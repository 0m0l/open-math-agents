import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1

open Finset ArithmeticFunction

private lemma sigma_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  simpa using sigma_one_apply_prime_pow (i := e) hp

private lemma geom_sum_mul (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ j ∈ Finset.range (e + 1), p ^ j = p ^ (e + 1) - 1 := by
  induction e with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have hpm : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp
    have hmul : (p - 1) * p ^ (m + 1) + p ^ (m + 1) = p * p ^ (m + 1) := by
      calc (p - 1) * p ^ (m + 1) + p ^ (m + 1)
          = ((p - 1) + 1) * p ^ (m + 1) := by ring
        _ = p * p ^ (m + 1) := by rw [Nat.sub_add_cancel hp]
    rw [pow_succ' p (m + 1)]
    omega

private lemma sigma_prime_pow_lt_ratio (p e : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ e) < p * p ^ e := by
  rw [sigma_prime_pow_eq p e hp, geom_sum_mul p e hp.pos, pow_succ' p e]
  have hpos : 1 ≤ p * p ^ e := Nat.mul_pos hp.pos (pow_pos hp.pos e)
  omega

private lemma ratio_mono (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) :
    q * (p - 1) ≤ p * (q - 1) := by
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
  nlinarith

private lemma sigma_prime_pow_lt_q (p q e : ℕ) (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigma 1 (p ^ e) < q * p ^ e := by
  have h1 := sigma_prime_pow_lt_ratio p e hp
  have h2 := ratio_mono q p hq hqp
  have h3 : (q - 1) * ((p - 1) * sigma 1 (p ^ e)) < (q - 1) * (p * p ^ e) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h4 : (p - 1) * ((q - 1) * sigma 1 (p ^ e)) < (p - 1) * (q * p ^ e) := by
    calc (p - 1) * ((q - 1) * sigma 1 (p ^ e))
        = (q - 1) * ((p - 1) * sigma 1 (p ^ e)) := by ring
      _ < (q - 1) * (p * p ^ e) := h3
      _ = (p * (q - 1)) * p ^ e := by ring
      _ ≤ (q * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * (q * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

private lemma sigma_prime_pow_ge_add_one (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + 1 ≤ sigma 1 (p ^ e) := by
  rw [sigma_prime_pow_eq p e hp]
  have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub
  rw [Finset.sum_insert (by simp [show (0 : ℕ) ≠ e by omega]), Finset.sum_singleton] at hle
  simp only [pow_zero] at hle
  omega

private lemma coprime_M_prime (p : ℕ) (hp : p.Prime) (h53 : 71 ≤ p) :
    Nat.Coprime 5709405 p := by
  rw [Nat.coprime_comm]
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have hM : (5709405 : ℕ) = 3 * (5 * (13 * (19 * (23 * 67)))) := by norm_num
  rw [hM] at hdvd
  rcases hp.dvd_mul.mp hdvd with h | hr; · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hr with h | hr; · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hr with h | hr; · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hr with h | hr; · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hr with h | h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega

private lemma sigma_M_eq : sigma 1 5709405 = 10967040 := by
  have hM : (5709405 : ℕ) = 3 * 5 * 13 * 19 * 23 * 67 := by norm_num
  rw [hM]
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  rw [hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num)]
  have sp : ∀ p : ℕ, p.Prime → sigma 1 p = p + 1 := fun p hp => by
    have := sigma_one_apply_prime_pow (i := 1) hp
    simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
               zero_add, pow_zero] at this
    omega
  rw [sp 3 (by norm_num), sp 5 (by norm_num), sp 13 (by norm_num),
      sp 19 (by norm_num), sp 23 (by norm_num), sp 67 (by norm_num)]
  norm_num

private lemma covers_insert {S : Finset ℕ} {lo hi d : ℕ}
    (hcov : ∀ k, lo ≤ k → k ≤ hi → ∃ T ⊆ S, ∑ x ∈ T, x = k)
    (hd : d ∉ S) (hle : d ≤ hi - lo + 1) (hlo : lo ≤ hi) :
    ∀ k, lo ≤ k → k ≤ hi + d → ∃ T ⊆ insert d S, ∑ x ∈ T, x = k := by
  intro k hk1 hk2
  by_cases h1 : k ≤ hi
  · obtain ⟨T, hTS, hsum⟩ := hcov k hk1 h1
    exact ⟨T, hTS.trans (Finset.subset_insert d S), hsum⟩
  · obtain ⟨T, hTS, hsum⟩ := hcov (k - d) (by omega) (by omega)
    have hdT : d ∉ T := fun h => hd (hTS h)
    refine ⟨insert d T, Finset.insert_subset_insert d hTS, ?_⟩
    rw [Finset.sum_insert hdT, hsum]
    omega

private lemma covers_greedy {S : Finset ℕ} {lo hi : ℕ} {ds : List ℕ}
    (hcov : ∀ k, lo ≤ k → k ≤ hi → ∃ T ⊆ S, ∑ x ∈ T, x = k)
    (hlo : lo ≤ hi) (hnd : ds.Nodup) (hdisj : ∀ d ∈ ds, d ∉ S)
    (hok : (ds.foldr (fun d rest h => d ≤ h - lo + 1 ∧ rest (h + d)) (fun _ => True)) hi) :
    ∀ k, lo ≤ k → k ≤ hi + ds.sum → ∃ T ⊆ S ∪ ds.toFinset, ∑ x ∈ T, x = k := by
  induction ds generalizing S hi with
  | nil => simpa using hcov
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hd_not, hds_nd⟩ := hnd
    dsimp only [List.foldr] at hok
    obtain ⟨hle, hok'⟩ := hok
    have hdS : d ∉ S := hdisj d List.mem_cons_self
    have hcov' := covers_insert hcov hdS hle hlo
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hd_not (h ▸ hx), hdisj x (List.mem_cons_of_mem d hx)⟩
    have hres := ih hcov' (by omega) hds_nd hdisj' hok'
    have hunion : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by
      ext x
      simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
    rw [hunion] at hres
    simpa [List.sum_cons, Nat.add_assoc] using hres

set_option maxHeartbeats 800000 in
private lemma L0_covers_a :
    ∀ k, 50 ≤ k → k ≤ 120 →
      ∃ T ⊆ ([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ).toFinset, ∑ x ∈ T, x = k := by
  intro k hk1 hk2
  interval_cases k
  · exact ⟨{3, 13, 15, 19}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 23}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 23, 39}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩

set_option maxHeartbeats 800000 in
private lemma L0_covers_b :
    ∀ k, 121 ≤ k → k ≤ 190 →
      ∃ T ⊆ ([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ).toFinset, ∑ x ∈ T, x = k := by
  intro k hk1 hk2
  interval_cases k
  · exact ⟨{1, 3, 5, 13, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 23, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 23, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 23, 39, 57}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 13, 15, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 13, 15, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 13, 15, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 5, 13, 15, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 15, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 15, 19, 23, 39, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{5, 15, 19, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 13, 19, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 13, 19, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{3, 5, 15, 19, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 3, 5, 15, 19, 23, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{13, 15, 39, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩
  · exact ⟨{1, 13, 15, 39, 57, 65}, by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, by rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num⟩

private lemma L0_covers :
    ∀ k, 50 ≤ k → k ≤ 190 →
      ∃ T ⊆ ([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ).toFinset, ∑ x ∈ T, x = k := by
  intro k hk1 hk2
  by_cases h1 : k ≤ 120
  · exact L0_covers_a k hk1 h1
  · exact L0_covers_b k (by omega) hk2

private lemma base_M_covers :
    ∃ D0 ⊆ (5709405 : ℕ).properDivisors,
      ∀ k, 50 ≤ k → k ≤ 5257585 → ∃ T ⊆ D0, ∑ x ∈ T, x = k := by
  have hchain : (([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ) ++ [67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135]).IsChain (· < ·) := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
               and_true]
    norm_num
  have hpw : (([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ) ++ [67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135]).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hchain
  have hnd_all : (([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ) ++ [67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135]).Nodup :=
    hpw.imp ne_of_lt
  have hnd1 : ([67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135] : List ℕ).Nodup := (List.nodup_append.mp hnd_all).2.1
  have hdisj : ∀ d ∈ ([67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135] : List ℕ),
      d ∉ ([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ).toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_all).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hok : (([67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135] : List ℕ).foldr
      (fun d rest h => d ≤ h - 50 + 1 ∧ rest (h + d)) (fun _ => True)) 190 := by
    dsimp only [List.foldr]
    norm_num
  have hsum : 190 + ([67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135] : List ℕ).sum = 5257585 := by norm_num
  have hcov := covers_greedy L0_covers (by omega) hnd1 hdisj hok
  rw [hsum] at hcov
  refine ⟨([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ).toFinset ∪ ([67, 69, 95, 115, 195, 201, 247, 285, 299, 335, 345, 437, 741, 871, 897, 1005, 1235, 1273, 1311, 1495, 1541, 2185, 2613, 3705, 3819, 4355, 4485, 4623, 5681, 6365, 6555, 7705, 13065, 16549, 17043, 19095, 20033, 23115, 28405, 29279, 49647, 60099, 82745, 85215, 87837, 100165, 146395, 248235, 300495, 380627, 439185, 1141881, 1903135] : List ℕ).toFinset, ?_, hcov⟩
  intro d hd
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append] at hd
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [Nat.mem_properDivisors]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨5709405, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1903135, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1141881, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨439185, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨380627, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨300495, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨248235, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨146395, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨100165, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨87837, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨85215, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨82745, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨60099, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨49647, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨29279, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨28405, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨23115, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨20033, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨19095, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨17043, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨16549, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨13065, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨7705, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨6555, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨6365, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨5681, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨4623, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨4485, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨4355, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨3819, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨3705, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2613, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2185, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1541, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1495, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1311, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1273, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1235, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1005, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨897, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨871, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨741, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨437, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨345, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨335, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨299, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨285, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨247, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨201, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨195, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨115, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨95, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨69, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨67, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨65, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨57, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨39, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨23, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨19, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨15, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨13, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨5, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨3, by norm_num⟩, by norm_num⟩

private lemma covers_mul_prime_pow (e : ℕ) {A U p : ℕ} {D : Finset ℕ}
    (hD_sub : D ⊆ A.properDivisors)
    (hcov : ∀ k, 50 ≤ k → k ≤ U → ∃ T ⊆ D, ∑ x ∈ T, x = k) (hU : 50 ≤ U)
    (hp : p.Prime) (hcop : Nat.Coprime A p)
    (hgap : 50 * p + 50 ≤ U) :
    ∃ D' ⊆ (A * p ^ e).properDivisors,
      ∀ k, 50 ≤ k → k ≤ U * sigma 1 (p ^ e) → ∃ T ⊆ D', ∑ x ∈ T, x = k := by
  rw [sigma_prime_pow_eq p e hp]
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (m + 1)).biUnion (fun j => D.image (fun d => d * p ^ j))
  have hS_sub : ∀ m, S m ⊆ (A * p ^ m).properDivisors := by
    intro m x hx
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
    obtain ⟨j, hj, d, hd, rfl⟩ := hx
    have hd' := Nat.mem_properDivisors.mp (hD_sub hd)
    rw [Nat.mem_properDivisors]
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    exact ⟨Nat.mul_dvd_mul hd'.1 (Nat.pow_dvd_pow p hjm),
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd'.2 (pow_pos hp.pos j))
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos hjm))⟩
  have hS_cov : ∀ m k, 50 ≤ k → k ≤ U * (∑ j ∈ Finset.range (m + 1), p ^ j) →
      ∃ T ⊆ S m, ∑ x ∈ T, x = k := by
    intro m
    induction m with
    | zero =>
      have hS0 : S 0 = D := by ext x; simp [S]
      rw [hS0]
      simpa using hcov
    | succ m ih =>
      set Tm : ℕ := ∑ j ∈ Finset.range (m + 1), p ^ j
      set P : ℕ := p ^ (m + 1)
      have hP_pos : 0 < P := pow_pos hp.pos (m + 1)
      have hSm1 : S (m + 1) = S m ∪ D.image (fun d => d * P) := by
        ext x
        simp only [S, P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨j, hj, d, hd, rfl⟩
          by_cases hjm : j < m + 1
          · exact Or.inl ⟨j, hjm, d, hd, rfl⟩
          · have hjeq : j = m + 1 := by omega
            subst hjeq
            exact Or.inr ⟨d, hd, rfl⟩
        · rintro (⟨j, hj, d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
          · exact ⟨j, by omega, d, hd, rfl⟩
          · exact ⟨m + 1, by omega, d, hd, rfl⟩
      have hdisj : Disjoint (S m) (D.image (fun d => d * P)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S, P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
        obtain ⟨j, hj, d1, hd1, rfl⟩ := hx1
        obtain ⟨d2, _, heq⟩ := hx2
        have hpow : p ^ (m + 1) = p ^ j * p ^ (m + 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, ← Nat.mul_assoc] at heq
        have hcancel : d1 = d2 * p ^ (m + 1 - j) := by
          have : d2 * p ^ j * p ^ (m + 1 - j) = (d2 * p ^ (m + 1 - j)) * p ^ j := by ring
          rw [this] at heq
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j) heq.symm
        have hp_dvd_d1 : p ∣ d1 := by
          rw [hcancel]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d2
        have hp_dvd_A : p ∣ A := hp_dvd_d1.trans (Nat.mem_properDivisors.mp (hD_sub hd1)).1
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_A dvd_rfl)
      have hTm_bound : 50 + 50 * P ≤ U * Tm := by
        cases m with
        | zero =>
          have hT0 : Tm = 1 := by simp [Tm]
          have hP0 : P = p := by simp [P]
          rw [hT0, hP0]; omega
        | succ m' =>
          have hpm_le : p ^ (m' + 1) + 1 ≤ Tm := by
            have hsub : ({0, m' + 1} : Finset ℕ) ⊆ Finset.range (m' + 1 + 1) := by
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
            have hsum_le := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub
            rw [Finset.sum_insert (by simp), Finset.sum_singleton] at hsum_le
            simp only [pow_zero] at hsum_le
            change 1 + p ^ (m' + 1) ≤ Tm at hsum_le
            omega
          have hPeq : P = p * p ^ (m' + 1) := by dsimp [P]; rw [pow_succ']
          have h1 : 50 * P ≤ U * p ^ (m' + 1) := by
            rw [hPeq, ← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
          have h2 : U * (p ^ (m' + 1) + 1) ≤ U * Tm := Nat.mul_le_mul_left U hpm_le
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
      have hsum_range : ∑ j ∈ Finset.range (m + 2), p ^ j = Tm + P := by
        dsimp [Tm, P]; rw [Finset.sum_range_succ]
      rw [hsum_range, Nat.mul_add, hSm1]
      intro k hk1 hk2
      by_cases hk_le : k ≤ U * Tm
      · obtain ⟨T, hTsub, hTsum⟩ := ih k hk1 hk_le
        exact ⟨T, hTsub.trans Finset.subset_union_left, hTsum⟩
      · have hsplit : ∃ q r, 50 ≤ q ∧ q ≤ U ∧ 50 ≤ r ∧ r ≤ U * Tm ∧ r + q * P = k := by
          by_cases hbig : k - 50 ≤ U * P
          · refine ⟨(k - 50) / P, 50 + (k - 50) % P, ?_, ?_, by omega, ?_, ?_⟩
            · exact (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
            · exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
            · have hmod := Nat.mod_lt (k - 50) hP_pos; have hP_le : P ≤ 50 * P := Nat.le_mul_of_pos_left P (by omega); omega
            · have hdm := Nat.div_add_mod (k - 50) P; rw [Nat.mul_comm] at hdm; omega
          · refine ⟨U, k - U * P, hU, le_rfl, by omega, by omega, by omega⟩
        obtain ⟨q, r, hq1, hq2, hr1, hr2, hrq⟩ := hsplit
        obtain ⟨T1, hT1sub, hT1sum⟩ := ih r hr1 hr2
        obtain ⟨T2, hT2sub, hT2sum⟩ := hcov q hq1 hq2
        let T2' := T2.image (fun d => d * P)
        have hT2'_sub : T2' ⊆ D.image (fun d => d * P) := Finset.image_subset_image hT2sub
        have hdisjT : Disjoint T1 T2' := hdisj.mono hT1sub hT2'_sub
        have hinj : Function.Injective (fun d : ℕ => d * P) := fun a b hab =>
          Nat.eq_of_mul_eq_mul_right hP_pos hab
        have hT2'_sum : ∑ x ∈ T2', x = q * P := by
          dsimp [T2']
          rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.sum_mul, hT2sum]
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1sub hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hT1sum, hT2'_sum, hrq]
  exact ⟨S e, hS_sub e, hS_cov e⟩

private lemma p1_le_137
    {p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (heq : 365568 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
        sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)) =
      380627 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) + 1) :
    p1 ≤ 137 := by
  by_contra hgt
  have hb1 : 139 ≤ p1 := by
    have : p1 ≠ 138 := fun h => by subst h; norm_num at hp1
    omega
  have hb2 : 149 ≤ p2 := by
    have hnot : ∀ x, 140 ≤ x → x ≤ 148 → ¬ x.Prime := by intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2
  have hb3 : 151 ≤ p3 := by
    have : p3 ≠ 150 := fun h => by subst h; norm_num at hp3
    omega
  have hb4 : 157 ≤ p4 := by
    have hnot : ∀ x, 152 ≤ x → x ≤ 156 → ¬ x.Prime := by intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4
  have hb5 : 163 ≤ p5 := by
    have hnot : ∀ x, 158 ≤ x → x ≤ 162 → ¬ x.Prime := by intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p5 (by omega) (by omega) hp5
  have hb6 : 167 ≤ p6 := by
    have hnot : ∀ x, 164 ≤ x → x ≤ 166 → ¬ x.Prime := by intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p6 (by omega) (by omega) hp6
  have r1 := sigma_prime_pow_lt_q p1 139 e1 hp1 (by norm_num) hb1
  have r2 := sigma_prime_pow_lt_q p2 149 e2 hp2 (by norm_num) hb2
  have r3 := sigma_prime_pow_lt_q p3 151 e3 hp3 (by norm_num) hb3
  have r4 := sigma_prime_pow_lt_q p4 157 e4 hp4 (by norm_num) hb4
  have r5 := sigma_prime_pow_lt_q p5 163 e5 hp5 (by norm_num) hb5
  have r6 := sigma_prime_pow_lt_q p6 167 e6 hp6 (by norm_num) hb6
  have hprod : (138 * 148 * 150 * 156 * 162 * 166) *
      (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
        sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)) <
      (139 * 149 * 151 * 157 * 163 * 167) *
        (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have h12' := Nat.mul_lt_mul'' r1 r2
    have h34' := Nat.mul_lt_mul'' r3 r4
    have h56' := Nat.mul_lt_mul'' r5 r6
    have h14' := Nat.mul_lt_mul'' h12' h34'
    have h16' := Nat.mul_lt_mul'' h14' h56'
    calc _ = (138 * sigma 1 (p1 ^ e1) * (148 * sigma 1 (p2 ^ e2))) *
             (150 * sigma 1 (p3 ^ e3) * (156 * sigma 1 (p4 ^ e4))) *
             (162 * sigma 1 (p5 ^ e5) * (166 * sigma 1 (p6 ^ e6))) := by ring
      _ < _ := h16'
      _ = _ := by ring
  have hcoef : (365568 : ℕ) * (139 * 149 * 151 * 157 * 163 * 167) ≤
      380627 * (138 * 148 * 150 * 156 * 162 * 166) := by norm_num
  have hlt : 365568 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
      sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)) <
      380627 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by norm_num : 0 < 365568)
    have hle := Nat.mul_le_mul_right
      (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) hcoef
    have hfin : (138 * 148 * 150 * 156 * 162 * 166) *
        (365568 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
          sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6))) <
        (138 * 148 * 150 * 156 * 162 * 166) *
          (380627 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)) := by
      calc _ = 365568 * ((138 * 148 * 150 * 156 * 162 * 166) *
                (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
                  sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6))) := by ring
        _ < 365568 * ((139 * 149 * 151 * 157 * 163 * 167) *
              (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)) := hmul
        _ = (365568 * (139 * 149 * 151 * 157 * 163 * 167)) *
              (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
        _ ≤ (380627 * (138 * 148 * 150 * 156 * 162 * 166)) *
              (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := hle
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left hfin
  omega

private lemma mod_23396352_of_dio (Q m : ℕ) (hQ_ge : 13977253 ≤ Q)
    (hlin : 23396352 * m = 380627 * Q + 1) : Q % 23396352 = 13977253 := by
  have hmul_inv : 23396352 * (9419099 * m) + 13977253 = 23396352 * (153236 * Q + 1) + Q := by
    have : 380627 * 9419099 = 23396352 * 153236 + 1 := by norm_num
    have h1 : 9419099 * (23396352 * m) = 9419099 * (380627 * Q + 1) := by rw [hlin]
    have h2 : 9419099 * (380627 * Q + 1) = (380627 * 9419099) * Q + 9419099 := by ring
    have h3 : (380627 * 9419099) * Q + 9419099 =
        23396352 * (153236 * Q) + Q + 9419099 := by rw [this]; ring
    rw [h2, h3] at h1
    have h4 : 23396352 * (9419099 * m) = 23396352 * (153236 * Q) + Q + 9419099 := by linarith
    have h5 : 23396352 * (153236 * Q + 1) = 23396352 * (153236 * Q) + 23396352 := by ring
    have h6 : 9419099 + 13977253 = 23396352 := by norm_num
    linarith
  have hle : 153236 * Q + 1 ≤ 9419099 * m := by
    have : 23396352 * (153236 * Q + 1) ≤ 23396352 * (9419099 * m) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have hdvd : 23396352 ∣ Q - 13977253 := by
    refine ⟨9419099 * m - (153236 * Q + 1), ?_⟩
    rw [Nat.mul_sub]
    have hsub : 23396352 * (153236 * Q + 1) + (Q - 13977253) = 23396352 * (9419099 * m) := by
      have : 13977253 + (Q - 13977253) = Q := Nat.add_sub_of_le hQ_ge
      linarith
    exact (Nat.sub_eq_of_eq_add (by linarith)).symm
  obtain ⟨q, hq⟩ := hdvd
  have hQ_eq' : Q = 13977253 + 23396352 * q := by
    have : 13977253 + (Q - 13977253) = Q := Nat.add_sub_of_le hQ_ge
    linarith
  rw [hQ_eq', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num)]

/-- Squarefree excess-30 Diophantine residual for M = 5709405 and 6 primes >= 71 (at most 7486193 candidates). -/
def H1 : Prop :=
  ∀ (p1 p2 p3 p4 p5 p6 : ℕ),
    p1.Prime → p2.Prime → p3.Prime → p4.Prime → p5.Prime → p6.Prime →
    71 ≤ p1 → p1 ≤ 137 → p1 < p2 → p2 < p3 → p3 < p4 → p4 < p5 → p5 < p6 →
    let Q := p1 * p2 * p3 * p4 * p5 * p6
    let S := (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
    Q ≤ 175149599651802 →
    Q % 23396352 = 13977253 →
    365568 * S = 380627 * Q + 1 →
    365568 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) <
      380627 * (p1 * p2 * p3 * p4 * p5) →
    False

/-- Non-squarefree excess-30 Diophantine residual for M = 5709405 and 6 prime powers >= 71. -/
def H2 : Prop :=
  ∀ (p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ),
    p1.Prime → p2.Prime → p3.Prime → p4.Prime → p5.Prime → p6.Prime →
    71 ≤ p1 → p1 ≤ 137 → p1 < p2 → p2 < p3 → p3 < p4 → p4 < p5 → p5 < p6 →
    1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → 1 ≤ e5 → 1 ≤ e6 →
    (2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3 ∨ 2 ≤ e4 ∨ 2 ≤ e5 ∨ 2 ≤ e6) →
    let Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6
    let S := ArithmeticFunction.sigma 1 Q
    Q ≤ 175149599651802 →
    365568 * S = 380627 * Q + 1 →
    (∀ d ∈ (5709405 * Q).properDivisors, d.Deficient) →
    False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 xs ys hfits _
  dsimp only
  intro hlt hweird hdef_all
  obtain ⟨hxs_f2, hys_fold, hys_len⟩ := hfits
  rcases xs with _ | ⟨⟨q1, a1⟩, xs1⟩; · cases hxs_f2
  rcases List.forall₂_cons.mp hxs_f2 with ⟨hx1, hxs1⟩
  rcases xs1 with _ | ⟨⟨q2, a2⟩, xs2⟩; · cases hxs1
  rcases List.forall₂_cons.mp hxs1 with ⟨hx2, hxs2⟩
  rcases xs2 with _ | ⟨⟨q3, a3⟩, xs3⟩; · cases hxs2
  rcases List.forall₂_cons.mp hxs2 with ⟨hx3, hxs3⟩
  rcases xs3 with _ | ⟨⟨q4, a4⟩, xs4⟩; · cases hxs3
  rcases List.forall₂_cons.mp hxs3 with ⟨hx4, hxs4⟩
  rcases xs4 with _ | ⟨⟨q5, a5⟩, xs5⟩; · cases hxs4
  rcases List.forall₂_cons.mp hxs4 with ⟨hx5, hxs5⟩
  rcases xs5 with _ | ⟨⟨q6, a6⟩, xs6⟩; · cases hxs5
  rcases List.forall₂_cons.mp hxs5 with ⟨hx6, hxs6⟩
  rcases xs6 with _ | ⟨_, _⟩; swap; · cases hxs6
  have hq1 : q1 = 3 := hx1.2.1.symm; have ha1 : a1 = 1 := (hx1.2.2.2 rfl).symm
  have hq2 : q2 = 5 := hx2.2.1.symm; have ha2 : a2 = 1 := (hx2.2.2.2 rfl).symm
  have hq3 : q3 = 13 := hx3.2.1.symm; have ha3 : a3 = 1 := (hx3.2.2.2 rfl).symm
  have hq4 : q4 = 19 := hx4.2.1.symm; have ha4 : a4 = 1 := (hx4.2.2.2 rfl).symm
  have hq5 : q5 = 23 := hx5.2.1.symm; have ha5 : a5 = 1 := (hx5.2.2.2 rfl).symm
  have hq6 : q6 = 67 := hx6.2.1.symm; have ha6 : a6 = 1 := (hx6.2.2.2 rfl).symm
  subst hq1; subst ha1; subst hq2; subst ha2; subst hq3; subst ha3
  subst hq4; subst ha4; subst hq5; subst ha5; subst hq6; subst ha6
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩,
      _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, ys_rest⟩⟩⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  rcases ys_rest with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  obtain ⟨h49_p1, _, hp1, hodd1, he1, hys_fold⟩ := hys_fold
  obtain ⟨hp1_p2, _, hp2, hodd2, he2, hys_fold⟩ := hys_fold
  obtain ⟨hp2_p3, _, hp3, hodd3, he3, hys_fold⟩ := hys_fold
  obtain ⟨hp3_p4, _, hp4, hodd4, he4, hys_fold⟩ := hys_fold
  obtain ⟨hp4_p5, _, hp5, hodd5, he5, hys_fold⟩ := hys_fold
  obtain ⟨hp5_p6, _, hp6, hodd6, he6, _⟩ := hys_fold
  have h53 : 71 ≤ p1 := by
    have hnot : ∀ x, 69 ≤ x → x ≤ 70 → ¬ x.Prime := by intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1
  have h12 : p1 < p2 := by omega
  have h23 : p2 < p3 := by omega
  have h34 : p3 < p4 := by omega
  have h45 : p4 < p5 := by omega
  have h56 : p5 < p6 := by omega
  set Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6
  have hn_eq : (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (67, 1)] ++
      [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)]).map
      (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = 5709405 * Q := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
               List.prod_cons, List.prod_nil, mul_one, Q]
    ring
  rw [hn_eq] at hlt hweird hdef_all
  have hQ_le : Q ≤ 175149599651802 := by omega
  have hcop_pow : ∀ a b e : ℕ, Nat.Coprime a b → Nat.Coprime a (b ^ e) :=
    fun _ _ _ h => h.pow_right _
  have hcp : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → Nat.Coprime a b :=
    fun ha hb hab => (Nat.coprime_primes ha hb).mpr (by omega)
  have hcM1 := hcop_pow _ _ e1 (coprime_M_prime p1 hp1 h53)
  have hcM2 := hcop_pow _ _ e2 (coprime_M_prime p2 hp2 (by omega))
  have hcM3 := hcop_pow _ _ e3 (coprime_M_prime p3 hp3 (by omega))
  have hcM4 := hcop_pow _ _ e4 (coprime_M_prime p4 hp4 (by omega))
  have hcM5 := hcop_pow _ _ e5 (coprime_M_prime p5 hp5 (by omega))
  have hcM6 := hcop_pow _ _ e6 (coprime_M_prime p6 hp6 (by omega))
  have hc12 := (hcp hp1 hp2 h12).pow e1 e2
  have hc13 := (hcp hp1 hp3 (by omega)).pow e1 e3
  have hc14 := (hcp hp1 hp4 (by omega)).pow e1 e4
  have hc15 := (hcp hp1 hp5 (by omega)).pow e1 e5
  have hc16 := (hcp hp1 hp6 (by omega)).pow e1 e6
  have hc23 := (hcp hp2 hp3 h23).pow e2 e3
  have hc24 := (hcp hp2 hp4 (by omega)).pow e2 e4
  have hc25 := (hcp hp2 hp5 (by omega)).pow e2 e5
  have hc26 := (hcp hp2 hp6 (by omega)).pow e2 e6
  have hc34 := (hcp hp3 hp4 h34).pow e3 e4
  have hc35 := (hcp hp3 hp5 (by omega)).pow e3 e5
  have hc36 := (hcp hp3 hp6 (by omega)).pow e3 e6
  have hc45 := (hcp hp4 hp5 h45).pow e4 e5
  have hc46 := (hcp hp4 hp6 (by omega)).pow e4 e6
  have hc56 := (hcp hp5 hp6 h56).pow e5 e6
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hsigQ : sigma 1 Q =
      sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
        sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) := by
    dsimp only [Q]
    rw [hm.map_mul_of_coprime ((((hc16.mul_left hc26).mul_left hc36).mul_left hc46).mul_left hc56),
        hm.map_mul_of_coprime (((hc15.mul_left hc25).mul_left hc35).mul_left hc45),
        hm.map_mul_of_coprime ((hc14.mul_left hc24).mul_left hc34),
        hm.map_mul_of_coprime (hc13.mul_left hc23),
        hm.map_mul_of_coprime hc12]
  have hcopMQ : Nat.Coprime 5709405 Q := by
    dsimp only [Q]
    exact ((((hcM1.mul_right hcM2).mul_right hcM3).mul_right hcM4).mul_right hcM5).mul_right hcM6
  have hsigN : sigma 1 (5709405 * Q) = 10967040 * sigma 1 Q := by
    rw [hm.map_mul_of_coprime hcopMQ, sigma_M_eq]
  have hsum_prop : ∑ d ∈ (5709405 * Q).properDivisors, d = sigma 1 (5709405 * Q) - 5709405 * Q := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 5709405 * Q)
    rw [← sigma_one_apply] at h
    omega
  have habund : 2 * (5709405 * Q) < sigma 1 (5709405 * Q) := by
    have hab := hweird.1
    unfold Nat.Abundant at hab
    omega
  have hdiv30 : 30 ∣ (sigma 1 (5709405 * Q) - 2 * (5709405 * Q)) := by
    refine ⟨365568 * sigma 1 Q - 380627 * Q, ?_⟩
    rw [hsigN]
    omega
  have hupper : sigma 1 (5709405 * Q) - 2 * (5709405 * Q) ≤ 5257585 * sigma 1 Q := by
    have r1 := (sigma_prime_pow_lt_q p1 71 e1 hp1 (by norm_num) h53).le
    have r2 := (sigma_prime_pow_lt_q p2 71 e2 hp2 (by norm_num) (by omega)).le
    have r3 := (sigma_prime_pow_lt_q p3 71 e3 hp3 (by norm_num) (by omega)).le
    have r4 := (sigma_prime_pow_lt_q p4 71 e4 hp4 (by norm_num) (by omega)).le
    have r5 := (sigma_prime_pow_lt_q p5 71 e5 hp5 (by norm_num) (by omega)).le
    have r6 := (sigma_prime_pow_lt_q p6 71 e6 hp6 (by norm_num) (by omega)).le
    have hsig_le : 70 ^ 6 * sigma 1 Q ≤ 71 ^ 6 * Q := by
      rw [hsigQ]; dsimp only [Q]
      have h12' := Nat.mul_le_mul r1 r2
      have h34' := Nat.mul_le_mul r3 r4
      have h56' := Nat.mul_le_mul r5 r6
      have h14' := Nat.mul_le_mul h12' h34'
      have h16' := Nat.mul_le_mul h14' h56'
      calc _ = (70 * sigma 1 (p1 ^ e1) * (70 * sigma 1 (p2 ^ e2))) *
               (70 * sigma 1 (p3 ^ e3) * (70 * sigma 1 (p4 ^ e4))) *
               (70 * sigma 1 (p5 ^ e5) * (70 * sigma 1 (p6 ^ e6))) := by ring
        _ ≤ _ := h16'
        _ = _ := by ring
    have hcoef : (5709455 : ℕ) * 71 ^ 6 ≤ 11418810 * 70 ^ 6 := by norm_num
    have hmul : 5709455 * sigma 1 Q ≤ 11418810 * Q := by
      have hfin : 70 ^ 6 * (5709455 * sigma 1 Q) ≤ 70 ^ 6 * (11418810 * Q) := by
        calc 70 ^ 6 * (5709455 * sigma 1 Q) = 5709455 * (70 ^ 6 * sigma 1 Q) := by ring
          _ ≤ 5709455 * (71 ^ 6 * Q) := Nat.mul_le_mul_left _ hsig_le
          _ = (5709455 * 71 ^ 6) * Q := by ring
          _ ≤ (11418810 * 70 ^ 6) * Q := Nat.mul_le_mul_right _ hcoef
          _ = 70 ^ 6 * (11418810 * Q) := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    rw [hsigN]
    omega
  by_cases he60 : 60 ≤ sigma 1 (5709405 * Q) - 2 * (5709405 * Q)
  · obtain ⟨D0, hD0_sub, hD0_cov⟩ := base_M_covers
    have hpow_ge : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ≤ p ^ e := fun p e hp he => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hp1_le : p1 ≤ p1 ^ e1 := hpow_ge p1 e1 hp1 he1
    have hp2_le : p2 ≤ p2 ^ e2 := hpow_ge p2 e2 hp2 he2
    have hp3_le : p3 ≤ p3 ^ e3 := hpow_ge p3 e3 hp3 he3
    have hp4_le : p4 ≤ p4 ^ e4 := hpow_ge p4 e4 hp4 he4
    have hp5_le : p5 ≤ p5 ^ e5 := hpow_ge p5 e5 hp5 he5
    have hp6_le : p6 ≤ p6 ^ e6 := hpow_ge p6 e6 hp6 he6
    have hp_prod_le : p1 * p2 * p3 * p4 * p5 * p6 ≤ Q := by
      dsimp only [Q]; gcongr
    have hs_ge : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ^ e ≤ sigma 1 (p ^ e) := fun p e hp he => by
      have := sigma_prime_pow_ge_add_one p e hp he; omega
    have hs1 := hs_ge p1 e1 hp1 he1
    have hs2 := hs_ge p2 e2 hp2 he2
    have hs3 := hs_ge p3 e3 hp3 he3
    have hs4 := hs_ge p4 e4 hp4 he4
    have hs5 := hs_ge p5 e5 hp5 he5
    have hs6 := hs_ge p6 e6 hp6 he6
    have hg1 : 50 * p1 + 50 ≤ 5257585 := by
      have h6 : p1 ^ 6 ≤ 175149599651802 := by
        calc p1 ^ 6 = p1 * p1 * p1 * p1 * p1 * p1 := by ring
          _ ≤ p1 * p2 * p3 * p4 * p5 * p6 := by gcongr <;> omega
          _ ≤ 175149599651802 := hp_prod_le.trans hQ_le
      by_contra hbig
      have : 237 ^ 6 ≤ p1 ^ 6 := Nat.pow_le_pow_left (by omega) 6
      norm_num at this; omega
    obtain ⟨D1, hD1_sub, hD1_cov⟩ :=
      covers_mul_prime_pow e1 hD0_sub hD0_cov (by omega) hp1 (coprime_M_prime p1 hp1 h53) hg1
    have hU1_ge : 50 ≤ 5257585 * sigma 1 (p1 ^ e1) := by
      have := Nat.mul_le_mul_left 5257585 (show 1 ≤ sigma 1 (p1 ^ e1) by omega); omega
    have hg2 : 50 * p2 + 50 ≤ 5257585 * sigma 1 (p1 ^ e1) := by
      have h5 : p2 ^ 5 ≤ 175149599651802 := by
        calc p2 ^ 5 = p2 * p2 * p2 * p2 * p2 := by ring
          _ ≤ p2 * p3 * p4 * p5 * p6 := by gcongr <;> omega
          _ = 1 * (p2 * p3 * p4 * p5 * p6) := by ring
          _ ≤ p1 * (p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul_right _ hp1.pos
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 175149599651802 := hp_prod_le.trans hQ_le
      have hp2_b : p2 ≤ 705 := by
        by_contra hbig
        have : 706 ^ 5 ≤ p2 ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at this; omega
      have hbase : 50 * p2 + 50 ≤ 5257585 := by omega
      exact hbase.trans (by
        have := Nat.mul_le_mul_left 5257585 (show 1 ≤ sigma 1 (p1 ^ e1) by omega); omega)
    have hcop2 : Nat.Coprime (5709405 * p1 ^ e1) p2 :=
      (coprime_M_prime p2 hp2 (by omega)).mul_left ((hcp hp1 hp2 h12).pow_left e1)
    obtain ⟨D2, hD2_sub, hD2_cov⟩ := covers_mul_prime_pow e2 hD1_sub hD1_cov hU1_ge hp2 hcop2 hg2
    have hU2_ge : 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) := by
      have := Nat.mul_le_mul_left (5257585 * sigma 1 (p1 ^ e1)) (show 1 ≤ sigma 1 (p2 ^ e2) by omega)
      omega
    have hg3 : 50 * p3 + 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) := by
      have h4 : p3 ^ 4 ≤ 175149599651802 := by
        calc p3 ^ 4 = p3 * p3 * p3 * p3 := by ring
          _ ≤ p3 * p4 * p5 * p6 := by gcongr <;> omega
          _ = 1 * (p3 * p4 * p5 * p6) := by ring
          _ ≤ (p1 * p2) * (p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul_right _ (Nat.mul_pos hp1.pos hp2.pos)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 175149599651802 := hp_prod_le.trans hQ_le
      have hp3_b : p3 ≤ 3637 := by
        by_contra hbig
        have : 3638 ^ 4 ≤ p3 ^ 4 := Nat.pow_le_pow_left (by omega) 4
        norm_num at this; omega
      have hbase : 50 * p3 + 50 ≤ 5257585 := by omega
      have h1_le : 1 ≤ sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) := Nat.mul_pos (by omega) (by omega)
      calc 50 * p3 + 50 ≤ 5257585 := hbase
        _ = 5257585 * 1 := by ring
        _ ≤ 5257585 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2)) := Nat.mul_le_mul_left _ h1_le
        _ = 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) := by ring
    have hcop3 : Nat.Coprime (5709405 * p1 ^ e1 * p2 ^ e2) p3 :=
      ((coprime_M_prime p3 hp3 (by omega)).mul_left ((hcp hp1 hp3 (by omega)).pow_left e1)).mul_left
        ((hcp hp2 hp3 h23).pow_left e2)
    obtain ⟨D3, hD3_sub, hD3_cov⟩ := covers_mul_prime_pow e3 hD2_sub hD2_cov hU2_ge hp3 hcop3 hg3
    have hU3_ge : 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) := by
      have := Nat.mul_le_mul_left (5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2))
        (show 1 ≤ sigma 1 (p3 ^ e3) by omega)
      omega
    have hP3 : 409457 ≤ p1 * p2 * p3 := by
      have h2' : 73 ≤ p2 := by
        have : p2 ≠ 72 := fun h => by subst h; norm_num at hp2
        omega
      have h3' : 79 ≤ p3 := by
        have hnot : ∀ x, 74 ≤ x → x ≤ 78 → ¬ x.Prime := by intro x a b; interval_cases x <;> norm_num
        by_contra hc; exact hnot p3 (by omega) (by omega) hp3
      calc 409457 = 71 * 73 * 79 := by norm_num
        _ ≤ p1 * p2 * p3 := by gcongr
    have hg4 : 50 * p4 + 50 ≤
        5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) := by
      have hp4_le_Q : (p1 * p2 * p3) * p4 ≤ 175149599651802 := by
        calc (p1 * p2 * p3) * p4 = (p1 * p2 * p3 * p4) * 1 := by ring
          _ ≤ (p1 * p2 * p3 * p4) * (p5 * p6) :=
              Nat.mul_le_mul_left _ (Nat.mul_pos hp5.pos hp6.pos)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 175149599651802 := hp_prod_le.trans hQ_le
      have hprod_le_sig : p1 * p2 * p3 ≤ sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) := by
        gcongr <;> omega
      have hmul_b : (p1 * p2 * p3) * (50 * p4 + 50) ≤ 5257585 * (p1 * p2 * p3) ^ 2 := by
        have h1' : 50 * ((p1 * p2 * p3) * p4) ≤ 50 * 175149599651802 :=
          Nat.mul_le_mul_left 50 hp4_le_Q
        have h2' : 50 * (p1 * p2 * p3) ≤ (p1 * p2 * p3) ^ 2 := by
          calc 50 * (p1 * p2 * p3) ≤ (p1 * p2 * p3) * (p1 * p2 * p3) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (p1 * p2 * p3) ^ 2 := by ring
        have hsq : 409457 ^ 2 ≤ (p1 * p2 * p3) ^ 2 := Nat.pow_le_pow_left hP3 2
        have hnum : 50 * 175149599651802 ≤ 5257584 * 409457 ^ 2 := by norm_num
        have h3' : 50 * 175149599651802 ≤ 5257584 * (p1 * p2 * p3) ^ 2 :=
          hnum.trans (Nat.mul_le_mul_left _ hsq)
        calc (p1 * p2 * p3) * (50 * p4 + 50)
            = 50 * ((p1 * p2 * p3) * p4) + 50 * (p1 * p2 * p3) := by ring
          _ ≤ 5257584 * (p1 * p2 * p3) ^ 2 + (p1 * p2 * p3) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 5257585 * (p1 * p2 * p3) ^ 2 := by ring
      have hfin : (p1 * p2 * p3) * (50 * p4 + 50) ≤
          (p1 * p2 * p3) * (5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3)) := by
        calc _ ≤ 5257585 * (p1 * p2 * p3) ^ 2 := hmul_b
          _ = (p1 * p2 * p3) * (5257585 * (p1 * p2 * p3)) := by ring
          _ ≤ (p1 * p2 * p3) * (5257585 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_le_sig)
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by positivity)
    have hcop4 : Nat.Coprime (5709405 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) p4 :=
      (((coprime_M_prime p4 hp4 (by omega)).mul_left ((hcp hp1 hp4 (by omega)).pow_left e1)).mul_left
        ((hcp hp2 hp4 (by omega)).pow_left e2)).mul_left ((hcp hp3 hp4 h34).pow_left e3)
    obtain ⟨D4, hD4_sub, hD4_cov⟩ := covers_mul_prime_pow e4 hD3_sub hD3_cov hU3_ge hp4 hcop4 hg4
    have hU4_ge : 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
        sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) := by
      have := Nat.mul_le_mul_left
        (5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3))
        (show 1 ≤ sigma 1 (p4 ^ e4) by omega)
      omega
    have hg5 : 50 * p5 + 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
        sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) := by
      have hp5_le_Q : (p1 * p2 * p3 * p4) * p5 ≤ 175149599651802 := by
        calc (p1 * p2 * p3 * p4) * p5 = (p1 * p2 * p3 * p4 * p5) * 1 := by ring
          _ ≤ (p1 * p2 * p3 * p4 * p5) * p6 := Nat.mul_le_mul_left _ hp6.pos
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 175149599651802 := hp_prod_le.trans hQ_le
      have hP4 : 409457 ≤ p1 * p2 * p3 * p4 := by
        calc 409457 = 409457 * 1 := by ring
          _ ≤ (p1 * p2 * p3) * p4 := Nat.mul_le_mul hP3 hp4.pos
      have hprod_le_sig : p1 * p2 * p3 * p4 ≤
          sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) := by
        gcongr <;> omega
      have hmul_b : (p1 * p2 * p3 * p4) * (50 * p5 + 50) ≤
          5257585 * (p1 * p2 * p3 * p4) ^ 2 := by
        have h1' : 50 * ((p1 * p2 * p3 * p4) * p5) ≤ 50 * 175149599651802 :=
          Nat.mul_le_mul_left 50 hp5_le_Q
        have h2' : 50 * (p1 * p2 * p3 * p4) ≤ (p1 * p2 * p3 * p4) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4) ≤ (p1 * p2 * p3 * p4) * (p1 * p2 * p3 * p4) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (p1 * p2 * p3 * p4) ^ 2 := by ring
        have hsq : 409457 ^ 2 ≤ (p1 * p2 * p3 * p4) ^ 2 := Nat.pow_le_pow_left hP4 2
        have hnum : 50 * 175149599651802 ≤ 5257584 * 409457 ^ 2 := by norm_num
        have h3' : 50 * 175149599651802 ≤ 5257584 * (p1 * p2 * p3 * p4) ^ 2 :=
          hnum.trans (Nat.mul_le_mul_left _ hsq)
        calc (p1 * p2 * p3 * p4) * (50 * p5 + 50)
            = 50 * ((p1 * p2 * p3 * p4) * p5) + 50 * (p1 * p2 * p3 * p4) := by ring
          _ ≤ 5257584 * (p1 * p2 * p3 * p4) ^ 2 + (p1 * p2 * p3 * p4) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 5257585 * (p1 * p2 * p3 * p4) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4) * (50 * p5 + 50) ≤
          (p1 * p2 * p3 * p4) * (5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
            sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4)) := by
        calc _ ≤ 5257585 * (p1 * p2 * p3 * p4) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4) * (5257585 * (p1 * p2 * p3 * p4)) := by ring
          _ ≤ (p1 * p2 * p3 * p4) * (5257585 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
                sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_le_sig)
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by positivity)
    have hcop5 : Nat.Coprime (5709405 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) p5 :=
      ((((coprime_M_prime p5 hp5 (by omega)).mul_left ((hcp hp1 hp5 (by omega)).pow_left e1)).mul_left
        ((hcp hp2 hp5 (by omega)).pow_left e2)).mul_left ((hcp hp3 hp5 (by omega)).pow_left e3)).mul_left
        ((hcp hp4 hp5 h45).pow_left e4)
    obtain ⟨D5, hD5_sub, hD5_cov⟩ := covers_mul_prime_pow e5 hD4_sub hD4_cov hU4_ge hp5 hcop5 hg5
    have hU5_ge : 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
        sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) := by
      have := Nat.mul_le_mul_left
        (5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4))
        (show 1 ≤ sigma 1 (p5 ^ e5) by omega)
      omega
    have hg6 : 50 * p6 + 50 ≤ 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
        sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) := by
      have hp6_le_Q : (p1 * p2 * p3 * p4 * p5) * p6 ≤ 175149599651802 :=
        hp_prod_le.trans hQ_le
      have hP5 : 409457 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 409457 = 409457 * 1 * 1 := by ring
          _ ≤ (p1 * p2 * p3) * p4 * p5 := Nat.mul_le_mul (Nat.mul_le_mul hP3 hp4.pos) hp5.pos
      have hprod_le_sig : p1 * p2 * p3 * p4 * p5 ≤
          sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
            sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) := by
        gcongr <;> omega
      have hmul_b : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤
          5257585 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
        have h1' : 50 * ((p1 * p2 * p3 * p4 * p5) * p6) ≤ 50 * 175149599651802 :=
          Nat.mul_le_mul_left 50 hp6_le_Q
        have h2' : 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4 * p5) ≤
                (p1 * p2 * p3 * p4 * p5) * (p1 * p2 * p3 * p4 * p5) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (p1 * p2 * p3 * p4 * p5) ^ 2 := by ring
        have hsq : 409457 ^ 2 ≤ (p1 * p2 * p3 * p4 * p5) ^ 2 := Nat.pow_le_pow_left hP5 2
        have hnum : 50 * 175149599651802 ≤ 5257584 * 409457 ^ 2 := by norm_num
        have h3' : 50 * 175149599651802 ≤ 5257584 * (p1 * p2 * p3 * p4 * p5) ^ 2 :=
          hnum.trans (Nat.mul_le_mul_left _ hsq)
        calc (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50)
            = 50 * ((p1 * p2 * p3 * p4 * p5) * p6) + 50 * (p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ 5257584 * (p1 * p2 * p3 * p4 * p5) ^ 2 + (p1 * p2 * p3 * p4 * p5) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 5257585 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤
          (p1 * p2 * p3 * p4 * p5) * (5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
            sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5)) := by
        calc _ ≤ 5257585 * (p1 * p2 * p3 * p4 * p5) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4 * p5) * (5257585 * (p1 * p2 * p3 * p4 * p5)) := by ring
          _ ≤ (p1 * p2 * p3 * p4 * p5) * (5257585 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
                sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_le_sig)
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by positivity)
    have hcop6 : Nat.Coprime (5709405 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) p6 :=
      (((((coprime_M_prime p6 hp6 (by omega)).mul_left ((hcp hp1 hp6 (by omega)).pow_left e1)).mul_left
        ((hcp hp2 hp6 (by omega)).pow_left e2)).mul_left ((hcp hp3 hp6 (by omega)).pow_left e3)).mul_left
        ((hcp hp4 hp6 (by omega)).pow_left e4)).mul_left ((hcp hp5 hp6 h56).pow_left e5)
    obtain ⟨D6, hD6_sub, hD6_cov⟩ := covers_mul_prime_pow e6 hD5_sub hD5_cov hU5_ge hp6 hcop6 hg6
    have hD6_sub' : D6 ⊆ (5709405 * Q).properDivisors := by
      have : 5709405 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = 5709405 * Q := by
        dsimp only [Q]; ring
      rwa [← this]
    have hhi_eq : 5257585 * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
        sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) = 5257585 * sigma 1 Q := by
      rw [hsigQ]; ring
    rw [hhi_eq] at hD6_cov
    obtain ⟨T, hT_sub, hT_sum⟩ :=
      hD6_cov (sigma 1 (5709405 * Q) - 2 * (5709405 * Q)) (by omega) hupper
    have hT_pd : T ⊆ (5709405 * Q).properDivisors := hT_sub.trans hD6_sub'
    have hcomp_sum : ∑ x ∈ (5709405 * Q).properDivisors \ T, x = 5709405 * Q := by
      have hs := Finset.sum_sdiff hT_pd (f := id)
      simp only [id_eq] at hs
      omega
    have hn_pos : 0 < 5709405 * Q := by
      have : 0 < Q := by
        dsimp only [Q]
        have := hp1.pos; have := hp2.pos; have := hp3.pos
        have := hp4.pos; have := hp5.pos; have := hp6.pos
        positivity
      positivity
    exact hweird.2 ⟨hn_pos, (5709405 * Q).properDivisors \ T, Finset.sdiff_subset, hcomp_sum⟩
  · have he30 : sigma 1 (5709405 * Q) - 2 * (5709405 * Q) = 30 := by
      obtain ⟨t, ht⟩ := hdiv30
      omega
    have hdio : 365568 * sigma 1 Q = 380627 * Q + 1 := by
      rw [hsigN] at he30 habund
      omega
    have hdio' : 365568 * (sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
        sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6)) =
        380627 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) + 1 := by
      rw [← hsigQ]; exact hdio
    have hp1_137 : p1 ≤ 137 := p1_le_137 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hdio'
    by_cases hall1 : e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 ∧ e5 = 1 ∧ e6 = 1
    · rcases hall1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have sp : ∀ p : ℕ, p.Prime → sigma 1 (p ^ 1) = p + 1 := fun p hp => by
        rw [sigma_prime_pow_eq p 1 hp]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                   zero_add, pow_zero, pow_one]
        omega
      have hS_eq : sigma 1 Q = (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
        rw [hsigQ, sp p1 hp1, sp p2 hp2, sp p3 hp3, sp p4 hp4, sp p5 hp5, sp p6 hp6]
      have hQ_eq : Q = p1 * p2 * p3 * p4 * p5 * p6 := by dsimp only [Q]; ring
      have he1' : 2 ∣ p1 + 1 := by obtain ⟨k, hk⟩ := hodd1; exact ⟨k + 1, by omega⟩
      have he2' : 2 ∣ p2 + 1 := by obtain ⟨k, hk⟩ := hodd2; exact ⟨k + 1, by omega⟩
      have he3' : 2 ∣ p3 + 1 := by obtain ⟨k, hk⟩ := hodd3; exact ⟨k + 1, by omega⟩
      have he4' : 2 ∣ p4 + 1 := by obtain ⟨k, hk⟩ := hodd4; exact ⟨k + 1, by omega⟩
      have he5' : 2 ∣ p5 + 1 := by obtain ⟨k, hk⟩ := hodd5; exact ⟨k + 1, by omega⟩
      have he6' : 2 ∣ p6 + 1 := by obtain ⟨k, hk⟩ := hodd6; exact ⟨k + 1, by omega⟩
      have h64 : 64 ∣ sigma 1 Q := by
        rw [hS_eq]
        obtain ⟨k1, hk1⟩ := he1'; obtain ⟨k2, hk2⟩ := he2'; obtain ⟨k3, hk3⟩ := he3'
        obtain ⟨k4, hk4⟩ := he4'; obtain ⟨k5, hk5⟩ := he5'; obtain ⟨k6, hk6⟩ := he6'
        refine ⟨k1 * k2 * k3 * k4 * k5 * k6, ?_⟩
        rw [hk1, hk2, hk3, hk4, hk5, hk6]; ring
      have hmod : Q % 23396352 = 13977253 := by
        obtain ⟨m, hm⟩ := h64
        rw [hm] at hdio
        have hlin : 23396352 * m = 380627 * Q + 1 := by linarith
        have hQ_ge : 13977253 ≤ Q := by
          rw [hQ_eq]
          have h2_54 : 72 ≤ p2 := Nat.succ_le_of_lt (lt_of_le_of_lt h53 h12)
          have h3_55 : 73 ≤ p3 := Nat.succ_le_of_lt (lt_of_le_of_lt h2_54 h23)
          have h4_56 : 74 ≤ p4 := Nat.succ_le_of_lt (lt_of_le_of_lt h3_55 h34)
          have h5_57 : 75 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt h4_56 h45)
          have h6_58 : 76 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt h5_57 h56)
          calc 13977253 ≤ 71 * 72 * 73 * 74 * 75 * 76 := by norm_num
            _ ≤ p1 * p2 * p3 * p4 * p5 * p6 := by gcongr
        exact mod_23396352_of_dio Q m hQ_ge hlin
      have hd_mem : 5709405 * (p1 * p2 * p3 * p4 * p5) ∈ (5709405 * Q).properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨⟨p6, by rw [hQ_eq]; ring⟩, ?_⟩
        rw [hQ_eq]
        have hp_pos : 0 < 5709405 * (p1 * p2 * p3 * p4 * p5) := by
          have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; have := hp5.pos
          positivity
        calc 5709405 * (p1 * p2 * p3 * p4 * p5)
            < 5709405 * (p1 * p2 * p3 * p4 * p5) * p6 := lt_mul_of_one_lt_right hp_pos hp6.one_lt
          _ = 5709405 * (p1 * p2 * p3 * p4 * p5 * p6) := by ring
      have hd_def := hdef_all _ hd_mem
      have hsig_d : sigma 1 (5709405 * (p1 * p2 * p3 * p4 * p5)) =
          10967040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by
        have hd_cop : Nat.Coprime 5709405 (p1 * p2 * p3 * p4 * p5) := by
          have c1 := coprime_M_prime p1 hp1 h53
          have c2 := coprime_M_prime p2 hp2 (le_of_lt (lt_of_le_of_lt h53 h12))
          have c3 := coprime_M_prime p3 hp3 (le_of_lt (lt_of_le_of_lt h53 (lt_trans h12 h23)))
          have c4 := coprime_M_prime p4 hp4 (le_of_lt (lt_of_le_of_lt h53 (lt_trans (lt_trans h12 h23) h34)))
          have c5 := coprime_M_prime p5 hp5 (le_of_lt (lt_of_le_of_lt h53 (lt_trans (lt_trans (lt_trans h12 h23) h34) h45)))
          exact (((c1.mul_right c2).mul_right c3).mul_right c4).mul_right c5
        rw [hm.map_mul_of_coprime hd_cop, sigma_M_eq]
        have h1' : sigma 1 p1 = p1 + 1 := by simpa using sp p1 hp1
        have h2' : sigma 1 p2 = p2 + 1 := by simpa using sp p2 hp2
        have h3' : sigma 1 p3 = p3 + 1 := by simpa using sp p3 hp3
        have h4' : sigma 1 p4 = p4 + 1 := by simpa using sp p4 hp4
        have h5' : sigma 1 p5 = p5 + 1 := by simpa using sp p5 hp5
        have c12 : Nat.Coprime p1 p2 := hcp hp1 hp2 h12
        have c13 : Nat.Coprime p1 p3 := hcp hp1 hp3 (lt_trans h12 h23)
        have c14 : Nat.Coprime p1 p4 := hcp hp1 hp4 (lt_trans (lt_trans h12 h23) h34)
        have c15 : Nat.Coprime p1 p5 := hcp hp1 hp5 (lt_trans (lt_trans (lt_trans h12 h23) h34) h45)
        have c23 : Nat.Coprime p2 p3 := hcp hp2 hp3 h23
        have c24 : Nat.Coprime p2 p4 := hcp hp2 hp4 (lt_trans h23 h34)
        have c25 : Nat.Coprime p2 p5 := hcp hp2 hp5 (lt_trans (lt_trans h23 h34) h45)
        have c34 : Nat.Coprime p3 p4 := hcp hp3 hp4 h34
        have c35 : Nat.Coprime p3 p5 := hcp hp3 hp5 (lt_trans h34 h45)
        have c45 : Nat.Coprime p4 p5 := hcp hp4 hp5 h45
        rw [hm.map_mul_of_coprime (((c15.mul_left c25).mul_left c35).mul_left c45),
            hm.map_mul_of_coprime ((c14.mul_left c24).mul_left c34),
            hm.map_mul_of_coprime (c13.mul_left c23),
            hm.map_mul_of_coprime c12,
            h1', h2', h3', h4', h5']
      have hlt_d : 365568 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) <
          380627 * (p1 * p2 * p3 * p4 * p5) := by
        have hsum_d := Nat.sum_divisors_eq_sum_properDivisors_add_self
          (n := 5709405 * (p1 * p2 * p3 * p4 * p5))
        rw [← sigma_one_apply, hsig_d] at hsum_d
        unfold Nat.Deficient at hd_def
        have h30 : 30 * (365568 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) <
            30 * (380627 * (p1 * p2 * p3 * p4 * p5)) := by linarith
        exact Nat.lt_of_mul_lt_mul_left h30
      exact h1 p1 p2 p3 p4 p5 p6 hp1 hp2 hp3 hp4 hp5 hp6 h53 hp1_137 h12 h23 h34 h45 h56
        (hQ_eq ▸ hQ_le) (hQ_eq ▸ hmod) (by rw [← hS_eq, ← hQ_eq]; exact hdio) hlt_d
    · have hge2 : 2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3 ∨ 2 ≤ e4 ∨ 2 ≤ e5 ∨ 2 ≤ e6 := by omega
      exact h2 p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6
        hp1 hp2 hp3 hp4 hp5 hp6 h53 hp1_137 h12 h23 h34 h45 h56
        he1 he2 he3 he4 he5 he6 hge2 hQ_le hdio hdef_all

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
