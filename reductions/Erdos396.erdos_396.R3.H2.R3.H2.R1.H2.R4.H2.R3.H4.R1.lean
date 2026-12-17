import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3_H4_R1

open Finset

def H1 : Prop :=
  ∀ k B T : ℕ, k + 1 ≤ B →
    ∃ X ≥ T, ∃ n ∈ Ico X (2 * X),
      k < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
        p ^ 2 ≤ 2 * (n - i)

def H2 : Prop := by
  classical
  exact
    ∀ k : ℕ, ∃ B T : ℕ, k + 1 ≤ B ∧
      let A := fun n : ℕ =>
        k < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          p ^ 2 ≤ 2 * (n - i)
      let G := fun (n p : ℕ) =>
        ∀ i ≤ k, p ∣ n - i → p ^ 2 ≤ n - i →
          let q := (n - i) / p
          padicValNat p (n - i) ≤
            ((Icc 1 (Nat.log p (2 * q))).filter
              (fun j => p ≤ 2 * ((q / p ^ (j - 1)) % p))).card
      ∀ X ≥ T, ∀ p : ℕ, p.Prime → B < p →
        let s := (Ico X (2 * X)).filter
          (fun n => A n ∧ ∀ r < p, r.Prime → B < r → G n r)
        s.Nonempty → (s.filter (fun n => ¬ G n p)).card < s.card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3.H4 := by
  classical
  intro h1 h2 k
  have carry (p q j : ℕ) (hp : 0 < p) (hj : 1 ≤ j)
      (hb : p ≤ 2 * ((q / p ^ (j - 1)) % p)) :
      1 ≤ (2 * q) / p ^ j - 2 * (q / p ^ j) := by
    let d := p ^ (j - 1)
    let r := q / d
    have hpj : p ^ j = d * p := by
      change p ^ j = p ^ (j - 1) * p
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    have hquot : q / p ^ j = r / p := by
      rw [hpj, ← Nat.div_div_eq_div_mul]
    have hdecomp : r % p + p * (r / p) = r := Nat.mod_add_div r p
    have hblock : (2 * (r / p) + 1) * p ≤ 2 * r := by
      calc
        (2 * (r / p) + 1) * p = 2 * (r / p) * p + p := by ring
        _ ≤ 2 * (r / p) * p + 2 * (r % p) := Nat.add_le_add_left hb _
        _ = 2 * (r % p + p * (r / p)) := by ring
        _ = 2 * r := by rw [hdecomp]
    have hrq : r * d ≤ q := Nat.div_mul_le_self q d
    have hscaled : (2 * (q / p ^ j) + 1) * p ^ j ≤ 2 * q := by
      rw [hquot, hpj]
      calc
        (2 * (r / p) + 1) * (d * p) = ((2 * (r / p) + 1) * p) * d := by ring
        _ ≤ (2 * r) * d := Nat.mul_le_mul_right d hblock
        _ = 2 * (r * d) := by ring
        _ ≤ 2 * q := Nat.mul_le_mul_left 2 hrq
    have hle := (Nat.le_div_iff_mul_le (pow_pos hp j)).2 hscaled
    omega

  obtain ⟨B, T, hkB, hstep⟩ := h2 k
  obtain ⟨X, hTX, n₀, hn₀I, hn₀A⟩ := h1 k B T hkB
  let A := fun n : ℕ =>
    k < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
      p ^ 2 ≤ 2 * (n - i)
  let G := fun (n p : ℕ) =>
    ∀ i ≤ k, p ∣ n - i → p ^ 2 ≤ n - i →
      let q := (n - i) / p
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * q))).filter
          (fun j => p ≤ 2 * ((q / p ^ (j - 1)) % p))).card
  let S := fun a : ℕ =>
    (Ico X (2 * X)).filter
      (fun n => A n ∧ ∀ r < a, r.Prime → B < r → G n r)
  have hmem (n a : ℕ) :
      n ∈ S a ↔ n ∈ Ico X (2 * X) ∧ A n ∧
        ∀ r < a, r.Prime → B < r → G n r := by
    simp only [S, Finset.mem_filter]
  have hsurvive (a : ℕ) : (S a).Nonempty := by
    induction a with
    | zero =>
        refine ⟨n₀, (hmem n₀ 0).2 ⟨hn₀I, hn₀A, ?_⟩⟩
        intro r hr
        omega
    | succ a ih =>
        have hex : ∃ n ∈ S a, (a.Prime ∧ B < a → G n a) := by
          by_cases ha : a.Prime ∧ B < a
          · have hlt : ((S a).filter (fun n => ¬ G n a)).card < (S a).card :=
              hstep X hTX a ha.1 ha.2 ih
            by_contra hnone
            have hsub : S a ⊆ (S a).filter (fun n => ¬ G n a) := by
              intro n hn
              exact Finset.mem_filter.mpr ⟨hn, fun hg => hnone ⟨n, hn, fun _ => hg⟩⟩
            exact (not_le_of_gt hlt) (Finset.card_le_card hsub)
          · obtain ⟨n, hn⟩ := ih
            exact ⟨n, hn, fun h => (ha h).elim⟩
        obtain ⟨n, hn, hnew⟩ := hex
        obtain ⟨hnI, hnA, hprev⟩ := (hmem n a).1 hn
        refine ⟨n, (hmem n (a + 1)).2 ⟨hnI, hnA, ?_⟩⟩
        intro r hr hrp hBr
        by_cases hra : r < a
        · exact hprev r hra hrp hBr
        · have hre : r = a := by omega
          subst r
          exact hnew ⟨hrp, hBr⟩
  obtain ⟨n, hn⟩ := hsurvive (2 * X)
  obtain ⟨hnI, hnA, hscreen⟩ := (hmem n (2 * X)).1 hn
  obtain ⟨hkn, hfac, hsmooth⟩ := hnA
  have hnX : n < 2 * X := (Finset.mem_Ico.mp hnI).2
  have hfac' : (k + 1).factorial ^ 2 ∣ n + 1 := by
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hkB
    have hd : (k + 1).factorial ^ 2 ∣ B.factorial ^ 2 :=
      ⟨c ^ 2, by rw [hc, mul_pow]⟩
    exact hd.trans hfac
  refine ⟨n, hkn, hfac', ?_⟩
  intro p hp hkp i hik hdiv
  have hm : 0 < n - i := by omega
  have hpB : B < p := by
    by_contra! hle
    have hpf : p ∣ B.factorial := Nat.dvd_factorial hp.pos hle
    have hpf2 : p ∣ B.factorial ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hpf _
    have hi : p ∣ i + 1 := by
      have he : n + 1 - (n - i) = i + 1 := by omega
      rw [← he]
      exact Nat.dvd_sub (hpf2.trans hfac) hdiv
    have hpi := Nat.le_of_dvd (Nat.succ_pos i) hi
    omega
  let q := (n - i) / p
  let s := Icc 1 (Nat.log p (2 * q))
  let t := s.filter (fun j => p ≤ 2 * ((q / p ^ (j - 1)) % p))
  have hsum : t.card ≤ ∑ j ∈ s, ((2 * q) / p ^ j - 2 * (q / p ^ j)) := by
    have hts : t ⊆ s := Finset.filter_subset _ _
    calc
      t.card = ∑ j ∈ t, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ t, ((2 * q) / p ^ j - 2 * (q / p ^ j)) := by
        apply Finset.sum_le_sum
        intro j hj
        change j ∈ s.filter (fun a => p ≤ 2 * ((q / p ^ (a - 1)) % p)) at hj
        obtain ⟨hjs, hjd⟩ := Finset.mem_filter.mp hj
        exact carry p q j hp.pos (Finset.mem_Icc.mp hjs).1 hjd
      _ ≤ ∑ j ∈ s, ((2 * q) / p ^ j - 2 * (q / p ^ j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hts (by
          intro j _ _
          exact Nat.zero_le _)
  change padicValNat p (n - i) ≤ ∑ j ∈ s, ((2 * q) / p ^ j - 2 * (q / p ^ j))
  refine le_trans ?_ hsum
  by_cases hsq : p ^ 2 ≤ n - i
  · have hpm := Nat.le_of_dvd hm hdiv
    have hpX : p < 2 * X := by omega
    exact hscreen p hpX hp hpB i hik hdiv hsq
  · have hmul : p * q = n - i := by
      simpa [q, Nat.mul_comm] using Nat.div_mul_cancel hdiv
    have hqp : q < p := by
      by_contra! h
      have hle := Nat.mul_le_mul_left p h
      rw [hmul] at hle
      exact hsq (by simpa [pow_two] using hle)
    have hscaled : p * p ≤ p * (2 * q) := by
      calc
        p * p = p ^ 2 := by rw [pow_two]
        _ ≤ 2 * (n - i) := hsmooth p hp hpB i hik hdiv
        _ = p * (2 * q) := by rw [← hmul]; ring
    have hpq : p ≤ 2 * q := by
      by_contra! h
      exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left h hp.pos)
    have hlog : 1 ≤ Nat.log p (2 * q) := by
      exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).2 (by simpa using hpq)
    have ht : 1 ∈ t := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlog⟩, ?_⟩
      simpa [Nat.mod_eq_of_lt hqp] using hpq
    have hcard : 0 < t.card := Finset.card_pos.mpr ⟨1, ht⟩
    have hv : padicValNat p (n - i) ≤ 1 := by
      by_contra! h
      have hval : p ^ padicValNat p (n - i) ∣ n - i := by
        first
        | exact pow_padicValNat_dvd
        | exact pow_padicValNat_dvd p (n - i)
        | exact?
      have he : 2 + (padicValNat p (n - i) - 2) = padicValNat p (n - i) := by omega
      have hpow : p ^ 2 ∣ p ^ padicValNat p (n - i) :=
        ⟨p ^ (padicValNat p (n - i) - 2), by rw [← pow_add, he]⟩
      exact hsq (Nat.le_of_dvd hm (hpow.trans hval))
    exact hv.trans (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3_H4_R1
