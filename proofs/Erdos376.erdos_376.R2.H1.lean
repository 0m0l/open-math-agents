import OMAReductions.R_Erdos376_erdos_376_R2
import Mathlib

open Finset

private def Good (r n : ℕ) : Prop :=
  ∀ k : ℕ, 2 * ((n / r ^ k) % r) < r

private lemma good_pow {r : ℕ} (hr : 3 ≤ r) (a : ℕ) : Good r (r ^ a) := by
  intro k
  by_cases hka : k = a
  · subst hka
    rw [Nat.div_self (pow_pos (by omega) _), Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hlt : k < a
    · have hpow : r ^ a = r ^ k * (r * r ^ (a - k - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hpow, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
      simp
      omega
    · have hgt : a < k := by omega
      have hltp : r ^ a < r ^ k := Nat.pow_lt_pow_right (by omega) hgt
      rw [Nat.div_eq_of_lt hltp]
      simp
      omega

private lemma good_add_of_dvd {r N y k : ℕ} (hr : 1 ≤ r) (hN : Good r N)
    (hdvd : r ^ k ∣ N) (hy : Good r y) (hylt : y < r ^ k) :
    Good r (N + y) := by
  intro i
  obtain ⟨m, rfl⟩ := hdvd
  by_cases hik : i < k
  · have hpow : r ^ k = r ^ i * (r * r ^ (k - i - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have hdiv : (r ^ k * m + y) / r ^ i = r * (r ^ (k - i - 1) * m) + y / r ^ i := by
      rw [hpow]
      have hmul : r ^ i * (r * r ^ (k - i - 1)) * m + y =
          y + r ^ i * (r * (r ^ (k - i - 1) * m)) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (pow_pos (by omega) _), add_comm]
    rw [hdiv, Nat.mul_add_mod]
    exact hy i
  · have hge : k ≤ i := by omega
    have hdiv_k : (r ^ k * m + y) / r ^ k = m := by
      rw [add_comm, Nat.add_mul_div_left _ _ (pow_pos (by omega) _),
          Nat.div_eq_of_lt hylt, zero_add]
    have hdiv_kN : (r ^ k * m) / r ^ k = m :=
      Nat.mul_div_cancel_left m (pow_pos (by omega) _)
    have hdiv_i : (r ^ k * m + y) / r ^ i = (r ^ k * m) / r ^ i := by
      have hpow : r ^ i = r ^ k * r ^ (i - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_k, hdiv_kN]
    rw [hdiv_i]
    exact hN i

private lemma two_mul_mod_lt_of_good {r n : ℕ} (hr : 1 ≤ r) (hn : Good r n) :
    ∀ k : ℕ, 2 * (n % r ^ k) < r ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    have ih := two_mul_mod_lt_of_good hr hn k
    have hdig : 2 * ((n / r ^ k) % r) < r := hn k
    have hmod : n % r ^ (k + 1) = n % r ^ k + r ^ k * ((n / r ^ k) % r) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod, pow_succ]
    have h1 : 2 * ((n / r ^ k) % r) + 1 ≤ r := by omega
    have h2 : r ^ k * (2 * ((n / r ^ k) % r) + 1) ≤ r ^ k * r :=
      Nat.mul_le_mul_left (r ^ k) h1
    nlinarith

private lemma coprime_centralBinom_of_good {p n : ℕ} (hp : p.Prime) (hn : Good p n) :
    n.centralBinom.Coprime p := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hpos : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hfac_pos : 0 < ((2 * n).choose n).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hpos hdvd
  rw [Nat.factorization_choose hp (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)] at hfac_pos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hfac_pos
  have hcond := (Finset.mem_filter.mp hi).2
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hcond
  have hlt := two_mul_mod_lt_of_good (by have := hp.two_le; omega) hn i
  omega

private lemma round_up_base {r δ : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) (hδ : 0 < δ)
    (hnot : ¬ Good r δ) :
    ∃ y j : ℕ, Good r y ∧ r ^ j ∣ y ∧ δ < y ∧ y < 2 * δ ∧ 2 * (y - δ) < r ^ j := by
  have hrpos : 0 < r := by omega
  have hr2 : 2 ≤ r := by omega
  have hex_bad : ∃ k : ℕ, r ≤ 2 * ((δ / r ^ k) % r) := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨k0, hk0⟩ := hex_bad
  have hk0_lt : k0 < δ + 1 := by
    have hpos_div : 0 < δ / r ^ k0 := by
      by_contra hz
      have h0 : δ / r ^ k0 = 0 := Nat.eq_zero_of_not_pos hz
      rw [h0] at hk0
      simp at hk0
      omega
    have hle : r ^ k0 ≤ δ := by
      by_contra hgt
      have hlt : δ < r ^ k0 := by omega
      rw [Nat.div_eq_of_lt hlt] at hpos_div
      omega
    have hpow_gt : k0 < r ^ k0 := Nat.lt_pow_self (by omega : 1 < r)
    omega
  let S : Finset ℕ := (Finset.range (δ + 1)).filter fun k => r ≤ 2 * ((δ / r ^ k) % r)
  have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0_lt, hk0⟩⟩
  let i : ℕ := S.max' hSne
  have hi_mem : i ∈ S := Finset.max'_mem S hSne
  have hi_bad : r ≤ 2 * ((δ / r ^ i) % r) := (Finset.mem_filter.mp hi_mem).2
  have hi_lt : i < δ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
  have habove_i : ∀ k : ℕ, i < k → 2 * ((δ / r ^ k) % r) < r := by
    intro k hk
    by_cases hklt : k < δ + 1
    · by_contra hge
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, by omega⟩
      have hle := Finset.le_max' S k hmem
      omega
    · have hpow : δ < r ^ k := lt_of_lt_of_le (by omega : δ < k) (le_of_lt (Nat.lt_pow_self (by omega : 1 < r)))
      rw [Nat.div_eq_of_lt hpow]
      simp
      omega
  let T : Finset ℕ := (Finset.Ioc i (δ + 1)).filter fun k => 2 * ((δ / r ^ k) % r) + 2 < r
  have hTne : T.Nonempty := by
    refine ⟨δ + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi_lt, le_rfl⟩, ?_⟩⟩
    have hpow : δ < r ^ (δ + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self δ) (le_of_lt (Nat.lt_pow_self (by omega : 1 < r)))
    rw [Nat.div_eq_of_lt hpow]
    simp
    omega
  let j : ℕ := T.min' hTne
  have hj_mem : j ∈ T := Finset.min'_mem T hTne
  have hij : i < j := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj_mem).1).1
  have hj_dig : 2 * ((δ / r ^ j) % r) + 2 < r := (Finset.mem_filter.mp hj_mem).2
  have hmid : ∀ k : ℕ, i < k → k < j → 2 * ((δ / r ^ k) % r) = r - 1 := by
    intro k hik hkj
    have h1 : 2 * ((δ / r ^ k) % r) < r := habove_i k hik
    have h2 : ¬ (2 * ((δ / r ^ k) % r) + 2 < r) := by
      intro hlt
      have hk_le : k ≤ δ + 1 := le_trans (le_of_lt hkj) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj_mem).1).2
      have hmem : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hik, hk_le⟩, hlt⟩
      have hle := Finset.min'_le T k hmem
      omega
    rcases hrodd with ⟨t, ht⟩
    omega
  have hmod_gt : ∀ m : ℕ, i < m → m ≤ j → r ^ m < 2 * (δ % r ^ m) := by
    intro m him hmj
    induction m with
    | zero => omega
    | succ m ih =>
      have hmod : δ % r ^ (m + 1) = δ % r ^ m + r ^ m * ((δ / r ^ m) % r) := by
        rw [pow_succ, Nat.mod_mul]
      rw [hmod, pow_succ]
      by_cases hm : m = i
      · rw [hm]
        rcases hrodd with ⟨t, ht⟩
        have h1 : r ^ i * r + r ^ i ≤ 2 * (r ^ i * ((δ / r ^ i) % r)) := by
          calc r ^ i * r + r ^ i = r ^ i * (r + 1) := by ring
            _ ≤ r ^ i * (2 * ((δ / r ^ i) % r)) := Nat.mul_le_mul_left (r ^ i) (by omega)
            _ = 2 * (r ^ i * ((δ / r ^ i) % r)) := by ring
        have hpow_pos : 0 < r ^ i := pow_pos hrpos i
        calc r ^ i * r < r ^ i * r + r ^ i := Nat.lt_add_of_pos_right hpow_pos
          _ ≤ 2 * (r ^ i * ((δ / r ^ i) % r)) := h1
          _ ≤ 2 * (δ % r ^ i + r ^ i * ((δ / r ^ i) % r)) :=
              Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
      · have ih' := ih (by omega) (by omega)
        have hmk := hmid m (by omega) (by omega)
        have hmul : r ^ m * (2 * ((δ / r ^ m) % r)) = r ^ m * (r - 1) := by rw [hmk]
        have hmul2 : r ^ m * (r - 1) + r ^ m = r ^ m * r := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        nlinarith
  have hmod_j : r ^ j < 2 * (δ % r ^ j) := hmod_gt j hij le_rfl
  let y : ℕ := (δ / r ^ j + 1) * r ^ j
  have hy_dvd : r ^ j ∣ y := dvd_mul_left _ _
  have hδ_eq : δ = δ / r ^ j * r ^ j + δ % r ^ j := by
    have h := Nat.div_add_mod δ (r ^ j)
    linarith
  have hmod_lt : δ % r ^ j < r ^ j := Nat.mod_lt δ (pow_pos hrpos j)
  have hy_gt : δ < y := by
    dsimp only [y]
    rw [add_mul, one_mul]
    omega
  have hdiff : y - δ = r ^ j - δ % r ^ j := by
    dsimp only [y]
    rw [add_mul, one_mul]
    omega
  have h2diff : 2 * (y - δ) < r ^ j := by omega
  have hy_lt2 : y < 2 * δ := by
    have hle : δ % r ^ j ≤ δ := Nat.mod_le δ (r ^ j)
    omega
  have hy_good : Good r y := by
    intro k
    by_cases hkj : k < j
    · have hpow : r ^ j = r ^ k * (r * r ^ (j - k - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hdiv : y / r ^ k = r * (r ^ (j - k - 1) * (δ / r ^ j + 1)) := by
        have hmul : y = r ^ k * (r * (r ^ (j - k - 1) * (δ / r ^ j + 1))) := by
          dsimp only [y]
          conv_lhs => arg 2; rw [hpow]
          ring
        rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hrpos k)]
      rw [hdiv, Nat.mul_mod_right]
      omega
    · by_cases heq : k = j
      · rw [heq]
        have hdiv : y / r ^ j = δ / r ^ j + 1 :=
          Nat.mul_div_cancel _ (pow_pos hrpos j)
        have hmod1 : (δ / r ^ j + 1) % r = (δ / r ^ j) % r + 1 := by
          have hlt : (δ / r ^ j) % r + 1 < r := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r), Nat.mod_eq_of_lt hlt]
        rw [hdiv, hmod1]
        omega
      · have hgt : j < k := by omega
        have hpow : r ^ k = r ^ j * (r * r ^ (k - j - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have hdiv_step : (δ / r ^ j + 1) / r = (δ / r ^ j) / r := by
          set q := δ / r ^ j
          have hq : q = r * (q / r) + q % r := (Nat.div_add_mod q r).symm
          have hlt : q % r + 1 < r := by omega
          have h1 : (q + 1) / r = (q % r + 1 + r * (q / r)) / r := by
            congr 1; omega
          rw [h1, Nat.add_mul_div_left _ _ hrpos, Nat.div_eq_of_lt hlt, zero_add]
        have hdiv_y : y / r ^ k = δ / r ^ k := by
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              Nat.mul_div_cancel _ (pow_pos hrpos j),
              ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_step]
        rw [hdiv_y]
        exact habove_i k (lt_trans hij hgt)
  exact ⟨y, j, hy_good, hy_dvd, hy_gt, hy_lt2, h2diff⟩

private lemma ping_pong :
    ∀ δ : ℕ, ∀ p q X Y k l : ℕ,
      3 ≤ p → Odd p → 3 ≤ q → Odd q →
      Good p X → p ^ k ∣ X →
      Good q Y → q ^ l ∣ Y →
      Y = X + δ → 2 * δ < p ^ k → 2 * δ < q ^ l →
      ∃ n : ℕ, X ≤ n ∧ Good p n ∧ Good q n := by
  intro δ
  induction δ using Nat.strong_induction_on with
  | h δ ih =>
    intro p q X Y k l hp hpo hq hqo hXp hXpk hYq hYql hYX hδp hδq
    by_cases hδ0 : δ = 0
    · subst hδ0
      simp only [add_zero] at hYX
      rw [hYX] at hYq
      exact ⟨X, le_rfl, hXp, hYq⟩
    · by_cases hgood_δ : Good p δ
      · have hYp : Good p Y := by
          rw [hYX]
          exact good_add_of_dvd (by omega) hXp hXpk hgood_δ (by omega)
        exact ⟨Y, by omega, hYp, hYq⟩
      · obtain ⟨y, j, hyp, hy_dvd, hδy, hy2δ, h2diff⟩ :=
          round_up_base hp hpo (by omega) hgood_δ
        have hylt : y < p ^ k := by omega
        have hXYp : Good p (X + y) := good_add_of_dvd (by omega) hXp hXpk hyp hylt
        have hpj_le : p ^ j ≤ y := Nat.le_of_dvd (by omega) hy_dvd
        have hjk : j < k := by
          by_contra hge
          have hle : p ^ k ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hpj_dvd_X : p ^ j ∣ X :=
          dvd_trans (Nat.pow_dvd_pow p (le_of_lt hjk)) hXpk
        have hpj_dvd_Xy : p ^ j ∣ X + y := dvd_add hpj_dvd_X hy_dvd
        have hδ'_lt : y - δ < δ := by omega
        obtain ⟨n, hYn, hnq, hnp⟩ :=
          ih (y - δ) hδ'_lt q p Y (X + y) l j hq hqo hp hpo hYq hYql hXYp hpj_dvd_Xy
            (by omega) (by omega) h2diff
        exact ⟨n, by omega, hnp, hnq⟩

private lemma exists_close_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (M : ℕ) :
    ∃ a b : ℕ, M ≤ min (p ^ a) (q ^ b) ∧
      ((q ^ b < p ^ a ∧ 2 * (p ^ a - q ^ b) < q ^ b) ∨
       (p ^ a < q ^ b ∧ 2 * (q ^ b - p ^ a) < p ^ a)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set α : ℝ := Real.log p / Real.log q
  have hpow_ne : ∀ r s : ℕ, 0 < r → p ^ r ≠ q ^ s := by
    intro r s hr heq
    have hd : p ∣ q ^ s := by
      have h1 : p ∣ p ^ r := dvd_pow_self p (by omega)
      rw [heq] at h1
      exact h1
    have hdpq : p ∣ q := hp.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime hq).mp hdpq with h1 | h2
    · exact hp.ne_one h1
    · exact hne h2
  have hα_irr : ∀ (r : ℕ) (z : ℤ), 0 < r → (r : ℝ) * α ≠ (z : ℝ) := by
    intro r z hr heq
    have hz_pos : 0 < z := by
      have hpos : (0 : ℝ) < (r : ℝ) * α :=
        mul_pos (by exact_mod_cast hr) (div_pos hlogp_pos hlogq_pos)
      rw [heq] at hpos
      exact_mod_cast hpos
    lift z to ℕ using (le_of_lt hz_pos)
    have hlog : Real.log ((p ^ r : ℕ) : ℝ) = Real.log ((q ^ z : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow, Real.log_pow]
      dsimp only [α] at heq
      rw [← mul_div_assoc] at heq
      exact (div_eq_iff hlogq_pos.ne').mp heq
    have hreal : ((p ^ r : ℕ) : ℝ) = ((q ^ z : ℕ) : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast pow_pos hp.pos r))
        (Set.mem_Ioi.mpr (by exact_mod_cast pow_pos hq.pos z)) hlog
    exact hpow_ne r z hr (by exact_mod_cast hreal)
  have hgap : ∀ r : ℕ, 0 < r → ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℤ, ε ≤ |(r : ℝ) * α - (z : ℝ)| := by
    intro r hr
    set c : ℤ := round ((r : ℝ) * α)
    have hne_c : (r : ℝ) * α ≠ (c : ℝ) := hα_irr r c hr
    refine ⟨|(r : ℝ) * α - (c : ℝ)|, abs_pos.mpr (sub_ne_zero.mpr hne_c), fun z => ?_⟩
    by_cases hzc : z = c
    · subst hzc; exact le_rfl
    · have h1 : |(r : ℝ) * α - (c : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have h2 : (1 : ℝ) ≤ |(z : ℝ) - (c : ℝ)| := by
        have hne' : (z - c : ℤ) ≠ 0 := sub_ne_zero.mpr hzc
        have habs : (1 : ℤ) ≤ |z - c| := Int.one_le_abs hne'
        exact_mod_cast habs
      have htri : |(z : ℝ) - (c : ℝ)| ≤ |(r : ℝ) * α - (c : ℝ)| + |(r : ℝ) * α - (z : ℝ)| := by
        have : (z : ℝ) - (c : ℝ) = ((r : ℝ) * α - (c : ℝ)) - ((r : ℝ) * α - (z : ℝ)) := by ring
        rw [this]
        exact abs_sub _ _
      linarith
  let K : ℕ := max M 2
  have hmin_gap : ∃ δ : ℝ, 0 < δ ∧
      ∀ r ∈ Finset.Icc 1 K, ∀ z : ℤ, δ ≤ |(r : ℝ) * α - (z : ℝ)| := by
    have hforall : ∀ r : ℕ, ∃ ε : ℝ, 0 < ε ∧
        (r ∈ Finset.Icc 1 K → ∀ z : ℤ, ε ≤ |(r : ℝ) * α - (z : ℝ)|) := by
      intro r
      by_cases hr : r ∈ Finset.Icc 1 K
      · obtain ⟨ε, hε, hz⟩ := hgap r (Finset.mem_Icc.mp hr).1
        exact ⟨ε, hε, fun _ => hz⟩
      · exact ⟨1, one_pos, fun h => False.elim (hr h)⟩
    choose eps heps_pos heps_le using hforall
    have hne_Icc : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 K) eps hne_Icc
    exact ⟨eps r0, heps_pos r0, fun r hr z => le_trans (hmin r hr) (heps_le r hr z)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hmin_gap
  have hstep_pos : 0 < min δ (Real.log (3 / 2) / Real.log q) :=
    lt_min hδ_pos (div_pos (Real.log_pos (by norm_num)) hlogq_pos)
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / min δ (Real.log (3 / 2) / Real.log q))
  have hBpos : 0 < B := by
    have h0 : (0 : ℝ) < 1 / min δ (Real.log (3 / 2) / Real.log q) := one_div_pos.mpr hstep_pos
    have h1 : (0 : ℝ) < (B : ℝ) := lt_trans h0 hB
    exact_mod_cast h1
  let bucket : Fin (B + 1) → Fin B := fun i =>
    ⟨Nat.floor ((B : ℝ) * Int.fract ((i.val : ℝ) * α)), by
      have hf0 : 0 ≤ Int.fract ((i.val : ℝ) * α) := Int.fract_nonneg _
      have hf1 : Int.fract ((i.val : ℝ) * α) < 1 := Int.fract_lt_one _
      have hB_posR : (0 : ℝ) < B := by exact_mod_cast hBpos
      have hmul : (B : ℝ) * Int.fract ((i.val : ℝ) * α) < (B : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg B) hf0)).mpr hmul⟩
  have hcard : Fintype.card (Fin B) < Fintype.card (Fin (B + 1)) := by simp
  obtain ⟨i1, i2, hne_i, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ u v : Fin (B + 1), u.val < v.val ∧ bucket u = bucket v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with h | h
    · exact ⟨i1, i2, h, hbeq⟩
    · exact ⟨i2, i1, h, hbeq.symm⟩
  obtain ⟨u, v, huv, hbuv⟩ := hpair
  have hfl_eq : Nat.floor ((B : ℝ) * Int.fract ((u.val : ℝ) * α)) =
      Nat.floor ((B : ℝ) * Int.fract ((v.val : ℝ) * α)) := congrArg Fin.val hbuv
  have hfract_close : |Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α)| <
      min δ (Real.log (3 / 2) / Real.log q) := by
    set fu := Int.fract ((u.val : ℝ) * α)
    set fv := Int.fract ((v.val : ℝ) * α)
    set n0 := Nat.floor ((B : ℝ) * fu)
    have hu1 : (n0 : ℝ) ≤ (B : ℝ) * fu :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg _))
    have hu2 : (B : ℝ) * fu < (n0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv1 : (n0 : ℝ) ≤ (B : ℝ) * fv := by
      rw [hfl_eq]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg _))
    have hv2 : (B : ℝ) * fv < (n0 : ℝ) + 1 := by
      rw [hfl_eq]
      exact Nat.lt_floor_add_one _
    have hdiff_lt : |(B : ℝ) * (fv - fu)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hB_posR : (0 : ℝ) < B := by exact_mod_cast hBpos
    rw [abs_mul, abs_of_pos hB_posR] at hdiff_lt
    have h1 : |fv - fu| < 1 / (B : ℝ) := (lt_div_iff₀ hB_posR).mpr (by linarith)
    have h2 : 1 / (B : ℝ) < min δ (Real.log (3 / 2) / Real.log q) := by
      rw [div_lt_iff₀ hB_posR]
      have h3 := (div_lt_iff₀ hstep_pos).mp hB
      linarith
    exact lt_trans h1 h2
  set a : ℕ := v.val - u.val
  have ha_pos : 0 < a := by omega
  set bz : ℤ := ⌊(v.val : ℝ) * α⌋ - ⌊(u.val : ℝ) * α⌋
  have hclose_z : |(a : ℝ) * α - (bz : ℝ)| < min δ (Real.log (3 / 2) / Real.log q) := by
    have heq : (a : ℝ) * α - (bz : ℝ) =
        Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α) := by
      have haR : (a : ℝ) = (v.val : ℝ) - (u.val : ℝ) := by
        exact_mod_cast Nat.cast_sub (le_of_lt huv)
      dsimp only [bz]
      push_cast
      rw [Int.fract, Int.fract, haR]
      ring
    rw [heq]
    exact hfract_close
  have hclose_δ : |(a : ℝ) * α - (bz : ℝ)| < δ :=
    lt_of_lt_of_le hclose_z (min_le_left _ _)
  have hclose_log : |(a : ℝ) * α - (bz : ℝ)| < Real.log (3 / 2) / Real.log q :=
    lt_of_lt_of_le hclose_z (min_le_right _ _)
  have ha_gtK : K < a := by
    by_contra hle
    have hmem : a ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨ha_pos, by omega⟩
    have hge := hδ_le a hmem bz
    linarith
  have hlog_bound : |Real.log ((p ^ a : ℕ) : ℝ) - (bz : ℝ) * Real.log q| < Real.log (3 / 2) := by
    have h1 := (lt_div_iff₀ hlogq_pos).mp hclose_log
    have h2 : (|(a : ℝ) * α - (bz : ℝ)|) * Real.log q =
        |Real.log ((p ^ a : ℕ) : ℝ) - (bz : ℝ) * Real.log q| := by
      conv_lhs => rw [← abs_of_pos hlogq_pos]
      rw [← abs_mul]
      congr 1
      push_cast
      rw [Real.log_pow]
      dsimp only [α]
      field_simp [hlogq_pos.ne']
    linarith
  have hbz_pos : 0 < bz := by
    have hpa_ge : (4 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by
      have h4 : 4 ≤ p ^ a := by
        have h2a : 2 ^ 2 ≤ p ^ a :=
          le_trans (Nat.pow_le_pow_left hp2 2) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ a))
        omega
      exact_mod_cast h4
    have hlog4 : Real.log (3 / 2) < Real.log ((p ^ a : ℕ) : ℝ) :=
      Real.log_lt_log (by norm_num) (by linarith)
    have hlb := (abs_lt.mp hlog_bound).2
    have hpos_prod : 0 < (bz : ℝ) * Real.log q := by linarith
    have hpos_bz : (0 : ℝ) < (bz : ℝ) := pos_of_mul_pos_left hpos_prod hlogq_pos.le
    exact_mod_cast hpos_bz
  obtain ⟨b, hb_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hbz_pos)
  have hlog_pq : |Real.log ((p ^ a : ℕ) : ℝ) - Real.log ((q ^ b : ℕ) : ℝ)| < Real.log (3 / 2) := by
    rw [hb_eq] at hlog_bound
    simpa [Real.log_pow] using hlog_bound
  have hratio1 : ((p ^ a : ℕ) : ℝ) < (3 / 2 : ℝ) * ((q ^ b : ℕ) : ℝ) := by
    have h1 := (abs_lt.mp hlog_pq).2
    have h2 : Real.log ((p ^ a : ℕ) : ℝ) < Real.log ((3 / 2 : ℝ) * ((q ^ b : ℕ) : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (pow_pos hq.pos b).ne')]
      linarith
    exact (Real.log_lt_log_iff (by exact_mod_cast pow_pos hp.pos a)
      (mul_pos (by norm_num) (by exact_mod_cast pow_pos hq.pos b))).mp h2
  have hratio2 : ((q ^ b : ℕ) : ℝ) < (3 / 2 : ℝ) * ((p ^ a : ℕ) : ℝ) := by
    have h1 := (abs_lt.mp hlog_pq).1
    have h2 : Real.log ((q ^ b : ℕ) : ℝ) < Real.log ((3 / 2 : ℝ) * ((p ^ a : ℕ) : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (pow_pos hp.pos a).ne')]
      linarith
    exact (Real.log_lt_log_iff (by exact_mod_cast pow_pos hq.pos b)
      (mul_pos (by norm_num) (by exact_mod_cast pow_pos hp.pos a))).mp h2
  have h2pa : 2 * p ^ a < 3 * q ^ b := by
    have : (2 : ℝ) * ((p ^ a : ℕ) : ℝ) < 3 * ((q ^ b : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h2qb : 2 * q ^ b < 3 * p ^ a := by
    have : (2 : ℝ) * ((q ^ b : ℕ) : ℝ) < 3 * ((p ^ a : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hpa_ge : 2 * M ≤ p ^ a := by
    have ha2 : 2 * M ≤ 2 ^ a := by
      have h1 : M < a := lt_of_le_of_lt (le_max_left M 2) ha_gtK
      have h3 : 2 * M ≤ 2 ^ (M + 1) := by
        rw [pow_succ, mul_comm (2 ^ M) 2]
        exact Nat.mul_le_mul_left 2 (le_of_lt Nat.lt_two_pow_self)
      exact le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega : M + 1 ≤ a))
    exact le_trans ha2 (Nat.pow_le_pow_left hp2 a)
  have hqb_ge : M ≤ q ^ b := by omega
  have hmin_ge : M ≤ min (p ^ a) (q ^ b) := le_min (by omega) hqb_ge
  refine ⟨a, b, hmin_ge, ?_⟩
  rcases lt_or_gt_of_ne (hpow_ne a b ha_pos) with hlt | hgt
  · exact Or.inr ⟨hlt, by omega⟩
  · exact Or.inl ⟨hgt, by omega⟩

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H1 := by
  intro p q hp hpo hq hqo
  rw [Set.infinite_iff_exists_gt]
  intro M
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hpo with ⟨t, ht⟩
    omega
  have hq3 : 3 ≤ q := by
    have h2 := hq.two_le
    rcases hqo with ⟨t, ht⟩
    omega
  by_cases hpq : p = q
  · subst hpq
    refine ⟨p ^ (M + 1), ?_, ?_⟩
    · have hg : Good p (p ^ (M + 1)) := good_pow hp3 (M + 1)
      have hc : (p ^ (M + 1)).centralBinom.Coprime p := coprime_centralBinom_of_good hp hg
      exact hc.mul_right hc
    · exact lt_of_lt_of_le (Nat.lt_succ_self M) (le_of_lt (Nat.lt_pow_self hp.one_lt))
  · obtain ⟨a, b, hmin, hcases⟩ := exists_close_powers hp hq hpq (M + 1)
    rcases hcases with ⟨hlt, h2diff⟩ | ⟨hlt, h2diff⟩
    · obtain ⟨n, hge, hnq, hnp⟩ :=
        ping_pong (p ^ a - q ^ b) q p (q ^ b) (p ^ a) b a hq3 hqo hp3 hpo
          (good_pow hq3 b) dvd_rfl (good_pow hp3 a) dvd_rfl (by omega) h2diff (by omega)
      refine ⟨n, ?_, ?_⟩
      · exact (coprime_centralBinom_of_good hp hnp).mul_right (coprime_centralBinom_of_good hq hnq)
      · have hqb : M + 1 ≤ q ^ b := le_trans hmin (min_le_right _ _)
        omega
    · obtain ⟨n, hge, hnp, hnq⟩ :=
        ping_pong (q ^ b - p ^ a) p q (p ^ a) (q ^ b) a b hp3 hpo hq3 hqo
          (good_pow hp3 a) dvd_rfl (good_pow hq3 b) dvd_rfl (by omega) h2diff (by omega)
      refine ⟨n, ?_, ?_⟩
      · exact (coprime_centralBinom_of_good hp hnp).mul_right (coprime_centralBinom_of_good hq hnq)
      · have hpa : M + 1 ≤ p ^ a := le_trans hmin (min_le_left _ _)
        omega
