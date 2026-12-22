import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1

-- Reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1 of step Erdos677.erdos_677.R1.H4.R1.H2.R1.H4
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-tier1-v3
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`29 ≤ k`, `324k ≤ m`): regime split with LinearShift slice and proved CRT-adversary

This reduction splits `Erdos677.erdos_677.R1.H4.R1.H2.R1.H4` (`29 ≤ k`, `n + k ≤ m`, `324k ≤ m`)
by **proving unconditionally inside this file** the all-`k` CRT-adversary theorem:

* If `lcm(1, …, k - 1) ∣ (m - n)` and `n < m`, then `lcm(m + 1, …, m + k) ≠ lcm(n + 1, …, n + k)`.

Proof (via `Nat.factorization`): for every prime `p` and exponent `s ≥ 1`, let `S(a, s)` be the
indices `i ∈ {1, …, k}` with `p^s ∣ (a + i)`. Then `v_p(P_k(a)) - v_p(L_k(a)) = ∑_{s ≥ 1} (|S(a, s)| - 1)`.
If `p^s < k`, then `p^s ∣ lcm(1, …, k - 1) ∣ (m - n)`, so `S(m, s) = S(n, s)`.
If `p^s ≥ k`, then any two distinct elements of `{a + 1, …, a + k}` differ by `< k ≤ p^s`,
so `|S(a, s)| ≤ 1` and `|S(a, s)| - 1 = 0` for both `m` and `n`.
Thus `v_p(P_k(m)) - v_p(L_k(m)) = v_p(P_k(n)) - v_p(L_k(n))` for every prime `p`.
Equality `L_k(m) = L_k(n)` therefore forces `P_k(m) = P_k(n)`, contradicting `P_k(n) < P_k(m)`.

Subgoals:
* `H1`: Small-`n` regime (`4n ≤ 5k`).
* `H2`: Hanson ratio-ceiling regime (`3(n + k) ≤ m + k`).
* `H3`: LinearShift-`C2` slice (`432 ≤ k ∧ m ≤ n + 2 * k`).
* `H4`: Open interior (`5k < 4n`, `m + k < 3(n + k)`, `k < 432 ∨ n + 2k < m`, `¬ lcm(1, …, k - 1) ∣ (m - n)`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1

open Finset

/-- Small-`n` regime (`4n ≤ 5k`). -/
def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → 4 * n ≤ 5 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Hanson ratio-ceiling regime (`3(n + k) ≤ m + k`). -/
def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → 3 * (n + k) ≤ m + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- LinearShift-`C2` slice (`432 ≤ k` and `m ≤ n + 2k`). -/
def H3 : Prop :=
  ∀ k m n : ℕ, 432 ≤ k → n + k ≤ m → 324 * k ≤ m → m ≤ n + 2 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining open interior after removing `H1`–`H3` and the proved CRT-adversary class. -/
def H4 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
    5 * k < 4 * n → m + k < 3 * (n + k) → (k < 432 ∨ n + 2 * k < m) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

lemma lcmInterval_pos (a k : ℕ) : 0 < Finset.lcmInterval a k := by
  unfold Finset.lcmInterval
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  simp only [mem_Ioc] at hx
  have hx0' : x = 0 := hx0
  omega

lemma nat_le_eq_sum_ind {x E : ℕ} (hx : x ≤ E) :
    x = ∑ s ∈ Icc 1 E, (if s ≤ x then 1 else 0) := by
  have hsub : (Icc 1 E).filter (fun s => s ≤ x) = Icc 1 x := by
    ext s; simp only [mem_filter, mem_Icc]; omega
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hsub, Nat.card_Icc]
  omega

lemma prime_pow_dvd_lcmInterval_iff {a k p s : ℕ} (hp : p.Prime) :
    p ^ s ∣ Finset.lcmInterval a k ↔ (s = 0 ∨ ∃ i ∈ Ioc 0 k, p ^ s ∣ a + i) := by
  constructor
  · intro hd
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · right
      have hpos : 0 < Finset.lcmInterval a k := lcmInterval_pos a k
      have hs_le : s ≤ (Finset.lcmInterval a k).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
      by_contra hno
      push Not at hno
      have hall : ∀ x ∈ Ioc a (a + k), x.factorization p ≤ s - 1 := by
        intro x hx
        simp only [mem_Ioc] at hx
        have hnd : ¬ p ^ s ∣ x := by
          have hx_eq : x = a + (x - a) := by omega
          rw [hx_eq]
          exact hno (x - a) (mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hlt : ¬ s ≤ x.factorization p := fun hle =>
          hnd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hle)
        omega
      have hsupp : (Finset.lcmInterval a k).factorization p ≤ s - 1 := by
        have hbound : ∀ T : Finset ℕ, (∀ x ∈ T, 0 < x ∧ x.factorization p ≤ s - 1) →
            (T.lcm id).factorization p ≤ s - 1 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert x T hxT ih =>
            intro hT
            have hx := hT x (mem_insert_self x T)
            have hT' := ih (fun y hy => hT y (mem_insert_of_mem hy))
            have hTlcm : T.lcm id ≠ 0 := by
              intro h0; rw [Finset.lcm_eq_zero_iff] at h0
              rcases h0 with ⟨y, hy, hy0⟩
              have hy0' : y = 0 := hy0
              have := (hT y (mem_insert_of_mem hy)).1; omega
            have hlcm_eq : GCDMonoid.lcm x (T.lcm id) = Nat.lcm x (T.lcm id) :=
              Nat.dvd_antisymm
                (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
                (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
            rw [Finset.lcm_insert, id_eq, hlcm_eq, Nat.factorization_lcm (by omega) hTlcm,
                Finsupp.sup_apply]
            exact max_le hx.2 hT'
        exact hbound (Ioc a (a + k)) (fun x hx => ⟨by simp only [mem_Ioc] at hx; omega, hall x hx⟩)
      omega
  · rintro (rfl | ⟨i, hi, hd⟩)
    · exact one_dvd _
    · simp only [mem_Ioc] at hi
      exact dvd_trans hd (Finset.dvd_lcm (mem_Ioc.mpr ⟨by omega, by omega⟩))

lemma defect_vp_eq_sum_card_sub_one (a k p E : ℕ) (hp : p.Prime)
    (hE : (Finset.lcmInterval a k).factorization p ≤ E) :
    (∏ i ∈ Ioc 0 k, (a + i)).factorization p - (Finset.lcmInterval a k).factorization p =
      ∑ s ∈ Icc 1 E, (((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).card - 1) := by
  have hLpos : Finset.lcmInterval a k ≠ 0 := ne_of_gt (lcmInterval_pos a k)
  have hPfac : (∏ i ∈ Ioc 0 k, (a + i)).factorization p =
      ∑ s ∈ Icc 1 E, ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).card := by
    have hprod : (∏ i ∈ Ioc 0 k, (a + i)).factorization p =
        ∑ i ∈ Ioc 0 k, (a + i).factorization p := by
      rw [Nat.factorization_prod (fun i hi => by simp only [mem_Ioc] at hi; omega)]
      exact Finsupp.finsetSum_apply _ _ _
    rw [hprod]
    have hterm : ∀ i ∈ Ioc 0 k, (a + i).factorization p =
        ∑ s ∈ Icc 1 E, (if p ^ s ∣ a + i then 1 else 0) := by
      intro i hi
      simp only [mem_Ioc] at hi
      have hle_L : (a + i).factorization p ≤ (Finset.lcmInterval a k).factorization p := by
        have hd : a + i ∣ Finset.lcmInterval a k :=
          Finset.dvd_lcm (mem_Ioc.mpr ⟨by omega, by omega⟩)
        exact Nat.factorization_le_iff_dvd (by omega) hLpos |>.mpr hd p
      rw [nat_le_eq_sum_ind (le_trans hle_L hE)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hp.pow_dvd_iff_le_factorization (show a + i ≠ 0 by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hLfac : (Finset.lcmInterval a k).factorization p =
      ∑ s ∈ Icc 1 E, (if ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).Nonempty then 1 else 0) := by
    rw [nat_le_eq_sum_ind hE]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hiff : s ≤ (Finset.lcmInterval a k).factorization p ↔
        ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).Nonempty := by
      rw [← hp.pow_dvd_iff_le_factorization hLpos, prime_pow_dvd_lcmInterval_iff hp]
      simp only [show s ≠ 0 by omega, false_or, Finset.Nonempty, mem_filter]
    simp only [hiff]
  have hsub_sum : ∀ (S : Finset ℕ) (f g : ℕ → ℕ), (∀ s ∈ S, g s ≤ f s) →
      (∑ s ∈ S, f s) - (∑ s ∈ S, g s) = ∑ s ∈ S, (f s - g s) := by
    intro S f g hfg
    have hadd : (∑ s ∈ S, (f s - g s)) + (∑ s ∈ S, g s) = ∑ s ∈ S, f s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs => Nat.sub_add_cancel (hfg s hs)
    omega
  rw [hPfac, hLfac, hsub_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hne : ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).Nonempty
    · rw [if_pos hne]
    · rw [if_neg hne]
      have : ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      omega
  · intro s _
    by_cases hne : ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).Nonempty
    · rw [if_pos hne]; exact Finset.card_pos.mpr hne
    · rw [if_neg hne]; exact Nat.zero_le _

lemma lcmInterval_ne_of_pred_dvd_diff {m n k : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    (hD : Finset.lcmInterval 0 (k - 1) ∣ (m - n)) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hPm_pos : 0 < ∏ i ∈ Ioc 0 k, (m + i) :=
    Finset.prod_pos fun i hi => by simp only [mem_Ioc] at hi; omega
  have hPn_pos : 0 < ∏ i ∈ Ioc 0 k, (n + i) :=
    Finset.prod_pos fun i hi => by simp only [mem_Ioc] at hi; omega
  have hPeq : (∏ i ∈ Ioc 0 k, (m + i)) = ∏ i ∈ Ioc 0 k, (n + i) := by
    apply Nat.eq_of_factorization_eq (ne_of_gt hPm_pos) (ne_of_gt hPn_pos)
    intro p
    by_cases hp : p.Prime
    · set E : ℕ := max ((Finset.lcmInterval m k).factorization p)
                       ((Finset.lcmInterval n k).factorization p)
      have hdm := defect_vp_eq_sum_card_sub_one m k p E hp (le_max_left _ _)
      have hdn := defect_vp_eq_sum_card_sub_one n k p E hp (le_max_right _ _)
      have hsum_eq :
          ∑ s ∈ Icc 1 E, (((Ioc 0 k).filter (fun i => p ^ s ∣ m + i)).card - 1) =
          ∑ s ∈ Icc 1 E, (((Ioc 0 k).filter (fun i => p ^ s ∣ n + i)).card - 1) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hlt : p ^ s < k
        · have hmem : p ^ s ∈ Ioc 0 (k - 1) :=
            mem_Ioc.mpr ⟨Nat.pow_pos hp.pos, by omega⟩
          have hd_diff : p ^ s ∣ (m - n) :=
            dvd_trans (Finset.dvd_lcm (f := id) hmem)
              (by simpa only [Finset.lcmInterval, Nat.zero_add] using hD)
          have hfilt : (Ioc 0 k).filter (fun i => p ^ s ∣ m + i) =
              (Ioc 0 k).filter (fun i => p ^ s ∣ n + i) := by
            ext i
            simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            have hm_eq : m + i = (n + i) + (m - n) := by omega
            rw [hm_eq]
            exact Nat.dvd_add_left hd_diff
          rw [hfilt]
        · have hcard_le : ∀ a : ℕ, ((Ioc 0 k).filter (fun i => p ^ s ∣ a + i)).card ≤ 1 := by
            intro a
            refine Finset.card_le_one.mpr fun i hi j hj => ?_
            simp only [mem_filter, mem_Ioc] at hi hj
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have hsub : p ^ s ∣ (j - i) := by
                have h_eq : j - i = (a + j) - (a + i) := by omega
                rw [h_eq]; exact Nat.dvd_sub hj.2 hi.2
              have := Nat.le_of_dvd (by omega) hsub; omega
            · have hsub : p ^ s ∣ (i - j) := by
                have h_eq : i - j = (a + i) - (a + j) := by omega
                rw [h_eq]; exact Nat.dvd_sub hi.2 hj.2
              have := Nat.le_of_dvd (by omega) hsub; omega
          have hm1 := hcard_le m
          have hn1 := hcard_le n
          omega
      have hL_le : ∀ a : ℕ, (Finset.lcmInterval a k).factorization p ≤
          (∏ i ∈ Ioc 0 k, (a + i)).factorization p := by
        intro a
        have hd : Finset.lcmInterval a k ∣ ∏ i ∈ Ioc 0 k, (a + i) := by
          refine Finset.lcm_dvd fun x hx => ?_
          simp only [mem_Ioc] at hx
          have hmem : x - a ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega, by omega⟩
          have hx_eq : x = a + (x - a) := by omega
          rw [hx_eq]; exact Finset.dvd_prod_of_mem _ hmem
        have hPa_ne : (∏ i ∈ Ioc 0 k, (a + i)) ≠ 0 := by
          refine ne_of_gt (Finset.prod_pos fun i hi => by simp only [mem_Ioc] at hi; omega)
        exact Nat.factorization_le_iff_dvd (ne_of_gt (lcmInterval_pos a k)) hPa_ne |>.mpr hd p
      have hLm := hL_le m
      have hLn := hL_le n
      have hLeq : (Finset.lcmInterval m k).factorization p = (Finset.lcmInterval n k).factorization p := by rw [heq]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hPlt : (∏ i ∈ Ioc 0 k, (n + i)) < ∏ i ∈ Ioc 0 k, (m + i) :=
    Finset.prod_lt_prod (fun i hi => by simp only [mem_Ioc] at hi; omega)
      (fun i _ => by omega) ⟨1, mem_Ioc.mpr ⟨by omega, hk⟩, by omega⟩
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 k m n hk29 hmn hm324
  by_cases hn5 : 4 * n ≤ 5 * k
  · exact h1 k m n hk29 hmn hm324 hn5
  · by_cases hr3 : 3 * (n + k) ≤ m + k
    · exact h2 k m n hk29 hmn hm324 hr3
    · by_cases hlin : 432 ≤ k ∧ m ≤ n + 2 * k
      · exact h3 k m n hlin.1 hmn hm324 hlin.2
      · by_cases hcrt : Finset.lcmInterval 0 (k - 1) ∣ (m - n)
        · exact lcmInterval_ne_of_pred_dvd_diff (by omega) (by omega) hcrt
        · exact h4 k m n hk29 hmn hm324 (by omega) (by omega) (by omega) hcrt

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1
