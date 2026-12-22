import OMAReductions.R_oeis_a373613_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a373613.R1.H2.R1.H2.R1.H1`

We prove Stewart's multiplicative extension lemma for the divisor-gap criterion (practical numbers):
if `r` satisfies `d ≤ 1 + ∑_{e ∈ r.divisors, e < d} e` for every divisor `d` of `r`, and
`s ≤ 1 + ∑_{e ∈ r.divisors} e`, then `r * s` also satisfies the divisor-gap criterion.

Proof outline:
1. Prime factor case (`gap_mul_prime`): for `r > 0`, prime `p ≤ 1 + σ(r)`, and `d ∈ (r * p).divisors`:
   - If `d ∈ r.divisors`, monotonicity of `divisors` gives the bound immediately.
   - If `d ∉ r.divisors` and `d ≤ 1 + σ(r)`, either all divisors of `r` lie below `d` or the least
     divisor `M` of `r` above `d` satisfies `d < M ≤ 1 + ∑_{e ∣ r, e < M} e = 1 + ∑_{e ∣ r, e < d} e`.
   - If `d ∉ r.divisors` and `1 + σ(r) < d`, then `p ∣ d` and `a = d / p ∈ r.divisors`.
     The shifted set `T = (r.divisors.filter (· < a)).image (p * ·)` lies in
     `(r * p).divisors.filter (· < d)` and is disjoint from `U := r.divisors.filter (· < p)`
     (when `p ∣ r`) or `U := r.divisors` (when `¬ p ∣ r`), giving `p ≤ 1 + ∑ U` and
     `d = p * a ≤ p + ∑ T ≤ 1 + ∑ (U ∪ T)`.
2. General `s`: peel off the least prime factor `p = s.minFac` by strong induction on `s`.
-/

namespace OMA.P_oeis_a373613_R1_H2_R1_H2_R1_H1

private def Gap (m : ℕ) : Prop :=
  ∀ d ∈ m.divisors, d ≤ 1 + ∑ e ∈ m.divisors.filter (fun e => e < d), e

private lemma divisors_subset_mul_right {r s : ℕ} (hs : s ≠ 0) :
    r.divisors ⊆ (r * s).divisors := by
  intro e he
  rcases eq_or_ne r 0 with rfl | hr
  · simp at he
  · rw [Nat.mem_divisors] at he ⊢
    exact ⟨he.1.trans (dvd_mul_right r s), mul_ne_zero hr hs⟩

private lemma gap_mul_prime {r p : ℕ} (hr : r ≠ 0) (hGr : Gap r) (hp : p.Prime)
    (hp_le : p ≤ 1 + ∑ e ∈ r.divisors, e) : Gap (r * p) := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hrp_ne : r * p ≠ 0 := mul_ne_zero hr hp_ne
  have hsub : r.divisors ⊆ (r * p).divisors := divisors_subset_mul_right hp_ne
  intro d hd
  let Dlt := (r * p).divisors.filter (fun e => e < d)
  change d ≤ 1 + ∑ e ∈ Dlt, e
  by_cases hdr : d ∈ r.divisors
  · have hflt : r.divisors.filter (fun e => e < d) ⊆ Dlt :=
      Finset.filter_subset_filter _ hsub
    have hsum : ∑ e ∈ r.divisors.filter (fun e => e < d), e ≤ ∑ e ∈ Dlt, e :=
      Finset.sum_le_sum_of_subset hflt
    have hbase := hGr d hdr
    omega
  · by_cases hsmall : d ≤ 1 + ∑ e ∈ r.divisors, e
    · by_cases hall : ∀ e ∈ r.divisors, e < d
      · have hsubD : r.divisors ⊆ Dlt := fun e he =>
          Finset.mem_filter.mpr ⟨hsub he, hall e he⟩
        have hsum : ∑ e ∈ r.divisors, e ≤ ∑ e ∈ Dlt, e :=
          Finset.sum_le_sum_of_subset hsubD
        omega
      · push Not at hall
        let above := r.divisors.filter (fun e => d < e)
        have habove_ne : above.Nonempty := by
          obtain ⟨e, he, hle⟩ := hall
          have hne : e ≠ d := fun h => hdr (h ▸ he)
          exact ⟨e, Finset.mem_filter.mpr ⟨he, lt_of_le_of_ne hle hne.symm⟩⟩
        let M := above.min' habove_ne
        have hM_mem : M ∈ above := Finset.min'_mem above habove_ne
        have hM_div : M ∈ r.divisors := (Finset.mem_filter.mp hM_mem).1
        have hd_lt_M : d < M := (Finset.mem_filter.mp hM_mem).2
        have hM_flt : r.divisors.filter (fun e => e < M) ⊆ Dlt := by
          intro e he
          obtain ⟨he_div, he_lt_M⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨hsub he_div, ?_⟩
          by_contra hnot
          have hd_le_e : d ≤ e := Nat.le_of_not_lt hnot
          have hne : d ≠ e := fun h => hdr (h ▸ he_div)
          have he_ab : e ∈ above := Finset.mem_filter.mpr ⟨he_div, lt_of_le_of_ne hd_le_e hne⟩
          have hM_le_e : M ≤ e := Finset.min'_le above e he_ab
          omega
        have hsum : ∑ e ∈ r.divisors.filter (fun e => e < M), e ≤ ∑ e ∈ Dlt, e :=
          Finset.sum_le_sum_of_subset hM_flt
        have hbase := hGr M hM_div
        omega
    · have hd_gt : 1 + ∑ e ∈ r.divisors, e < d := Nat.lt_of_not_ge hsmall
      have hd_dvd : d ∣ r * p := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hrp_ne)
      have hnot_dvd_r : ¬ d ∣ r := fun h => hdr (Nat.mem_divisors.mpr ⟨h, hr⟩)
      have hp_dvd_d : p ∣ d := by
        by_contra hnp
        have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
        exact hnot_dvd_r (hcop.dvd_of_dvd_mul_right hd_dvd)
      obtain ⟨a, rfl⟩ := hp_dvd_d
      have ha_dvd_r : a ∣ r := by
        have h1 : p * a ∣ p * r := by simpa [mul_comm] using hd_dvd
        exact Nat.dvd_of_mul_dvd_mul_left hp_pos h1
      have ha_div : a ∈ r.divisors := Nat.mem_divisors.mpr ⟨ha_dvd_r, hr⟩
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_r (Nat.pos_of_ne_zero hr)
      let T : Finset ℕ := (r.divisors.filter (fun e => e < a)).image (fun e => p * e)
      have hT_sub : T ⊆ Dlt := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨he_div, he_lt⟩ := Finset.mem_filter.mp he
        have he_dvd : e ∣ r := (Nat.mem_divisors.mp he_div).1
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hrp_ne⟩, ?_⟩
        · rw [mul_comm r p]
          exact Nat.mul_dvd_mul_left p he_dvd
        · exact Nat.mul_lt_mul_of_pos_left he_lt hp_pos
      have hT_sum : ∑ x ∈ T, x = p * ∑ e ∈ r.divisors.filter (fun e => e < a), e := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp_pos h), Finset.mul_sum]
      have ha_gap : a ≤ 1 + ∑ e ∈ r.divisors.filter (fun e => e < a), e := hGr a ha_div
      have hpa_le : p * a ≤ p + ∑ x ∈ T, x := by
        have hmul : p * a ≤ p * (1 + ∑ e ∈ r.divisors.filter (fun e => e < a), e) :=
          Nat.mul_le_mul_left p ha_gap
        rw [mul_add, mul_one, ← hT_sum] at hmul
        exact hmul
      by_cases hpr : p ∣ r
      · let U : Finset ℕ := r.divisors.filter (fun e => e < p)
        have hU_sub : U ⊆ Dlt := by
          intro u hu
          obtain ⟨hu_div, hu_lt⟩ := Finset.mem_filter.mp hu
          refine Finset.mem_filter.mpr ⟨hsub hu_div, ?_⟩
          have hp_le_pa : p ≤ p * a := Nat.le_mul_of_pos_right p ha_pos
          omega
        have hdisj : Disjoint U T := by
          rw [Finset.disjoint_left]
          intro x hxU hxT
          obtain ⟨hx_div, hx_lt⟩ := Finset.mem_filter.mp hxU
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxT
          have hpe_pos : 0 < p * e :=
            Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx_div).1 (Nat.pos_of_ne_zero hr)
          have he_pos : 0 < e := Nat.pos_of_mul_pos_left hpe_pos
          have hp_le_pe : p ≤ p * e := Nat.le_mul_of_pos_right p he_pos
          omega
        have hp_gap : p ≤ 1 + ∑ u ∈ U, u := hGr p (Nat.mem_divisors.mpr ⟨hpr, hr⟩)
        have hUT_sum : ∑ u ∈ U, u + ∑ x ∈ T, x ≤ ∑ e ∈ Dlt, e := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset (Finset.union_subset hU_sub hT_sub)
        omega
      · let U : Finset ℕ := r.divisors
        have hU_sub : U ⊆ Dlt := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨hsub hu, ?_⟩
          have hu_le : u ≤ ∑ e ∈ r.divisors, e :=
            Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
          omega
        have hdisj : Disjoint U T := by
          rw [Finset.disjoint_left]
          intro x hxU hxT
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxT
          have hpe_dvd : p * e ∣ r := (Nat.mem_divisors.mp hxU).1
          exact hpr ((dvd_mul_right p e).trans hpe_dvd)
        have hUT_sum : ∑ u ∈ U, u + ∑ x ∈ T, x ≤ ∑ e ∈ Dlt, e := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset (Finset.union_subset hU_sub hT_sub)
        dsimp only [U] at hUT_sum
        omega

private theorem gap_mul : ∀ s r : ℕ, Gap r → s ≤ 1 + ∑ e ∈ r.divisors, e → Gap (r * s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro r hGr hs
    rcases eq_or_ne r 0 with rfl | hr
    · intro d hd; simp at hd
    · rcases eq_or_ne s 0 with rfl | hs0
      · intro d hd; simp at hd
      · rcases eq_or_ne s 1 with rfl | hs1
        · simpa using hGr
        · let p := s.minFac
          have hp : p.Prime := Nat.minFac_prime hs1
          have hp_dvd : p ∣ s := Nat.minFac_dvd s
          have hp_le_s : p ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hp_dvd
          let s' := s / p
          have hs_eq : p * s' = s := Nat.mul_div_cancel' hp_dvd
          have hs'_lt : s' < s := Nat.div_lt_self (Nat.pos_of_ne_zero hs0) hp.one_lt
          have hGrp : Gap (r * p) := gap_mul_prime hr hGr hp (hp_le_s.trans hs)
          have hsum_le : ∑ e ∈ r.divisors, e ≤ ∑ e ∈ (r * p).divisors, e :=
            Finset.sum_le_sum_of_subset (divisors_subset_mul_right hp.ne_zero)
          have hs'_le : s' ≤ 1 + ∑ e ∈ (r * p).divisors, e := by omega
          have hres := ih s' hs'_lt (r * p) hGrp hs'_le
          rwa [mul_assoc, hs_eq] at hres

end OMA.P_oeis_a373613_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1_H2_R1.H1 := by
  intro r s hGr hs
  exact OMA.P_oeis_a373613_R1_H2_R1_H2_R1_H1.gap_mul s r hGr hs
