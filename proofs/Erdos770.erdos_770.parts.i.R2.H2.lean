import OMAReductions.R_Erdos770_erdos_770_parts_i_R2
import Mathlib

-- Step Erdos770.erdos_770.parts.i.R2.H2: hypothesis H2 of reduction Erdos770.erdos_770.parts.i.R2
-- Credit: @nunukim
-- The truncated set is periodic with period M = ∏_{2 ≤ q ≤ Q} (q - 1) (each modulus divides q - 1
-- by Fermat), and a periodic set of naturals has a density.

namespace OMA.E770H2

open Filter Topology

lemma count_add_period (p : ℕ → Prop) [DecidablePred p] (M : ℕ) (hp : ∀ n, p (n + M) ↔ p n)
    (N : ℕ) : Nat.count p (M + N) = Nat.count p M + Nat.count p N := by
  rw [Nat.count_add]
  congr 2
  funext k
  rw [add_comm]
  exact propext (hp k)

lemma count_mul (p : ℕ → Prop) [DecidablePred p] (M : ℕ) (hp : ∀ n, p (n + M) ↔ p n)
    (k r : ℕ) : Nat.count p (M * k + r) = k * Nat.count p M + Nat.count p r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M * (k + 1) + r = M + (M * k + r) by ring, count_add_period p M hp, ih]
    ring

lemma periodic_density (S : Set ℕ) (M : ℕ) (hM : 0 < M) (hp : ∀ n, n + M ∈ S ↔ n ∈ S) :
    ∃ a : ℝ, S.HasDensity a := by
  classical
  let p : ℕ → Prop := fun n => n ∈ S
  have hpd : ∀ N : ℕ, S.partialDensity Set.univ N = (Nat.count p N : ℝ) / N := by
    intro N
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have h1 : S ∩ Set.Iio N = ↑((Finset.range N).filter p) := by
      ext x
      simp [p, and_comm]
    have h2 : (Set.Iio N : Set ℕ) = ↑(Finset.range N) := by
      ext x
      simp
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range,
      Nat.count_eq_card_filter_range]
  set c := Nat.count p M with hc
  refine ⟨(c : ℝ) / M, ?_⟩
  unfold Set.HasDensity
  simp only [hpd]
  rw [← tendsto_sub_nhds_zero_iff]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdecomp := count_mul p M hp (N / M) (N % M)
  rw [Nat.div_add_mod] at hdecomp
  have hr : N % M < M := Nat.mod_lt _ hM
  have hcr : Nat.count p (N % M) ≤ N % M := Nat.count_le p
  have hcM : c ≤ M := Nat.count_le p
  have hN' : (N : ℝ) = M * (N / M : ℕ) + (N % M : ℕ) := by exact_mod_cast (Nat.div_add_mod N M).symm
  have hcnt : (Nat.count p N : ℝ) = (N / M : ℕ) * c + (Nat.count p (N % M) : ℕ) := by
    exact_mod_cast hdecomp
  have e : (Nat.count p N : ℝ) / N - c / M =
      ((M : ℝ) * (Nat.count p (N % M) : ℕ) - c * (N % M : ℕ)) / (N * M) := by
    field_simp
    rw [hcnt]
    linear_combination (-(c : ℝ)) * hN'
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hNr hMr), div_le_div_iff₀ (mul_pos hNr hMr) hNr]
  have a1 : (0 : ℝ) ≤ (Nat.count p (N % M) : ℕ) := Nat.cast_nonneg _
  have a2 : ((Nat.count p (N % M) : ℕ) : ℝ) ≤ M := by exact_mod_cast (hcr.trans hr.le)
  have a3 : (0 : ℝ) ≤ (N % M : ℕ) := Nat.cast_nonneg _
  have a4 : ((N % M : ℕ) : ℝ) ≤ M := by exact_mod_cast hr.le
  have a5 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have a6 : (c : ℝ) ≤ M := by exact_mod_cast hcM
  have hab : |(M : ℝ) * (Nat.count p (N % M) : ℕ) - c * (N % M : ℕ)| ≤ M * M := by
    rw [abs_le]
    constructor <;> nlinarith
  calc |(M : ℝ) * (Nat.count p (N % M) : ℕ) - c * (N % M : ℕ)| * N ≤ M * M * N :=
        mul_le_mul_of_nonneg_right hab hNr.le
    _ = M * (N * M) := by ring

lemma L_dvd (m q : ℕ) (hq : q.Prime) (hm : m < q) :
    (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  refine Finset.lcm_dvd fun b hb => ?_
  rw [Finset.mem_Icc] at hb
  refine orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ?_)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem main : ∀ m Q : ℕ, ∃ a : ℝ, Set.HasDensity {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧
    q.Prime ∧ m < q ∧ (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n} a := by
  intro m Q
  refine periodic_density _ (∏ q ∈ Finset.Icc 2 Q, (q - 1))
    (Finset.prod_pos fun q hq => by rw [Finset.mem_Icc] at hq; omega) fun n => ?_
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (exists_congr fun q => and_congr_right fun hqQ =>
    and_congr_right fun hq => and_congr_right fun hm => ?_)
  refine (Nat.dvd_add_left ?_)
  exact (L_dvd m q hq hm).trans
    (Finset.dvd_prod_of_mem (fun q => q - 1) (Finset.mem_Icc.2 ⟨hq.two_le, hqQ⟩))

end OMA.E770H2

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R2.H2 := OMA.E770H2.main
