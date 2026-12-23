import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2
import Mathlib

/-!
# Lifting primes from a fixed residue class to a tower of moduli

Use the dyadic block above exp U. The characters lifted from the base
modulus contribute exactly the base class count times its group order.
Only the complementary characters need a uniform estimate. A second
moment over this complement suffices by finite Cauchy-Schwarz.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H1_R1

open DirichletCharacter Filter Finset Real
open scoped Classical

/-- A lower bound with one logarithm to spare at the fixed base modulus. -/
def H1 : Prop :=
  ∀ (D : ℕ) [NeZero D], 4 ∣ D → ∀ᶠ t : ℝ in atTop,
    let P := (Ioc ⌊exp t⌋₊ ⌊2 * exp t⌋₊).filter Nat.Prime
    exp t / t ^ 2 < ((P.filter fun p => p ≡ 1 [MOD D]).card : ℝ)

/-- A second moment bound for the twists not induced from the base.
The modulus may grow polynomially with the logarithm of the endpoint. -/
def H2 : Prop :=
  ∀ (D K : ℕ) [NeZero D], 4 ∣ D → ∀ᶠ t : ℝ in atTop,
    ∀ (k : ℕ) (hk : 1 < k), (D : ℝ) ^ k ≤ t ^ K →
      let P := (Ioc ⌊exp t⌋₊ ⌊2 * exp t⌋₊).filter Nat.Prime
      let h : D ∣ D ^ k := dvd_pow_self D (by omega)
      let old := univ.image (changeLevel (R := ℂ) h)
      t ^ K * (∑ χ ∈ univ \ old, ‖∑ p ∈ P, χ (p : ZMod (D ^ k))‖ ^ 2) ≤
        (exp t / t ^ 2) ^ 2

lemma lift_value {d q : ℕ} (h : d ∣ q) (χ : DirichletCharacter ℂ d)
    (p : ℕ) (hp : IsUnit (p : ZMod q)) :
    changeLevel h χ (p : ZMod q) = χ (p : ZMod d) := by
  rw [changeLevel_def, ← hp.unit_spec]
  rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  change χ (↑(ZMod.unitsMap h hp.unit) : ZMod d) = _
  rw [ZMod.unitsMap_val, hp.unit_spec, ZMod.cast_natCast h]

lemma base_sum {d q : ℕ} [NeZero d] [NeZero q] (h : d ∣ q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, IsUnit (p : ZMod q)) :
    (∑ χ ∈ univ.image (changeLevel (R := ℂ) h), ∑ p ∈ P, χ (p : ZMod q)) =
      ((P.filter fun p => p ≡ 1 [MOD d]).card : ℂ) * d.totient := by
  rw [sum_image (changeLevel_injective h).injOn, sum_comm]
  calc
    _ = ∑ p ∈ P, if p ≡ 1 [MOD d] then (d.totient : ℂ) else 0 := by
      refine sum_congr rfl fun p hp' => ?_
      simp_rw [lift_value h _ p (hp p hp')]
      rw [sum_characters_eq]
      simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    _ = _ := by rw [← sum_filter]; simp

lemma moment_bound {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (F : DirichletCharacter ℂ q → ℂ) {A : ℝ} (hq : (q : ℝ) ≤ A) :
    ‖∑ χ ∈ S, F χ‖ ^ 2 ≤ A * ∑ χ ∈ S, ‖F χ‖ ^ 2 := by
  have hc : S.card ≤ q := by
    apply (card_le_univ S).trans
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le _
  have hs : (S.card : ℝ) ≤ A := (Nat.cast_le.mpr hc).trans hq
  calc
    _ ≤ (∑ χ ∈ S, ‖F χ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (S.card : ℝ) * ∑ χ ∈ S, ‖F χ‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun χ => ‖F χ‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

/-- An empty class forces the complementary moment to pay for the full
contribution of the base characters. -/
lemma detect {d q : ℕ} [NeZero d] [NeZero q] (h : d ∣ q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, IsUnit (p : ZMod q))
    {A B : ℝ} (hq : (q : ℝ) ≤ A) (hb : 0 ≤ B)
    (hbase : B < ((P.filter fun p => p ≡ 1 [MOD d]).card : ℝ))
    (hm : A * (∑ χ ∈ univ \ univ.image (changeLevel (R := ℂ) h),
      ‖∑ p ∈ P, χ (p : ZMod q)‖ ^ 2) ≤ B ^ 2) :
    ∃ p ∈ P, p ≡ 1 [MOD q] := by
  by_contra! hempty
  let F := fun χ : DirichletCharacter ℂ q => ∑ p ∈ P, χ (p : ZMod q)
  let S := univ.image (changeLevel (R := ℂ) h)
  have hall : ∑ χ, F χ = 0 := by
    unfold F
    rw [sum_comm]
    refine sum_eq_zero fun p hmem => sum_characters_eq_zero ℂ ?_
    simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] using hempty p hmem
  have he : (∑ χ ∈ univ \ S, F χ) =
      -(((P.filter fun p => p ≡ 1 [MOD d]).card : ℂ) * d.totient) := by
    rw [sum_sdiff_eq_sub (subset_univ S), hall, zero_sub]
    exact congrArg Neg.neg (base_sum h P hp)
  have hn := (moment_bound (univ \ S) F hq).trans hm
  rw [he, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hn
  have hd : (1 : ℝ) ≤ d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have hlt := hbase.trans_le (le_mul_of_one_le_right (by positivity) hd)
  exact (not_lt_of_ge hn) (pow_lt_pow_left₀ hlt hb (by decide))

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2.H1 := by
  intro base twists D K _ hD
  have small : ∀ᶠ t : ℝ in atTop, t ^ K < exp t := by
    filter_upwards [(tendsto_pow_mul_exp_neg_atTop_nhds_zero K).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    simpa only [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos t)] using ht
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (((base D hD).and (twists D K hD)).and small)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1 : ℝ)] with W hW hw
  intro k hk hsize U hU
  obtain ⟨⟨hb, hm⟩, hu⟩ := hT U (hW.trans hU.1)
  have hq : (D : ℝ) ^ k ≤ U ^ K :=
    hsize.trans (pow_le_pow_left₀ (by linarith) hU.1 K)
  let P := (Ioc ⌊exp U⌋₊ ⌊2 * exp U⌋₊).filter Nat.Prime
  have lower (p : ℕ) (hp : p ∈ P) : exp U < p :=
    (Nat.floor_lt (exp_pos U).le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hcast : ((D ^ k : ℕ) : ℝ) ≤ U ^ K := by simpa only [Nat.cast_pow] using hq
  have hunit : ∀ p ∈ P, IsUnit (p : ZMod (D ^ k)) := by
    intro p hp
    have hl : D ^ k < p := by exact_mod_cast (hcast.trans_lt hu).trans (lower p hp)
    rw [ZMod.isUnit_iff_coprime, (mem_filter.mp hp).2.coprime_iff_not_dvd]
    exact fun h => hl.not_ge (Nat.le_of_dvd (pow_pos (NeZero.pos D) k) h)
  have hd : D ∣ D ^ k := dvd_pow_self D (by omega)
  obtain ⟨p, hp, hc⟩ := detect hd P hunit hcast (by positivity) hb (hm k hk hq)
  have hprime := (mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  refine ⟨p, hprime, hc, ((lt_log_iff_exp_lt hp0).mpr (lower p hp)).le, ?_⟩
  rw [log_le_iff_le_exp hp0, exp_add, mul_comm (exp U)]
  have hupp := (mem_Ioc.mp (mem_filter.mp hp).1).2
  exact ((Nat.le_floor_iff (by positivity : 0 ≤ 2 * exp U)).mp hupp).trans
    (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp W]) (exp_pos U).le)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H1_R1

