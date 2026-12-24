import OMAReductions.R_oeis_a107342_R1
import Mathlib

-- Step oeis-a107342.R1.H1 of @perturbedmuffin's reduction
-- Credit: @para1lel

/-!
For each digit length m, sieve the 3^m words by divisors up to D = 10^(m/B)
coprime to 30. A square of a sum of Ramanujan sums has diagonal main term
at most the squarefree harmonic mass. Its error uses tau(d)^2 for d ≤ D².

To bound that error, reduce the frequencies to lowest terms. Weighted Cauchy
and a divisor moment cost 33 harmonic factors in the squared bound. For the
remaining moment, group denominators by decades. The centered decimal carries
of a reduced fraction of denominator in (10^k,10^(k+1)] encode it injectively
in 2(k+1)+1 places together with the initial rounded integer. Every nonzero
carry costs a uniform factor r < 1 in the normalized Fourier product. Thus a
fixed high moment over the entire decade costs at most 3*(9/4)^(k+1).

Multiplication by 10 permutes the reduced residues. Use the high moment on
one of the first L blocks, then save a factor r on each remaining full block.
This gives geometric decay in both k and the number of blocks, enough for
all 33 harmonic factors and the desired saving. Finally sum the digit lengths.
-/

open Finset
noncomputable section
namespace DigitSieve

def nums (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (10^(m-1)) (10^m)).filter fun n => ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9

def rough (D : ℕ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter fun n => ∀ d : ℕ, 1 < d → d ≤ D → d.Coprime 30 → ¬ d ∣ n

def sf (D : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 D).filter fun d => d.Coprime 30 ∧ Squarefree d

def mass (D : ℕ) : ℝ := ∑ d ∈ sf D, 1 / (d : ℝ)

def err (s : Finset ℕ) (d : ℕ) : ℝ := |((s.filter fun n => d ∣ n).card : ℝ) - (s.card : ℝ) / d|

def tau (d : ℕ) : ℝ := (d.divisors.card : ℝ)

def harm (D : ℕ) : ℝ := ∑ d ∈ Icc 1 D, 1 / (d : ℝ)

def phase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

def digit (x : ℝ) : ℝ := ‖(phase (4*x) + phase (6*x) + phase (9*x)) / 3‖

def wave (m : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range m, digit (10^j * x)

def points (q : ℕ) : Finset ℕ := (Ico 1 q).filter fun a => a.Coprime q

def band (k : ℕ) : Finset ℕ := (Ioc (10^k) (10^(k+1))).filter fun q => q.Coprime 30

def spec (m q : ℕ) : ℝ := ∑ a ∈ points q, wave m ((a:ℝ) / q)

def total (m d : ℕ) : ℝ := ∑ a ∈ Ico 1 d, wave m ((a:ℝ) / d)

end DigitSieve
end

noncomputable section
namespace DigitSieve

private theorem mass_factor {D n : ℕ} (hn : n ∈ Icc 1 D) :
    ∃ g ∈ Icc 1 30, ∃ b ∈ Icc 1 D, ∃ d ∈ sf D, g * (b ^ 2 * d) = n := by
  obtain ⟨hn₁, hnD⟩ := mem_Icc.mp hn
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree n
  let g := a.gcd 30
  let d := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a (by decide)
  have hgd : g * d = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a 30)
  have hsf : Squarefree (g * d) := hgd.symm ▸ ha
  obtain ⟨hc, _, hd⟩ := Nat.squarefree_mul_iff.mp hsf
  have hcop : d.Coprime 30 := by
    have h : d.Coprime (g * (30 / g)) :=
      hc.symm.mul_right (Nat.coprime_div_gcd_div_gcd hg)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right a 30)] at h
  have hb : b ∣ n := hab ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).trans (Nat.dvd_mul_right _ a)
  have hdvd : d ∣ n := by rw [← hab, ← hgd]; exact (Nat.dvd_mul_left d g).trans (Nat.dvd_mul_left _ _)
  have hmem : ∀ x : ℕ, x ∣ n → x ∈ Icc 1 D := fun _ hx =>
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hx hn₁, (Nat.le_of_dvd hn₁ hx).trans hnD⟩
  refine ⟨g, mem_Icc.mpr ⟨hg, Nat.gcd_le_right a (by decide)⟩, b, hmem b hb,
    d, mem_filter.mpr ⟨hmem d hdvd, hcop, hd⟩, ?_⟩
  rw [mul_left_comm, hgd, hab]

private theorem mass_sq_sum (D : ℕ) : (∑ b ∈ Icc 1 D, 1 / (b : ℝ) ^ 2) ≤ 2 := by
  suffices (∑ b ∈ Icc 1 D, 1 / (b : ℝ) ^ 2) ≤ 2 - 2 / ((D : ℝ) + 1) from
    this.trans (sub_le_self _ (by positivity))
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    linarith

theorem mass_lower (D : ℕ) : harm D ≤ 1000 * mass D := by
  let P := Icc 1 30 ×ˢ (Icc 1 D ×ˢ sf D)
  let val := fun p : ℕ × ℕ × ℕ => p.1 * (p.2.1 ^ 2 * p.2.2)
  let wt := fun p : ℕ × ℕ × ℕ => 1 / (p.2.1 : ℝ) ^ 2 * (1 / (p.2.2 : ℝ))
  have hm : 0 ≤ mass D := by unfold mass; positivity
  calc
    harm D ≤ ∑ n ∈ Icc 1 D, ∑ p ∈ P, if val p = n then wt p else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨g, hg, b, hb, d, hd, he⟩ := mass_factor hn
      have hp : (g, b, d) ∈ P := mem_product.mpr ⟨hg, mem_product.mpr ⟨hb, hd⟩⟩
      refine le_trans ?_ (single_le_sum (f := fun p => if val p = n then wt p else 0)
        (fun p _ => by unfold wt; split <;> positivity) hp)
      rw [if_pos (show val (g, b, d) = n from he)]
      change 1 / (n : ℝ) ≤ 1 / (b : ℝ) ^ 2 * (1 / (d : ℝ))
      rw [one_div_mul_one_div]
      have hb₁ := (mem_Icc.mp hb).1
      have hd₁ := (mem_Icc.mp (mem_filter.mp hd).1).1
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Nat.le_mul_of_pos_left (b ^ 2 * d) (mem_Icc.mp hg).1).trans_eq he
    _ ≤ ∑ p ∈ P, wt p := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · unfold wt; positivity
    _ = 30 * (∑ b ∈ Icc 1 D, 1 / (b : ℝ) ^ 2) * mass D := by
      simp only [P, wt, sum_product, sum_const, nsmul_eq_mul, Nat.card_Icc]
      rw [mul_assoc, mass, sum_mul_sum]
      norm_num
    _ ≤ 1000 * mass D := mul_le_mul_of_nonneg_right (by linarith [mass_sq_sum D]) hm

private theorem mass_decade (n : ℕ) (hn : 1 ≤ n) :
    harm n + 1 / 2 ≤ harm (n * 10) ∧ harm (n * 10) ≤ harm n + 10 := by
  have hsplit : Icc 1 (n * 10) = Icc 1 n ∪ Ioc n (n * 10) := by
    ext i
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 n) (Ioc n (n * 10)) :=
    disjoint_left.mpr fun _ hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
  have hcard : #(Ioc n (n * 10)) = n * 9 := by rw [Nat.card_Ioc]; omega
  unfold harm
  rw [hsplit, sum_union hdis]
  constructor
  · apply add_le_add_right
    calc
      (1 : ℝ) / 2 ≤ ∑ _ ∈ Ioc n (n * 10), 1 / ((n * 10 : ℕ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul, hcard]
        push_cast
        field_simp
        norm_num
      _ ≤ _ := sum_le_sum fun i hi =>
        one_div_le_one_div_of_le (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le n) (mem_Ioc.mp hi).1))
          (by exact_mod_cast (mem_Ioc.mp hi).2)
  · apply add_le_add_right
    calc
      _ ≤ ∑ _ ∈ Ioc n (n * 10), 1 / (n : ℝ) := sum_le_sum fun i hi =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ioc.mp hi).1.le)
      _ ≤ 10 := by
        rw [sum_const, nsmul_eq_mul, hcard]
        push_cast
        field_simp
        norm_num

theorem harm10 (k : ℕ) : (k : ℝ) / 2 ≤ harm (10 ^ k) ∧ harm (10 ^ k) ≤ 10 * ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num [harm]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    obtain ⟨hl, hu⟩ := mass_decade (10 ^ k) (Nat.one_le_pow k 10 (by decide))
    constructor <;> linarith [ih.1, ih.2]

end DigitSieve
end

noncomputable section
namespace DigitSieve

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem energy_sf {D d : ℕ} (hd : d ∈ sf D) :
    (1 ≤ d ∧ d ≤ D) ∧ d.Coprime 30 ∧ Squarefree d := by
  simpa only [sf, mem_filter, mem_Icc] using hd

private theorem energy_sf_dvd {D d e : ℕ} (hd : d ∈ sf D) (hed : e ∣ d) : e ∈ sf D := by
  obtain ⟨⟨hd0, hdD⟩, hc, hs⟩ := energy_sf hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hed hd0,
    (Nat.le_of_dvd hd0 hed).trans hdD⟩, hc.of_dvd_left hed, hs.squarefree_of_dvd hed⟩

private theorem energy_mu_sq {D d : ℕ} (hd : d ∈ sf D) : (μ d : ℝ) ^ 2 = 1 := by
  rw [← Int.cast_pow, moebius_sq, if_pos (energy_sf hd).2.2, Int.cast_one]

private def energyCoeff (D e : ℕ) : ℝ :=
  ∑ d ∈ (sf D).filter (e ∣ ·), ((μ d : ℝ) / d) * (μ (d / e) : ℝ)

private def energyWeight (D e : ℕ) : ℝ := e * energyCoeff D e

private theorem energy_mu_sum {D l d : ℕ} (hl : l ∈ sf D) (hd : d ∈ sf D) :
    (∑ e ∈ ((sf D).filter (l ∣ ·)).filter (· ∣ d), (μ (d / e) : ℝ)) =
      if d = l then 1 else 0 := by
  have hl0 : 0 < l := (energy_sf hl).1.1
  have hd0 : 0 < d := (energy_sf hd).1.1
  by_cases hld : l ∣ d
  · have hq : 0 < d / l := Nat.div_pos (Nat.le_of_dvd hd0 hld) hl0
    calc
      _ = ∑ k ∈ (d / l).divisors, (μ (d / l / k) : ℝ) := by
        symm
        refine sum_bij (fun k _ => l * k) ?_ ?_ ?_ ?_
        · intro k hk
          have h := (Nat.dvd_div_iff_mul_dvd hld).mp (Nat.dvd_of_mem_divisors hk)
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨energy_sf_dvd hd h, dvd_mul_right l k⟩, h⟩
        · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hl0 h
        · intro e he
          obtain ⟨he', hed⟩ := mem_filter.mp he
          obtain ⟨k, rfl⟩ := (mem_filter.mp he').2
          exact ⟨k, Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hld).mpr hed,
            hq.ne'⟩, rfl⟩
        · intro k _
          rw [Nat.div_div_eq_div_mul]
      _ = ∑ k ∈ (d / l).divisors, (μ k : ℝ) := by
        rw [← Nat.sum_divisorsAntidiagonal (fun _ k => (μ k : ℝ)),
          Nat.sum_divisorsAntidiagonal' (fun _ k => (μ k : ℝ))]
      _ = _ := by
        rw [← Int.cast_sum, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]
        simp only [Nat.div_eq_iff_eq_mul_right hl0 hld, mul_one, apply_ite Int.cast,
          Int.cast_one, Int.cast_zero]
  · rw [if_neg (show d ≠ l from fun h => hld (h ▸ dvd_refl _))]
    apply sum_eq_zero
    intro e he
    obtain ⟨he', hed⟩ := mem_filter.mp he
    exact (hld (dvd_trans (mem_filter.mp he').2 hed)).elim

private theorem energy_coeff_sum {D l : ℕ} (hl : l ∈ sf D) :
    (∑ e ∈ (sf D).filter (l ∣ ·), energyCoeff D e) = (μ l : ℝ) / l := by
  unfold energyCoeff
  calc
    _ = ∑ d ∈ sf D, ((μ d : ℝ) / d) *
        ∑ e ∈ ((sf D).filter (l ∣ ·)).filter (· ∣ d), (μ (d / e) : ℝ) := by
      conv_lhs => arg 2; ext e; rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_filter (fun e => e ∣ d), mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by
      rw [sum_eq_single_of_mem l hl]
      · rw [energy_mu_sum hl hl, if_pos rfl, mul_one]
      · intro d hd hdl
        rw [energy_mu_sum hl hd, if_neg hdl, mul_zero]

private theorem energy_gcd_sum {D e g : ℕ} (he : e ∈ sf D) :
    (e.gcd g : ℝ) * energyCoeff D e * energyCoeff D g =
      ∑ l ∈ sf D, (l.totient : ℝ) *
        ((if l ∣ e then energyCoeff D e else 0) * (if l ∣ g then energyCoeff D g else 0)) := by
  have hgcd : 0 < e.gcd g := Nat.gcd_pos_of_pos_left _ (energy_sf he).1.1
  have ht : (e.gcd g).divisors = (sf D).filter (fun l => l ∣ e ∧ l ∣ g) := by
    ext l
    rw [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨energy_sf_dvd he h.1.1, h.1⟩, fun h => ⟨h.2, hgcd.ne'⟩⟩
  rw [← Nat.sum_totient (e.gcd g), Nat.cast_sum, ht, sum_mul, sum_mul, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases hle : l ∣ e <;> by_cases hlg : l ∣ g <;> simp [hle, hlg, mul_assoc]

private theorem energy_main (D : ℕ) :
    (∑ e ∈ sf D, ∑ g ∈ sf D, (e.gcd g : ℝ) * energyCoeff D e * energyCoeff D g) ≤
      mass D := by
  calc
    _ = ∑ l ∈ sf D, (l.totient : ℝ) * (∑ e ∈ (sf D).filter (l ∣ ·), energyCoeff D e) ^ 2 := by
      simp_rw [sum_filter, pow_two, sum_mul_sum, mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [sum_comm (f := fun l g => (l.totient : ℝ) *
        ((if l ∣ e then energyCoeff D e else 0) * (if l ∣ g then energyCoeff D g else 0)))]
      exact sum_congr rfl fun _ _ => energy_gcd_sum he
    _ ≤ mass D := by
      refine sum_le_sum fun l hl => ?_
      have hl0 : 0 < l := (energy_sf hl).1.1
      rw [energy_coeff_sum hl, div_pow, energy_mu_sq hl]
      calc
        _ ≤ (l : ℝ) * (1 / (l : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le l)) (by positivity)
        _ = _ := by field_simp

private theorem energy_mu_abs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast (abs_moebius_le_one (n := d))

private theorem energy_weight_bound {D e : ℕ} (he : e ∈ sf D) :
    |energyWeight D e| ≤ harm D := by
  have he0 : 0 < e := (energy_sf he).1.1
  let t := (sf D).filter (e ∣ ·)
  calc
    _ ≤ ∑ d ∈ t, |(e : ℝ) * ((μ d : ℝ) / d * (μ (d / e) : ℝ))| := by
      unfold energyWeight energyCoeff
      rw [mul_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ t, 1 / ((d / e : ℕ) : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hed : e ∣ d := (mem_filter.mp hd).2
      rw [Nat.cast_div hed (by positivity : (e : ℝ) ≠ 0), abs_mul, abs_mul, abs_div,
        abs_of_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      calc
        _ ≤ (e : ℝ) * (1 / d * 1) := by
          gcongr
          · exact energy_mu_abs _
          · exact energy_mu_abs _
        _ = _ := by rw [div_div_eq_mul_div, mul_one, one_mul, mul_one_div]
    _ = ∑ k ∈ t.image (· / e), 1 / (k : ℝ) := by
      symm
      apply sum_image
      intro i hi j hj hij
      exact (Nat.div_left_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2).mp hij
    _ ≤ harm D := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro k hk
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
      obtain ⟨hd', hed⟩ := mem_filter.mp hd
      have hdD := (energy_sf hd').1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdD.1 hed) he0,
        (Nat.div_le_self d e).trans hdD.2⟩

private theorem energy_err_sum (D : ℕ) (s : Finset ℕ) :
    (∑ e ∈ sf D, ∑ g ∈ sf D, err s (e.lcm g)) ≤
      ∑ d ∈ (Icc 1 (D ^ 2)).filter (fun d => d.Coprime 30), tau d ^ 2 * err s d := by
  let P := sf D ×ˢ sf D
  let L (p : ℕ × ℕ) := p.1.lcm p.2
  have hL : ∀ p ∈ P, L p ∈ (Icc 1 (D ^ 2)).filter (fun d => d.Coprime 30) := by
    intro p hp
    obtain ⟨he, hg⟩ := mem_product.mp hp
    obtain ⟨⟨he0, heD⟩, hec, -⟩ := energy_sf he
    obtain ⟨⟨hg0, hgD⟩, hgc, -⟩ := energy_sf hg
    rw [sq]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.lcm_pos he0 hg0,
      (Nat.lcm_le_mul he0 hg0).trans (Nat.mul_le_mul heD hgD)⟩,
      (hec.mul_left hgc).of_dvd_left (Nat.lcm_dvd_mul _ _)⟩
  calc
    _ = ∑ p ∈ P, err s (L p) := (sum_product _ _ (fun p => err s (L p))).symm
    _ = ∑ d ∈ (Icc 1 (D ^ 2)).filter (fun d => d.Coprime 30),
          ∑ p ∈ P.filter (fun p => L p = d), err s (L p) :=
      (sum_fiberwise_of_maps_to hL _).symm
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      let F := P.filter (fun p => L p = d)
      have hF : F ⊆ d.divisors ×ˢ d.divisors := by
        intro p hp
        have h : L p = d := (mem_filter.mp hp).2
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left _ _, hd0.ne'⟩,
          Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right _ _, hd0.ne'⟩⟩
      calc
        _ = ∑ _p ∈ F, err s d := by
          refine sum_congr rfl fun p hp => ?_
          rw [(mem_filter.mp hp).2]
        _ = (F.card : ℝ) * err s d := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hc := card_le_card hF
          rw [card_product] at hc
          rw [tau, sq]
          exact_mod_cast hc

private def energyAmp (D n : ℕ) : ℝ :=
  ∑ e ∈ sf D, if e ∣ n then energyWeight D e else 0

private theorem energy_rough {D n : ℕ} {s : Finset ℕ} (hn : n ∈ rough D s) :
    energyAmp D n = mass D := by
  classical
  rw [energyAmp, sum_eq_single 1]
  · rw [if_pos (one_dvd n), energyWeight, Nat.cast_one, one_mul, energyCoeff, mass,
      filter_true_of_mem (fun d _ => one_dvd d)]
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.div_one, div_mul_eq_mul_div, ← pow_two, energy_mu_sq hd]
  · intro e he he1
    obtain ⟨⟨he0, heD⟩, hc, -⟩ := energy_sf he
    exact if_neg ((mem_filter.mp hn).2 e (lt_of_le_of_ne he0 (Ne.symm he1)) heD hc)
  · intro h1
    rw [if_pos (one_dvd n), energyWeight, energyCoeff, sum_eq_zero, mul_zero]
    intro d hd
    exact (h1 (energy_sf_dvd (mem_filter.mp hd).1 (one_dvd d))).elim

private theorem energy_expand (D : ℕ) (s : Finset ℕ) :
    (∑ n ∈ s, energyAmp D n ^ 2) =
      ∑ e ∈ sf D, ∑ g ∈ sf D, energyWeight D e * energyWeight D g *
        ((s.filter fun n => e.lcm g ∣ n).card : ℝ) := by
  simp_rw [energyAmp, pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases he : e ∣ n <;> by_cases hg : g ∣ n <;> simp [Nat.lcm_dvd_iff, he, hg]

private theorem energy_pair {D e g : ℕ} (s : Finset ℕ) (he : e ∈ sf D) (hg : g ∈ sf D) :
    energyWeight D e * energyWeight D g * ((s.filter fun n => e.lcm g ∣ n).card : ℝ) ≤
      (s.card : ℝ) * ((e.gcd g : ℝ) * energyCoeff D e * energyCoeff D g) +
        harm D ^ 2 * err s (e.lcm g) := by
  have hmain : energyWeight D e * energyWeight D g * ((s.card : ℝ) / e.lcm g) =
      (s.card : ℝ) * ((e.gcd g : ℝ) * energyCoeff D e * energyCoeff D g) := by
    have hl : 0 < (e.lcm g : ℝ) := by
      exact_mod_cast Nat.lcm_pos (energy_sf he).1.1 (energy_sf hg).1.1
    have hprod : (e : ℝ) * g = (e.gcd g : ℝ) * e.lcm g := by
      exact_mod_cast (Nat.gcd_mul_lcm e g).symm
    unfold energyWeight
    calc
      _ = (s.card : ℝ) * (((e : ℝ) * g) / e.lcm g) * energyCoeff D e * energyCoeff D g := by ring
      _ = _ := by rw [hprod, mul_div_cancel_right₀ _ hl.ne']; ring
  rw [← hmain, ← sub_le_iff_le_add', ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, sq]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact mul_le_mul (energy_weight_bound he) (energy_weight_bound hg) (abs_nonneg _)
    ((abs_nonneg _).trans (energy_weight_bound he))

theorem energy (D : ℕ) (s : Finset ℕ) :
    ((rough D s).card : ℝ) * mass D ^ 2 ≤ (s.card : ℝ) * mass D + harm D ^ 2 *
      ∑ d ∈ (Icc 1 (D ^ 2)).filter (fun d => d.Coprime 30), tau d ^ 2 * err s d := by
  classical
  calc
    _ = ∑ n ∈ rough D s, energyAmp D n ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun n hn => by rw [energy_rough hn]
    _ ≤ ∑ n ∈ s, energyAmp D n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
    _ ≤ (s.card : ℝ) *
        (∑ e ∈ sf D, ∑ g ∈ sf D, (e.gcd g : ℝ) * energyCoeff D e * energyCoeff D g) +
        harm D ^ 2 * (∑ e ∈ sf D, ∑ g ∈ sf D, err s (e.lcm g)) := by
      rw [energy_expand]
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun _ he => sum_le_sum fun _ hg => energy_pair s he hg
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (energy_main D) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (energy_err_sum D s) (sq_nonneg _))

end DigitSieve
end

noncomputable section
namespace DigitSieve

private theorem divisor_tau_mul (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr Finset.card_mul_le

private theorem divisor_tau_step (n k : ℕ) :
    tau n ^ (k + 1) / (n : ℝ) ≤
      ∑ p ∈ n.divisorsAntidiagonal, tau p.1 ^ k / (p.1 : ℝ) * (tau p.2 ^ k / (p.2 : ℝ)) := by
  calc
    _ = ∑ _p ∈ n.divisorsAntidiagonal, tau n ^ k / (n : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, card_map, pow_succ',
        ← mul_div_assoc]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, div_mul_div_comm, ← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by unfold tau; positivity) (divisor_tau_mul _ _) k) (by positivity)

private theorem divisor_tau_moment (D k : ℕ) :
    (∑ d ∈ Icc 1 D, tau d ^ k / (d : ℝ)) ≤ harm D ^ (2 ^ k) := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
    let f (a : ℕ) := tau a ^ k / (a : ℝ)
    have hf (a : ℕ) : 0 ≤ f a := by unfold f tau; positivity
    have hd : (↑(Icc 1 D) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
      intro a _ b _ hab
      refine disjoint_left.mpr fun p hp hp' => ?_
      exact hab ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hp').1)
    have hs : (Icc 1 D).biUnion Nat.divisorsAntidiagonal ⊆ Icc 1 D ×ˢ Icc 1 D := by
      intro p hp
      obtain ⟨n, hn, h⟩ := mem_biUnion.mp hp
      have bound {d : ℕ} (hd : d ∈ n.divisors) : d ∈ Icc 1 D :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.mem_divisors.mp hd).1).trans (mem_Icc.mp hn).2⟩
      exact mem_product.mpr ⟨bound (Nat.fst_mem_divisors_of_mem_antidiagonal h),
        bound (Nat.snd_mem_divisors_of_mem_antidiagonal h)⟩
    calc
      _ ≤ ∑ n ∈ Icc 1 D, ∑ p ∈ n.divisorsAntidiagonal, f p.1 * f p.2 :=
        sum_le_sum fun n _ => divisor_tau_step n k
      _ = ∑ p ∈ (Icc 1 D).biUnion Nat.divisorsAntidiagonal, f p.1 * f p.2 :=
        (sum_biUnion hd).symm
      _ ≤ ∑ p ∈ Icc 1 D ×ˢ Icc 1 D, f p.1 * f p.2 :=
        sum_le_sum_of_subset_of_nonneg hs fun p _ _ => mul_nonneg (hf p.1) (hf p.2)
      _ = (∑ d ∈ Icc 1 D, f d) ^ 2 := by rw [sq, sum_mul_sum, sum_product]
      _ ≤ (harm D ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun d _ => hf d) ih 2
      _ = harm D ^ (2 ^ (k + 1)) := by rw [pow_succ 2 k, pow_mul]

theorem tau_fourth (D : ℕ) :
    (∑ d ∈ Icc 1 D, tau d ^ 4 / (d : ℝ)) ≤ harm D ^ 16 :=
  divisor_tau_moment D 4

end DigitSieve
end

noncomputable section
namespace DigitSieve

private theorem fourier_nums_one : nums 1 = {4, 6, 9} := by
  ext n
  simp only [nums, mem_filter, mem_Ico, tsub_self, pow_zero, pow_one, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hl, hu⟩, h⟩
    rw [Nat.digits_of_lt 10 n (by omega) hu] at h
    exact h n (by simp)
  · intro h
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.digits_of_lt 10 n (by omega) (by omega)]
    simpa using h

private theorem fourier_nums_step (m : ℕ) (hm : 1 ≤ m) :
    nums (m + 1) = ((nums m) ×ˢ ({4, 6, 9} : Finset ℕ)).image (fun p => p.2 + 10 * p.1) := by
  have he : 10^m = 10^(m-1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  ext n
  simp only [nums, mem_filter, mem_Ico, Nat.add_sub_cancel, pow_succ, mem_image,
    mem_product, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hl, hu⟩, h⟩
    have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
    rw [Nat.digits_def' (by decide : 1 < 10) hn, List.forall_mem_cons] at h
    exact ⟨(n / 10, n % 10), ⟨⟨⟨by omega, by omega⟩, h.2⟩, h.1⟩, Nat.mod_add_div n 10⟩
  · rintro ⟨⟨y, x⟩, ⟨⟨⟨hl, hu⟩, h⟩, hx⟩, rfl⟩
    change x = 4 ∨ x = 6 ∨ x = 9 at hx
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.digits_add 10 (by decide) x y (by omega) (.inl (by omega)), List.forall_mem_cons]
    exact ⟨hx, h⟩

private theorem fourier_append_inj (s : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 + 10 * p.1) ↑(s ×ˢ ({4, 6, 9} : Finset ℕ)) := by
  rintro ⟨y, x⟩ hp ⟨z, w⟩ hq he
  simp only [mem_coe, mem_product, mem_insert, mem_singleton] at hp hq
  change x + 10 * y = w + 10 * z at he
  apply Prod.ext <;> omega

theorem nums_card (m : ℕ) (hm : 1 ≤ m) : (nums m).card = 3^m := by
  induction m, hm using Nat.le_induction with
  | base => rw [fourier_nums_one]; decide
  | succ m hm ih =>
    rw [fourier_nums_step m hm, card_image_of_injOn (fourier_append_inj _), card_product,
      ih, pow_succ, show ({4, 6, 9} : Finset ℕ).card = 3 by decide]

private theorem fourier_digit_sum (x : ℝ) :
    ‖∑ n ∈ ({4, 6, 9} : Finset ℕ), phase ((n : ℝ) * x)‖ = 3 * digit x := by
  norm_num [digit, norm_div, ← add_assoc]
  ring

private theorem fourier_append_phase (n k : ℕ) (x : ℝ) :
    phase ((↑(k + 10 * n) : ℝ) * x) = phase (n * (10 * x)) * phase (k * x) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem fourier_wave_step (m : ℕ) (x : ℝ) :
    wave (m + 1) x = wave m (10 * x) * digit x := by
  unfold wave
  rw [prod_range_succ']
  simp [pow_succ, mul_assoc]

private theorem fourier_norm_sum (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    ‖∑ n ∈ nums m, phase ((n : ℝ) * x)‖ = 3^m * wave m x := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    rw [fourier_nums_one, fourier_digit_sum]
    simp [wave]
  | succ m hm ih =>
    rw [fourier_nums_step m hm, sum_image (fourier_append_inj _), sum_product]
    simp only [fourier_append_phase, ← mul_sum, ← sum_mul]
    rw [norm_mul, ih (10 * x), fourier_digit_sum, pow_succ, fourier_wave_step]
    ring

private theorem fourier_orthogonality (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (∑ a ∈ range d, phase ((n : ℝ) * ((a : ℝ) / d))) = if d ∣ n then (d : ℂ) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d (by omega)
  have hphase (a : ℕ) : phase ((n : ℝ) * ((a : ℝ) / d)) = (z ^ n) ^ a := by
    unfold z phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  split_ifs with hn
  · simp [(hz.pow_eq_one_iff_dvd n).mpr hn]
  · have hne := sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd n).mp hn)
    apply (mul_eq_zero.mp _).resolve_right hne
    rw [geom_sum_mul, ← pow_mul, mul_comm n d, pow_mul, hz.pow_eq_one, one_pow, sub_self]

private theorem fourier_nonzero_sum (s : Finset ℕ) (d : ℕ) (hd : 1 ≤ d) :
    (∑ a ∈ Ico 1 d, ∑ n ∈ s, phase ((n : ℝ) * ((a : ℝ) / d))) =
      ((s.filter fun n => d ∣ n).card : ℂ) * d - s.card := by
  rw [sum_Ico_eq_sub _ hd, sum_comm]
  simp_rw [fourier_orthogonality d hd]
  rw [← sum_filter]
  simp [phase]

private theorem fourier_err_norm (s : Finset ℕ) (d : ℕ) (hd : 1 ≤ d) :
    err s d = ‖∑ a ∈ Ico 1 d, ∑ n ∈ s, phase ((n : ℝ) * ((a : ℝ) / d))‖ / d := by
  rw [fourier_nonzero_sum s d hd, err, ← Real.norm_eq_abs, ← Complex.norm_real,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Complex.ofReal_natCast, ← Complex.norm_natCast d, ← norm_div, sub_div,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0))]

theorem err_bound (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    err (nums m) d ≤ (3 : ℝ)^m / d * total m d := by
  rw [fourier_err_norm _ d hd]
  refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
  simp_rw [fourier_norm_sum m hm]
  rw [← mul_sum, total]
  exact le_of_eq (by ring)

end DigitSieve
end

noncomputable section
namespace DigitSieve

private theorem gap_phase_eq (x y : ℝ) : phase x = phase y ↔ ∃ n : ℤ, x = y + n := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  refine exists_congr fun n => ?_
  rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' h]
  norm_cast

private theorem gap_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem digit_period (x : ℝ) (n : ℤ) : digit (x + n) = digit x := by
  have hp (k : ℤ) : phase (k * (x + n)) = phase (k * x) :=
    (gap_phase_eq _ _).2 ⟨k * n, by rw [mul_add, Int.cast_mul]⟩
  have h4 := hp 4
  have h6 := hp 6
  have h9 := hp 9
  norm_num at h4 h6 h9
  unfold digit
  rw [h4, h6, h9]

theorem digit_le (x : ℝ) : digit x ≤ 1 := by
  rw [digit, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num), one_mul]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [gap_phase_norm, gap_phase_norm, gap_phase_norm]
  norm_num

private theorem gap_phase_pair {x y z : ℝ} (h : 3 ≤ ‖phase x + phase y + phase z‖) :
    phase x = phase y := by
  have hL := h.trans (norm_add_le _ _)
  rw [gap_phase_norm] at hL
  have hSq := parallelogram_law_with_norm ℂ (phase x) (phase y)
  rw [gap_phase_norm, gap_phase_norm] at hSq
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [sq_nonneg (‖phase x + phase y‖ - 2), sq_pos_of_pos hpos]

private theorem gap_digit_lt {x : ℝ} (hx : x ∈ Set.Icc (1/100 : ℝ) (99/100)) : digit x < 1 := by
  by_contra! h
  rw [digit, norm_div, Complex.norm_ofNat, le_div_iff₀ (by norm_num), one_mul] at h
  obtain ⟨a, ha⟩ := (gap_phase_eq _ _).1 (gap_phase_pair h)
  rw [add_right_comm] at h
  obtain ⟨b, hb⟩ := (gap_phase_eq _ _).1 (gap_phase_pair h)
  have he : x = ((2 * a - b : ℤ) : ℝ) := by push_cast; linarith
  have hi : 0 < ((2 * a - b : ℤ) : ℝ) ∧ ((2 * a - b : ℤ) : ℝ) < 1 := by
    rw [← he]
    constructor <;> linarith [hx.1, hx.2]
  norm_cast at hi
  omega

theorem digit_gap : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : ℝ, (∀ n : ℤ, 1/100 ≤ |x - n|) → digit x ≤ r := by
  have hc : Continuous digit := by unfold digit phase; fun_prop
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (1 : ℝ)/100 ≤ 99/100 by norm_num)) hc.continuousOn
  refine ⟨max (1/2) (digit u), (show (0 : ℝ) < 1/2 by norm_num).trans_le (le_max_left _ _),
    max_lt (by norm_num) (gap_digit_lt hu), ?_⟩
  intro x hx
  have h₀ := hx ⌊x⌋
  have h₁ := hx (⌊x⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))] at h₀
  rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one x))] at h₁
  have hmem : Int.fract x ∈ Set.Icc (1/100 : ℝ) (99/100) := ⟨h₀, by unfold Int.fract; linarith⟩
  rw [← Int.fract_add_floor x, digit_period]
  exact (hm hmem).trans (le_max_right _ _)

end DigitSieve
end

noncomputable section
namespace DigitSieve

private def packRound (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

private lemma packRound_bounds (x : ℝ) :
    -(1 / 2) ≤ x - packRound x ∧ x - packRound x < 1 / 2 := by
  unfold packRound
  constructor
  · linarith only [Int.floor_le (x + 1 / 2)]
  · linarith only [Int.lt_floor_add_one (x + 1 / 2)]

private abbrev PackInc := ↥(Icc (-5 : ℤ) 5)

private def packZero : PackInc := ⟨0, by simp⟩

private def packStep (x : ℝ) : PackInc := by
  let z := 10 * (x - (packRound x : ℝ))
  refine ⟨packRound z, mem_Icc.mpr ?_⟩
  obtain ⟨hx, hx'⟩ := packRound_bounds x
  obtain ⟨hz, hz'⟩ := packRound_bounds z
  have hzdef : z = 10 * (x - (packRound x : ℝ)) := rfl
  have hlo : (-6 : ℝ) < packRound z := by linarith only [hx, hz', hzdef]
  have hhi : (packRound z : ℝ) < 6 := by linarith only [hx', hz, hzdef]
  have : (-6 : ℤ) < packRound z := by exact_mod_cast hlo
  have : packRound z < (6 : ℤ) := by exact_mod_cast hhi
  omega

private lemma packRound_ten (x : ℝ) :
    packRound (10 * x) = 10 * packRound x + (packStep x).val := by
  change ⌊10 * x + 1 / 2⌋ = 10 * packRound x + ⌊10 * (x - (packRound x : ℝ)) + 1 / 2⌋
  rw [← Int.floor_intCast_add]
  push_cast
  congr 1
  ring

private lemma packStep_gap {r : ℝ}
    (hgap : ∀ x : ℝ, (∀ n : ℤ, 1 / 100 ≤ |x - n|) → digit x ≤ r)
    (hp : ∀ (x : ℝ) (n : ℤ), digit (x + n) = digit x)
    (x : ℝ) (hx : packStep x ≠ packZero) : digit x ≤ r := by
  rw [← sub_add_cancel x (packRound x : ℝ), hp]
  apply hgap
  intro n
  by_contra! hn
  obtain ⟨ha, hb⟩ := abs_lt.mp hn
  obtain ⟨hc, hd⟩ := packRound_bounds x
  have hn₁ : (-1 : ℝ) < n := by linarith
  have hn₂ : (n : ℝ) < 1 := by linarith
  have : (-1 : ℤ) < n := by exact_mod_cast hn₁
  have : n < (1 : ℤ) := by exact_mod_cast hn₂
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at ha hb
  apply hx
  apply Subtype.ext
  change ⌊10 * (x - (packRound x : ℝ)) + 1 / 2⌋ = (0 : ℤ)
  rw [Int.floor_eq_iff, Int.cast_zero]
  constructor <;> linarith

private abbrev PackWord (m : ℕ) := ℤ × (Fin m → PackInc)

private def packCode (m : ℕ) (x : ℝ) : PackWord m :=
  (packRound x, fun j => packStep (10 ^ (j : ℕ) * x))

private lemma packCode_round {m : ℕ} {x y : ℝ} (h : packCode m x = packCode m y) :
    packRound (10 ^ m * x) = packRound (10 ^ m * y) := by
  suffices ∀ j ≤ m, packRound (10 ^ j * x) = packRound (10 ^ j * y) from this m le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simpa [packCode] using congrArg Prod.fst h
  | succ j ih =>
    intro hj
    have e : packStep (10 ^ j * x) = packStep (10 ^ j * y) :=
      congrFun (congrArg Prod.snd h) ⟨j, hj⟩
    rw [pow_succ', mul_assoc, mul_assoc, packRound_ten, packRound_ten, e,
      ih (Nat.le_of_succ_le hj)]

private lemma packCode_cross (k a q b d : ℕ)
    (hq : 0 < q) (hd : 0 < d) (hq' : q ≤ 10 ^ (k + 1)) (hd' : d ≤ 10 ^ (k + 1))
    (he : packCode (2 * (k + 1) + 1) ((a : ℝ) / q) =
      packCode (2 * (k + 1) + 1) ((b : ℝ) / d)) : a * d = b * q := by
  let m := 2 * (k + 1) + 1
  have hden : (q : ℝ) * d ≤ 10 ^ m := by
    calc
      (q : ℝ) * d ≤ 10 ^ (k + 1) * 10 ^ (k + 1) := by
        exact_mod_cast Nat.mul_le_mul hq' hd'
      _ = 10 ^ (2 * (k + 1)) := by rw [two_mul, ← pow_add]
      _ ≤ 10 ^ m := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hc := packCode_round he
  have ha := packRound_bounds (10 ^ m * ((a : ℝ) / q))
  have hb := packRound_bounds (10 ^ m * ((b : ℝ) / d))
  rw [hc] at ha
  have hsmall : 10 ^ m * |(a : ℝ) / q - (b : ℝ) / d| < 1 := by
    rw [← abs_of_pos (show (0 : ℝ) < 10 ^ m by positivity), ← abs_mul, abs_lt]
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  have hsmall' := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hden (abs_nonneg _)) hsmall
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hid : ((q : ℝ) * d) * ((a : ℝ) / q - (b : ℝ) / d) = a * (d : ℝ) - b * (q : ℝ) := by
    field_simp
  rw [← abs_of_pos (mul_pos hqR hdR), ← abs_mul, hid] at hsmall'
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hsmall'
  have h₃ : a * d < b * q + 1 := by
    exact_mod_cast (show (a : ℝ) * d < b * (q : ℝ) + 1 by linarith)
  have h₄ : b * q < a * d + 1 := by
    exact_mod_cast (show (b : ℝ) * q < a * (d : ℝ) + 1 by linarith)
  omega

private lemma packCode_inj (k : ℕ) :
    Set.InjOn (fun p : (Σ _ : ℕ, ℕ) => packCode (2 * (k + 1) + 1) ((p.2 : ℝ) / p.1))
      ↑((band k).sigma points) := by
  rintro ⟨q, a⟩ hp ⟨d, b⟩ hp' he
  obtain ⟨hq, ha⟩ := mem_sigma.mp hp
  obtain ⟨hd, hb⟩ := mem_sigma.mp hp'
  have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).2
  have hd' := (mem_Ioc.mp (mem_filter.mp hd).1).2
  obtain ⟨ha', hac⟩ := mem_filter.mp ha
  obtain ⟨hb', hbc⟩ := mem_filter.mp hb
  have hq0 : 0 < q := Nat.zero_lt_of_lt (mem_Ico.mp ha').2
  have hd0 : 0 < d := Nat.zero_lt_of_lt (mem_Ico.mp hb').2
  have h := packCode_cross k a q b d hq0 hd0 hq' hd' he
  have hqd : q = d := Nat.dvd_antisymm
    (hac.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left q b))
    (hbc.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left d a))
  subst d
  exact congrArg (Sigma.mk q) (Nat.mul_right_cancel hq0 h)

private lemma packStart {a q : ℕ} (ha : a ∈ points q) :
    packRound ((a : ℝ) / q) ∈ Icc (0 : ℤ) 1 := by
  have haq : a < q := (mem_Ico.mp (mem_filter.mp ha).1).2
  have hu : (a : ℝ) / q < 1 := (div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt haq)).mpr
    (by exact_mod_cast haq)
  have hl : 0 ≤ (a : ℝ) / q := by positivity
  obtain ⟨h₁, h₂⟩ := packRound_bounds ((a : ℝ) / q)
  have h₃ : (-1 : ℝ) < packRound ((a : ℝ) / q) := by linarith
  have h₄ : (packRound ((a : ℝ) / q) : ℝ) < 2 := by linarith
  have : (-1 : ℤ) < packRound ((a : ℝ) / q) := by exact_mod_cast h₃
  have : packRound ((a : ℝ) / q) < (2 : ℤ) := by exact_mod_cast h₄
  rw [mem_Icc]
  omega

private lemma packCode_nat (m n : ℕ) : packCode m n = ((n : ℤ), fun _ => packZero) := by
  have hnat (b : ℕ) : packRound b = b := by
    unfold packRound
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  apply Prod.ext
  · exact hnat n
  · funext i
    change packStep (10 ^ (i : ℕ) * (n : ℝ)) = packZero
    rw [← show ((10 ^ (i : ℕ) * n : ℕ) : ℝ) = 10 ^ (i : ℕ) * (n : ℝ) by push_cast; rfl]
    generalize 10 ^ (i : ℕ) * n = b
    apply Subtype.ext
    change packRound (10 * ((b : ℝ) - (packRound b : ℝ))) = 0
    rw [hnat, Int.cast_natCast, sub_self, mul_zero]
    simpa using hnat 0

private def packCost (s : ℝ) (i : PackInc) : ℝ := s + if i = packZero then 1 - s else 0

private lemma packCost_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (i : PackInc) :
    0 ≤ packCost s i := by
  unfold packCost
  apply add_nonneg hs
  split
  · exact sub_nonneg.mpr hs'
  · exact le_rfl

private def packWeight {m : ℕ} (s : ℝ) (w : PackWord m) : ℝ := ∏ i, packCost s (w.2 i)

private lemma packWave_le {r : ℝ}
    (hgap : ∀ x : ℝ, (∀ n : ℤ, 1 / 100 ≤ |x - n|) → digit x ≤ r)
    (hle : ∀ x : ℝ, digit x ≤ 1) (hp : ∀ (x : ℝ) (n : ℤ), digit (x + n) = digit x)
    (m L : ℕ) (x : ℝ) : wave m x ^ L ≤ packWeight (r ^ L) (packCode m x) := by
  unfold wave packWeight
  rw [← Fin.prod_univ_eq_prod_range (fun j => digit (10 ^ j * x)) m, ← prod_pow]
  apply prod_le_prod
  · exact fun _ _ => pow_nonneg (norm_nonneg _) _
  intro i _
  let z := 10 ^ (i : ℕ) * x
  change digit z ^ L ≤ packCost (r ^ L) (packStep z)
  by_cases hi : packStep z = packZero
  · rw [packCost, if_pos hi, add_sub_cancel]
    exact pow_le_one₀ (norm_nonneg _) (hle z)
  · rw [packCost, if_neg hi, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (packStep_gap hgap hp z hi) _

private lemma packSum (s : ℝ) (m : ℕ) :
    (∑ w ∈ (Icc (0 : ℤ) 1) ×ˢ (@univ (Fin m → PackInc) _), packWeight s w) =
      2 * (1 + 10 * s) ^ m := by
  have hcost : ∑ i, packCost s i = 1 + 10 * s := by
    unfold packCost
    rw [sum_add_distrib, Fintype.sum_ite_eq' packZero (fun _ => 1 - s), sum_const,
      card_univ, Fintype.card_coe, Int.card_Icc, show ((5 : ℤ) + 1 - -5).toNat = 11 by decide]
    norm_num
    ring
  have hword : (∑ w : Fin m → PackInc, ∏ i, packCost s (w i)) = (1 + 10 * s) ^ m := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => PackInc) (fun _ i => packCost s i)]
    simp only [hcost, prod_const, card_univ, Fintype.card_fin]
  rw [sum_product]
  simp only [packWeight, hword, sum_const, Int.card_Icc, nsmul_eq_mul,
    show ((1 : ℤ) + 1 - 0).toNat = 2 by decide]
  norm_num

theorem packing {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hgap : ∀ x : ℝ, (∀ n : ℤ, 1 / 100 ≤ |x - n|) → digit x ≤ r)
    (hle : ∀ x : ℝ, digit x ≤ 1) (hp : ∀ (x : ℝ) (n : ℤ), digit (x + n) = digit x)
    (k L : ℕ) (hL : 10 * r ^ L ≤ 1 / 2) :
    (∑ q ∈ band k, ∑ a ∈ points q, wave (2 * (k + 1) + 1) ((a : ℝ) / q) ^ L) ≤
      3 * ((9 : ℝ) / 4) ^ (k + 1) := by
  classical
  let m := 2 * (k + 1) + 1
  let code (p : Σ _ : ℕ, ℕ) := packCode m ((p.2 : ℝ) / p.1)
  let codes := (Icc (0 : ℤ) 1) ×ˢ (@univ (Fin m → PackInc) _)
  have hsub : ((band k).sigma points).image code ⊆ codes := by
    intro w hw
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨packStart (mem_sigma.mp hp').2, mem_univ _⟩
  rw [sum_sigma' (band k) points]
  calc
    _ ≤ ∑ p ∈ (band k).sigma points, packWeight (r ^ L) (code p) :=
      sum_le_sum fun p _ => packWave_le hgap hle hp m L _
    _ = ∑ w ∈ ((band k).sigma points).image code, packWeight (r ^ L) w :=
      (sum_image (packCode_inj k)).symm
    _ ≤ ∑ w ∈ codes, packWeight (r ^ L) w :=
      sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
        prod_nonneg fun _ _ => packCost_nonneg (pow_nonneg hr.le L) (pow_le_one₀ hr.le hr1.le) _
    _ = 2 * (1 + 10 * r ^ L) ^ m := packSum _ _
    _ ≤ 2 * ((3 : ℝ) / 2) ^ m := by
      gcongr
      linarith
    _ = _ := by
      dsimp [m]
      rw [pow_succ, pow_mul, show ((3 : ℝ) / 2) ^ 2 = 9 / 4 by norm_num]
      ring

theorem one_block {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hgap : ∀ x : ℝ, (∀ n : ℤ, 1 / 100 ≤ |x - n|) → digit x ≤ r)
    (hle : ∀ x : ℝ, digit x ≤ 1) (hp : ∀ (x : ℝ) (n : ℤ), digit (x + n) = digit x)
    (k q a : ℕ) (hq : q ∈ band k) (ha : a ∈ points q) :
    wave (2 * (k + 1) + 1) ((a : ℝ) / q) ≤ r := by
  let m := 2 * (k + 1) + 1
  let x := (a : ℝ) / q
  have hnz : ∃ i : Fin m, (packCode m x).2 i ≠ packZero := by
    by_contra! hzero
    let n := (packRound x).toNat
    have hn : (n : ℤ) = packRound x := Int.toNat_of_nonneg (mem_Icc.mp (packStart ha)).1
    have he : packCode m x = packCode m ((n : ℝ) / 1) := by
      rw [div_one, packCode_nat, hn]
      exact Prod.ext rfl (funext hzero)
    obtain ⟨ha0, haq⟩ := mem_Ico.mp (mem_filter.mp ha).1
    have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).2
    have hc := packCode_cross k a q n 1 (Nat.zero_lt_of_lt haq) (by decide) hq'
      (Nat.succ_le_of_lt (by positivity)) (by simpa only [Nat.cast_one] using he)
    rw [mul_one] at hc
    exact (Nat.not_dvd_of_pos_of_lt ha0 haq) ⟨n, by rw [hc, mul_comm]⟩
  obtain ⟨i, hi⟩ := hnz
  have hw := packWave_le hgap hle hp m 1 x
  rw [pow_one, pow_one] at hw
  refine hw.trans ?_
  unfold packWeight
  calc
    _ ≤ ∏ j ∈ ({i} : Finset (Fin m)), packCost r ((packCode m x).2 j) := by
      apply prod_le_prod_of_subset_of_le_one (subset_univ _)
      · exact fun _ _ => packCost_nonneg hr.le hr1.le _
      intro j _ _
      unfold packCost
      split <;> linarith
    _ = r := by rw [prod_singleton, packCost, if_neg hi, add_zero]

end DigitSieve
end

noncomputable section
namespace DigitSieve

private theorem shift_coprime {k q : ℕ} (hq : q ∈ band k) (j : ℕ) : q.Coprime (10 ^ j) := by
  exact (Nat.Coprime.of_dvd_right (show 10 ∣ 30 by decide) (mem_filter.mp hq).2).pow_right j

private theorem shift_mem {j q a : ℕ} (hc : q.Coprime (10 ^ j)) (ha : a ∈ points q) :
    10 ^ j * a % q ∈ points q := by
  obtain ⟨har, hac⟩ := mem_filter.mp ha
  obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp har
  have hq : 1 < q := ha₁.trans_lt ha₂
  have hr : Nat.Coprime (10 ^ j * a % q) q := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact (hc.symm.mul_left hac).symm
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_,
    Nat.mod_lt _ (zero_lt_one.trans hq)⟩, hr⟩
  intro hz
  rw [hz, Nat.coprime_zero_left] at hr
  exact hq.ne' hr

private theorem shift_value (j t : ℕ) {q a : ℕ} (ha : a ∈ points q) :
    wave t ((10 : ℝ) ^ j * ((a : ℝ) / q)) = wave t (((10 ^ j * a % q : ℕ) : ℝ) / q) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (Nat.zero_le a |>.trans_lt (mem_Ico.mp (mem_filter.mp ha).1).2))
  have hd : ((10 ^ j * a % q : ℕ) : ℝ) + q * ((10 ^ j * a / q : ℕ) : ℝ) = 10 ^ j * (a : ℝ) := by
    exact_mod_cast Nat.mod_add_div (10 ^ j * a) q
  rw [← mul_div_assoc, ← hd, add_div, mul_div_cancel_left₀ _ hq]
  unfold wave
  refine prod_congr rfl fun i _ => ?_
  have hi (n : ℕ) : (10 : ℝ) ^ i * n = ((10 ^ i * (n : ℤ) : ℤ) : ℝ) := by simp
  rw [mul_add, hi, digit_period]

theorem shifted_sum (k j t L : ℕ) :
    (∑ q ∈ band k, ∑ a ∈ points q, wave t ((10 : ℝ) ^ j * ((a : ℝ) / q)) ^ L) =
      ∑ q ∈ band k, ∑ a ∈ points q, wave t ((a : ℝ) / q) ^ L := by
  refine sum_congr rfl fun q hq => ?_
  let f (a : ℕ) := 10 ^ j * a % q
  have hc := shift_coprime hq j
  have hm : ∀ a ∈ points q, f a ∈ points q := fun _ ha => shift_mem hc ha
  have hi : Set.InjOn f ↑(points q) := by
    intro a ha b hb he
    have hab : a ≡ b [MOD q] := Nat.ModEq.cancel_left_of_coprime hc he
    exact hab.eq_of_lt_of_lt (mem_Ico.mp (mem_filter.mp ha).1).2 (mem_Ico.mp (mem_filter.mp hb).1).2
  refine sum_nbij f hm hi (surjOn_of_injOn_of_card_le f (fun _ => hm _) hi le_rfl) ?_
  intro a ha
  exact congrArg (fun y : ℝ => y ^ L) (shift_value j t ha)

theorem shifted_le (k j t q a : ℕ) (hq : q ∈ band k) (ha : a ∈ points q) (r : ℝ)
    (h : ∀ b ∈ points q, wave t ((b : ℝ) / q) ≤ r) :
    wave t ((10 : ℝ) ^ j * ((a : ℝ) / q)) ≤ r := by
  rw [shift_value j t ha]
  exact h _ (shift_mem (shift_coprime hq j) ha)

end DigitSieve
end

noncomputable section
namespace DigitSieve

private theorem denom_wave_nonneg (m : ℕ) (x : ℝ) : 0 ≤ wave m x :=
  prod_nonneg fun _ _ => norm_nonneg _

private theorem denom_spec_nonneg (m q : ℕ) : 0 ≤ spec m q :=
  sum_nonneg fun _ _ => denom_wave_nonneg _ _

private def denomPairs (d : ℕ) : Finset (ℕ × ℕ) :=
  d.divisorsAntidiagonal.filter fun p => 1 < p.1

private theorem denom_reduce (m d : ℕ) :
    total m d ≤ ∑ p ∈ denomPairs d, spec m p.1 := by
  let r (a : ℕ) : (Σ _ : ℕ × ℕ, ℕ) := ⟨(d / a.gcd d, a.gcd d), a / a.gcd d⟩
  have hr : (Ico 1 d).image r ⊆ (denomPairs d).sigma (fun p => points p.1) := by
    refine image_subset_iff.mpr fun a ha => ?_
    obtain ⟨ha, had⟩ := mem_Ico.mp ha
    have hg := Nat.gcd_pos_of_pos_left d ha
    have hb : 1 ≤ a / a.gcd d := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a d)) hg
    have hlt : a / a.gcd d < d / a.gcd d := by
      apply Nat.lt_of_mul_lt_mul_right (a := a.gcd d)
      rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left a d), Nat.div_mul_cancel (Nat.gcd_dvd_right a d)]
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.div_mul_cancel (Nat.gcd_dvd_right a d), ((show 0 < a from ha).trans had).ne'⟩,
      hb.trans_lt hlt⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hb, hlt⟩, Nat.coprime_div_gcd_div_gcd hg⟩⟩
  have hi : Set.InjOn r ↑(Ico 1 d) := by
    intro a _ b _ h
    have he := congrArg (fun p : (Σ _ : ℕ × ℕ, ℕ) => p.2 * p.1.2) h
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left a d)).symm.trans
      (he.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left b d)))
  unfold total spec
  rw [sum_sigma']
  calc
    _ = ∑ p ∈ (Ico 1 d).image r, wave m ((p.2 : ℝ) / p.1.1) := by
      rw [sum_image hi]
      refine sum_congr rfl fun a ha => congrArg (wave m) ?_
      have hg := Nat.gcd_pos_of_pos_left d (mem_Ico.mp ha).1
      dsimp only [r]
      symm
      rw [← mul_div_mul_right _ _ (show (a.gcd d : ℝ) ≠ 0 by positivity),
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a d),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a d)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => denom_wave_nonneg _ _

private theorem denom_term (m d : ℕ) :
    tau d ^ 2 * (total m d / d) ≤
      ∑ p ∈ denomPairs d, (tau p.1 ^ 2 * spec m p.1 / p.1) * (tau p.2 ^ 2 / p.2) := by
  calc
    _ ≤ tau d ^ 2 * ((∑ p ∈ denomPairs d, spec m p.1) / d) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (denom_reduce m d)
        (Nat.cast_nonneg d)) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_div, mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp).1).1, Nat.cast_mul]
      calc
        _ ≤ (tau p.1 * tau p.2) ^ 2 * (spec m p.1 / ((p.1 : ℝ) * p.2)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by unfold tau; positivity) (divisor_tau_mul _ _) 2)
            (div_nonneg (denom_spec_nonneg _ _) (by positivity))
        _ = _ := by rw [mul_pow, div_mul_div_comm, ← mul_div_assoc]; ring

private theorem denom_rectangle (m D : ℕ) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 30), tau d ^ 2 * (total m d / d)) ≤
      (∑ q ∈ (Ioc 1 D).filter (fun q => q.Coprime 30), tau q ^ 2 * spec m q / q) *
        ∑ e ∈ Icc 1 D, tau e ^ 2 / e := by
  let s := (Icc 1 D).filter (fun d => d.Coprime 30)
  let t := (Ioc 1 D).filter (fun q => q.Coprime 30)
  let F (p : ℕ × ℕ) := (tau p.1 ^ 2 * spec m p.1 / p.1) * (tau p.2 ^ 2 / p.2)
  have hd : (↑s : Set ℕ).PairwiseDisjoint denomPairs := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact hab ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp').1).1)
  have hs : s.biUnion denomPairs ⊆ t ×ˢ Icc 1 D := by
    intro p hp
    obtain ⟨n, hn, h⟩ := mem_biUnion.mp hp
    obtain ⟨hn, hc⟩ := mem_filter.mp hn
    obtain ⟨hn, hD⟩ := mem_Icc.mp hn
    obtain ⟨hp, hq⟩ := mem_filter.mp h
    have h₁ := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).1
    have h₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq, (Nat.le_of_dvd hn h₁).trans hD⟩,
      Nat.Coprime.of_dvd_left h₁ hc⟩, mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₂,
        (Nat.le_of_dvd hn (Nat.mem_divisors.mp h₂).1).trans hD⟩⟩
  calc
    _ ≤ ∑ d ∈ s, ∑ p ∈ denomPairs d, F p := sum_le_sum fun d _ => denom_term m d
    _ = ∑ p ∈ s.biUnion denomPairs, F p := (sum_biUnion hd).symm
    _ ≤ ∑ p ∈ t ×ˢ Icc 1 D, F p := by
      refine sum_le_sum_of_subset_of_nonneg hs fun p _ _ => ?_
      have := denom_spec_nonneg m p.1
      unfold F
      positivity
    _ = _ := by rw [sum_product, sum_mul_sum]

private theorem denom_cauchy {D : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 D) (g : ℕ → ℝ) :
    (∑ q ∈ s, tau q ^ 2 * g q / q) ^ 2 ≤ harm D ^ 16 * ∑ q ∈ s, g q ^ 2 / q := by
  have hc := sum_mul_sq_le_sq_mul_sq s (fun q => tau q ^ 2 / Real.sqrt q)
    (fun q => g q / Real.sqrt q)
  simp only [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, show 2 * 2 = 4 by rfl] at hc
  apply hc.trans
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (tau_fourth D))
    (sum_nonneg fun q _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg q))
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

theorem denom (m D : ℕ) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 30), tau d ^ 2 * (total m d / d)) ^ 2 ≤
      harm D ^ 33 * ∑ q ∈ (Ioc 1 D).filter (fun q => q.Coprime 30), spec m q ^ 2 / (q : ℝ) := by
  let t := (Ioc 1 D).filter (fun q => q.Coprime 30)
  have ht : t ⊆ Icc 1 D := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨h₁.le, h₂⟩
  have hg := denom_cauchy ht (spec m)
  have hf : (∑ e ∈ Icc 1 D, tau e ^ 2 / e) ^ 2 ≤ harm D ^ 16 * harm D := by
    simpa only [mul_one, one_pow, harm] using
      denom_cauchy (D := D) (s := Icc 1 D) (fun _ h => h) (fun _ => 1)
  refine (pow_le_pow_left₀ ?_ (denom_rectangle m D) 2).trans ?_
  · refine sum_nonneg fun d _ => mul_nonneg (sq_nonneg _) (div_nonneg ?_ (Nat.cast_nonneg d))
    exact sum_nonneg fun _ _ => denom_wave_nonneg _ _
  · rw [mul_pow]
    refine (mul_le_mul hg hf (sq_nonneg _) ((sq_nonneg _).trans hg)).trans ?_
    unfold t
    exact le_of_eq (by ring)

end DigitSieve
end


noncomputable section
namespace DigitSieve

private theorem wpos (m : ℕ) (x : ℝ) : 0 ≤ wave m x :=
  prod_nonneg fun _ _ => norm_nonneg _

private theorem wsplit (a b : ℕ) (x : ℝ) :
    wave (a+b) x = wave a x * wave b (10^a*x) := by
  unfold wave
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_add, mul_comm ((10:ℝ)^a), mul_assoc]

private theorem wblocks (t M : ℕ) (x : ℝ) :
    wave (t*M) x = ∏ i ∈ range M, wave t (10^(t*i)*x) := by
  induction M with
  | zero => simp [wave]
  | succ m ih => rw [Nat.mul_succ, wsplit, ih, prod_range_succ]

private theorem wave_est (m t L N : ℕ) (x r : ℝ) (hL : 0 < L)
    (hlen : t*(L+N) ≤ m) (hb : ∀ j : ℕ, wave t (10^j*x) ≤ r) :
    wave m x ≤ (∑ i ∈ range L, wave t (10^(t*i)*x) ^ L) * r ^ N := by
  let f (i : ℕ) := wave t (10^(t*i)*x)
  have hf (i : ℕ) : 0 ≤ f i := wpos _ _
  have hr := (hf 0).trans (hb (t*0))
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range L) f (nonempty_range_iff.mpr hL.ne')
  have hfirst : (∏ j ∈ range L, f j) ≤ ∑ j ∈ range L, f j ^ L := by
    refine le_trans ?_ (single_le_sum (f := fun j => f j ^ L)
      (fun j _ => pow_nonneg (hf j) _) hi)
    simpa using prod_le_prod (s := range L) (fun j _ => hf j) (fun j hj => hmax j hj)
  have hsecond : (∏ j ∈ range N, f (L+j)) ≤ r^N := by
    simpa using prod_le_prod (s := range N) (fun j _ => hf (L+j)) (fun j _ => hb (t*(L+j)))
  calc
    wave m x ≤ wave (t*(L+N)) x := by
      conv_lhs => rw [← Nat.add_sub_of_le hlen, wsplit]
      exact mul_le_of_le_one_right (wpos ..)
        (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => digit_le _))
    _ ≤ _ := by
      rw [wblocks, prod_range_add]
      exact mul_le_mul hfirst hsecond (prod_nonneg (fun j _ => hf _))
        (sum_nonneg fun j _ => pow_nonneg (hf j) _)

private theorem spec_nonneg (m q : ℕ) : 0 ≤ spec m q :=
  sum_nonneg fun _ _ => wpos _ _

private theorem band_est (m t k L N : ℕ) (r : ℝ) (hr : 0 < r) (hL : 0 < L)
    (hlen : t*(L+N) ≤ m)
    (hb : ∀ q ∈ band k, ∀ a ∈ points q, wave t ((a:ℝ)/q) ≤ r)
    (hp : (∑ q ∈ band k, ∑ a ∈ points q, wave t ((a:ℝ)/q) ^ L) ≤
      10 * ((9:ℝ)/4)^(k+1)) :
    (∑ q ∈ band k, spec m q ^ 2 / (q:ℝ)) ≤
      (30*(L:ℝ))^2 * ((3:ℝ)/5)^k * (r^N)^2 := by
  have hsum : (∑ q ∈ band k, spec m q) ≤
      L * (10 * ((9:ℝ)/4)^(k+1)) * r ^ N := by
    calc
      _ ≤ ∑ q ∈ band k, ∑ a ∈ points q, (∑ i ∈ range L,
          wave t (10^(t*i) * ((a:ℝ)/q)) ^ L) * r^N := by
        refine sum_le_sum fun q hq => sum_le_sum fun a ha => ?_
        exact wave_est m t L N _ r hL hlen fun j => shifted_le k j t q a hq ha r (hb q hq)
      _ = (∑ i ∈ range L, ∑ q ∈ band k, ∑ a ∈ points q,
          wave t (10^(t*i) * ((a:ℝ)/q)) ^ L) * r^N := by
        simp only [← sum_mul]
        congr 1
        rw [sum_comm (s := range L)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ _ := by
        simp only [shifted_sum, sum_const, card_range, nsmul_eq_mul]
        gcongr
  have hsq : (∑ q ∈ band k, spec m q ^ 2) ≤ (∑ q ∈ band k, spec m q)^2 := by
    rw [sq (∑ q ∈ band k, spec m q), sum_mul]
    apply sum_le_sum
    intro q hq
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => spec_nonneg m i) hq)
      (spec_nonneg _ _)
  calc
    _ ≤ (∑ q ∈ band k, spec m q ^ 2) / (10:ℝ)^k := by
      rw [sum_div]
      refine sum_le_sum fun q hq => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hq).1).1.le
    _ ≤ (L * (10 * ((9:ℝ)/4)^(k+1)) * r ^ N)^2 / (10:ℝ)^k := by
      exact div_le_div_of_nonneg_right (hsq.trans (pow_le_pow_left₀
        (sum_nonneg fun q _ => spec_nonneg m q) hsum 2)) (by positivity)
    _ = ((45/2:ℝ)*L)^2 * (((9/4:ℝ)^2)/10)^k * (r^N)^2 := by
      rw [pow_succ (9/4:ℝ) k, div_pow ((9/4:ℝ)^2) 10 k, ← pow_mul (9/4:ℝ) 2 k,
        mul_comm 2 k, pow_mul (9/4:ℝ) k 2]
      ring
    _ ≤ (30*(L:ℝ))^2 * ((3:ℝ)/5)^k * (r^N)^2 := by
      gcongr (?_ * (L:ℝ))^2 * ?_^k * (r^N)^2 <;> norm_num

end DigitSieve
end


noncomputable section
namespace DigitSieve

private theorem decay_shift (r : ℝ) (hr : 0 < r) (hr' : r < 1) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n:ℝ) + a)^36 * r^n ≤ C := by
  obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 36 hr.le hr').bddAbove_range
  refine ⟨(max B 1) / r^a, by positivity, fun n => ?_⟩
  rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add, ← Nat.cast_add]
  exact le_trans (hB (Set.mem_range_self (n+a))) (le_max_left _ _)

private theorem decade_sum (f : ℕ → ℝ) (K : ℕ) :
    (∑ q ∈ (Ioc 1 (10^K)).filter (fun q => q.Coprime 30), f q) =
      ∑ k ∈ range K, ∑ q ∈ band k, f q := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih]
    unfold band
    simp only [sum_filter]
    exact (sum_Ioc_consecutive _ (Nat.one_le_pow K 10 (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ K))).symm

private theorem all_bands (L : ℕ) (hL : 0 < L) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hs : ∀ k : ℕ, ∀ q ∈ band k, ∀ a ∈ points q,
      wave (2*(k+1)+1) ((a:ℝ)/q) ≤ r)
    (hp : ∀ k : ℕ, (∑ q ∈ band k, ∑ a ∈ points q,
      wave (2*(k+1)+1) ((a:ℝ)/q) ^ L) ≤ 10 * ((9:ℝ)/4)^(k+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 6*L ≤ m →
      (m:ℝ)^36 * (∑ q ∈ (Ioc 1 (10^(2*(m/(6*L))))).filter (fun q => q.Coprime 30),
        spec m q ^ 2 / (q:ℝ)) ≤ m * C := by
  obtain ⟨X, hx, hX⟩ := decay_shift (3/5) (by norm_num) (by norm_num) 1
  obtain ⟨Y, hy, hY⟩ := decay_shift (r^2) (by positivity) (pow_lt_one₀ hr.le hr1 (by decide)) (L+1)
  let C := (30*(L:ℝ))^2 * 3^36 * X * Y
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, fun m hm => ?_⟩
  let K := 2*(m/(6*L))
  have hK : K * (3*L) ≤ m := by
    calc
      _ = (6*L)*(m/(6*L)) := by unfold K; ring
      _ ≤ m := Nat.mul_div_le _ _
  have hKm : K ≤ m := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hK
  rw [decade_sum, mul_sum]
  calc
    _ ≤ ∑ _k ∈ range K, C := by
      apply sum_le_sum
      intro k hk
      have hk' : k+1 ≤ K := mem_range.mp hk
      let t := 2*(k+1)+1
      have ht : 0 < t := by unfold t; omega
      have htl : t*L ≤ m := by
        calc
          _ ≤ (3*K)*L := Nat.mul_le_mul_right _ (by unfold t; omega)
          _ = K*(3*L) := by ring
          _ ≤ m := hK
      let N := m/t-L
      have hN : L + N = m/t := Nat.add_sub_of_le ((Nat.le_div_iff_mul_le ht).mpr
        (by rw [mul_comm]; exact htl))
      have hm' : (m:ℝ) ≤ 3 * ((k:ℝ) + (1:ℕ)) * ((N:ℝ) + (↑(L+1 : ℕ) : ℝ)) := by
        have h : m ≤ 3 * (k+1) * (N+(L+1)) := by
          have hn : N+(L+1) = m/t+1 := by omega
          rw [hn]
          exact (Nat.lt_mul_div_succ m ht).le.trans
            (Nat.mul_le_mul_right _ (by unfold t; omega))
        exact_mod_cast h
      have hb := band_est m t k L N r hr hL (by rw [hN]; exact Nat.mul_div_le _ _) (hs k) (hp k)
      calc
        _ ≤ (3 * ((k:ℝ) + (1:ℕ)) * ((N:ℝ) + (↑(L+1 : ℕ) : ℝ)))^36 *
            ((30*(L:ℝ))^2 * ((3:ℝ)/5)^k * (r^N)^2) := by
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm' _) hb
            (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (30*(L:ℝ))^2 * 3^36 * (((k:ℝ) + (1:ℕ))^36 * (3/5:ℝ)^k) *
            (((N:ℝ) + (↑(L+1 : ℕ) : ℝ))^36 * (r^2)^N) := by
          rw [← pow_mul r N, mul_comm N 2, pow_mul r 2, mul_pow, mul_pow]
          simp only [mul_assoc, mul_comm, mul_left_comm]
        _ ≤ C := by
          unfold C
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hX k) (by positivity)) (hY N)
            (by positivity) (by positivity)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKm) hc.le

end DigitSieve
end


noncomputable section
namespace DigitSieve

def remainder (m D : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 30), tau d ^ 2 * (total m d / d)

private theorem polynomial_bound (m H S T C : ℝ) (hm : 0 < m) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h : H ≤ 30*m) (hs : m^36 * S ≤ m*C) (ht : T^2 ≤ H^33 * S) :
    m*T ≤ Real.sqrt (30^33*C) := by
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ hm
  calc
    m * (m*T)^2 = m^3 * T^2 := by ring
    _ ≤ m^3 * ((30*m)^33 * S) := by
      exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hH h _) hS)) (by positivity)
    _ = 30^33 * (m^36 * S) := by ring
    _ ≤ 30^33 * (m*C) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

private theorem small_remainder : ∃ B : ℕ, 2 ≤ B ∧ ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ,
    B ≤ m → (m:ℝ) * remainder m ((10^(m/B))^2) ≤ A := by
  obtain ⟨r, hr, hr1, hg⟩ := digit_gap
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/20 by norm_num) hr1
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hL
    norm_num at hL
  obtain ⟨C, hc, hC⟩ := all_bands L hl r hr hr1
    (fun k q hq a ha => one_block hr hr1 hg digit_le digit_period k q a hq ha)
    (fun k => (packing hr hr1 hg digit_le digit_period k L (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  refine ⟨6*L, by omega, Real.sqrt (30^33*C), by positivity, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmk : (m/(6*L):ℕ) ≤ m := Nat.div_le_self ..
  rw [← pow_mul, mul_comm _ 2]
  have hmp : 0 < m := hm1
  refine polynomial_bound (m:ℝ) (harm (10^(2*(m/(6*L))))) _ _ C (by positivity)
    (by unfold harm; exact sum_nonneg fun _ _ => by positivity)
    ?_ ?_ (hC m hm) (denom _ _)
  · exact sum_nonneg fun _ _ => by positivity
  refine (harm10 _).2.trans ?_
  push_cast
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmk' : ((m/(6*L):ℕ):ℝ) ≤ m := by exact_mod_cast hmk
  linarith

private theorem normalized_error (m D : ℕ) (hm : 1 ≤ m) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 30), tau d ^ 2 * err (nums m) d) ≤
      (3:ℝ)^m * remainder m D := by
  unfold remainder
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  refine (mul_le_mul_of_nonneg_left (err_bound m d hm (mem_Icc.mp (mem_filter.mp hd).1).1)
    (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end DigitSieve
end

noncomputable section
namespace DigitSieve

private def unionTargets (m : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ 10 ^ m ∧
    (∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9) ∧
    ∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = 3 * p)}

private theorem unionTargets_step (L m : ℕ) (hL : 2 ≤ L) (hm : L ≤ m) :
    (unionTargets (m + 1)).ncard ≤ (unionTargets m).ncard +
      (rough (10 ^ ((m + 1) / L)) (nums (m + 1))).card := by
  classical
  let r := rough (10 ^ ((m + 1) / L)) (nums (m + 1))
  have hf : (unionTargets m).Finite :=
    (Set.finite_Iic (10 ^ m : ℕ)).subset fun _ hn => hn.2.1
  have hsub : unionTargets (m + 1) ⊆ unionTargets m ∪ (r : Set ℕ) := by
    rintro n ⟨hpos, htop, hd, p, hp, hn⟩
    by_cases hw : n ≤ 10 ^ m
    · exact Or.inl ⟨hpos, hw, hd, p, hp, hn⟩
    right
    have hu : n < 10 ^ (m + 1) := by
      refine lt_of_le_of_ne htop ?_
      rintro rfl
      have hz : 0 ∈ Nat.digits 10 (10 ^ (m + 1)) := by
        rw [Nat.digits_def' (by decide : 1 < 10) hpos, pow_succ]
        simp
      simpa using hd 0 hz
    have he : (m + 1) / L + 1 ≤ m := by
      have : (m + 1) / L ≤ (m + 1) / 2 := Nat.div_le_div_left hL (by decide)
      omega
    have hpow : 3 * 10 ^ ((m + 1) / L) ≤ 10 ^ m := by
      calc
        _ ≤ 10 * 10 ^ ((m + 1) / L) := Nat.mul_le_mul_right _ (by decide)
        _ = 10 ^ ((m + 1) / L + 1) := (pow_succ' ..).symm
        _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, hu⟩, hd⟩, ?_⟩
    · simpa using (lt_of_not_ge hw).le
    intro d hd1 hdD hcop hdvd
    have hdp : d ∣ p := by
      rcases hn with rfl | rfl
      · exact (hcop.of_dvd_right (by decide : 2 ∣ 30)).dvd_of_dvd_mul_left hdvd
      · exact (hcop.of_dvd_right (by decide : 3 ∣ 30)).dvd_of_dvd_mul_left hdvd
    rcases (Nat.dvd_prime hp).mp hdp with h | h
    · exact hd1.ne h.symm
    · have hnp : n ≤ 3 * p := by omega
      rw [h] at hdD
      exact hw (hnp.trans ((Nat.mul_le_mul_left 3 hdD).trans hpow))
  refine (Set.ncard_le_ncard hsub (hf.union r.finite_toSet)).trans ?_
  simpa only [Set.ncard_coe_finset] using Set.ncard_union_le (unionTargets m) (r : Set ℕ)

theorem combine (L : ℕ) (hL : 2 ≤ L) (C : ℝ) (hC : 0 < C)
    (bound : ∀ m : ℕ, L ≤ m → ((rough (10 ^ (m / L)) (nums m)).card : ℝ) ≤ C * 3 ^ m / m) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ 10 ^ m ∧
        (∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9) ∧
        ∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = 3 * p)} : ℝ) ≤ C * 3 ^ m / (m : ℝ) := by
  let K : ℝ := max (3 * C) (((10 ^ L + 1 : ℕ) : ℝ) * L)
  have hk : 3 * C ≤ K := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  refine ⟨K, hK, ?_⟩
  intro m hm
  change ((unionTargets m).ncard : ℝ) ≤ K * 3 ^ m / m
  apply (le_div_iff₀ (by positivity : 0 < (m : ℝ))).mpr
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m + 1 ≤ L
    · have hs : unionTargets (m + 1) ⊆ Set.Iic (10 ^ L : ℕ) :=
        fun _ hn => hn.2.1.trans (Nat.pow_le_pow_right (by decide) h)
      have hcard := Set.ncard_le_ncard hs
      rw [Set.ncard_Iic_nat] at hcard
      calc
        _ ≤ ((10 ^ L + 1 : ℕ) : ℝ) * L :=
          mul_le_mul (Nat.cast_le.mpr hcard) (Nat.cast_le.mpr h) (by positivity) (by positivity)
        _ ≤ K := le_max_right _ _
        _ ≤ K * 3 ^ (m + 1) := le_mul_of_one_le_right hK.le (one_le_pow₀ (by norm_num))
    · have hm' : 1 ≤ m := by omega
      have hs := unionTargets_step L m hL (by omega)
      have hr := (le_div_iff₀ (by positivity : 0 < ((m + 1 : ℕ) : ℝ))).mp
        (bound (m + 1) (by omega))
      have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * m)
      calc
        _ ≤ (((unionTargets m).ncard : ℝ) +
            ((rough (10 ^ ((m + 1) / L)) (nums (m + 1))).card : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
        _ ≤ K * 3 ^ (m + 1) := by
          rw [add_mul]
          have hprev := mul_le_mul_of_nonneg_left hm2
            (by positivity : 0 ≤ ((unionTargets m).ncard : ℝ))
          have hk' := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (3 : ℝ) ^ m)
          rw [pow_succ] at hr ⊢
          linarith [ih hm']

end DigitSieve
end


noncomputable section
namespace DigitSieve

private theorem rough_scale (m B : ℕ) (hb : 2 ≤ B) (hm : B ≤ m) :
    (m:ℝ) ≤ 4000 * B * mass (10^(m/B)) := by
  have hb0 : 0 < B := by omega
  have hq : 1 ≤ m/B := (Nat.le_div_iff_mul_le hb0).mpr (by simpa)
  have hd : m ≤ B * (2*(m/B)) := (Nat.lt_mul_div_succ m hb0).le.trans
    (Nat.mul_le_mul_left B (by omega))
  calc
    (m:ℝ) ≤ (B:ℝ) * (2*((m/B:ℕ):ℝ)) := by exact_mod_cast hd
    _ ≤ (B:ℝ) * (4000 * mass (10^(m/B))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [(harm10 (m/B)).1, mass_lower (10^(m/B))]
    _ = _ := by ring

private theorem cancel_mass (m X M H A Z T P : ℝ) (hm : 0 < m) (hP : 0 < P)
    (hH : 0 ≤ H) (hM : m ≤ Z*M) (hZ : 0 < Z) (hh : H ≤ 1000*M)
    (hT : m*T ≤ A) (he : X*M^2 ≤ P*M + H^2 * (P*T)) (ht : 0 ≤ T) :
    X ≤ (Z+1000^2*A)*P/m := by
  have hm0 : 0 < M := pos_of_mul_pos_right (hm.trans_le hM) hZ.le
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm0)
  calc
    X*m*M^2 = m*(X*M^2) := by ring
    _ ≤ m*(P*M + H^2*(P*T)) := mul_le_mul_of_nonneg_left he hm.le
    _ = m*(P*M) + H^2*P*(m*T) := by ring
    _ ≤ Z*M*(P*M) + (1000*M)^2*P*A := by
      apply add_le_add (mul_le_mul_of_nonneg_right hM (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH hh 2) hP.le)
        hT (mul_nonneg hm.le ht) (by positivity)
    _ = _ := by ring

private theorem rough_estimate (m B : ℕ) (hb : 2 ≤ B) (hm : B ≤ m) (A : ℝ)
    (he : (m:ℝ) * remainder m ((10^(m/B))^2) ≤ A) :
    ((rough (10^(m/B)) (nums m)).card : ℝ) ≤ (4000*B+1000^2*A)*3^m/m := by
  let D := 10^(m/B)
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := hm1
  have hb0 : 0 < B := by omega
  have hen := energy D (nums m)
  rw [nums_card m hm1, Nat.cast_pow, Nat.cast_ofNat] at hen
  refine cancel_mass m _ (mass D) (harm D) A (4000*B) (remainder m (D^2)) (3^m)
    (by positivity) (by positivity) (sum_nonneg fun _ _ => by positivity)
    (rough_scale m B hb hm) (by positivity) (mass_lower D) he
    (hen.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (normalized_error m _ hm1)
      (sq_nonneg _)))) ?_
  unfold remainder
  apply sum_nonneg
  intro d _
  exact mul_nonneg (sq_nonneg _) (div_nonneg (sum_nonneg fun _ _ => wpos _ _) (by positivity))

end DigitSieve
end

open DigitSieve

theorem OMA.solution : OMA.R_oeis_a107342_R1.H1 := by
  obtain ⟨B, hb, A, ha, h⟩ := small_remainder
  exact combine B hb (4000*B+1000^2*A) (by positivity) fun m hm =>
    rough_estimate m B hb hm A (h m hm)
