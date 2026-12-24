import OMAStatements.S_mo_162858
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_162858
open Set Ideal Filter
open scoped Topology

namespace OMA.P_mo_162858

lemma retained_prime (i : ℕ) : (retained i).Prime :=
  Nat.prime_nth_prime _

lemma denom_mem (z : ℤ) : z ∈ denominators ↔ ∀ i, ¬ (retained i : ℤ) ∣ z := by
  simp [denominators, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff, intIdeal,
    Ideal.mem_span_singleton]

lemma denom_disjoint (i : ℕ) :
    Disjoint (denominators : Set ℤ) (intIdeal (retained i) : Set ℤ) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  exact (denom_mem z).mp hz i (Ideal.mem_span_singleton.mp hz')

noncomputable def point (i : ℕ) : PrimeSpectrum D :=
  ⟨Ideal.map (algebraMap ℤ D) (intIdeal (retained i)),
    IsLocalization.isPrime_of_isPrime_disjoint denominators D _ inferInstance (denom_disjoint i)⟩

lemma point_under (i : ℕ) : (point i).asIdeal.under ℤ = intIdeal (retained i) :=
  IsLocalization.under_map_of_isPrime_disjoint denominators D inferInstance (denom_disjoint i)

lemma norm_eq (P : PrimeSpectrum D) (p : ℕ) (hp : p.Prime)
    (h : P.asIdeal.under ℤ = intIdeal p) : OMA.S_mo_162858.norm P = p := by
  letI : P.asIdeal.IsPrime := P.isPrime
  have hm : (P.asIdeal.under ℤ).IsMaximal := by
    rw [h]
    exact (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  let f := Ideal.quotientMap P.asIdeal (algebraMap ℤ D) (I := P.asIdeal.under ℤ) le_rfl
  have hb : Function.Bijective f :=
    ⟨Ideal.quotientMap_injective, IsLocalization.surjective_quotientMap_of_maximal_of_localization denominators D hm⟩
  unfold OMA.S_mo_162858.norm
  rw [← Nat.card_congr (Equiv.ofBijective f hb), h, intIdeal,
    Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma point_norm (i : ℕ) : OMA.S_mo_162858.norm (point i) = retained i :=
  norm_eq _ _ (retained_prime i) (point_under i)

lemma point_injective : Function.Injective point := by
  intro i j h
  have he : retained i = retained j := by
    simpa only [point_norm] using congrArg OMA.S_mo_162858.norm h
  have he' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
  omega

lemma point_surj (P : PrimeSpectrum D) (hP : 0 < OMA.S_mo_162858.norm P) : ∃ i, point i = P := by
  have hp := (IsLocalization.isPrime_iff_isPrime_disjoint denominators D P.asIdeal).mp P.isPrime
  obtain h | ⟨p, hprime, h⟩ := Ideal.isPrime_int_iff.mp hp.1
  · let f := Ideal.quotientMap P.asIdeal (algebraMap ℤ D) (I := P.asIdeal.under ℤ) le_rfl
    have hi : Function.Injective f := Ideal.quotientMap_injective
    have hi' : Infinite (ℤ ⧸ P.asIdeal.under ℤ) := by
      rw [h]
      exact Infinite.of_injective (RingEquiv.quotientBot ℤ).symm (RingEquiv.quotientBot ℤ).symm.injective
    letI : Infinite (D ⧸ P.asIdeal) := Infinite.of_injective f hi
    simp [OMA.S_mo_162858.norm] at hP
  · have he : ∃ i, retained i = p := by
      by_contra hn
      have hd : (p : ℤ) ∈ denominators := by
        rw [denom_mem]
        intro i hi
        exact hn ⟨i, ((hprime.dvd_iff_eq (retained_prime i).ne_one).mp
          (Int.natCast_dvd_natCast.mp hi)).symm⟩
      exact Set.disjoint_left.mp hp.2 hd (h ▸ Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    obtain ⟨i, hi⟩ := he
    refine ⟨i, PrimeSpectrum.ext_iff.mpr ?_⟩
    change Ideal.map (algebraMap ℤ D) (intIdeal (retained i)) = P.asIdeal
    rw [hi, intIdeal, ← h]
    exact IsLocalization.map_under denominators D P.asIdeal

lemma count_eq (x : ℕ) : count x = (Nat.primeCounting x + 1) / 2 := by
  classical
  let k := (Nat.primeCounting x + 1) / 2
  have hiff (i : ℕ) : retained i ≤ x ↔ i < k := by
    have h := Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime (a := 2*i) (b := x+1)
    change (2*i < Nat.primeCounting x ↔ retained i < x+1) at h
    dsimp [k]
    omega
  let f : Fin k → {P : PrimeSpectrum D // 0 < OMA.S_mo_162858.norm P ∧ OMA.S_mo_162858.norm P ≤ x} :=
    fun i => ⟨point i, by rw [point_norm]; exact ⟨(retained_prime i).pos, (hiff i).mpr i.isLt⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (point_injective (congrArg Subtype.val h))
    · intro P
      obtain ⟨i, hi⟩ := point_surj P.val P.prop.1
      have hix : retained i ≤ x := by rw [← point_norm, hi]; exact P.prop.2
      exact ⟨⟨i, (hiff i).mp hix⟩, Subtype.ext hi⟩
  unfold count
  rw [← Nat.card_congr (Equiv.ofBijective f hb)]
  simp [k]

end OMA.P_mo_162858

open OMA.P_mo_162858

theorem OMA.solution : type_of% @OMA.S_mo_162858.main := by
  refine ⟨⟨IsLocalization.isDomain_localization ?_⟩, count_eq, Real.exp (1/2), ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    rintro rfl
    exact (denom_mem 0).mp hz 0 (dvd_zero _)
  · exact Real.one_lt_exp_iff.mpr (by norm_num)
  · have h := Real.exp_one_lt_three
    have he : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1/2)]
  · intro he
    have hh := Real.exp_lt_exp.mpr (show (1/2 : ℝ) < 1 by norm_num)
    rw [he] at hh
    exact lt_irrefl _ hh
  · intro h
    rw [Real.log_exp]
    have ht : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
    have hb (n : ℕ) : 0 ≤ 2 * (count n : ℝ) - Nat.primeCounting n ∧
        2 * (count n : ℝ) - Nat.primeCounting n ≤ 1 := by
      have h₁ : Nat.primeCounting n ≤ 2 * count n := by rw [count_eq]; omega
      have h₂ : 2 * count n ≤ Nat.primeCounting n + 1 := by rw [count_eq]; omega
      have h₁' : (Nat.primeCounting n : ℝ) ≤ 2 * (count n : ℝ) := by exact_mod_cast h₁
      have h₂' : 2 * (count n : ℝ) ≤ (Nat.primeCounting n : ℝ) + 1 := by exact_mod_cast h₂
      constructor <;> linarith
    have hc := tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun n => (hb n).1) (Eventually.of_forall fun n => (hb n).2) ht
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).add hc
    have he : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≠ 0 :=
      (ht.eventually (eventually_gt_atTop 0)).mono fun _ hn => ne_of_gt hn
    have hh : Tendsto (fun n : ℕ => 2 * (count n : ℝ) / Nat.primeCounting n) atTop (𝓝 1) := by
      have hd' : Tendsto (fun n : ℕ => 1 + (2 * (count n : ℝ) - Nat.primeCounting n) / Nat.primeCounting n) atTop (𝓝 1) := by simpa using hd
      refine Tendsto.congr' ?_ hd'
      filter_upwards [he] with n hn
      field_simp
      <;> ring
    have hf : Tendsto (fun n : ℕ => (2 * (count n : ℝ) / Nat.primeCounting n) * ((Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n))) atTop (𝓝 1) := by simpa using hh.mul h
    refine Tendsto.congr' ?_ hf
    filter_upwards [he] with n hn
    simp only [div_div, div_eq_mul_inv]
    field_simp
    <;> ring
