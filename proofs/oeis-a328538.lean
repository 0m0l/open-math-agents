import OMAStatements.S_oeis_a328538
open Finset renaming mem_filter → 𝒜,mem_product → 𝒞,mem_Icc → 𝒥,card_bij → 𝒴,Icc → 𝒵,mem_range → 𝒹,mem_singleton → 𝒽,range → 𝓀,notMem_empty → 𝓃,card_singleton → 𝓈,card_empty → 𝓉,sum_filter_add_sum_filter_not → 𝓎,sum_congr → 𝓓,mem_coe → 𝓖,sum_involution → 𝓚,sum_singleton → 𝓜,sum_nbij → 𝓴,sum_filter → 𝓵,sum_eq_zero → 𝓶,sum_empty → 𝓷,mem_insert → 𝓸,card_filter_add_card_filter_not → 𝓹,card_filter → 𝓺,card_eq_sum_ones → 𝓻
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝒱
open Int renaming mul_ediv_cancel' → 𝒢,natAbs_eq_natAbs_iff → 𝒦,natAbs_sq → 𝒬,natAbs_pos → 𝒯,dvd_of_emod_eq_zero → 𝒰,mul_emod → 𝒳,add_emod → 𝒷,natAbs_mul → 𝒻,prime_three → 𝓁,natCast_dvd → 𝓅,natAbs_natCast → 𝓇,modEq_iff_dvd → 𝓊,natAbs_eq → 𝓋,natAbs → 𝓒,natCast_natAbs → 𝓥
open Multiset renaming exists_mem_of_ne_zero → 𝓑,sum_cons → 𝓯,mem_cons_of_mem → 𝓰,le_sum_of_mem → 𝓱,exists_cons_of_mem → 𝓲
open Nat renaming dvd_of_mod_eq_zero → 𝒩,prime_three → 𝒲,dvd_add_left → 𝒶,mul_mod → 𝒸,mod_lt → 𝒾,strong_induction_on → 𝒿,pos_of_ne_zero → 𝓂,sqrt → 𝓆,mul_left_cancel → 𝓌,sqrt_eq → 𝓍,prime_two → 𝓐,sub_sub_self → 𝓔,one_le_pow → 𝓘,le_mul_of_pos_right → 𝓛,cast_sum → 𝓠,mul_div_cancel' → 𝓢,sub_add_cancel → 𝓣,cast_nonneg → 𝓦,succ_pos → 𝓧,mod_mod → 𝓬,add_mod → 𝓭
open Nat.Partition renaming summable_genFun_term' → 𝓨,hasProd_genFun → 𝓩,genFun → 𝓪,coeff_genFun → 𝓫
open Nat.Prime renaming dvd_of_dvd_pow → 𝒪,dvd_mul → 𝓏
open ZMod renaming natCast_eq_natCast_iff → 𝓗,natCast_eq_zero_iff → 𝓙


open OMA.S_oeis_a328538

namespace OMA.P_oeis_a328538

open PowerSeries Finset

/-! ### Part 1: Power series over ZMod 2 and generating function equivalence -/

open Classical in
noncomputable def sqSeries (a : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if IsSquare (a * n + 1) then 1 else 0

noncomputable def partSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (partitionCount n : ZMod 2)

lemma coeff_sqSeries (a n : ℕ) :
    (sqSeries a).coeff n = if IsSquare (a * n + 1) then 1 else 0 := by
  simp [sqSeries]

lemma coeff_partSeries (n : ℕ) :
    partSeries.coeff n = (partitionCount n : ZMod 2) := by
  simp [partSeries]

lemma isSquare_24_iff_mem_range_pentagonal (n : ℕ) :
    IsSquare (24 * n + 1) ↔ n ∈ Set.range pentagonal := by
  constructor
  · rintro ⟨r, hr⟩
    have hr2 : r * r = 24 * n + 1 := hr.symm
    have hmod : r % 6 = 1 ∨ r % 6 = 5 := by
      have h1 : (r * r) % 6 = 1 := by omega
      have h2 : (r % 6) * (r % 6) % 6 = 1 := by
        simpa [𝒸          ] using h1
      have hlt : r % 6 < 6 := 𝒾          r (by omega)
      interval_cases (r % 6) <;> simp_all
    rcases hmod with h1 | h5
    · refine ⟨-((r / 6 : ℕ) : ℤ), ?_⟩
      have hdiv : r = 6 * (r / 6) + 1 := by omega
      have hpent := two_mul_natCast_pentagonal_neg (r / 6 : ℕ)
      have hEq : 24 * (n : ℤ) + 1 = (6 * ((r / 6 : ℕ) : ℤ) + 1) ^ 2 := by
        have : (r : ℤ) * r = 24 * n + 1 := by exact_mod_cast hr2
        have : (r : ℤ) = 6 * ((r / 6 : ℕ) : ℤ) + 1 := by exact_mod_cast hdiv
        nlinarith
      have : (pentagonal (-(r / 6 : ℕ) : ℤ) : ℤ) = n := by nlinarith
      exact_mod_cast this
    · refine ⟨((r / 6 + 1 : ℕ) : ℤ), ?_⟩
      have hdiv : r = 6 * (r / 6) + 5 := by omega
      have hpent := two_mul_natCast_pentagonal ((r / 6 + 1 : ℕ) : ℤ)
      have hEq : 24 * (n : ℤ) + 1 = (6 * ((r / 6 + 1 : ℕ) : ℤ) - 1) ^ 2 := by
        have : (r : ℤ) * r = 24 * n + 1 := by exact_mod_cast hr2
        have : (r : ℤ) = 6 * ((r / 6 + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
        nlinarith
      have : (pentagonal ((r / 6 + 1 : ℕ) : ℤ) : ℤ) = n := by linarith
      exact_mod_cast this
  · rintro ⟨k, rfl⟩
    have hpent := two_mul_natCast_pentagonal k
    refine ⟨(6 * k - 1).natAbs, ?_⟩
    have hsq : ((6 * k - 1).natAbs : ℤ) * ((6 * k - 1).natAbs : ℤ) =
        24 * (pentagonal k : ℤ) + 1 := by
      rw [← sq, 𝒬            ]
      linarith
    exact_mod_cast hsq.symm

lemma sqSeries_24_eq_pentagonalSeries :
    sqSeries 24 = PowerSeries.pentagonalSeries (ZMod 2) := by
  ext n
  rw [coeff_sqSeries]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos ((isSquare_24_iff_mem_range_pentagonal _).mpr ⟨k, rfl⟩),
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with hk | hk
    · rw [Int.negOnePow_even k hk]; simp
    · rw [Int.negOnePow_odd k hk]; simp
  · rw [if_neg (mt (isSquare_24_iff_mem_range_pentagonal n).mp h),
      PowerSeries.coeff_pentagonalSeries_eq_zero _ h]

lemma partSeries_eq_genFun :
    partSeries = 𝓪                    (fun _ _ => (1 : ZMod 2)) := by
  ext n
  rw [coeff_partSeries, 𝓫                         ]
  simp [partitionCount]

open scoped PowerSeries.WithPiTopology in
lemma geometric_factor_mul_one_sub (m : ℕ) (hm : 0 < m) :
    letI : TopologicalSpace (ZMod 2) := ⊥
    ((1 : PowerSeries (ZMod 2)) +
      ∑' j : ℕ, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ (m * (j + 1))) *
      (1 - X ^ m) = 1 := by
  letI : TopologicalSpace (ZMod 2) := ⊥
  haveI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  set g : PowerSeries (ZMod 2) :=
    1 + ∑' j : ℕ, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ (m * (j + 1))
  have hsum : Summable (fun j : ℕ => (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ (m * (j + 1))) :=
    𝓨                                   (fun _ _ => (1 : ZMod 2)) hm.ne'
  have hg : ∀ d : ℕ, g.coeff d = if m ∣ d then 1 else 0 := by
    intro d
    change ((1 : PowerSeries (ZMod 2)) +
      ∑' j : ℕ, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ (m * (j + 1))).coeff d = _
    rw [map_add, hsum.map_tsum _ (WithPiTopology.continuous_coeff (ZMod 2) d)]
    by_cases hd0 : d = 0
    · subst hd0
      have hz : ∀ j : ℕ, ((1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ (m * (j + 1))).coeff 0 = 0 := by
        intro j
        rw [one_smul, coeff_X_pow, if_neg]
        exact (Nat.mul_pos hm (𝓧            j)).ne
      simp [hz]
    · rw [coeff_one, if_neg hd0, zero_add]
      by_cases hd : m ∣ d
      · rw [if_pos hd]
        obtain ⟨q, rfl⟩ := hd
        have hq : 0 < q := 𝓂                  (by rintro rfl; exact hd0 (by simp))
        rw [tsum_eq_single (q - 1)]
        · rw [one_smul, coeff_X_pow, if_pos]
          rw [𝓣                  hq]
        · intro b hb
          rw [one_smul, coeff_X_pow, if_neg]
          intro heq
          have : q = b + 1 := 𝓌                   hm heq
          omega
      · rw [if_neg hd]
        have hzero : ∀ j : ℕ, ((1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ (m * (j + 1))).coeff d = 0 := by
          intro j
          rw [one_smul, coeff_X_pow, if_neg]
          intro heq
          exact hd ⟨j + 1, heq⟩
        simp_rw [hzero]
        simp
  ext d
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hg d]
  by_cases hd0 : d = 0
  · subst hd0
    have hlt : ¬ m ≤ 0 := by omega
    simp [hlt]
  · rw [coeff_one, if_neg hd0]
    by_cases hle : m ≤ d
    · rw [if_pos hle, hg (d - m)]
      have hiff : m ∣ d ↔ m ∣ d - m := by
        constructor
        · intro h; exact Nat.dvd_sub h (dvd_refl m)
        · intro h
          have := dvd_add h (dvd_refl m)
          rwa [𝓣                  hle] at this
      by_cases h : m ∣ d
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    · rw [if_neg hle]
      have hndvd : ¬ m ∣ d := by
        intro ⟨q, hq⟩
        rcases q with _ | q
        · omega
        · nlinarith
      simp [hndvd]

open scoped PowerSeries.WithPiTopology in
lemma partSeries_mul_sqSeries_24 :
    partSeries * sqSeries 24 = 1 := by
  letI : TopologicalSpace (ZMod 2) := ⊥
  haveI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  rw [partSeries_eq_genFun, sqSeries_24_eq_pentagonalSeries]
  have h1 := 𝓩                            (fun _ _ => (1 : ZMod 2))
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have hmul := h1.mul h2
  have hfun : (fun i : ℕ =>
      ((1 : PowerSeries (ZMod 2)) + ∑' j, (1 : ZMod 2) • X ^ ((i + 1) * (j + 1))) *
      (1 - X ^ (i + 1))) = fun _ => (1 : PowerSeries (ZMod 2)) := by
    funext i
    exact geometric_factor_mul_one_sub (i + 1) (𝓧            i)
  rw [hfun] at hmul
  exact hmul.unique hasProd_one

lemma coeff_sqSeries_mul_partSeries (a n : ℕ) :
    (sqSeries a * partSeries).coeff n = (squareSum a n : ZMod 2) := by
  rw [coeff_mul, squareSum, 𝓠           ]
  rw [𝓵                , 𝒱                                             (fun i j =>
    (sqSeries a).coeff i * partSeries.coeff j)]
  refine 𝓓                rfl fun k _ => ?_
  rw [coeff_sqSeries, coeff_partSeries]
  split_ifs <;> simp

lemma zmod2_eq_ite_iff (m : ℕ) (P : Prop) [Decidable P] :
    (m : ZMod 2) = (if P then 1 else 0) ↔ (m % 2 = 1 ↔ P) := by
  have hm : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    rw [𝓗                          ]
    exact (Nat.mod_modEq m 2).symm
  have hr : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hr with h0 | h1
  · rw [hm, h0]; by_cases hP : P <;> simp [hP]
  · rw [hm, h1]; by_cases hP : P <;> simp [hP]

lemma parityIdentity_iff_sqSeries_mul (a b : ℕ) :
    ParityIdentity a b ↔ sqSeries a = sqSeries b * sqSeries 24 := by
  have h1 : ParityIdentity a b ↔ sqSeries a * partSeries = sqSeries b := by
    constructor
    · intro h
      ext n
      rw [coeff_sqSeries_mul_partSeries, coeff_sqSeries]
      exact (zmod2_eq_ite_iff _ _).mpr (h n)
    · intro h n
      have hn := congrArg (fun f => f.coeff n) h
      rw [coeff_sqSeries_mul_partSeries, coeff_sqSeries] at hn
      exact (zmod2_eq_ite_iff _ _).mp hn
  rw [h1]
  constructor
  · intro h
    calc sqSeries a = sqSeries a * (partSeries * sqSeries 24) := by
          rw [partSeries_mul_sqSeries_24, mul_one]
      _ = (sqSeries a * partSeries) * sqSeries 24 := by rw [mul_assoc]
      _ = sqSeries b * sqSeries 24 := by rw [h]
  · intro h
    calc sqSeries a * partSeries = (sqSeries b * sqSeries 24) * partSeries := by rw [h]
      _ = sqSeries b * (partSeries * sqSeries 24) := by rw [mul_assoc, mul_comm (sqSeries 24)]
      _ = sqSeries b := by rw [partSeries_mul_sqSeries_24, mul_one]

/-! ### Part 2: Solution-counting bridge and involution helper -/

def solSet (b n : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (24 * b * n + 24 + b)) ×ˢ (𝒵          1 (24 * b * n + 24 + b))).filter
    (fun p => b ∣ p.1 ^ 2 - 1 ∧ 24 ∣ p.2 ^ 2 - 1 ∧
      24 * p.1 ^ 2 + b * p.2 ^ 2 = 24 * b * n + 24 + b)

lemma coeff_sqSeries_mul_24 (b n : ℕ) (hb : 0 < b) :
    (sqSeries b * sqSeries 24).coeff n = ((solSet b n).card : ZMod 2) := by
  rw [coeff_mul, 𝒱                                            
    (fun i j => (sqSeries b).coeff i * (sqSeries 24).coeff j)]
  have hsum :
      ∑ k ∈ 𝓀            (n + 1), (sqSeries b).coeff k * (sqSeries 24).coeff (n - k) =
      (((𝓀            (n + 1)).filter
        (fun k => IsSquare (b * k + 1) ∧ IsSquare (24 * (n - k) + 1))).card : ZMod 2) := by
    rw [𝓺                 , 𝓠           ]
    refine 𝓓                rfl fun k _ => ?_
    rw [coeff_sqSeries, coeff_sqSeries]
    split_ifs <;> simp_all
  rw [hsum]
  congr 1
  refine 𝒴              
    (fun k _ => (𝓆        (b * k + 1), 𝓆        (24 * (n - k) + 1))) ?_ ?_ ?_
  · intro k hk
    simp only [𝒜                , 𝒹               ] at hk
    obtain ⟨hkn, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hk
    have hy2 : 𝓆        (b * k + 1) ^ 2 = b * k + 1 := by
      rw [hy, 𝓍          , sq]
    have hz2 : 𝓆        (24 * (n - k) + 1) ^ 2 = 24 * (n - k) + 1 := by
      rw [hz, 𝓍          , sq]
    have hy1 : 1 ≤ 𝓆        (b * k + 1) := by
      by_contra hlt; push_neg at hlt
      have : 𝓆        (b * k + 1) = 0 := by omega
      rw [this] at hy2; omega
    have hz1 : 1 ≤ 𝓆        (24 * (n - k) + 1) := by
      by_contra hlt; push_neg at hlt
      have : 𝓆        (24 * (n - k) + 1) = 0 := by omega
      rw [this] at hz2; omega
    have heq : 24 * 𝓆        (b * k + 1) ^ 2 + b * 𝓆        (24 * (n - k) + 1) ^ 2 =
        24 * b * n + 24 + b := by
      rw [hy2, hz2]
      have hkn' : k ≤ n := Nat.lt_succ_iff.mp hkn
      zify [hkn']
      ring
    have hy_le : 𝓆        (b * k + 1) ≤ 24 * b * n + 24 + b := by nlinarith
    have hz_le : 𝓆        (24 * (n - k) + 1) ≤ 24 * b * n + 24 + b := by nlinarith
    simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ]
    refine ⟨⟨⟨hy1, hy_le⟩, ⟨hz1, hz_le⟩⟩, ?_, ?_, heq⟩
    · exact ⟨k, by omega⟩
    · exact ⟨n - k, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [𝒜                , 𝒹               ] at hk₁ hk₂
    obtain ⟨_, ⟨y₁, hy₁⟩, _⟩ := hk₁
    obtain ⟨_, ⟨y₂, hy₂⟩, _⟩ := hk₂
    have h1 : 𝓆        (b * k₁ + 1) ^ 2 = b * k₁ + 1 := by rw [hy₁, 𝓍          , sq]
    have h2 : 𝓆        (b * k₂ + 1) ^ 2 = b * k₂ + 1 := by rw [hy₂, 𝓍          , sq]
    have hfst : 𝓆        (b * k₁ + 1) = 𝓆        (b * k₂ + 1) := congrArg Prod.fst heq
    rw [hfst] at h1
    have : b * k₁ = b * k₂ := by omega
    exact 𝓌                   hb this
  · intro p hp
    simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, ⟨k, hk⟩, ⟨m, hm⟩, heq⟩ := hp
    have hy2 : b * k + 1 = p.1 ^ 2 := by
      have : 1 ≤ p.1 ^ 2 := by nlinarith
      omega
    have hz2 : 24 * m + 1 = p.2 ^ 2 := by
      have : 1 ≤ p.2 ^ 2 := by nlinarith
      omega
    have hkm : k + m = n := by
      have : 24 * b * (k + m) = 24 * b * n := by nlinarith
      exact 𝓌                   (by positivity) this
    refine ⟨k, ?_, ?_⟩
    · simp only [𝒜                , 𝒹               ]
      refine ⟨by omega, ⟨p.1, by rw [← sq]; exact hy2⟩, ⟨p.2, by rw [← sq, ← hkm]; simp [hz2]⟩⟩
    · ext
      · dsimp; rw [hy2, sq, 𝓍          ]
      · dsimp; rw [show n - k = m by omega, hz2, sq, 𝓍          ]

lemma parityIdentity_iff_solSet (a b : ℕ) (hb : 0 < b) :
    ParityIdentity a b ↔
      ∀ n : ℕ, (solSet b n).card % 2 = if IsSquare (a * n + 1) then 1 else 0 := by
  rw [parityIdentity_iff_sqSeries_mul]
  constructor
  · intro h n
    have hn := congrArg (fun f => f.coeff n) h
    rw [coeff_sqSeries, coeff_sqSeries_mul_24 b n hb] at hn
    have hiff := (zmod2_eq_ite_iff (solSet b n).card (IsSquare (a * n + 1))).mp hn.symm
    have hlt : (solSet b n).card % 2 < 2 := 𝒾          _ (by omega)
    split_ifs with hsq
    · exact hiff.mpr hsq
    · have : (solSet b n).card % 2 ≠ 1 := mt hiff.mp hsq
      omega
  · intro h
    ext n
    rw [coeff_sqSeries, coeff_sqSeries_mul_24 b n hb]
    symm
    rw [zmod2_eq_ite_iff]
    have hn := h n
    split_ifs at hn with hsq
    · simp [hn, hsq]
    · simp [hn, hsq]

lemma card_mod_two_of_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_inv : ∀ x ∈ S, f (f x) = x) :
    S.card % 2 = (S.filter (fun x => f x = x)).card % 2 := by
  have hz : (S.card : ZMod 2) = ((S.filter (fun x => f x = x)).card : ZMod 2) := by
    have hsplit : S.card = (S.filter (fun x => f x = x)).card +
        (S.filter (fun x => f x ≠ x)).card :=
      (𝓹                                      (s := S) (p := fun x => f x = x)).symm
    rw [hsplit, Nat.cast_add]
    suffices ((S.filter (fun x => f x ≠ x)).card : ZMod 2) = 0 by rw [this, add_zero]
    rw [𝓻                      , 𝓠           ]
    simp only [Nat.cast_one]
    refine 𝓚                     (fun x _ => f x) ?_ ?_ ?_ ?_
    · intro x _; decide
    · intro x hx _
      simp only [𝒜                ] at hx
      exact hx.2
    · intro x hx
      simp only [𝒜                ] at hx ⊢
      refine ⟨hf_mem x hx.1, ?_⟩
      intro heq
      rw [hf_inv x hx.1] at heq
      exact hx.2 heq.symm
    · intro x hx
      simp only [𝒜                ] at hx
      exact hf_inv x hx.1
  have hmod : S.card ≡ (S.filter (fun x => f x = x)).card [MOD 2] :=
    (𝓗                           _ _ 2).mp hz
  exact hmod

/-! ### Part 3: Forward direction via Dirichlet primes and quadratic reciprocity -/

lemma legendreSym_neg_six_mul_eq_neg_one {b p : ℕ} (hb : 0 < b) (hp : p.Prime)
    (hmod : (p : ℤ) ≡ -1 [ZMOD (24 * b : ℕ)]) :
    haveI : Fact p.Prime := ⟨hp⟩
    legendreSym p (-(6 * (b : ℤ))) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h24 : (24 : ℤ) ∣ (p : ℤ) + 1 := by
    obtain ⟨t, ht⟩ := 𝓊.mp                 hmod.symm
    refine ⟨(b : ℤ) * t, ?_⟩
    push_cast at ht
    linarith
  have hp8 : p % 8 = 7 := by omega
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four (by omega)]
  have htwo : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    norm_num
    omega
  have hprime : ∀ q : ℕ, q.Prime → q ∣ 6 * b → legendreSym p (q : ℤ) = 1 := by
    intro q hq hqdvd
    by_cases hq2 : q = 2
    · subst hq2; exact htwo
    · have hqodd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hq2
        · exact hodd
      haveI : Fact q.Prime := ⟨hq⟩
      have hqdvd24 : (q : ℤ) ∣ (p : ℤ) + 1 := by
        obtain ⟨t, ht⟩ := 𝓊.mp                 hmod.symm
        obtain ⟨s, hs⟩ := hqdvd
        refine ⟨4 * (s : ℤ) * t, ?_⟩
        push_cast at ht
        have : (6 * b : ℤ) = (q : ℤ) * s := by exact_mod_cast hs
        nlinarith
      have hqp : legendreSym q (p : ℤ) = legendreSym q (-1) := by
        rw [legendreSym.mod, legendreSym.mod q (-1)]
        congr 1
        exact (𝓊.mpr                 (by simpa [sub_neg_eq_add] using hqdvd24)).symm
      have hpq : p ≠ q := by
        rintro rfl
        have : (p : ℤ) ∣ 1 := by
          have := dvd_sub hqdvd24 (dvd_refl (p : ℤ))
          simpa using this
        exact hp.not_dvd_one (by exact_mod_cast this)
      have hrec := legendreSym.quadratic_reciprocity hp2 hq2 hpq
      rw [hqp, legendreSym.at_neg_one hq2] at hrec
      have hp_half : (p / 2) % 2 = 1 := by omega
      have h1 : (-1 : ℤ) ^ (p / 2 * (q / 2)) = (-1 : ℤ) ^ (q / 2) := by
        rw [pow_mul]
        have : (-1 : ℤ) ^ (p / 2) = -1 := by
          rw [neg_one_pow_eq_pow_mod_two, hp_half]; simp
        rw [this]
      rw [h1] at hrec
      have hchi : ZMod.χ₄ (q : ZMod 4) = (-1 : ℤ) ^ (q / 2) := by
        have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases hq4 with h1 | h3
        · rw [ZMod.χ₄_nat_one_mod_four h1]
          have : (q / 2) % 2 = 0 := by omega
          rw [neg_one_pow_eq_pow_mod_two, this]; simp
        · rw [ZMod.χ₄_nat_three_mod_four h3]
          have : (q / 2) % 2 = 1 := by omega
          rw [neg_one_pow_eq_pow_mod_two, this]; simp
      rw [hchi] at hrec
      have hsq : ((-1 : ℤ) ^ (q / 2)) * ((-1 : ℤ) ^ (q / 2)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc legendreSym p (q : ℤ)
          = ((-1 : ℤ) ^ (q / 2) * (-1 : ℤ) ^ (q / 2)) * legendreSym p (q : ℤ) := by rw [hsq, one_mul]
        _ = (-1 : ℤ) ^ (q / 2) * ((-1 : ℤ) ^ (q / 2) * legendreSym p (q : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (q / 2) * (-1 : ℤ) ^ (q / 2) := by rw [hrec]
        _ = 1 := hsq
  have hprod : ∀ m : ℕ, 0 < m → m ∣ 6 * b → legendreSym p (m : ℤ) = 1 := by
    intro m hm hdvd
    induction m using 𝒿                       with
    | h m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
        obtain ⟨r, rfl⟩ := hqm
        have hr0 : 0 < r := 𝓂                  (by rintro rfl; omega)
        have hrlt : r < q * r := by
          have := hq.one_lt
          nlinarith
        have hq_dvd : q ∣ 6 * b := dvd_trans (dvd_mul_right q r) hdvd
        have hr_dvd : r ∣ 6 * b := dvd_trans (dvd_mul_left r q) hdvd
        push_cast
        rw [legendreSym.mul, hprime q hq hq_dvd, ih r hrlt hr0 hr_dvd, one_mul]
  have h6b := hprod (6 * b) (by omega) (dvd_refl _)
  have : -(6 * (b : ℤ)) = (-1) * ((6 * b : ℕ) : ℤ) := by push_cast; ring
  rw [this, legendreSym.mul, hneg1, h6b, mul_one]

lemma unique_sol_of_inert_prime {b p : ℕ} (hb : 0 < b) (hp : p.Prime)
    (hmod : (p : ℤ) ≡ -1 [ZMOD (24 * b : ℕ)]) :
    ∀ k y z : ℕ, 0 < y → 0 < z → 24 * y ^ 2 + b * z ^ 2 = (24 + b) * p ^ (2 * k) →
      y = p ^ k ∧ z = p ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hleg := legendreSym_neg_six_mul_eq_neg_one hb hp hmod
  have hp24 : ¬ p ∣ 24 := by
    intro hdvd
    obtain ⟨t, ht⟩ := 𝓊.mp                 hmod.symm
    have h1 : (p : ℤ) ∣ 24 := by exact_mod_cast hdvd
    have h2 : (p : ℤ) ∣ (p : ℤ) + 1 := dvd_trans h1 (by refine ⟨(b : ℤ) * t, ?_⟩; push_cast at ht; linarith)
    have h3 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h2 (dvd_refl (p : ℤ))
      simpa using this
    have : p ∣ 1 := by exact_mod_cast h3
    exact hp.not_dvd_one this
  intro k
  induction k with
  | zero =>
    intro y z hy hz heq
    simp only [mul_zero, pow_zero, mul_one] at heq ⊢
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    have hz2 : 1 ≤ z ^ 2 := by nlinarith
    have hbz : b ≤ b * z ^ 2 := 𝓛                       b hz2
    have hy_le : y ^ 2 ≤ 1 := by omega
    have hz_le : b * z ^ 2 ≤ b * 1 := by omega
    have hz2_le : z ^ 2 ≤ 1 := Nat.le_of_mul_le_mul_left hz_le hb
    exact ⟨by nlinarith, by nlinarith⟩
  | succ k ih =>
    intro y z hy hz heq
    have hp_dvd_sum : p ∣ 24 * y ^ 2 + b * z ^ 2 := by
      rw [heq, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
      exact ⟨(24 + b) * p ^ (2 * k) * p, by ring⟩
    have hpz : p ∣ z := by
      by_contra hndvd
      have hz0 : (z : ZMod p) ≠ 0 := by
        rwa [Ne, 𝓙                       ]
      have hcong : ((12 * y : ℕ) : ZMod p) ^ 2 = (-(6 * (b : ℤ)) : ZMod p) * ((z : ZMod p) ^ 2) := by
        have h0 : ((24 * y ^ 2 + b * z ^ 2 : ℕ) : ZMod p) = 0 :=
          (𝓙                        _ _).mpr hp_dvd_sum
        have h6 : (6 : ZMod p) * ((24 * y ^ 2 + b * z ^ 2 : ℕ) : ZMod p) = 0 := by
          rw [h0, mul_zero]
        push_cast at h6 ⊢
        linear_combination h6
      have hsq : IsSquare ((-(6 * (b : ℤ)) : ℤ) : ZMod p) := by
        refine ⟨((12 * y : ℕ) : ZMod p) * (z : ZMod p)⁻¹, ?_⟩
        rw [← sq, mul_pow, hcong, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
        push_cast; rfl
      have hne : legendreSym p (-(6 * (b : ℤ))) ≠ -1 := by
        intro heq
        rw [legendreSym.eq_neg_one_iff] at heq
        exact heq hsq
      exact hne hleg
    have hpy : p ∣ y := by
      obtain ⟨z', rfl⟩ := hpz
      have h1 : p ∣ 24 * y ^ 2 := by
        have : 24 * y ^ 2 + b * (p * z') ^ 2 = 24 * y ^ 2 + p * (b * p * z' ^ 2) := by ring
        rw [this] at hp_dvd_sum
        exact (𝒶                ⟨b * p * z' ^ 2, by ring⟩).mp hp_dvd_sum
      have h2 : p ∣ y ^ 2 := (hp.dvd_mul.mp h1).resolve_left hp24
      exact hp.dvd_of_dvd_pow h2
    obtain ⟨y', rfl⟩ := hpy
    obtain ⟨z', rfl⟩ := hpz
    have hy' : 0 < y' := 𝓂                  (by rintro rfl; omega)
    have hz' : 0 < z' := 𝓂                  (by rintro rfl; omega)
    have heq' : 24 * y' ^ 2 + b * z' ^ 2 = (24 + b) * p ^ (2 * k) := by
      have hp2pos : 0 < p ^ 2 := by have := hp.pos; positivity
      refine 𝓌                   hp2pos ?_
      have hpow : p ^ (2 * (k + 1)) = p ^ 2 * p ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
      rw [hpow] at heq
      calc p ^ 2 * (24 * y' ^ 2 + b * z' ^ 2)
          = 24 * (p * y') ^ 2 + b * (p * z') ^ 2 := by ring
        _ = (24 + b) * (p ^ 2 * p ^ (2 * k)) := heq
        _ = p ^ 2 * ((24 + b) * p ^ (2 * k)) := by ring
    obtain ⟨hy_eq, hz_eq⟩ := ih y' z' hy' hz' heq'
    rw [hy_eq, hz_eq, pow_succ']
    exact ⟨rfl, rfl⟩

set_option maxHeartbeats 400000 in
lemma forward_relation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ParityIdentity a b) :
    24 * b = a * (24 + b) := by
  have hsol := (parityIdentity_iff_solSet a b hb).mp h
  have hcop : IsCoprime (-1 : ℤ) ((24 * b : ℕ) : ℤ) := ⟨-1, 0, by norm_num⟩
  obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 1 (by omega : 24 * b ≠ 0) hcop
  have hp2 : 2 ≤ p := hp.two_le
  have hsq_k : ∀ k : ℕ, ∃ x : ℕ,
      24 * b * (x : ℤ) ^ 2 = a * (24 + b) * (p : ℤ) ^ (2 * k) + ((24 * b : ℤ) - a * (24 + b)) := by
    intro k
    have hp2k_mod : (24 * b : ℕ) ∣ p ^ (2 * k) - 1 := by
      have h1 : ((p : ℤ) ^ (2 * k)) ≡ (-1 : ℤ) ^ (2 * k) [ZMOD (24 * b : ℕ)] := hmod.pow (2 * k)
      have hneg : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [hneg] at h1
      have hdvd : ((24 * b : ℕ) : ℤ) ∣ (p : ℤ) ^ (2 * k) - 1 := 𝓊.mp                 h1.symm
      have hge : 1 ≤ p ^ (2 * k) := 𝓘              _ _ hp.pos
      have : ((p ^ (2 * k) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * k) - 1 := by
        rw [Nat.cast_sub hge]; push_cast; rfl
      rw [← this] at hdvd
      exact_mod_cast hdvd
    have hb_dvd : b ∣ p ^ (2 * k) - 1 := dvd_trans (dvd_mul_left b 24) hp2k_mod
    have h24_dvd : 24 ∣ p ^ (2 * k) - 1 := dvd_trans (dvd_mul_right 24 b) hp2k_mod
    set n := (p ^ (2 * k) - 1) / b + (p ^ (2 * k) - 1) / 24
    have hge : 1 ≤ p ^ (2 * k) := 𝓘              _ _ hp.pos
    have hbn : 24 * b * n + 24 + b = (24 + b) * p ^ (2 * k) := by
      have h1 : b * ((p ^ (2 * k) - 1) / b) = p ^ (2 * k) - 1 := 𝓢                   hb_dvd
      have h2 : 24 * ((p ^ (2 * k) - 1) / 24) = p ^ (2 * k) - 1 := 𝓢                   h24_dvd
      have h1' : b * ((p ^ (2 * k) - 1) / b) + 1 = p ^ (2 * k) := by omega
      have h2' : 24 * ((p ^ (2 * k) - 1) / 24) + 1 = p ^ (2 * k) := by omega
      calc 24 * b * n + 24 + b
          = 24 * (b * ((p ^ (2 * k) - 1) / b) + 1) + b * (24 * ((p ^ (2 * k) - 1) / 24) + 1) := by
            simp only [n]; ring
        _ = 24 * p ^ (2 * k) + b * p ^ (2 * k) := by rw [h1', h2']
        _ = (24 + b) * p ^ (2 * k) := by ring
    have hcard : (solSet b n).card = 1 := by
      have hset : solSet b n = {(p ^ k, p ^ k)} := by
        ext ⟨y, z⟩
        simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ,
          𝒽                   , Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, _, _, heq⟩
          rw [hbn] at heq
          exact unique_sol_of_inert_prime hb hp hmod k y z hy1 hz1 heq
        · rintro ⟨rfl, rfl⟩
          have hpk : 1 ≤ p ^ k := 𝓘              _ _ hp.pos
          have hsqp : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
          have hle : p ^ k ≤ 24 * b * n + 24 + b := by
            rw [hbn]
            have : p ^ k ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp.pos (by omega)
            nlinarith
          refine ⟨⟨⟨hpk, hle⟩, ⟨hpk, hle⟩⟩, ?_, ?_, ?_⟩
          · rw [hsqp]; exact hb_dvd
          · rw [hsqp]; exact h24_dvd
          · rw [hsqp, hbn]; ring
      rw [hset, 𝓈                    ]
    have hn := hsol n
    rw [hcard] at hn
    have hsq : IsSquare (a * n + 1) := by
      by_contra hnsq
      rw [if_neg hnsq] at hn
      norm_num at hn
    obtain ⟨x, hx⟩ := hsq
    refine ⟨x, ?_⟩
    have hx2 : (x : ℤ) ^ 2 = a * (n : ℤ) + 1 := by
      have : x * x = a * n + 1 := hx.symm
      have : (x : ℤ) * x = a * n + 1 := by exact_mod_cast this
      linarith [sq (x : ℤ)]
    have hbnZ : 24 * (b : ℤ) * n + 24 + b = (24 + b) * (p : ℤ) ^ (2 * k) := by
      exact_mod_cast hbn
    nlinarith
  set D : ℤ := (24 * b : ℤ) - a * (24 + b)
  by_contra hD
  have hD0 : D ≠ 0 := by intro heq; apply hD; linarith
  set k : ℕ := D.natAbs * p + 24 * b + 2
  obtain ⟨x₁, hx₁⟩ := hsq_k k
  obtain ⟨x₂, hx₂⟩ := hsq_k (k + 1)
  have hdiff : 24 * (b : ℤ) * ((x₂ : ℤ) - p * x₁) * ((x₂ : ℤ) + p * x₁) = D * (1 - (p : ℤ) ^ 2) := by
    have hpow : (p : ℤ) ^ (2 * (k + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
    rw [hpow] at hx₂
    nlinarith
  have hne0 : (x₂ : ℤ) - p * x₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hdiff
    have hp1 : (1 - (p : ℤ) ^ 2) ≠ 0 := by nlinarith
    exact hD0 ((mul_eq_zero.mp hdiff.symm).resolve_right hp1)
  have habs_ge : 1 ≤ |(x₂ : ℤ) - p * x₁| := by
    have : 0 < |(x₂ : ℤ) - p * x₁| := abs_pos.mpr hne0
    omega
  have hpk_ge : (D.natAbs : ℤ) ^ 2 * (p : ℤ) ^ 2 + (D.natAbs : ℤ) < (p : ℤ) ^ (2 * k) := by
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    have hk_lt_p : k < p ^ k := lt_of_lt_of_le hk_lt h2k
    have hsq_lt : k ^ 2 < p ^ (2 * k) := by
      calc k ^ 2 < (p ^ k) ^ 2 := by nlinarith
        _ = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hnat : D.natAbs ^ 2 * p ^ 2 + D.natAbs < k ^ 2 := by
      have h1 : D.natAbs ≤ D.natAbs * p := 𝓛                       D.natAbs hp.pos
      have hk_eq : k = D.natAbs * p + (24 * b + 2) := by rfl
      rw [hk_eq]
      have hexp : (D.natAbs * p + (24 * b + 2)) ^ 2 =
          D.natAbs ^ 2 * p ^ 2 + 2 * (24 * b + 2) * (D.natAbs * p) + (24 * b + 2) ^ 2 := by ring
      rw [hexp]
      have : 1 ≤ (24 * b + 2) ^ 2 := by nlinarith
      have : D.natAbs * p ≤ 2 * (24 * b + 2) * (D.natAbs * p) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact_mod_cast lt_trans hnat hsq_lt
  have hx1_big : (D.natAbs : ℤ) * ((p : ℤ) ^ 2 - 1) < 24 * (b : ℤ) * ((x₂ : ℤ) + p * x₁) := by
    have hx1_sq : (24 * b : ℤ) * (x₁ : ℤ) ^ 2 ≥ (p : ℤ) ^ (2 * k) + D := by
      have h1 : (a : ℤ) * (24 + b) ≥ 1 := by nlinarith
      have h2 : (p : ℤ) ^ (2 * k) ≥ 1 := one_le_pow₀ (by omega)
      nlinarith
    have hD_le : -(D.natAbs : ℤ) ≤ D := by
      have := neg_abs_le D
      rwa [← 𝓥                  D] at this
    have hx1_gt : (D.natAbs : ℤ) * (p : ℤ) < 24 * (b : ℤ) * (x₁ : ℤ) := by
      have hsq_lt : ((D.natAbs : ℤ) * (p : ℤ)) ^ 2 < (24 * (b : ℤ) * (x₁ : ℤ)) ^ 2 := by
        have h24b1 : (1 : ℤ) ≤ 24 * (b : ℤ) := by omega
        have hstep1 : ((D.natAbs : ℤ) * (p : ℤ)) ^ 2 < (24 * (b : ℤ)) * (x₁ : ℤ) ^ 2 := by
          nlinarith
        have hstep2 : (24 * (b : ℤ)) * (x₁ : ℤ) ^ 2 ≤ (24 * (b : ℤ) * (x₁ : ℤ)) ^ 2 := by
          have : (24 * (b : ℤ) * (x₁ : ℤ)) ^ 2 = (24 * (b : ℤ)) * ((24 * (b : ℤ)) * (x₁ : ℤ) ^ 2) := by ring
          rw [this]
          nlinarith [sq_nonneg (x₁ : ℤ)]
        linarith
      by_contra hle
      push_neg at hle
      have hnn : 0 ≤ 24 * (b : ℤ) * (x₁ : ℤ) := by positivity
      have hsq_le : (24 * (b : ℤ) * (x₁ : ℤ)) ^ 2 ≤ ((D.natAbs : ℤ) * (p : ℤ)) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self hnn hle
      linarith
    have hmul_p : (D.natAbs : ℤ) * (p : ℤ) ^ 2 < 24 * (b : ℤ) * ((p : ℤ) * (x₁ : ℤ)) := by
      nlinarith
    have hx2_nn : (0 : ℤ) ≤ (x₂ : ℤ) := 𝓦               x₂
    have hD_nn : (0 : ℤ) ≤ (D.natAbs : ℤ) := 𝓦               D.natAbs
    nlinarith
  have hbound : |D * (1 - (p : ℤ) ^ 2)| < |24 * (b : ℤ) * ((x₂ : ℤ) - p * x₁) * ((x₂ : ℤ) + p * x₁)| := by
    rw [abs_mul, abs_mul, abs_mul]
    have h24b : |24 * (b : ℤ)| = 24 * (b : ℤ) := abs_of_pos (by positivity)
    have hsum : |(x₂ : ℤ) + p * x₁| = (x₂ : ℤ) + p * x₁ := abs_of_nonneg (by positivity)
    have h1p : |1 - (p : ℤ) ^ 2| = (p : ℤ) ^ 2 - 1 := by
      rw [abs_of_neg (by nlinarith)]; ring
    rw [h24b, hsum, h1p, ← 𝓥                  D]
    calc (D.natAbs : ℤ) * ((p : ℤ) ^ 2 - 1)
        < 24 * (b : ℤ) * ((x₂ : ℤ) + p * x₁) := hx1_big
      _ = 24 * (b : ℤ) * 1 * ((x₂ : ℤ) + p * x₁) := by ring
      _ ≤ 24 * (b : ℤ) * |(x₂ : ℤ) - p * x₁| * ((x₂ : ℤ) + p * x₁) := by
          have hpos1 : 0 ≤ 24 * (b : ℤ) := by positivity
          have hpos2 : 0 ≤ (x₂ : ℤ) + p * x₁ := by positivity
          have := mul_le_mul_of_nonneg_left habs_ge hpos1
          exact mul_le_mul_of_nonneg_right this hpos2
  rw [hdiff] at hbound
  exact lt_irrefl _ hbound

lemma forward_direction {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ParityIdentity a b) :
    (a, b) ∈ ({(6, 8), (8, 12), (12, 24), (15, 40), (16, 48), (20, 120), (21, 168)} :
      Finset (ℕ × ℕ)) := by
  have hrel := forward_relation ha hb h
  have ha_lt : a < 24 := by nlinarith
  have hnot1 : ∀ a' b', ¬ IsSquare (a' + 1) → ¬ IsSquare (b' + 1) → ¬ ParityIdentity a' b' := by
    intro a' b' hna hnb hid
    have h1 := hid 1
    have hsum : squareSum a' 1 = 1 := by
      have h0 : IsSquare (a' * 0 + 1) := ⟨1, by simp⟩
      have h1' : ¬ IsSquare (a' * 1 + 1) := by simpa using hna
      have hp1 : partitionCount 1 = 1 := by
        rw [partitionCount, Fintype.card_eq_one_iff]
        refine ⟨⟨{1}, by simp, by simp⟩, fun p => ?_⟩
        ext
        have hsum := p.parts_sum
        have hpos : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
        by_cases h0 : p.parts = 0
        · rw [h0] at hsum; simp at hsum
        · obtain ⟨a, ha⟩ := 𝓑                              h0
          obtain ⟨t, ht⟩ := 𝓲                           ha
          rw [ht, 𝓯                ] at hsum
          have ha1 : a = 1 := by have := hpos a ha; omega
          have ht0 : t = 0 := by
            by_cases ht0 : t = 0
            · exact ht0
            · obtain ⟨c, hc⟩ := 𝓑                              ht0
              have hc1 : 1 ≤ c := hpos c (by rw [ht]; exact 𝓰                        hc)
              have hle : c ≤ t.sum := 𝓱                      hc
              omega
          rw [ht, ha1, ht0]; rfl
      have hfilt : (𝓀            2).filter (fun k => IsSquare (a' * k + 1)) = {0} := by
        ext k
        simp only [𝒜                , 𝒹               , 𝒽                   ]
        constructor
        · rintro ⟨hk, hsq⟩
          interval_cases k
          · rfl
          · exact absurd hsq h1'
        · rintro rfl
          exact ⟨by omega, h0⟩
      rw [squareSum, hfilt, 𝓜                   , Nat.sub_zero, hp1]
    rw [hsum] at h1
    simp only [Nat.one_mod, true_iff, mul_one] at h1
    exact hnb h1
  have hnsq : ∀ m k : ℕ, k * k < m → m < (k + 1) * (k + 1) → ¬ IsSquare m := by
    rintro m k h1 h2 ⟨r, hr⟩
    have : r ≤ k ∨ k + 1 ≤ r := by omega
    rcases this with h | h <;> nlinarith
  interval_cases a
  all_goals
    try omega
  · have hb_eq : b = 8 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 12 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 24 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 40 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 48 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 72 := by omega
    subst hb_eq
    exfalso
    exact hnot1 18 72 (hnsq 19 4 (by norm_num) (by norm_num)) (hnsq 73 8 (by norm_num) (by norm_num)) h
  · have hb_eq : b = 120 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 168 := by omega
    subst hb_eq; decide
  · have hb_eq : b = 264 := by omega
    subst hb_eq
    exfalso
    exact hnot1 22 264 (hnsq 23 4 (by norm_num) (by norm_num)) (hnsq 265 16 (by norm_num) (by norm_num)) h
  · have hb_eq : b = 552 := by omega
    subst hb_eq
    exfalso
    exact hnot1 23 552 (hnsq 24 4 (by norm_num) (by norm_num)) (hnsq 553 23 (by norm_num) (by norm_num)) h

/-! ### Part 4: Backward direction for all seven pairs -/

lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (f * f).coeff n = if n % 2 = 0 then f.coeff (n / 2) else 0 := by
  rw [coeff_mul, 𝒱                                             (fun i j => f.coeff i * f.coeff j)]
  have hsplit := (𝓎                                    (𝓀            (n + 1))
    (fun k => k = n - k) (fun k => f.coeff k * f.coeff (n - k))).symm
  rw [hsplit]
  have hzero : ∑ k ∈ (𝓀            (n + 1)).filter (fun k => ¬ k = n - k),
      f.coeff k * f.coeff (n - k) = 0 := by
    refine 𝓚                     (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [𝒜                , 𝒹               ] at hk
      rw [𝓔                (by omega), mul_comm (f.coeff (n - k))]
      exact CharTwo.add_self_eq_zero _
    · intro k hk _
      simp only [𝒜                ] at hk
      exact Ne.symm hk.2
    · intro k hk
      simp only [𝒜                , 𝒹               ] at hk ⊢
      refine ⟨by omega, ?_⟩
      rw [𝓔                (by omega)]
      exact Ne.symm hk.2
    · intro k hk
      simp only [𝒜                , 𝒹               ] at hk
      exact 𝓔                (by omega)
  rw [hzero, add_zero]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev]
    have hset : (𝓀            (n + 1)).filter (fun k => k = n - k) = {n / 2} := by
      ext k
      simp only [𝒜                , 𝒹               , 𝒽                   ]
      omega
    rw [hset, 𝓜                   ]
    have hsub : n - n / 2 = n / 2 := by omega
    rw [hsub]
    have hsq : ∀ x : ZMod 2, x * x = x := by decide
    exact hsq _
  · rw [if_neg hev]
    have hset : (𝓀            (n + 1)).filter (fun k => k = n - k) = ∅ := by
      ext k
      simp only [𝒜                , 𝒹               , 𝓃                  , iff_false]
      omega
    rw [hset, 𝓷               ]

lemma sqSeries_12_eq_sq : sqSeries 12 = sqSeries 24 * sqSeries 24 := by
  ext n
  rw [coeff_sq_zmod2, coeff_sqSeries]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev, coeff_sqSeries]
    have hiff : IsSquare (12 * n + 1) ↔ IsSquare (24 * (n / 2) + 1) := by
      have : 12 * n + 1 = 24 * (n / 2) + 1 := by omega
      rw [this]
    by_cases h : IsSquare (24 * (n / 2) + 1)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  · rw [if_neg hev, if_neg]
    rintro ⟨r, hr⟩
    have hmod8 : (r * r) % 8 = 1 ∨ (r * r) % 8 = 0 ∨ (r * r) % 8 = 4 := by
      have : (r * r) % 8 = (r % 8) * (r % 8) % 8 := 𝒸           r r 8
      have hlt : r % 8 < 8 := 𝒾          r (by omega)
      interval_cases (r % 8) <;> omega
    omega

lemma sqSeries_6_eq_sq_12 : sqSeries 6 = sqSeries 12 * sqSeries 12 := by
  ext n
  rw [coeff_sq_zmod2, coeff_sqSeries]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev, coeff_sqSeries]
    have hiff : IsSquare (6 * n + 1) ↔ IsSquare (12 * (n / 2) + 1) := by
      have : 6 * n + 1 = 12 * (n / 2) + 1 := by omega
      rw [this]
    by_cases h : IsSquare (12 * (n / 2) + 1)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  · rw [if_neg hev, if_neg]
    rintro ⟨r, hr⟩
    have hmod4 : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
      have : (r * r) % 4 = (r % 4) * (r % 4) % 4 := 𝒸           r r 4
      have hlt : r % 4 < 4 := 𝒾          r (by omega)
      interval_cases (r % 4) <;> omega
    omega

lemma parityIdentity_12_24 : ParityIdentity 12 24 :=
  (parityIdentity_iff_sqSeries_mul 12 24).mpr sqSeries_12_eq_sq

/-! #### Pair (8, 12): 2*y^2 + z^2 = 3*M with 3 ∤ y -/

def S2 (M : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (3 * M)) ×ˢ (𝒵          1 (3 * M))).filter
    (fun p => 2 * p.1 ^ 2 + p.2 ^ 2 = 3 * M ∧ ¬ 3 ∣ p.1)

noncomputable def T2 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((𝒵          (1 : ℤ) M) ×ˢ (𝒵          (-(M : ℤ)) M)).filter
    (fun p => p.1 ^ 2 + 2 * p.2 ^ 2 = M ∧ ¬ (3 : ℤ) ∣ (p.1 + p.2))

lemma card_S2_eq_card_T2 (M : ℕ) (hM : M % 2 = 1) : (S2 M).card = (T2 M).card := by
  symm
  refine 𝒴              
    (fun p _ => ((p.1 + p.2).natAbs, (p.1 - 2 * p.2).natAbs)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [T2, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, _⟩, heq, h3⟩ := hp
    have hne1 : u + v ≠ 0 := fun h => h3 (by rw [h]; exact dvd_zero 3)
    have hne2 : u - 2 * v ≠ 0 := by
      intro h
      have : u = 2 * v := by omega
      rw [this] at heq
      omega
    have hsumZ : 2 * ((u + v).natAbs : ℤ) ^ 2 + ((u - 2 * v).natAbs : ℤ) ^ 2 = 3 * (M : ℤ) := by
      rw [𝒬            , 𝒬            ]
      linarith
    have hsum : 2 * (u + v).natAbs ^ 2 + (u - 2 * v).natAbs ^ 2 = 3 * M := by
      exact_mod_cast hsumZ
    have h1 : 1 ≤ (u + v).natAbs := 𝒯.mpr              hne1
    have h2 : 1 ≤ (u - 2 * v).natAbs := 𝒯.mpr              hne2
    simp only [S2, 𝒜                , 𝒞                 , 𝒥             ]
    refine ⟨⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩⟩, hsum, ?_⟩
    intro hdvd
    apply h3
    exact 𝓅.mpr               hdvd
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
    simp only [T2, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨habs1, habs2⟩ := hpair
    have h1 := 𝒦.mp                        habs1
    have h2 := 𝒦.mp                        habs2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · ext <;> omega
    · exfalso
      have h3div : (3 : ℤ) ∣ 2 * (u₁ + v₁) := by
        have : 2 * (u₁ + v₁) = 3 * (u₁ + v₂) := by omega
        exact ⟨u₁ + v₂, this⟩
      exact hp₁.2.2 (by omega)
    · exfalso
      have h3div : (3 : ℤ) ∣ 2 * (u₁ + v₁) := by
        have : 2 * (u₁ + v₁) = 3 * (u₁ - v₂) := by omega
        exact ⟨u₁ - v₂, this⟩
      exact hp₁.2.2 (by omega)
    · exfalso; omega
  · intro ⟨y, z⟩ hp
    simp only [S2, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, heq, h3y⟩ := hp
    have h3z : ¬ 3 ∣ z := by
      intro hz3
      have h1 : 3 ∣ 2 * y ^ 2 := by
        have : 3 ∣ 3 * M := dvd_mul_right 3 M
        rw [← heq] at this
        exact (𝒶                (dvd_trans hz3 (dvd_pow_self z (by omega)))).mp this
      have h2 : 3 ∣ y ^ 2 := (𝓏                 𝒲               |>.mp h1).resolve_left (by decide)
      exact h3y (𝒪                        𝒲               h2)
    set z' : ℤ := if y % 3 = z % 3 then (z : ℤ) else -(z : ℤ)
    have hdiv3 : (3 : ℤ) ∣ (y : ℤ) - z' := by
      simp only [z']
      split_ifs with hmod <;> omega
    have hdiv3' : (3 : ℤ) ∣ 2 * (y : ℤ) + z' := by omega
    set u₀ : ℤ := (2 * (y : ℤ) + z') / 3
    set v₀ : ℤ := ((y : ℤ) - z') / 3
    have hu₀ : 3 * u₀ = 2 * (y : ℤ) + z' := 𝒢                    hdiv3'
    have hv₀ : 3 * v₀ = (y : ℤ) - z' := 𝒢                    hdiv3
    have hquad : u₀ ^ 2 + 2 * v₀ ^ 2 = (M : ℤ) := by
      have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
      have heqZ : 2 * (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * (M : ℤ) := by exact_mod_cast heq
      have h9 : (3 * u₀) ^ 2 + 2 * (3 * v₀) ^ 2 = 3 * (2 * (y : ℤ) ^ 2 + z' ^ 2) := by
        rw [hu₀, hv₀]; ring
      rw [hz'2, heqZ] at h9
      linarith
    have hu0_ne : u₀ ≠ 0 := by
      intro h0; rw [h0] at hquad; omega
    set s : ℤ := if 0 < u₀ then 1 else -1
    refine ⟨(s * u₀, s * v₀), ?_, ?_⟩
    · simp only [T2, 𝒜                , 𝒞                 , 𝒥             ]
      have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
      have hpos : 1 ≤ s * u₀ := by simp only [s]; split_ifs <;> omega
      have hq : (s * u₀) ^ 2 + 2 * (s * v₀) ^ 2 = (M : ℤ) := by
        calc (s * u₀) ^ 2 + 2 * (s * v₀) ^ 2 = s ^ 2 * (u₀ ^ 2 + 2 * v₀ ^ 2) := by ring
          _ = (M : ℤ) := by rw [hs2, one_mul, hquad]
      refine ⟨⟨⟨hpos, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hq, ?_⟩
      intro hdvd
      have hsum : s * u₀ + s * v₀ = s * (y : ℤ) := by
        have h : u₀ + v₀ = (y : ℤ) := by omega
        rw [← h]; ring
      rw [hsum] at hdvd
      have h3y' : (3 : ℤ) ∣ (y : ℤ) := by
        simp only [s] at hdvd; split_ifs at hdvd <;> omega
      exact h3y (by exact_mod_cast h3y')
    · ext
      · dsimp
        have hsum : s * u₀ + s * v₀ = s * (y : ℤ) := by
          have h : u₀ + v₀ = (y : ℤ) := by omega
          rw [← h]; ring
        rw [hsum, 𝒻             ]
        have : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
        rw [this, one_mul, 𝓇                 ]
      · dsimp
        have hdiff : s * u₀ - 2 * (s * v₀) = s * z' := by
          have h : u₀ - 2 * v₀ = z' := by omega
          rw [← h]; ring
        rw [hdiff, 𝒻             ]
        have hs1 : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
        have hz1 : z'.natAbs = z := by simp only [z']; split_ifs <;> simp
        rw [hs1, one_mul, hz1]

lemma card_S2_mod_two_of_not_dvd_three (M : ℕ) (hM : M % 2 = 1) (h3 : ¬ 3 ∣ M) :
    (S2 M).card % 2 = if IsSquare M then 1 else 0 := by
  rw [card_S2_eq_card_T2 M hM]
  have hinv := card_mod_two_of_involution (T2 M) (fun p => (p.1, -p.2))
    (by
      intro ⟨u, v⟩ hp
      simp only [T2, 𝒜                , 𝒞                 , 𝒥             ] at hp ⊢
      refine ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by linarith, ?_⟩
      intro hdvd
      have h3M : (3 : ℤ) ∣ (M : ℤ) := by
        have : (M : ℤ) = (u - v) * (u + v) + 3 * v ^ 2 := by linarith [hp.2.1]
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left hdvd _) (dvd_mul_right 3 _)
      exact h3 (by exact_mod_cast h3M))
    (by intro ⟨u, v⟩ _; simp)
  rw [hinv]
  by_cases hsq : IsSquare M
  · rw [if_pos hsq]
    obtain ⟨r, hr⟩ := hsq
    have hrpos : 0 < r := 𝓂                  (by rintro rfl; omega)
    have hr3 : ¬ 3 ∣ r := fun h => h3 (by rw [hr]; exact dvd_mul_of_dvd_left h r)
    have hset : (T2 M).filter (fun p => (p.1, -p.2) = p) = {((r : ℤ), 0)} := by
      ext ⟨u, v⟩
      simp only [T2, 𝒜                , 𝒞                 , 𝒥             ,
        𝒽                   , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, _⟩, heq, _⟩, _, hv⟩
        have hv0 : v = 0 := by omega
        subst hv0
        have hu2 : u ^ 2 = (r : ℤ) ^ 2 := by
          have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
          linarith
        exact ⟨by nlinarith, rfl⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by omega⟩⟩, ?_, ?_⟩, trivial, by simp⟩
        · have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
          linarith
        · simpa using (show ¬ (3 : ℤ) ∣ (r : ℤ) from by exact_mod_cast hr3)
    rw [hset, 𝓈                    ]
  · rw [if_neg hsq]
    have hset : (T2 M).filter (fun p => (p.1, -p.2) = p) = ∅ := by
      ext ⟨u, v⟩
      simp only [T2, 𝒜                , 𝒞                 , 𝒥             ,
        𝓃                  , iff_false, Prod.mk.injEq, not_and]
      rintro ⟨⟨⟨hu1, _⟩, _⟩, heq, _⟩ _ hv
      have hv0 : v = 0 := by omega
      subst hv0
      apply hsq
      refine ⟨u.natAbs, ?_⟩
      have : (u.natAbs : ℤ) * u.natAbs = M := by rw [← sq, 𝒬            ]; linarith
      exact_mod_cast this.symm
    rw [hset, 𝓉                ]

lemma card_S2_three_mul (M : ℕ) (hM : M % 2 = 1) : (S2 (3 * M)).card = (S2 M).card := by
  rw [card_S2_eq_card_T2 (3 * M) (by omega)]
  refine 𝒴               (fun p _ => (p.2.natAbs, p.1.natAbs)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [T2, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, _⟩, heq, h3⟩ := hp
    have h3v : ¬ (3 : ℤ) ∣ v := by
      intro hv3
      have h3u2 : (3 : ℤ) ∣ u ^ 2 := by
        have : u ^ 2 = 3 * (M : ℤ) - 2 * v ^ 2 := by push_cast at heq; linarith
        rw [this]
        exact dvd_sub (dvd_mul_right 3 _) (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v (by omega))) 2)
      have h3u : (3 : ℤ) ∣ u := 𝓁.dvd_of_dvd_pow               h3u2
      exact h3 (dvd_add h3u hv3)
    have hvne : v ≠ 0 := fun h => h3v (by rw [h]; exact dvd_zero 3)
    have hsumZ : 2 * (v.natAbs : ℤ) ^ 2 + (u.natAbs : ℤ) ^ 2 = 3 * (M : ℤ) := by
      rw [𝒬            , 𝒬            ]
      push_cast at heq
      linarith
    have hsum : 2 * v.natAbs ^ 2 + u.natAbs ^ 2 = 3 * M := by exact_mod_cast hsumZ
    simp only [S2, 𝒜                , 𝒞                 , 𝒥             ]
    refine ⟨⟨⟨𝒯.mpr              hvne, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hsum, ?_⟩
    intro hdvd
    exact h3v (𝓅.mpr               hdvd)
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
    simp only [T2, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
    simp only [Prod.mk.injEq] at hpair
    have hu : u₁ = u₂ := by omega
    subst hu
    rcases 𝒦.mp                        hpair.1 with rfl | hneg
    · rfl
    · exfalso
      have hmod : (3 : ℤ) ∣ (u₁ - v₁) * (u₁ + v₁) := by
        have : (u₁ - v₁) * (u₁ + v₁) = 3 * (M : ℤ) - 3 * v₁ ^ 2 := by
          push_cast at hp₁; linarith [hp₁.2.1]
        rw [this]; exact ⟨(M : ℤ) - v₁ ^ 2, by ring⟩
      have h3neg : (3 : ℤ) ∣ u₁ - v₁ := by
        rcases (𝓁.dvd_or_dvd               hmod) with h1 | h2
        · exact h1
        · exact absurd h2 hp₁.2.2
      have : u₁ + v₂ = u₁ - v₁ := by omega
      rw [← this] at h3neg
      exact hp₂.2.2 h3neg
  · intro ⟨y, z⟩ hp
    simp only [S2, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, heq, h3y⟩ := hp
    have h3z : ¬ 3 ∣ z := by
      intro hz3
      have h1 : 3 ∣ 2 * y ^ 2 := by
        have : 3 ∣ 3 * M := dvd_mul_right 3 M
        rw [← heq] at this
        exact (𝒶                (dvd_trans hz3 (dvd_pow_self z (by omega)))).mp this
      have h2 : 3 ∣ y ^ 2 := (𝓏                 𝒲               |>.mp h1).resolve_left (by decide)
      exact h3y (𝒪                        𝒲               h2)
    set v : ℤ := if z % 3 = y % 3 then (y : ℤ) else -(y : ℤ)
    refine ⟨((z : ℤ), v), ?_, ?_⟩
    · simp only [T2, 𝒜                , 𝒞                 , 𝒥             ]
      have hv2 : v ^ 2 = (y : ℤ) ^ 2 := by simp only [v]; split_ifs <;> ring
      have heqZ : (z : ℤ) ^ 2 + 2 * v ^ 2 = (3 * M : ℕ) := by
        rw [hv2]; push_cast; exact_mod_cast (by linarith : z ^ 2 + 2 * y ^ 2 = 3 * M)
      refine ⟨⟨⟨by omega, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, heqZ, ?_⟩
      simp only [v]
      split_ifs with hmod <;> omega
    · ext
      · dsimp; simp only [v]; split_ifs <;> simp
      · rfl

lemma card_S2_mod_two (M : ℕ) (hM : M % 8 = 1) :
    (S2 M).card % 2 = if IsSquare M then 1 else 0 := by
  have hgen : ∀ n : ℕ, n % 2 = 1 →
      ∃ k M₀, n = 3 ^ k * M₀ ∧ ¬ 3 ∣ M₀ ∧ (S2 n).card % 2 = if IsSquare M₀ then 1 else 0 := by
    intro n
    induction n using 𝒿                       with
    | h n ih =>
      intro hn
      by_cases h3 : 3 ∣ n
      · obtain ⟨m, rfl⟩ := h3
        have hm_odd : m % 2 = 1 := by omega
        have hm_lt : m < 3 * m := by omega
        obtain ⟨k, M₀, hm_eq, h3M₀, hcard⟩ := ih m hm_lt hm_odd
        refine ⟨k + 1, M₀, ?_, h3M₀, ?_⟩
        · rw [pow_succ', mul_assoc, ← hm_eq]
        · rw [card_S2_three_mul m hm_odd, hcard]
      · refine ⟨0, n, by simp, h3, card_S2_mod_two_of_not_dvd_three n hn h3⟩
  obtain ⟨k, M₀, hMeq, h3M₀, hcard⟩ := hgen M (by omega)
  rw [hcard]
  have hiff : IsSquare M₀ ↔ IsSquare M := by
    constructor
    · rintro ⟨r, hr⟩
      have hM0_odd : M₀ % 2 = 1 := by
        by_contra hev
        have hM0_0 : M₀ % 2 = 0 := by omega
        have : M % 2 = 0 := by rw [hMeq, 𝒸          , hM0_0]; simp
        omega
      have hM0_8 : M₀ % 8 = 1 := by
        have hr_odd : r % 2 = 1 := by
          by_contra hev
          have hr0 : r % 2 = 0 := by omega
          have : (r * r) % 2 = 0 := by rw [𝒸          , hr0]
          omega
        have : (r * r) % 8 = (r % 8) * (r % 8) % 8 := 𝒸           r r 8
        have hlt : r % 8 < 8 := 𝒾          r (by omega)
        interval_cases (r % 8) <;> omega
      have h3k_8 : 3 ^ k % 8 = 1 := by
        have h1 : (3 ^ k * M₀) % 8 = 1 := by rwa [← hMeq]
        rw [𝒸          , hM0_8, mul_one, 𝓬          ] at h1
        exact h1
      have hk_even : k % 2 = 0 := by
        have hpow : ∀ j : ℕ, 3 ^ j % 8 = if j % 2 = 0 then 1 else 3 := by
          intro j
          induction j with
          | zero => decide
          | succ j ihj =>
            rw [pow_succ, 𝒸          , ihj]
            split_ifs <;> omega
        rw [hpow] at h3k_8
        split_ifs at h3k_8 with hev
        · exact hev
        · omega
      refine ⟨3 ^ (k / 2) * r, ?_⟩
      rw [hMeq, hr]
      have hk2 : 2 * (k / 2) = k := by omega
      calc 3 ^ k * (r * r) = 3 ^ (2 * (k / 2)) * (r * r) := by rw [hk2]
        _ = (3 ^ (k / 2) * 3 ^ (k / 2)) * (r * r) := by rw [pow_mul', sq]
        _ = (3 ^ (k / 2) * r) * (3 ^ (k / 2) * r) := by ring
    · rintro ⟨r, hr⟩
      have hpadic : ∀ j m r : ℕ, ¬ 3 ∣ m → 3 ^ j * m = r * r → IsSquare m := by
        intro j
        induction j using 𝒿                       with
        | h j ihj =>
          intro m r h3m heq
          rcases j with _ | _ | j
          · simp only [pow_zero, one_mul] at heq; exact ⟨r, heq⟩
          · exfalso
            have h3r : 3 ∣ r := 𝒪                        𝒲               (by
              rw [sq, ← heq]; exact dvd_mul_right 3 m)
            obtain ⟨r', rfl⟩ := h3r
            have : m = 3 * (r' * r') := by norm_num at heq; linarith
            exact h3m ⟨r' * r', this⟩
          · have h3r : 3 ∣ r := 𝒪                        𝒲               (by
              rw [sq, ← heq, pow_succ', pow_succ']; exact ⟨3 ^ j * (3 * m), by ring⟩)
            obtain ⟨r', rfl⟩ := h3r
            have heq' : 3 ^ j * m = r' * r' := by
              have : 9 * (3 ^ j * m) = 9 * (r' * r') := by
                rw [show 9 * (3 ^ j * m) = 3 ^ (j + 2) * m by rw [pow_add]; ring, heq]; ring
              omega
            exact ihj j (by omega) m r' h3m heq'
      exact hpadic k M₀ r h3M₀ (by rw [← hMeq, hr])
  by_cases h : IsSquare M₀
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

lemma parityIdentity_8_12 : ParityIdentity 8 12 := by
  rw [parityIdentity_iff_solSet 8 12 (by omega)]
  intro n
  have heq : (solSet 12 n).card = (S2 (8 * n + 1)).card := by
    refine 𝒴               (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro ⟨y, z⟩ hp
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, h12, h24, hsum⟩ := hp
      have hsum2 : 2 * y ^ 2 + z ^ 2 = 3 * (8 * n + 1) := by omega
      have h3y : ¬ 3 ∣ y := by
        intro h3
        obtain ⟨k, hk⟩ := h12
        have h3' : 3 ∣ y ^ 2 - 1 := dvd_trans ⟨4, by norm_num⟩ ⟨k, hk⟩
        have h3y2 : 3 ∣ y ^ 2 := dvd_trans h3 (dvd_pow_self y (by omega))
        have hy2ge : 1 ≤ y ^ 2 := by nlinarith
        omega
      simp only [S2, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, hsum2, h3y⟩
    · intro ⟨y, z⟩ hp
      simp only [S2, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hsum, h3y⟩ := hp
      have h3z : ¬ 3 ∣ z := by
        intro h3
        have h1 : 3 ∣ 2 * y ^ 2 := by
          have : 3 ∣ 3 * (8 * n + 1) := dvd_mul_right 3 _
          rw [← hsum] at this
          exact (𝒶                (dvd_trans h3 (dvd_pow_self z (by omega)))).mp this
        exact h3y (𝒪                        𝒲              
          ((𝓏                 𝒲               |>.mp h1).resolve_left (by decide)))
      have hyodd : y % 2 = 1 ∧ z % 2 = 1 := by
        have hmod8 : (2 * y ^ 2 + z ^ 2) % 8 = 3 := by omega
        have hy8 : y % 8 < 8 := 𝒾          y (by omega)
        have hz8 : z % 8 < 8 := 𝒾          z (by omega)
        have hpow : (2 * (y % 8) ^ 2 + (z % 8) ^ 2) % 8 = 3 := by
          simpa [𝓭          , 𝒸          , sq] using hmod8
        have hcase : (y % 8) % 2 = 1 ∧ (z % 8) % 2 = 1 := by
          interval_cases (y % 8) <;> interval_cases (z % 8) <;> simp_all
        omega
      have h3y' : y % 3 ≠ 0 := fun h => h3y (𝒩                      h)
      have h3z' : z % 3 ≠ 0 := fun h => h3z (𝒩                      h)
      have h12 : 12 ∣ y ^ 2 - 1 := by
        have hy12 : y % 12 < 12 := 𝒾          y (by omega)
        have h1 : (y ^ 2) % 12 = 1 := by
          have : (y ^ 2) % 12 = (y % 12) ^ 2 % 12 := by simp [sq, 𝒸          ]
          rw [this]
          have : (y % 12) % 2 = 1 := by omega
          have : (y % 12) % 3 ≠ 0 := by omega
          interval_cases (y % 12) <;> simp_all
        have hy2ge : 1 ≤ y ^ 2 := by nlinarith
        omega
      have h24 : 24 ∣ z ^ 2 - 1 := by
        have hz24 : z % 24 < 24 := 𝒾          z (by omega)
        have h1 : (z ^ 2) % 24 = 1 := by
          have : (z ^ 2) % 24 = (z % 24) ^ 2 % 24 := by simp [sq, 𝒸          ]
          rw [this]
          have : (z % 24) % 2 = 1 := by omega
          have : (z % 24) % 3 ≠ 0 := by omega
          interval_cases (z % 24) <;> simp_all
        have hz2ge : 1 ≤ z ^ 2 := by nlinarith
        omega
      refine ⟨(y, z), ?_, rfl⟩
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, h12, h24, by omega⟩
  rw [heq]
  exact card_S2_mod_two (8 * n + 1) (by omega)

lemma parityIdentity_6_8 : ParityIdentity 6 8 := by
  rw [parityIdentity_iff_sqSeries_mul]
  have h8 : sqSeries 8 = sqSeries 12 * sqSeries 24 :=
    (parityIdentity_iff_sqSeries_mul 8 12).mp parityIdentity_8_12
  calc sqSeries 6 = sqSeries 12 * sqSeries 12 := sqSeries_6_eq_sq_12
    _ = sqSeries 12 * (sqSeries 24 * sqSeries 24) := by rw [sqSeries_12_eq_sq]
    _ = (sqSeries 12 * sqSeries 24) * sqSeries 24 := by rw [mul_assoc]
    _ = sqSeries 8 * sqSeries 24 := by rw [← h8]

lemma parityIdentity_16_48 : ParityIdentity 16 48 := by
  rw [parityIdentity_iff_sqSeries_mul]
  have h8 : sqSeries 8 = sqSeries 12 * sqSeries 24 :=
    (parityIdentity_iff_sqSeries_mul 8 12).mp parityIdentity_8_12
  ext n
  have h2n := congrArg (fun f => f.coeff (2 * n)) h8
  have hlhs : (sqSeries 8).coeff (2 * n) = (sqSeries 16).coeff n := by
    rw [coeff_sqSeries, coeff_sqSeries]
    have : 8 * (2 * n) + 1 = 16 * n + 1 := by ring
    rw [this]
  rw [hlhs] at h2n
  rw [h2n, coeff_mul, coeff_mul]
  rw [𝒱                                             (fun i j => (sqSeries 12).coeff i * (sqSeries 24).coeff j),
    𝒱                                             (fun i j => (sqSeries 48).coeff i * (sqSeries 24).coeff j)]
  have heven_sum :
      ∑ k ∈ 𝓀            (2 * n + 1), (sqSeries 12).coeff k * (sqSeries 24).coeff (2 * n - k) =
      ∑ j ∈ 𝓀            (n + 1), (sqSeries 12).coeff (2 * j) * (sqSeries 24).coeff (2 * (n - j)) := by
    rw [← 𝓎                                    (𝓀            (2 * n + 1)) (fun k => k % 2 = 0)]
    have hodd_zero :
        ∑ k ∈ (𝓀            (2 * n + 1)).filter (fun k => ¬ k % 2 = 0),
          (sqSeries 12).coeff k * (sqSeries 24).coeff (2 * n - k) = 0 := by
      apply 𝓶                 
      intro k hk
      simp only [𝒜                ] at hk
      rw [sqSeries_12_eq_sq, coeff_sq_zmod2, if_neg hk.2, zero_mul]
    rw [hodd_zero, add_zero]
    refine 𝓴               (fun k => k / 2) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝒜                , 𝒹               ] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [𝓖             , 𝒜                ] at hk₁ hk₂
      dsimp only at heq
      omega
    · intro j hj
      simp only [𝓖             , 𝒹               ] at hj
      refine ⟨2 * j, ?_, by dsimp; omega⟩
      simp only [𝓖             , 𝒜                , 𝒹               ]
      omega
    · intro k hk
      simp only [𝒜                ] at hk
      have h1 : 2 * (k / 2) = k := by omega
      have h2 : 2 * (n - k / 2) = 2 * n - k := by omega
      rw [h1, h2]
  rw [heven_sum]
  have h12_24 : ∀ j, (sqSeries 12).coeff (2 * j) = (sqSeries 24).coeff j := by
    intro j
    rw [coeff_sqSeries, coeff_sqSeries]
    have : 12 * (2 * j) + 1 = 24 * j + 1 := by ring
    rw [this]
  have h24_48 : ∀ j, (sqSeries 24).coeff (2 * j) = (sqSeries 48).coeff j := by
    intro j
    rw [coeff_sqSeries, coeff_sqSeries]
    have : 24 * (2 * j) + 1 = 48 * j + 1 := by ring
    rw [this]
  have hsum2 :
      ∑ j ∈ 𝓀            (n + 1), (sqSeries 12).coeff (2 * j) * (sqSeries 24).coeff (2 * (n - j)) =
      ∑ j ∈ 𝓀            (n + 1), (sqSeries 24).coeff j * (sqSeries 48).coeff (n - j) := by
    refine 𝓓                rfl fun j _ => ?_
    rw [h12_24, h24_48]
  rw [hsum2,
    ← 𝒱                                             (fun i j => (sqSeries 24).coeff i * (sqSeries 48).coeff j),
    ← 𝒱                                             (fun i j => (sqSeries 48).coeff i * (sqSeries 24).coeff j)]
  rw [← coeff_mul, ← coeff_mul, mul_comm]

lemma int_sq_emod_two (x : ℤ) : (x ^ 2) % 2 = x % 2 := by
  have : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases this with h | h <;> simp [sq, 𝒳           , h]

lemma int_odd_sq_emod_eight (x : ℤ) (hx : x % 2 = 1) : (x ^ 2) % 8 = 1 := by
  have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [sq, 𝒳           , h]

lemma int_emod_two_of_natAbs {x : ℤ} (h : x.natAbs % 2 = 1) : x % 2 = 1 := by omega

lemma int_natAbs_emod_two_of_emod_two {x : ℤ} (h : x % 2 = 1) : x.natAbs % 2 = 1 := by omega

lemma six_dvd_sub_of_odd_mod_three {y z : ℕ} (hy2 : y % 2 = 1) (hz2 : z % 2 = 1)
    (hy3 : y % 3 ≠ 0) (hz3 : z % 3 ≠ 0) :
    (6 : ℤ) ∣ (y : ℤ) - (if y % 3 = z % 3 then (z : ℤ) else -(z : ℤ)) := by
  have hy6 : y % 6 = 1 ∨ y % 6 = 5 := by omega
  have hz6 : z % 6 = 1 ∨ z % 6 = 5 := by omega
  rcases hy6 with h1 | h1 <;> rcases hz6 with h2 | h2 <;> split_ifs <;> omega

lemma nat_odd_of_two_dvd_sq_sub_one {y : ℕ} (hy : 1 ≤ y) (h : 2 ∣ y ^ 2 - 1) : y % 2 = 1 := by
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hmod : (y ^ 2) % 2 = 1 := by omega
  have : (y ^ 2) % 2 = (y % 2) ^ 2 % 2 := by simp [sq, 𝒸          ]
  rw [this] at hmod
  have : y % 2 < 2 := 𝒾          y (by omega)
  interval_cases (y % 2) <;> simp_all

lemma nat_odd_sq_mod_eight {y : ℕ} (h : y % 2 = 1) : (y ^ 2) % 8 = 1 := by
  have : (y ^ 2) % 8 = (y % 8) ^ 2 % 8 := by simp [sq, 𝒸          ]
  rw [this]
  have hlt : y % 8 < 8 := 𝒾          y (by omega)
  have h2 : (y % 8) % 2 = 1 := by omega
  interval_cases (y % 8) <;> simp_all

lemma nat_sq_mod_three {y : ℕ} (h : y % 3 ≠ 0) : (y ^ 2) % 3 = 1 := by
  have : (y ^ 2) % 3 = (y % 3) ^ 2 % 3 := by simp [sq, 𝒸          ]
  rw [this]
  have hlt : y % 3 < 3 := 𝒾          y (by omega)
  interval_cases (y % 3) <;> simp_all

lemma int_3sq_5sq_emod_two (x y : ℤ) : (3 * x ^ 2 + 5 * y ^ 2) % 2 = (x + y) % 2 := by
  rw [𝒷           , 𝒳            3, 𝒳            5, int_sq_emod_two, int_sq_emod_two]
  omega

lemma int_3sq_5sq_odd_emod_eight {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    (3 * x ^ 2 + 5 * y ^ 2) % 8 = 0 := by
  rw [𝒷           , 𝒳            3, 𝒳            5,
    int_odd_sq_emod_eight x hx, int_odd_sq_emod_eight y hy]
  norm_num

lemma int_sign_of_four_dvd_sub {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (h4 : (4 : ℤ) ∣ a - b) :
    let b' : ℤ := if a.natAbs % 4 = b.natAbs % 4 then (b.natAbs : ℤ) else -(b.natAbs : ℤ)
    ((a.natAbs : ℤ) = a ∧ b' = b) ∨ ((a.natAbs : ℤ) = -a ∧ b' = -b) := by
  intro b'
  have h1 : a = (a.natAbs : ℤ) ∨ a = -(a.natAbs : ℤ) := 𝓋             a
  have h2 : b = (b.natAbs : ℤ) ∨ b = -(b.natAbs : ℤ) := 𝓋             b
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [b'] <;> split_ifs <;> omega

lemma int_sign_of_four_dvd_add {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (h4 : (4 : ℤ) ∣ a + b) :
    let b' : ℤ := if a.natAbs % 4 = b.natAbs % 4 then -(b.natAbs : ℤ) else (b.natAbs : ℤ)
    ((a.natAbs : ℤ) = a ∧ b' = b) ∨ ((a.natAbs : ℤ) = -a ∧ b' = -b) := by
  intro b'
  have h1 : a = (a.natAbs : ℤ) ∨ a = -(a.natAbs : ℤ) := 𝓋             a
  have h2 : b = (b.natAbs : ℤ) ∨ b = -(b.natAbs : ℤ) := 𝓋             b
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [b'] <;> split_ifs <;> omega

lemma int_sign_of_three_dvd_sub {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (h3 : (3 : ℤ) ∣ a - b) :
    let b' : ℤ := if a.natAbs % 3 = b.natAbs % 3 then (b.natAbs : ℤ) else -(b.natAbs : ℤ)
    ((a.natAbs : ℤ) = a ∧ b' = b) ∨ ((a.natAbs : ℤ) = -a ∧ b' = -b) := by
  intro b'
  have h1 : a = (a.natAbs : ℤ) ∨ a = -(a.natAbs : ℤ) := 𝓋             a
  have h2 : b = (b.natAbs : ℤ) ∨ b = -(b.natAbs : ℤ) := 𝓋             b
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [b'] <;> split_ifs <;> omega

/-! #### Pair (21, 168): y^2 + 7*z^2 = 8*M with y, z odd -/

def S7 (M : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (8 * M)) ×ˢ (𝒵          1 (8 * M))).filter
    (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 ^ 2 + 7 * p.2 ^ 2 = 8 * M)

noncomputable def T7 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((𝒵          (1 : ℤ) M) ×ˢ (𝒵          (-(M : ℤ)) M)).filter
    (fun p => p.1 ^ 2 + 7 * p.2 ^ 2 = M)

lemma card_S7_odd (M : ℕ) (hM : M % 2 = 1) (h7 : ¬ 7 ∣ M) :
    (S7 M).card % 2 = if IsSquare M then 1 else 0 := by
  have hbij : (S7 M).card = (T7 M).card := by
    symm
    refine 𝒴              
      (fun p _ => ((p.1 + 7 * p.2).natAbs, (p.1 - p.2).natAbs)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [T7, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hu1, _⟩, _⟩, heq⟩ := hp
      have hpar : (u + 7 * v) % 2 = 1 ∧ (u - v) % 2 = 1 := by
        have hmod : (u ^ 2 + 7 * v ^ 2) % 2 = 1 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      have hsumZ : ((u + 7 * v).natAbs : ℤ) ^ 2 + 7 * ((u - v).natAbs : ℤ) ^ 2 = 8 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; linarith
      have hsum : (u + 7 * v).natAbs ^ 2 + 7 * (u - v).natAbs ^ 2 = 8 * M := by exact_mod_cast hsumZ
      have hne1 : u + 7 * v ≠ 0 := by omega
      have hne2 : u - v ≠ 0 := by omega
      have hmod1 : (u + 7 * v).natAbs % 2 = 1 := by omega
      have hmod2 : (u - v).natAbs % 2 = 1 := by omega
      simp only [S7, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨𝒯.mpr              hne1, by nlinarith⟩, ⟨𝒯.mpr              hne2, by nlinarith⟩⟩,
        hmod1, hmod2, hsum⟩
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
      simp only [T7, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
      simp only [Prod.mk.injEq] at hpair
      rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
        rcases 𝒦.mp                        hpair.2 with h2 | h2
      · ext <;> omega
      · exfalso
        have hev : (u₂ + v₂) % 2 = 0 := by omega
        have hmod : (u₂ ^ 2 + 7 * v₂ ^ 2) % 2 = 0 := by
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two]; omega
        omega
      · exfalso
        have hev : (u₂ + v₂) % 2 = 0 := by omega
        have hmod : (u₂ ^ 2 + 7 * v₂ ^ 2) % 2 = 0 := by
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two]; omega
        omega
      · exfalso; omega
    · intro ⟨y, z⟩ hp
      simp only [S7, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, heq⟩ := hp
      set z' : ℤ := if y % 4 = z % 4 then (z : ℤ) else -(z : ℤ)
      have hdiv4 : (4 : ℤ) ∣ (y : ℤ) - z' := by simp only [z']; split_ifs <;> omega
      have hdiv4' : (4 : ℤ) ∣ (y : ℤ) + 7 * z' := by omega
      set u₁ : ℤ := ((y : ℤ) + 7 * z') / 4
      set v₁ : ℤ := ((y : ℤ) - z') / 4
      have hu₁ : 4 * u₁ = (y : ℤ) + 7 * z' := 𝒢                    hdiv4'
      have hv₁ : 4 * v₁ = (y : ℤ) - z' := 𝒢                    hdiv4
      have hq4 : u₁ ^ 2 + 7 * v₁ ^ 2 = 4 * (M : ℤ) := by
        have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
        have heqZ : (y : ℤ) ^ 2 + 7 * (z : ℤ) ^ 2 = 8 * (M : ℤ) := by exact_mod_cast heq
        have h16 : (4 * u₁) ^ 2 + 7 * (4 * v₁) ^ 2 = 8 * ((y : ℤ) ^ 2 + 7 * z' ^ 2) := by
          rw [hu₁, hv₁]; ring
        rw [hz'2, heqZ] at h16
        linarith
      have h2uv : (2 : ℤ) ∣ u₁ ∧ (2 : ℤ) ∣ v₁ := by
        have hpar : u₁ % 2 = v₁ % 2 := by
          have hmod : (u₁ ^ 2 + 7 * v₁ ^ 2) % 2 = 0 := by omega
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
          omega
        have h1 : u₁ % 2 = 0 ∧ v₁ % 2 = 0 := by
          by_contra hnot
          have hodd : u₁ % 2 = 1 ∧ v₁ % 2 = 1 := by omega
          have hmod8 : (u₁ ^ 2 + 7 * v₁ ^ 2) % 8 = 4 := by omega
          rw [𝒷           , 𝒳           , int_odd_sq_emod_eight u₁ hodd.1,
            int_odd_sq_emod_eight v₁ hodd.2] at hmod8
          norm_num at hmod8
        exact ⟨𝒰                       h1.1, 𝒰                       h1.2⟩
      set u₀ : ℤ := u₁ / 2
      set v₀ : ℤ := v₁ / 2
      have hu₀ : 2 * u₀ = u₁ := 𝒢                    h2uv.1
      have hv₀ : 2 * v₀ = v₁ := 𝒢                    h2uv.2
      have hquad : u₀ ^ 2 + 7 * v₀ ^ 2 = (M : ℤ) := by rw [← hu₀, ← hv₀] at hq4; linarith
      have hu0_ne : u₀ ≠ 0 := by
        intro h0; rw [h0] at hquad
        apply h7
        have : (7 : ℤ) ∣ (M : ℤ) := ⟨v₀ ^ 2, by linarith⟩
        exact_mod_cast this
      set s : ℤ := if 0 < u₀ then 1 else -1
      refine ⟨(s * u₀, s * v₀), ?_, ?_⟩
      · simp only [T7, 𝒜                , 𝒞                 , 𝒥             ]
        have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
        have hpos : 1 ≤ s * u₀ := by simp only [s]; split_ifs <;> omega
        have hq : (s * u₀) ^ 2 + 7 * (s * v₀) ^ 2 = (M : ℤ) := by
          calc (s * u₀) ^ 2 + 7 * (s * v₀) ^ 2 = s ^ 2 * (u₀ ^ 2 + 7 * v₀ ^ 2) := by ring
            _ = (M : ℤ) := by rw [hs2, one_mul, hquad]
        exact ⟨⟨⟨hpos, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hq⟩
      · ext
        · dsimp
          have : s * u₀ + 7 * (s * v₀) = s * (y : ℤ) := by
            have h : u₀ + 7 * v₀ = (y : ℤ) := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          rw [this, one_mul, 𝓇                 ]
        · dsimp
          have : s * u₀ - s * v₀ = s * z' := by
            have h : u₀ - v₀ = z' := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have hs1 : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          have hz1 : z'.natAbs = z := by simp only [z']; split_ifs <;> simp
          rw [hs1, one_mul, hz1]
  rw [hbij]
  rw [card_mod_two_of_involution (T7 M) (fun p => (p.1, -p.2))
    (by intro ⟨u, v⟩ hp; simp only [T7, 𝒜                , 𝒞                 , 𝒥             ] at hp ⊢
        exact ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by linarith⟩)
    (by intro ⟨u, v⟩ _; simp)]
  by_cases hsq : IsSquare M
  · rw [if_pos hsq]
    obtain ⟨r, hr⟩ := hsq
    have hrpos : 0 < r := 𝓂                  (by rintro rfl; omega)
    have hset : (T7 M).filter (fun p => (p.1, -p.2) = p) = {((r : ℤ), 0)} := by
      ext ⟨u, v⟩
      simp only [T7, 𝒜                , 𝒞                 , 𝒥             ,
        𝒽                   , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, _⟩, heq⟩, _, hv⟩
        have hv0 : v = 0 := by omega
        subst hv0
        have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
        exact ⟨by nlinarith, rfl⟩
      · rintro ⟨rfl, rfl⟩
        have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
        exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, trivial, by simp⟩
    rw [hset, 𝓈                    ]
  · rw [if_neg hsq]
    have hset : (T7 M).filter (fun p => (p.1, -p.2) = p) = ∅ := by
      ext ⟨u, v⟩
      simp only [T7, 𝒜                , 𝒞                 , 𝒥             ,
        𝓃                  , iff_false, Prod.mk.injEq, not_and]
      rintro ⟨⟨⟨hu1, _⟩, _⟩, heq⟩ _ hv
      have hv0 : v = 0 := by omega
      subst hv0
      apply hsq
      refine ⟨u.natAbs, ?_⟩
      have : (u.natAbs : ℤ) * u.natAbs = M := by rw [← sq, 𝒬            ]; linarith
      exact_mod_cast this.symm
    rw [hset, 𝓉                ]

lemma card_S7_two_mul (M : ℕ) (hM : 0 < M) : (S7 (2 * M)).card = (S7 M).card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    let z' : ℤ := if p.1 % 4 = p.2 % 4 then (p.2 : ℤ) else -(p.2 : ℤ)
    ((((p.1 : ℤ) + 7 * z') / 4).natAbs, (((p.1 : ℤ) - z') / 4).natAbs)
  have hf_mem : ∀ p ∈ S7 (2 * M), f p ∈ S7 M := by
    intro ⟨y, z⟩ hp
    simp only [S7, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, heq⟩ := hp
    dsimp only [f]
    set z' : ℤ := if y % 4 = z % 4 then (z : ℤ) else -(z : ℤ)
    have hdiv4 : (4 : ℤ) ∣ (y : ℤ) - z' := by simp only [z']; split_ifs <;> omega
    have hdiv4' : (4 : ℤ) ∣ (y : ℤ) + 7 * z' := by omega
    set u : ℤ := ((y : ℤ) + 7 * z') / 4
    set v : ℤ := ((y : ℤ) - z') / 4
    have hu : 4 * u = (y : ℤ) + 7 * z' := 𝒢                    hdiv4'
    have hv : 4 * v = (y : ℤ) - z' := 𝒢                    hdiv4
    have hq : u ^ 2 + 7 * v ^ 2 = 8 * (M : ℤ) := by
      have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
      have heqZ : (y : ℤ) ^ 2 + 7 * (z : ℤ) ^ 2 = 16 * (M : ℤ) := by
        exact_mod_cast (by linarith : y ^ 2 + 7 * z ^ 2 = 16 * M)
      have h16 : (4 * u) ^ 2 + 7 * (4 * v) ^ 2 = 8 * ((y : ℤ) ^ 2 + 7 * z' ^ 2) := by
        rw [hu, hv]; ring
      rw [hz'2, heqZ] at h16
      linarith
    have huv_odd : u % 2 = 1 ∧ v % 2 = 1 := by
      have hpar : u % 2 = v % 2 := by
        have hmod : (u ^ 2 + 7 * v ^ 2) % 2 = 0 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      by_contra hnot
      have hev : u % 2 = 0 ∧ v % 2 = 0 := by omega
      have h2u : (u / 2) ^ 2 + 7 * (v / 2) ^ 2 = 2 * (M : ℤ) := by
        have h1 := 𝒢                    (𝒰                       hev.1)
        have h2 := 𝒢                    (𝒰                       hev.2)
        rw [← h1, ← h2] at hq
        linarith
      have hpar2 : (u / 2) % 2 = (v / 2) % 2 := by
        have hmod : ((u / 2) ^ 2 + 7 * (v / 2) ^ 2) % 2 = 0 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      have : (2 : ℤ) * (y : ℤ) = u + 7 * v := by omega
      omega
    have hsum : u.natAbs ^ 2 + 7 * v.natAbs ^ 2 = 8 * M := by
      have : (u.natAbs : ℤ) ^ 2 + 7 * (v.natAbs : ℤ) ^ 2 = 8 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      exact_mod_cast this
    simp only [S7, 𝒜                , 𝒞                 , 𝒥             ]
    exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith⟩,
      ⟨𝒯.mpr              (by omega), by nlinarith⟩⟩, by omega, by omega, hsum⟩
  refine 𝒴               (fun p _ => f p) hf_mem ?_ ?_
  · intro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ hpair
    have hodd1 := hf_mem (y₁, z₁) hp₁
    simp only [S7, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂ hodd1
    dsimp only [f] at hpair hodd1
    simp only [Prod.mk.injEq] at hpair
    set z₁' : ℤ := if y₁ % 4 = z₁ % 4 then (z₁ : ℤ) else -(z₁ : ℤ)
    set z₂' : ℤ := if y₂ % 4 = z₂ % 4 then (z₂ : ℤ) else -(z₂ : ℤ)
    set u₁ : ℤ := ((y₁ : ℤ) + 7 * z₁') / 4
    set v₁ : ℤ := ((y₁ : ℤ) - z₁') / 4
    set u₂ : ℤ := ((y₂ : ℤ) + 7 * z₂') / 4
    set v₂ : ℤ := ((y₂ : ℤ) - z₂') / 4
    have h4₁ : 4 * u₁ = (y₁ : ℤ) + 7 * z₁' :=
      𝒢                    (by simp only [z₁']; split_ifs <;> omega)
    have h4₁' : 4 * v₁ = (y₁ : ℤ) - z₁' :=
      𝒢                    (by simp only [z₁']; split_ifs <;> omega)
    have h4₂ : 4 * u₂ = (y₂ : ℤ) + 7 * z₂' :=
      𝒢                    (by simp only [z₂']; split_ifs <;> omega)
    have h4₂' : 4 * v₂ = (y₂ : ℤ) - z₂' :=
      𝒢                    (by simp only [z₂']; split_ifs <;> omega)
    have hu1_odd : u₁ % 2 = 1 := int_emod_two_of_natAbs hodd1.2.1
    have hv1_odd : v₁ % 2 = 1 := int_emod_two_of_natAbs hodd1.2.2.1
    rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
      rcases 𝒦.mp                        hpair.2 with h2 | h2
    · have : (y₁ : ℤ) = y₂ := by omega
      have : z₁' = z₂' := by omega
      have hz : z₁ = z₂ := by
        have : z₁'.natAbs = z₂'.natAbs := congrArg 𝓒          this
        simp only [z₁', z₂'] at this; split_ifs at this <;> simpa using this
      exact Prod.ext (by omega) hz
    · exfalso
      have : (y₁ : ℤ) + y₂ = u₁ := by linarith
      have : (y₁ : ℤ) % 2 = 1 := by exact_mod_cast hp₁.2.1
      have : (y₂ : ℤ) % 2 = 1 := by exact_mod_cast hp₂.2.1
      omega
    · exfalso
      have : (y₁ : ℤ) + y₂ = 7 * v₁ := by linarith
      have : (y₁ : ℤ) % 2 = 1 := by exact_mod_cast hp₁.2.1
      have : (y₂ : ℤ) % 2 = 1 := by exact_mod_cast hp₂.2.1
      omega
    · exfalso
      have : (y₁ : ℤ) = -y₂ := by linarith
      omega
  · intro ⟨u, v⟩ hp
    simp only [S7, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huodd, hvodd, heq⟩ := hp
    set v' : ℤ := if u % 4 = v % 4 then -(v : ℤ) else (v : ℤ)
    have h2 : (2 : ℤ) ∣ (u : ℤ) + 7 * v' ∧ (2 : ℤ) ∣ (u : ℤ) - v' := by
      simp only [v']; split_ifs <;> omega
    set y₀ : ℤ := ((u : ℤ) + 7 * v') / 2
    set z₀ : ℤ := ((u : ℤ) - v') / 2
    have hy₀ : 2 * y₀ = (u : ℤ) + 7 * v' := 𝒢                    h2.1
    have hz₀ : 2 * z₀ = (u : ℤ) - v' := 𝒢                    h2.2
    have hyz_odd : y₀ % 2 = 1 ∧ z₀ % 2 = 1 := by simp only [v'] at hy₀ hz₀; split_ifs at hy₀ hz₀ <;> omega
    have hq : y₀ ^ 2 + 7 * z₀ ^ 2 = 16 * (M : ℤ) := by
      have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
      have heqZ : (u : ℤ) ^ 2 + 7 * (v : ℤ) ^ 2 = 8 * (M : ℤ) := by exact_mod_cast heq
      have h4 : (2 * y₀) ^ 2 + 7 * (2 * z₀) ^ 2 = 8 * ((u : ℤ) ^ 2 + 7 * v' ^ 2) := by
        rw [hy₀, hz₀]; ring
      rw [hv'2, heqZ] at h4
      linarith
    have hsum : y₀.natAbs ^ 2 + 7 * z₀.natAbs ^ 2 = 8 * (2 * M) := by
      have h16Z : (y₀.natAbs : ℤ) ^ 2 + 7 * (z₀.natAbs : ℤ) ^ 2 = 16 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      have h16 : y₀.natAbs ^ 2 + 7 * z₀.natAbs ^ 2 = 16 * M := by exact_mod_cast h16Z
      omega
    refine ⟨(y₀.natAbs, z₀.natAbs), ?_, ?_⟩
    · simp only [S7, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩,
        ⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩⟩, by omega, by omega, hsum⟩
    · dsimp only [f]
      have h4div : (4 : ℤ) ∣ y₀ - z₀ := by omega
      have hsign := int_sign_of_four_dvd_sub hyz_odd.1 hyz_odd.2 h4div
      rcases hsign with ⟨hy, hz⟩ | ⟨hy, hz⟩
      · rw [hy, hz]
        have hu_eq : (y₀ + 7 * z₀) / 4 = (u : ℤ) := by omega
        have hv_eq : (y₀ - z₀) / 4 = v' := by omega
        rw [hu_eq, hv_eq]
        ext
        · simp
        · simp only [v']; split_ifs <;> simp
      · rw [hy, hz]
        have hu_eq : (-y₀ + 7 * -z₀) / 4 = -(u : ℤ) := by omega
        have hv_eq : (-y₀ - -z₀) / 4 = -v' := by omega
        rw [hu_eq, hv_eq]
        ext
        · simp
        · simp only [v']; split_ifs <;> simp

set_option maxRecDepth 2000 in
lemma parityIdentity_21_168 : ParityIdentity 21 168 := by
  rw [parityIdentity_iff_solSet 21 168 (by omega)]
  intro n
  have heq : (solSet 168 n).card = (S7 (21 * n + 1)).card := by
    refine 𝒴               (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro ⟨y, z⟩ hp
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, h168, h24, hsum⟩ := hp
      have hsum7 : y ^ 2 + 7 * z ^ 2 = 8 * (21 * n + 1) := by omega
      have hyodd : y % 2 = 1 := nat_odd_of_two_dvd_sq_sub_one hy1 (dvd_trans ⟨84, by norm_num⟩ h168)
      have hzodd : z % 2 = 1 := nat_odd_of_two_dvd_sq_sub_one hz1 (dvd_trans ⟨12, by norm_num⟩ h24)
      simp only [S7, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, hyodd, hzodd, hsum7⟩
    · intro ⟨y, z⟩ hp
      simp only [S7, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, hsum⟩ := hp
      have h3y : y % 3 ≠ 0 ∧ z % 3 ≠ 0 := by
        have hmod3 : (y ^ 2 + 7 * z ^ 2) % 3 = 2 := by omega
        have hy3 : y % 3 < 3 := 𝒾          y (by omega)
        have hz3 : z % 3 < 3 := 𝒾          z (by omega)
        have hpow : ((y % 3) ^ 2 + 7 * (z % 3) ^ 2) % 3 = 2 := by
          simpa [𝓭          , 𝒸          , sq] using hmod3
        interval_cases (y % 3) <;> interval_cases (z % 3) <;> simp_all
      have h7y : (y ^ 2) % 7 = 1 := by omega
      have h8y : (y ^ 2) % 8 = 1 := nat_odd_sq_mod_eight hyodd
      have h8z : (z ^ 2) % 8 = 1 := nat_odd_sq_mod_eight hzodd
      have h3y2 : (y ^ 2) % 3 = 1 := nat_sq_mod_three h3y.1
      have h3z2 : (z ^ 2) % 3 = 1 := nat_sq_mod_three h3y.2
      have h168 : 168 ∣ y ^ 2 - 1 := by
        have hy2ge : 1 ≤ y ^ 2 := by nlinarith
        omega
      have h24 : 24 ∣ z ^ 2 - 1 := by
        have hz2ge : 1 ≤ z ^ 2 := by nlinarith
        omega
      refine ⟨(y, z), ?_, rfl⟩
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, h168, h24, by omega⟩
  rw [heq]
  set M := 21 * n + 1
  have hgen : ∀ m : ℕ, 0 < m → ¬ 7 ∣ m →
      ∃ k m₀, m = 2 ^ k * m₀ ∧ m₀ % 2 = 1 ∧ (S7 m).card % 2 = if IsSquare m₀ then 1 else 0 := by
    intro m
    induction m using 𝒿                       with
    | h m ih =>
      intro hm h7
      by_cases hev : m % 2 = 0
      · obtain ⟨k, m₀, hm_eq, hm₀_odd, hcard⟩ := ih (m / 2) (by omega) (by omega)
          (fun h => h7 (dvd_trans h (Nat.div_dvd_of_dvd (𝒩                      hev))))
        refine ⟨k + 1, m₀, ?_, hm₀_odd, ?_⟩
        · rw [pow_succ', mul_assoc, ← hm_eq]; omega
        · have : m = 2 * (m / 2) := by omega
          conv_lhs => rw [this]
          rw [card_S7_two_mul (m / 2) (by omega), hcard]
      · refine ⟨0, m, by simp, by omega, card_S7_odd m (by omega) h7⟩
  obtain ⟨k, m₀, hMeq, hm₀_odd, hcard⟩ := hgen M (by omega) (by omega)
  rw [hcard]
  have hiff : IsSquare m₀ ↔ IsSquare M := by
    constructor
    · rintro ⟨r, hr⟩
      have h3m0 : ¬ 3 ∣ m₀ := by
        intro h3
        have : 3 ∣ M := by rw [hMeq]; exact dvd_mul_of_dvd_right h3 _
        omega
      have hm0_3 : m₀ % 3 = 1 := by
        have hr3 : r % 3 < 3 := 𝒾          r (by omega)
        have : (r * r) % 3 = (r % 3) * (r % 3) % 3 := 𝒸           r r 3
        interval_cases (r % 3) <;> omega
      have h2k_3 : 2 ^ k % 3 = 1 := by
        have h1 : (2 ^ k * m₀) % 3 = 1 := by rw [← hMeq]; omega
        rw [𝒸          , hm0_3, mul_one, 𝓬          ] at h1
        exact h1
      have hk_even : k % 2 = 0 := by
        have hpow : ∀ j : ℕ, 2 ^ j % 3 = if j % 2 = 0 then 1 else 2 := by
          intro j
          induction j with
          | zero => decide
          | succ j ihj => rw [pow_succ, 𝒸          , ihj]; split_ifs <;> omega
        rw [hpow] at h2k_3
        split_ifs at h2k_3 with hev
        · exact hev
        · omega
      refine ⟨2 ^ (k / 2) * r, ?_⟩
      rw [hMeq, hr]
      have hk2 : 2 * (k / 2) = k := by omega
      calc 2 ^ k * (r * r) = 2 ^ (2 * (k / 2)) * (r * r) := by rw [hk2]
        _ = (2 ^ (k / 2) * 2 ^ (k / 2)) * (r * r) := by rw [pow_mul', sq]
        _ = (2 ^ (k / 2) * r) * (2 ^ (k / 2) * r) := by ring
    · rintro ⟨r, hr⟩
      have hpadic : ∀ j m r : ℕ, m % 2 = 1 → 2 ^ j * m = r * r → IsSquare m := by
        intro j
        induction j using 𝒿                       with
        | h j ihj =>
          intro m r hm heq
          rcases j with _ | _ | j
          · simp only [pow_zero, one_mul] at heq; exact ⟨r, heq⟩
          · exfalso
            have h2r : 2 ∣ r := 𝒪                        𝓐             (by
              rw [sq, ← heq]; exact dvd_mul_right 2 m)
            obtain ⟨r', rfl⟩ := h2r
            have : m = 2 * (r' * r') := by norm_num at heq; linarith
            omega
          · have h2r : 2 ∣ r := 𝒪                        𝓐             (by
              rw [sq, ← heq, pow_succ', pow_succ']; exact ⟨2 ^ j * (2 * m), by ring⟩)
            obtain ⟨r', rfl⟩ := h2r
            have heq' : 2 ^ j * m = r' * r' := by
              have : 4 * (2 ^ j * m) = 4 * (r' * r') := by
                rw [show 4 * (2 ^ j * m) = 2 ^ (j + 2) * m by rw [pow_add]; ring, heq]; ring
              omega
            exact ihj j (by omega) m r' hm heq'
      exact hpadic k m₀ r hm₀_odd (by rw [← hMeq, hr])
  by_cases h : IsSquare m₀
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-! #### Pair (15, 40): 3*y^2 + 5*z^2 = 8*M with y, z odd -/

def S15 (M : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (8 * M)) ×ˢ (𝒵          1 (8 * M))).filter
    (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * p.1 ^ 2 + 5 * p.2 ^ 2 = 8 * M)

def T15 (M : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (8 * M)) ×ˢ (𝒵          1 (8 * M))).filter
    (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 ^ 2 + 15 * p.2 ^ 2 = 8 * M)

noncomputable def U15 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((𝒵          (1 : ℤ) M) ×ˢ (𝒵          (-(M : ℤ)) M)).filter
    (fun p => p.1 ^ 2 + 15 * p.2 ^ 2 = M)

noncomputable def V15 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((𝒵          (1 : ℤ) M) ×ˢ (𝒵          (-(M : ℤ)) M)).filter
    (fun p => 3 * p.1 ^ 2 + 5 * p.2 ^ 2 = M)

lemma card_S15_odd (M : ℕ) (hM : M % 2 = 1) (h3 : ¬ 3 ∣ M) (h5 : ¬ 5 ∣ M) :
    (S15 M).card % 2 = if IsSquare M then 1 else 0 := by
  have hbij : (S15 M).card = (U15 M).card := by
    symm
    refine 𝒴              
      (fun p _ => ((p.1 + 5 * p.2).natAbs, (p.1 - 3 * p.2).natAbs)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [U15, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hu1, _⟩, _⟩, heq⟩ := hp
      have hpar : (u + 5 * v) % 2 = 1 ∧ (u - 3 * v) % 2 = 1 := by
        have hmod : (u ^ 2 + 15 * v ^ 2) % 2 = 1 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      have hsumZ : 3 * ((u + 5 * v).natAbs : ℤ) ^ 2 + 5 * ((u - 3 * v).natAbs : ℤ) ^ 2 = 8 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; linarith
      have hsum : 3 * (u + 5 * v).natAbs ^ 2 + 5 * (u - 3 * v).natAbs ^ 2 = 8 * M := by exact_mod_cast hsumZ
      simp only [S15, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith⟩,
        ⟨𝒯.mpr              (by omega), by nlinarith⟩⟩, by omega, by omega, hsum⟩
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
      simp only [U15, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
      simp only [Prod.mk.injEq] at hpair
      rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
        rcases 𝒦.mp                        hpair.2 with h2 | h2
      · ext <;> omega
      · exfalso
        have hev : (u₂ + v₂) % 2 = 0 := by omega
        have hmod : (u₂ ^ 2 + 15 * v₂ ^ 2) % 2 = 0 := by
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two]; omega
        omega
      · exfalso
        have hev : (u₂ + v₂) % 2 = 0 := by omega
        have hmod : (u₂ ^ 2 + 15 * v₂ ^ 2) % 2 = 0 := by
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two]; omega
        omega
      · exfalso; omega
    · intro ⟨y, z⟩ hp
      simp only [S15, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, heq⟩ := hp
      set z' : ℤ := if y % 4 = z % 4 then (z : ℤ) else -(z : ℤ)
      have hdiv4 : (4 : ℤ) ∣ (y : ℤ) - z' := by simp only [z']; split_ifs <;> omega
      have hdiv4' : (4 : ℤ) ∣ 3 * (y : ℤ) + 5 * z' := by omega
      set u₁ : ℤ := (3 * (y : ℤ) + 5 * z') / 4
      set v₁ : ℤ := ((y : ℤ) - z') / 4
      have hu₁ : 4 * u₁ = 3 * (y : ℤ) + 5 * z' := 𝒢                    hdiv4'
      have hv₁ : 4 * v₁ = (y : ℤ) - z' := 𝒢                    hdiv4
      have hq4 : u₁ ^ 2 + 15 * v₁ ^ 2 = 4 * (M : ℤ) := by
        have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
        have heqZ : 3 * (y : ℤ) ^ 2 + 5 * (z : ℤ) ^ 2 = 8 * (M : ℤ) := by exact_mod_cast heq
        have h16 : (4 * u₁) ^ 2 + 15 * (4 * v₁) ^ 2 = 8 * (3 * (y : ℤ) ^ 2 + 5 * z' ^ 2) := by
          rw [hu₁, hv₁]; ring
        rw [hz'2, heqZ] at h16
        linarith
      have h2uv : (2 : ℤ) ∣ u₁ ∧ (2 : ℤ) ∣ v₁ := by
        have hpar : u₁ % 2 = v₁ % 2 := by
          have hmod : (u₁ ^ 2 + 15 * v₁ ^ 2) % 2 = 0 := by omega
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
          omega
        have h1 : u₁ % 2 = 0 ∧ v₁ % 2 = 0 := by
          by_contra hnot
          have hodd : u₁ % 2 = 1 ∧ v₁ % 2 = 1 := by omega
          have hmod8 : (u₁ ^ 2 + 15 * v₁ ^ 2) % 8 = 4 := by omega
          rw [𝒷           , 𝒳           , int_odd_sq_emod_eight u₁ hodd.1,
            int_odd_sq_emod_eight v₁ hodd.2] at hmod8
          norm_num at hmod8
        exact ⟨𝒰                       h1.1, 𝒰                       h1.2⟩
      set u₀ : ℤ := u₁ / 2
      set v₀ : ℤ := v₁ / 2
      have hu₀ : 2 * u₀ = u₁ := 𝒢                    h2uv.1
      have hv₀ : 2 * v₀ = v₁ := 𝒢                    h2uv.2
      have hquad : u₀ ^ 2 + 15 * v₀ ^ 2 = (M : ℤ) := by rw [← hu₀, ← hv₀] at hq4; linarith
      have hu0_ne : u₀ ≠ 0 := by
        intro h0; rw [h0] at hquad
        apply h3
        have : (3 : ℤ) ∣ (M : ℤ) := ⟨5 * v₀ ^ 2, by linarith⟩
        exact_mod_cast this
      set s : ℤ := if 0 < u₀ then 1 else -1
      refine ⟨(s * u₀, s * v₀), ?_, ?_⟩
      · simp only [U15, 𝒜                , 𝒞                 , 𝒥             ]
        have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
        have hpos : 1 ≤ s * u₀ := by simp only [s]; split_ifs <;> omega
        have hq : (s * u₀) ^ 2 + 15 * (s * v₀) ^ 2 = (M : ℤ) := by
          calc (s * u₀) ^ 2 + 15 * (s * v₀) ^ 2 = s ^ 2 * (u₀ ^ 2 + 15 * v₀ ^ 2) := by ring
            _ = (M : ℤ) := by rw [hs2, one_mul, hquad]
        exact ⟨⟨⟨hpos, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hq⟩
      · ext
        · dsimp
          have : s * u₀ + 5 * (s * v₀) = s * (y : ℤ) := by
            have h : u₀ + 5 * v₀ = (y : ℤ) := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          rw [this, one_mul, 𝓇                 ]
        · dsimp
          have : s * u₀ - 3 * (s * v₀) = s * z' := by
            have h : u₀ - 3 * v₀ = z' := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have hs1 : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          have hz1 : z'.natAbs = z := by simp only [z']; split_ifs <;> simp
          rw [hs1, one_mul, hz1]
  rw [hbij]
  rw [card_mod_two_of_involution (U15 M) (fun p => (p.1, -p.2))
    (by intro ⟨u, v⟩ hp; simp only [U15, 𝒜                , 𝒞                 , 𝒥             ] at hp ⊢
        exact ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by linarith⟩)
    (by intro ⟨u, v⟩ _; simp)]
  by_cases hsq : IsSquare M
  · rw [if_pos hsq]
    obtain ⟨r, hr⟩ := hsq
    have hrpos : 0 < r := 𝓂                  (by rintro rfl; omega)
    have hset : (U15 M).filter (fun p => (p.1, -p.2) = p) = {((r : ℤ), 0)} := by
      ext ⟨u, v⟩
      simp only [U15, 𝒜                , 𝒞                 , 𝒥             ,
        𝒽                   , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, _⟩, heq⟩, _, hv⟩
        have hv0 : v = 0 := by omega
        subst hv0
        have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
        exact ⟨by nlinarith, rfl⟩
      · rintro ⟨rfl, rfl⟩
        have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
        exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, trivial, by simp⟩
    rw [hset, 𝓈                    ]
  · rw [if_neg hsq]
    have hset : (U15 M).filter (fun p => (p.1, -p.2) = p) = ∅ := by
      ext ⟨u, v⟩
      simp only [U15, 𝒜                , 𝒞                 , 𝒥             ,
        𝓃                  , iff_false, Prod.mk.injEq, not_and]
      rintro ⟨⟨⟨hu1, _⟩, _⟩, heq⟩ _ hv
      have hv0 : v = 0 := by omega
      subst hv0
      apply hsq
      refine ⟨u.natAbs, ?_⟩
      have : (u.natAbs : ℤ) * u.natAbs = M := by rw [← sq, 𝒬            ]; linarith
      exact_mod_cast this.symm
    rw [hset, 𝓉                ]

lemma card_S15_two_mul_eq_T15 (M : ℕ) (hM : 0 < M) : (S15 (2 * M)).card = (T15 M).card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    let z' : ℤ := if p.1 % 4 = p.2 % 4 then (p.2 : ℤ) else -(p.2 : ℤ)
    (((3 * (p.1 : ℤ) + 5 * z') / 4).natAbs, (((p.1 : ℤ) - z') / 4).natAbs)
  have hf_mem : ∀ p ∈ S15 (2 * M), f p ∈ T15 M := by
    intro ⟨y, z⟩ hp
    simp only [S15, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, heq⟩ := hp
    dsimp only [f]
    set z' : ℤ := if y % 4 = z % 4 then (z : ℤ) else -(z : ℤ)
    have hdiv4 : (4 : ℤ) ∣ (y : ℤ) - z' := by simp only [z']; split_ifs <;> omega
    have hdiv4' : (4 : ℤ) ∣ 3 * (y : ℤ) + 5 * z' := by omega
    set u : ℤ := (3 * (y : ℤ) + 5 * z') / 4
    set v : ℤ := ((y : ℤ) - z') / 4
    have hu : 4 * u = 3 * (y : ℤ) + 5 * z' := 𝒢                    hdiv4'
    have hv : 4 * v = (y : ℤ) - z' := 𝒢                    hdiv4
    have hq : u ^ 2 + 15 * v ^ 2 = 8 * (M : ℤ) := by
      have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
      have heqZ : 3 * (y : ℤ) ^ 2 + 5 * (z : ℤ) ^ 2 = 16 * (M : ℤ) := by
        exact_mod_cast (by linarith : 3 * y ^ 2 + 5 * z ^ 2 = 16 * M)
      have h16 : (4 * u) ^ 2 + 15 * (4 * v) ^ 2 = 8 * (3 * (y : ℤ) ^ 2 + 5 * z' ^ 2) := by
        rw [hu, hv]; ring
      rw [hz'2, heqZ] at h16
      linarith
    have huv_odd : u % 2 = 1 ∧ v % 2 = 1 := by
      have hpar : u % 2 = v % 2 := by
        have hmod : (u ^ 2 + 15 * v ^ 2) % 2 = 0 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      by_contra hnot
      have hev : u % 2 = 0 ∧ v % 2 = 0 := by omega
      have h2q : (u / 2) ^ 2 + 15 * (v / 2) ^ 2 = 2 * (M : ℤ) := by
        have h1 := 𝒢                    (𝒰                       hev.1)
        have h2 := 𝒢                    (𝒰                       hev.2)
        rw [← h1, ← h2] at hq
        linarith
      have hpar2 : (u / 2) % 2 = (v / 2) % 2 := by
        have hmod : ((u / 2) ^ 2 + 15 * (v / 2) ^ 2) % 2 = 0 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      have : 2 * (y : ℤ) = u + 5 * v := by omega
      omega
    have hsum : u.natAbs ^ 2 + 15 * v.natAbs ^ 2 = 8 * M := by
      have : (u.natAbs : ℤ) ^ 2 + 15 * (v.natAbs : ℤ) ^ 2 = 8 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      exact_mod_cast this
    simp only [T15, 𝒜                , 𝒞                 , 𝒥             ]
    exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith⟩,
      ⟨𝒯.mpr              (by omega), by nlinarith⟩⟩, by omega, by omega, hsum⟩
  refine 𝒴               (fun p _ => f p) hf_mem ?_ ?_
  · intro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ hpair
    have hodd1 := hf_mem (y₁, z₁) hp₁
    simp only [S15, T15, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂ hodd1
    dsimp only [f] at hpair hodd1
    simp only [Prod.mk.injEq] at hpair
    set z₁' : ℤ := if y₁ % 4 = z₁ % 4 then (z₁ : ℤ) else -(z₁ : ℤ)
    set z₂' : ℤ := if y₂ % 4 = z₂ % 4 then (z₂ : ℤ) else -(z₂ : ℤ)
    set u₁ : ℤ := (3 * (y₁ : ℤ) + 5 * z₁') / 4
    set v₁ : ℤ := ((y₁ : ℤ) - z₁') / 4
    set u₂ : ℤ := (3 * (y₂ : ℤ) + 5 * z₂') / 4
    set v₂ : ℤ := ((y₂ : ℤ) - z₂') / 4
    have h4₁ : 4 * u₁ = 3 * (y₁ : ℤ) + 5 * z₁' :=
      𝒢                    (by simp only [z₁']; split_ifs <;> omega)
    have h4₁' : 4 * v₁ = (y₁ : ℤ) - z₁' :=
      𝒢                    (by simp only [z₁']; split_ifs <;> omega)
    have h4₂ : 4 * u₂ = 3 * (y₂ : ℤ) + 5 * z₂' :=
      𝒢                    (by simp only [z₂']; split_ifs <;> omega)
    have h4₂' : 4 * v₂ = (y₂ : ℤ) - z₂' :=
      𝒢                    (by simp only [z₂']; split_ifs <;> omega)
    have hu1_odd : u₁ % 2 = 1 := int_emod_two_of_natAbs hodd1.2.1
    have hv1_odd : v₁ % 2 = 1 := int_emod_two_of_natAbs hodd1.2.2.1
    rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
      rcases 𝒦.mp                        hpair.2 with h2 | h2
    · have : (y₁ : ℤ) = y₂ := by omega
      have : z₁' = z₂' := by omega
      have hz : z₁ = z₂ := by
        have : z₁'.natAbs = z₂'.natAbs := congrArg 𝓒          this
        simp only [z₁', z₂'] at this; split_ifs at this <;> simpa using this
      exact Prod.ext (by omega) hz
    · exfalso
      have : (y₁ : ℤ) + y₂ = u₁ := by linarith
      have : (y₁ : ℤ) % 2 = 1 := by exact_mod_cast hp₁.2.1
      have : (y₂ : ℤ) % 2 = 1 := by exact_mod_cast hp₂.2.1
      omega
    · exfalso
      have : (y₁ : ℤ) + y₂ = 5 * v₁ := by linarith
      have : (y₁ : ℤ) % 2 = 1 := by exact_mod_cast hp₁.2.1
      have : (y₂ : ℤ) % 2 = 1 := by exact_mod_cast hp₂.2.1
      omega
    · exfalso
      have : (y₁ : ℤ) = -y₂ := by linarith
      omega
  · intro ⟨u, v⟩ hp
    simp only [T15, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huodd, hvodd, heq⟩ := hp
    set v' : ℤ := if u % 4 = v % 4 then (v : ℤ) else -(v : ℤ)
    have h2 : (2 : ℤ) ∣ (u : ℤ) + 5 * v' ∧ (2 : ℤ) ∣ (u : ℤ) - 3 * v' := by
      simp only [v']; split_ifs <;> omega
    set y₀ : ℤ := ((u : ℤ) + 5 * v') / 2
    set z₀ : ℤ := ((u : ℤ) - 3 * v') / 2
    have hy₀ : 2 * y₀ = (u : ℤ) + 5 * v' := 𝒢                    h2.1
    have hz₀ : 2 * z₀ = (u : ℤ) - 3 * v' := 𝒢                    h2.2
    have hyz_odd : y₀ % 2 = 1 ∧ z₀ % 2 = 1 := by simp only [v'] at hy₀ hz₀; split_ifs at hy₀ hz₀ <;> omega
    have hq : 3 * y₀ ^ 2 + 5 * z₀ ^ 2 = 16 * (M : ℤ) := by
      have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
      have heqZ : (u : ℤ) ^ 2 + 15 * (v : ℤ) ^ 2 = 8 * (M : ℤ) := by exact_mod_cast heq
      have h4 : 3 * (2 * y₀) ^ 2 + 5 * (2 * z₀) ^ 2 = 8 * ((u : ℤ) ^ 2 + 15 * v' ^ 2) := by
        rw [hy₀, hz₀]; ring
      rw [hv'2, heqZ] at h4
      linarith
    have hsum : 3 * y₀.natAbs ^ 2 + 5 * z₀.natAbs ^ 2 = 8 * (2 * M) := by
      have h16Z : 3 * (y₀.natAbs : ℤ) ^ 2 + 5 * (z₀.natAbs : ℤ) ^ 2 = 16 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      have h16 : 3 * y₀.natAbs ^ 2 + 5 * z₀.natAbs ^ 2 = 16 * M := by exact_mod_cast h16Z
      omega
    refine ⟨(y₀.natAbs, z₀.natAbs), ?_, ?_⟩
    · simp only [S15, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩,
        ⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩⟩, by omega, by omega, hsum⟩
    · dsimp only [f]
      have h4div : (4 : ℤ) ∣ y₀ - z₀ := by omega
      have hsign := int_sign_of_four_dvd_sub hyz_odd.1 hyz_odd.2 h4div
      rcases hsign with ⟨hy, hz⟩ | ⟨hy, hz⟩
      · rw [hy, hz]
        have hu_eq : (3 * y₀ + 5 * z₀) / 4 = (u : ℤ) := by omega
        have hv_eq : (y₀ - z₀) / 4 = v' := by omega
        rw [hu_eq, hv_eq]
        ext
        · simp
        · simp only [v']; split_ifs <;> simp
      · rw [hy, hz]
        have hu_eq : (3 * -y₀ + 5 * -z₀) / 4 = -(u : ℤ) := by omega
        have hv_eq : (-y₀ - -z₀) / 4 = -v' := by omega
        rw [hu_eq, hv_eq]
        ext
        · simp
        · simp only [v']; split_ifs <;> simp

lemma card_T15_odd_even (M : ℕ) (hM : M % 2 = 1) (h3 : ¬ 3 ∣ M) (h5 : ¬ 5 ∣ M) :
    (T15 M).card % 2 = 0 := by
  have hbij : (T15 M).card = (V15 M).card := by
    symm
    refine 𝒴              
      (fun p _ => ((3 * p.1 + 5 * p.2).natAbs, (p.1 - p.2).natAbs)) ?_ ?_ ?_
    · intro ⟨y, z⟩ hp
      simp only [V15, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, _⟩, heq⟩ := hp
      have hpar : (3 * y + 5 * z) % 2 = 1 ∧ (y - z) % 2 = 1 := by
        have hmod : (3 * y ^ 2 + 5 * z ^ 2) % 2 = 1 := by omega
        rw [int_3sq_5sq_emod_two] at hmod
        omega
      have hsumZ : ((3 * y + 5 * z).natAbs : ℤ) ^ 2 + 15 * ((y - z).natAbs : ℤ) ^ 2 = 8 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; linarith
      have hsum : (3 * y + 5 * z).natAbs ^ 2 + 15 * (y - z).natAbs ^ 2 = 8 * M := by exact_mod_cast hsumZ
      simp only [T15, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith⟩,
        ⟨𝒯.mpr              (by omega), by nlinarith⟩⟩, by omega, by omega, hsum⟩
    · intro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ hpair
      simp only [V15, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
      simp only [Prod.mk.injEq] at hpair
      rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
        rcases 𝒦.mp                        hpair.2 with h2 | h2
      · ext <;> omega
      · exfalso
        have hev : (y₂ + z₂) % 2 = 0 := by omega
        have hmod : (3 * y₂ ^ 2 + 5 * z₂ ^ 2) % 2 = 0 := by rw [int_3sq_5sq_emod_two]; omega
        omega
      · exfalso
        have hev : (y₂ + z₂) % 2 = 0 := by omega
        have hmod : (3 * y₂ ^ 2 + 5 * z₂ ^ 2) % 2 = 0 := by rw [int_3sq_5sq_emod_two]; omega
        omega
      · exfalso; omega
    · intro ⟨u, v⟩ hp
      simp only [T15, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huodd, hvodd, heq⟩ := hp
      set v' : ℤ := if u % 4 = v % 4 then -(v : ℤ) else (v : ℤ)
      have hdiv4 : (4 : ℤ) ∣ (u : ℤ) + 5 * v' := by simp only [v']; split_ifs <;> omega
      have hdiv4' : (4 : ℤ) ∣ (u : ℤ) - 3 * v' := by omega
      set y₁ : ℤ := ((u : ℤ) + 5 * v') / 4
      set z₁ : ℤ := ((u : ℤ) - 3 * v') / 4
      have hy₁ : 4 * y₁ = (u : ℤ) + 5 * v' := 𝒢                    hdiv4
      have hz₁ : 4 * z₁ = (u : ℤ) - 3 * v' := 𝒢                    hdiv4'
      have hq4 : 3 * y₁ ^ 2 + 5 * z₁ ^ 2 = 4 * (M : ℤ) := by
        have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
        have heqZ : (u : ℤ) ^ 2 + 15 * (v : ℤ) ^ 2 = 8 * (M : ℤ) := by exact_mod_cast heq
        have h16 : 3 * (4 * y₁) ^ 2 + 5 * (4 * z₁) ^ 2 = 8 * ((u : ℤ) ^ 2 + 15 * v' ^ 2) := by
          rw [hy₁, hz₁]; ring
        rw [hv'2, heqZ] at h16
        linarith
      have h2yz : (2 : ℤ) ∣ y₁ ∧ (2 : ℤ) ∣ z₁ := by
        have hpar : y₁ % 2 = z₁ % 2 := by
          have hmod : (3 * y₁ ^ 2 + 5 * z₁ ^ 2) % 2 = 0 := by omega
          rw [int_3sq_5sq_emod_two] at hmod
          omega
        have h1 : y₁ % 2 = 0 ∧ z₁ % 2 = 0 := by
          by_contra hnot
          have hodd : y₁ % 2 = 1 ∧ z₁ % 2 = 1 := by omega
          have hmod8 : (3 * y₁ ^ 2 + 5 * z₁ ^ 2) % 8 = 4 := by omega
          rw [int_3sq_5sq_odd_emod_eight hodd.1 hodd.2] at hmod8
          omega
        exact ⟨𝒰                       h1.1, 𝒰                       h1.2⟩
      set y₀ : ℤ := y₁ / 2
      set z₀ : ℤ := z₁ / 2
      have hy₀ : 2 * y₀ = y₁ := 𝒢                    h2yz.1
      have hz₀ : 2 * z₀ = z₁ := 𝒢                    h2yz.2
      have hquad : 3 * y₀ ^ 2 + 5 * z₀ ^ 2 = (M : ℤ) := by rw [← hy₀, ← hz₀] at hq4; linarith
      have hy0_ne : y₀ ≠ 0 := by
        intro h0; rw [h0] at hquad
        apply h5
        have : (5 : ℤ) ∣ (M : ℤ) := ⟨z₀ ^ 2, by linarith⟩
        exact_mod_cast this
      set s : ℤ := if 0 < y₀ then 1 else -1
      refine ⟨(s * y₀, s * z₀), ?_, ?_⟩
      · simp only [V15, 𝒜                , 𝒞                 , 𝒥             ]
        have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
        have hpos : 1 ≤ s * y₀ := by simp only [s]; split_ifs <;> omega
        have hq : 3 * (s * y₀) ^ 2 + 5 * (s * z₀) ^ 2 = (M : ℤ) := by
          calc 3 * (s * y₀) ^ 2 + 5 * (s * z₀) ^ 2 = s ^ 2 * (3 * y₀ ^ 2 + 5 * z₀ ^ 2) := by ring
            _ = (M : ℤ) := by rw [hs2, one_mul, hquad]
        exact ⟨⟨⟨hpos, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hq⟩
      · ext
        · dsimp
          have : 3 * (s * y₀) + 5 * (s * z₀) = s * (u : ℤ) := by
            have h : 3 * y₀ + 5 * z₀ = (u : ℤ) := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          rw [this, one_mul, 𝓇                 ]
        · dsimp
          have : s * y₀ - s * z₀ = s * v' := by
            have h : y₀ - z₀ = v' := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have hs1 : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          have hv1 : v'.natAbs = v := by simp only [v']; split_ifs <;> simp
          rw [hs1, one_mul, hv1]
  rw [hbij]
  rw [card_mod_two_of_involution (V15 M) (fun p => (p.1, -p.2))
    (by intro ⟨y, z⟩ hp; simp only [V15, 𝒜                , 𝒞                 , 𝒥             ] at hp ⊢
        exact ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by linarith⟩)
    (by intro ⟨y, z⟩ _; simp)]
  have hset : (V15 M).filter (fun p => (p.1, -p.2) = p) = ∅ := by
    ext ⟨y, z⟩
    simp only [V15, 𝒜                , 𝒞                 , 𝒥             ,
      𝓃                  , iff_false, Prod.mk.injEq, not_and]
    rintro ⟨⟨⟨hy1, _⟩, _⟩, heq⟩ _ hz
    have hz0 : z = 0 := by omega
    subst hz0
    apply h3
    have : (3 : ℤ) ∣ (M : ℤ) := ⟨y ^ 2, by linarith⟩
    exact_mod_cast this
  rw [hset, 𝓉                ]

lemma card_T15_two_mul_eq_S15 (M : ℕ) (hM : 0 < M) : (T15 (2 * M)).card = (S15 M).card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    let v' : ℤ := if p.1 % 4 = p.2 % 4 then -(p.2 : ℤ) else (p.2 : ℤ)
    ((((p.1 : ℤ) + 5 * v') / 4).natAbs, (((p.1 : ℤ) - 3 * v') / 4).natAbs)
  have hf_mem : ∀ p ∈ T15 (2 * M), f p ∈ S15 M := by
    intro ⟨u, v⟩ hp
    simp only [T15, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huodd, hvodd, heq⟩ := hp
    dsimp only [f]
    set v' : ℤ := if u % 4 = v % 4 then -(v : ℤ) else (v : ℤ)
    have hdiv4 : (4 : ℤ) ∣ (u : ℤ) + 5 * v' := by simp only [v']; split_ifs <;> omega
    have hdiv4' : (4 : ℤ) ∣ (u : ℤ) - 3 * v' := by omega
    set y : ℤ := ((u : ℤ) + 5 * v') / 4
    set z : ℤ := ((u : ℤ) - 3 * v') / 4
    have hy : 4 * y = (u : ℤ) + 5 * v' := 𝒢                    hdiv4
    have hz : 4 * z = (u : ℤ) - 3 * v' := 𝒢                    hdiv4'
    have hq : 3 * y ^ 2 + 5 * z ^ 2 = 8 * (M : ℤ) := by
      have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
      have heqZ : (u : ℤ) ^ 2 + 15 * (v : ℤ) ^ 2 = 16 * (M : ℤ) := by
        exact_mod_cast (by linarith : u ^ 2 + 15 * v ^ 2 = 16 * M)
      have h16 : 3 * (4 * y) ^ 2 + 5 * (4 * z) ^ 2 = 8 * ((u : ℤ) ^ 2 + 15 * v' ^ 2) := by
        rw [hy, hz]; ring
      rw [hv'2, heqZ] at h16
      linarith
    have hyz_odd : y % 2 = 1 ∧ z % 2 = 1 := by
      have hpar : y % 2 = z % 2 := by
        have hmod : (3 * y ^ 2 + 5 * z ^ 2) % 2 = 0 := by omega
        rw [int_3sq_5sq_emod_two] at hmod
        omega
      by_contra hnot
      have hev : y % 2 = 0 ∧ z % 2 = 0 := by omega
      have h2q : 3 * (y / 2) ^ 2 + 5 * (z / 2) ^ 2 = 2 * (M : ℤ) := by
        have h1 := 𝒢                    (𝒰                       hev.1)
        have h2 := 𝒢                    (𝒰                       hev.2)
        rw [← h1, ← h2] at hq
        linarith
      have hpar2 : (y / 2) % 2 = (z / 2) % 2 := by
        have hmod : (3 * (y / 2) ^ 2 + 5 * (z / 2) ^ 2) % 2 = 0 := by omega
        rw [int_3sq_5sq_emod_two] at hmod
        omega
      have : 2 * (u : ℤ) = 3 * y + 5 * z := by omega
      omega
    have hsum : 3 * y.natAbs ^ 2 + 5 * z.natAbs ^ 2 = 8 * M := by
      have : 3 * (y.natAbs : ℤ) ^ 2 + 5 * (z.natAbs : ℤ) ^ 2 = 8 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      exact_mod_cast this
    simp only [S15, 𝒜                , 𝒞                 , 𝒥             ]
    exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith⟩,
      ⟨𝒯.mpr              (by omega), by nlinarith⟩⟩, by omega, by omega, hsum⟩
  refine 𝒴               (fun p _ => f p) hf_mem ?_ ?_
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
    have hodd1 := hf_mem (u₁, v₁) hp₁
    simp only [T15, S15, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂ hodd1
    dsimp only [f] at hpair hodd1
    simp only [Prod.mk.injEq] at hpair
    set v₁' : ℤ := if u₁ % 4 = v₁ % 4 then -(v₁ : ℤ) else (v₁ : ℤ)
    set v₂' : ℤ := if u₂ % 4 = v₂ % 4 then -(v₂ : ℤ) else (v₂ : ℤ)
    set y₁ : ℤ := ((u₁ : ℤ) + 5 * v₁') / 4
    set z₁ : ℤ := ((u₁ : ℤ) - 3 * v₁') / 4
    set y₂ : ℤ := ((u₂ : ℤ) + 5 * v₂') / 4
    set z₂ : ℤ := ((u₂ : ℤ) - 3 * v₂') / 4
    have h4₁ : 4 * y₁ = (u₁ : ℤ) + 5 * v₁' :=
      𝒢                    (by simp only [v₁']; split_ifs <;> omega)
    have h4₁' : 4 * z₁ = (u₁ : ℤ) - 3 * v₁' :=
      𝒢                    (by simp only [v₁']; split_ifs <;> omega)
    have h4₂ : 4 * y₂ = (u₂ : ℤ) + 5 * v₂' :=
      𝒢                    (by simp only [v₂']; split_ifs <;> omega)
    have h4₂' : 4 * z₂ = (u₂ : ℤ) - 3 * v₂' :=
      𝒢                    (by simp only [v₂']; split_ifs <;> omega)
    have hy1_odd : y₁ % 2 = 1 := int_emod_two_of_natAbs hodd1.2.1
    have hz1_odd : z₁ % 2 = 1 := int_emod_two_of_natAbs hodd1.2.2.1
    rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
      rcases 𝒦.mp                        hpair.2 with h2 | h2
    · have : (u₁ : ℤ) = u₂ := by omega
      have : v₁' = v₂' := by omega
      have hv : v₁ = v₂ := by
        have : v₁'.natAbs = v₂'.natAbs := congrArg 𝓒          this
        simp only [v₁', v₂'] at this; split_ifs at this <;> simpa using this
      exact Prod.ext (by omega) hv
    · exfalso
      have : (u₁ : ℤ) + u₂ = 3 * y₁ := by linarith
      have : (u₁ : ℤ) % 2 = 1 := by exact_mod_cast hp₁.2.1
      have : (u₂ : ℤ) % 2 = 1 := by exact_mod_cast hp₂.2.1
      omega
    · exfalso
      have : (u₁ : ℤ) + u₂ = 5 * z₁ := by linarith
      have : (u₁ : ℤ) % 2 = 1 := by exact_mod_cast hp₁.2.1
      have : (u₂ : ℤ) % 2 = 1 := by exact_mod_cast hp₂.2.1
      omega
    · exfalso
      have : (u₁ : ℤ) = -u₂ := by linarith
      omega
  · intro ⟨y, z⟩ hp
    simp only [S15, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, heq⟩ := hp
    set z' : ℤ := if y % 4 = z % 4 then -(z : ℤ) else (z : ℤ)
    have h2 : (2 : ℤ) ∣ 3 * (y : ℤ) + 5 * z' ∧ (2 : ℤ) ∣ (y : ℤ) - z' := by
      simp only [z']; split_ifs <;> omega
    set u₀ : ℤ := (3 * (y : ℤ) + 5 * z') / 2
    set v₀ : ℤ := ((y : ℤ) - z') / 2
    have hu₀ : 2 * u₀ = 3 * (y : ℤ) + 5 * z' := 𝒢                    h2.1
    have hv₀ : 2 * v₀ = (y : ℤ) - z' := 𝒢                    h2.2
    have huv_odd : u₀ % 2 = 1 ∧ v₀ % 2 = 1 := by simp only [z'] at hu₀ hv₀; split_ifs at hu₀ hv₀ <;> omega
    have hq : u₀ ^ 2 + 15 * v₀ ^ 2 = 16 * (M : ℤ) := by
      have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
      have heqZ : 3 * (y : ℤ) ^ 2 + 5 * (z : ℤ) ^ 2 = 8 * (M : ℤ) := by exact_mod_cast heq
      have h4 : (2 * u₀) ^ 2 + 15 * (2 * v₀) ^ 2 = 8 * (3 * (y : ℤ) ^ 2 + 5 * z' ^ 2) := by
        rw [hu₀, hv₀]; ring
      rw [hz'2, heqZ] at h4
      linarith
    have hsum : u₀.natAbs ^ 2 + 15 * v₀.natAbs ^ 2 = 8 * (2 * M) := by
      have h16Z : (u₀.natAbs : ℤ) ^ 2 + 15 * (v₀.natAbs : ℤ) ^ 2 = 16 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      have h16 : u₀.natAbs ^ 2 + 15 * v₀.natAbs ^ 2 = 16 * M := by exact_mod_cast h16Z
      omega
    refine ⟨(u₀.natAbs, v₀.natAbs), ?_, ?_⟩
    · simp only [T15, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩,
        ⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩⟩, by omega, by omega, hsum⟩
    · dsimp only [f]
      have h4div : (4 : ℤ) ∣ u₀ + v₀ := by omega
      have hsign := int_sign_of_four_dvd_add huv_odd.1 huv_odd.2 h4div
      rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        have hy_eq : (u₀ + 5 * v₀) / 4 = (y : ℤ) := by omega
        have hz_eq : (u₀ - 3 * v₀) / 4 = z' := by omega
        rw [hy_eq, hz_eq]
        ext
        · simp
        · simp only [z']; split_ifs <;> simp
      · rw [hu, hv]
        have hy_eq : (-u₀ + 5 * -v₀) / 4 = -(y : ℤ) := by omega
        have hz_eq : (-u₀ - 3 * -v₀) / 4 = -z' := by omega
        rw [hy_eq, hz_eq]
        ext
        · simp
        · simp only [z']; split_ifs <;> simp

set_option maxRecDepth 2000 in
lemma parityIdentity_15_40 : ParityIdentity 15 40 := by
  rw [parityIdentity_iff_solSet 15 40 (by omega)]
  intro n
  have heq : (solSet 40 n).card = (S15 (15 * n + 1)).card := by
    refine 𝒴               (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro ⟨y, z⟩ hp
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, h40, h24, hsum⟩ := hp
      have hsum15 : 3 * y ^ 2 + 5 * z ^ 2 = 8 * (15 * n + 1) := by omega
      have hyodd : y % 2 = 1 := nat_odd_of_two_dvd_sq_sub_one hy1 (dvd_trans ⟨20, by norm_num⟩ h40)
      have hzodd : z % 2 = 1 := nat_odd_of_two_dvd_sq_sub_one hz1 (dvd_trans ⟨12, by norm_num⟩ h24)
      simp only [S15, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, hyodd, hzodd, hsum15⟩
    · intro ⟨y, z⟩ hp
      simp only [S15, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, hsum⟩ := hp
      have h5y : (y ^ 2) % 5 = 1 := by
        have hmod5 : (3 * y ^ 2) % 5 = 3 := by omega
        have : y % 5 < 5 := 𝒾          y (by omega)
        have : (3 * (y % 5) ^ 2) % 5 = 3 := by simpa [𝒸          , sq] using hmod5
        have h2 : (y ^ 2) % 5 = (y % 5) ^ 2 % 5 := by simp [sq, 𝒸          ]
        rw [h2]; interval_cases (y % 5) <;> omega
      have h3z : (z ^ 2) % 3 = 1 := by
        have hmod3 : (5 * z ^ 2) % 3 = 2 := by omega
        have : z % 3 < 3 := 𝒾          z (by omega)
        have : (5 * (z % 3) ^ 2) % 3 = 2 := by simpa [𝒸          , sq] using hmod3
        have h2 : (z ^ 2) % 3 = (z % 3) ^ 2 % 3 := by simp [sq, 𝒸          ]
        rw [h2]; interval_cases (z % 3) <;> omega
      have h8y : (y ^ 2) % 8 = 1 := nat_odd_sq_mod_eight hyodd
      have h8z : (z ^ 2) % 8 = 1 := nat_odd_sq_mod_eight hzodd
      have h40 : 40 ∣ y ^ 2 - 1 := by
        have : 1 ≤ y ^ 2 := by nlinarith
        omega
      have h24 : 24 ∣ z ^ 2 - 1 := by
        have : 1 ≤ z ^ 2 := by nlinarith
        omega
      refine ⟨(y, z), ?_, rfl⟩
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, h40, h24, by omega⟩
  rw [heq]
  have hgen : ∀ M : ℕ, 0 < M → ¬ 3 ∣ M → ¬ 5 ∣ M →
      (S15 M).card % 2 = if IsSquare M then 1 else 0 := by
    intro M
    induction M using 𝒿                       with
    | h M ih =>
      intro hM h3 h5
      by_cases hodd : M % 2 = 1
      · exact card_S15_odd M hodd h3 h5
      · by_cases h4 : M % 4 = 0
        · set M' := M / 4
          have hMeq : M = 4 * M' := by omega
          have hM' : 0 < M' := by omega
          have h3' : ¬ 3 ∣ M' := fun h => h3 (by rw [hMeq]; exact dvd_mul_of_dvd_right h 4)
          have h5' : ¬ 5 ∣ M' := fun h => h5 (by rw [hMeq]; exact dvd_mul_of_dvd_right h 4)
          rw [hMeq, show 4 * M' = 2 * (2 * M') by ring,
            card_S15_two_mul_eq_T15 (2 * M') (by omega),
            card_T15_two_mul_eq_S15 M' hM', ih M' (by omega) hM' h3' h5']
          have hiff : IsSquare M' ↔ IsSquare (2 * (2 * M')) := by
            constructor
            · rintro ⟨r, hr⟩; exact ⟨2 * r, by linarith⟩
            · rintro ⟨r, hr⟩
              have h2r : 2 ∣ r := 𝒪                        𝓐             (by
                rw [sq, ← hr]; exact ⟨2 * M', by ring⟩)
              obtain ⟨r', rfl⟩ := h2r
              exact ⟨r', by linarith⟩
          by_cases h : IsSquare M'
          · simp [h, hiff.mp h]
          · simp [h, mt hiff.mpr h]
        · set M' := M / 2
          have hMeq : M = 2 * M' := by omega
          have hM'_odd : M' % 2 = 1 := by omega
          have h3' : ¬ 3 ∣ M' := fun h => h3 (by rw [hMeq]; exact dvd_mul_of_dvd_right h 2)
          have h5' : ¬ 5 ∣ M' := fun h => h5 (by rw [hMeq]; exact dvd_mul_of_dvd_right h 2)
          rw [hMeq, card_S15_two_mul_eq_T15 M' (by omega), card_T15_odd_even M' hM'_odd h3' h5']
          rw [if_neg]
          rintro ⟨r, hr⟩
          have h2r : 2 ∣ r := 𝒪                        𝓐             (by
            rw [sq, ← hr]; exact dvd_mul_right 2 M')
          obtain ⟨r', rfl⟩ := h2r
          have : M' = 2 * (r' * r') := by linarith
          omega
  exact hgen (15 * n + 1) (by omega) (by omega) (by omega)

/-! #### Pair (20, 120): y^2 + 5*z^2 = 6*M with y, z odd and 3 ∤ y -/

def S5 (M : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (6 * M)) ×ˢ (𝒵          1 (6 * M))).filter
    (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ ¬ 3 ∣ p.1 ∧ p.1 ^ 2 + 5 * p.2 ^ 2 = 6 * M)

noncomputable def T5 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((𝒵          (1 : ℤ) M) ×ˢ (𝒵          (-(M : ℤ)) M)).filter
    (fun p => p.1 ^ 2 + 5 * p.2 ^ 2 = M)

def U5 (M : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒵          1 (3 * M)) ×ˢ (𝒵          1 (3 * M))).filter
    (fun p => ¬ 3 ∣ p.1 ∧ p.1 ^ 2 + 5 * p.2 ^ 2 = 3 * M)

noncomputable def V5 (M : ℕ) : Finset (ℤ × ℤ) :=
  ((𝒵          (1 : ℤ) (2 * M)) ×ˢ (𝒵          (-(2 * M : ℤ)) (2 * M))).filter
    (fun p => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 ^ 2 + 5 * p.2 ^ 2 = 2 * M)

lemma card_S5_not_dvd_three (M : ℕ) (hM : M % 2 = 1) (h3 : ¬ 3 ∣ M) (h5 : ¬ 5 ∣ M) :
    (S5 M).card % 2 = if IsSquare M then 1 else 0 := by
  have hbij : (S5 M).card = (T5 M).card := by
    symm
    refine 𝒴              
      (fun p _ => ((p.1 + 5 * p.2).natAbs, (p.1 - p.2).natAbs)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [T5, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hu1, _⟩, _⟩, heq⟩ := hp
      have hpar : (u + 5 * v) % 2 = 1 ∧ (u - v) % 2 = 1 := by
        have hmod : (u ^ 2 + 5 * v ^ 2) % 2 = 1 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      have h3nd : ¬ (3 : ℤ) ∣ (u + 5 * v) := by
        intro hdvd
        have h3M : (3 : ℤ) ∣ (M : ℤ) := by
          have : (M : ℤ) = (u + 5 * v) * (u - 5 * v) + 30 * v ^ 2 := by linarith
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_left hdvd _) (dvd_mul_of_dvd_left ⟨10, by norm_num⟩ _)
        exact h3 (by exact_mod_cast h3M)
      have hsumZ : ((u + 5 * v).natAbs : ℤ) ^ 2 + 5 * ((u - v).natAbs : ℤ) ^ 2 = 6 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; linarith
      have hsum : (u + 5 * v).natAbs ^ 2 + 5 * (u - v).natAbs ^ 2 = 6 * M := by exact_mod_cast hsumZ
      simp only [S5, 𝒜                , 𝒞                 , 𝒥             ]
      refine ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith⟩,
        ⟨𝒯.mpr              (by omega), by nlinarith⟩⟩, by omega, by omega, ?_, hsum⟩
      intro hdvd; exact h3nd (𝓅.mpr               hdvd)
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
      simp only [T5, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
      simp only [Prod.mk.injEq] at hpair
      rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
        rcases 𝒦.mp                        hpair.2 with h2 | h2
      · ext <;> omega
      · exfalso
        have h3div : (3 : ℤ) ∣ (u₁ + 5 * v₁) * (u₁ - 5 * v₁) + 30 * v₁ ^ 2 := by
          have h1' : (3 : ℤ) ∣ u₂ + 5 * v₂ + (u₂ - v₂) := by omega
          have : 3 ∣ M := by
            have : (3 : ℤ) ∣ (u₂ + 2 * v₂) := by omega
            have hM3 : (M : ℤ) = (u₂ + 2 * v₂) * (u₂ - 2 * v₂) + 9 * v₂ ^ 2 := by linarith [hp₂.2]
            have : (3 : ℤ) ∣ (M : ℤ) := by
              rw [hM3]; exact dvd_add (dvd_mul_of_dvd_left this _) ⟨3 * v₂ ^ 2, by ring⟩
            exact_mod_cast this
          exact absurd this h3
        exact h3 (by have : (u₁ + 5 * v₁) * (u₁ - 5 * v₁) + 30 * v₁ ^ 2 = M := by linarith [hp₁.2]
                     rw [this] at h3div; exact_mod_cast h3div)
      · exfalso
        have h3M : (3 : ℤ) ∣ (M : ℤ) := by
          have h1' : (3 : ℤ) ∣ u₂ + 2 * v₂ := by omega
          have hM3 : (M : ℤ) = (u₂ + 2 * v₂) * (u₂ - 2 * v₂) + 9 * v₂ ^ 2 := by linarith [hp₂.2]
          rw [hM3]; exact dvd_add (dvd_mul_of_dvd_left h1' _) ⟨3 * v₂ ^ 2, by ring⟩
        exact h3 (by exact_mod_cast h3M)
      · exfalso; omega
    · intro ⟨y, z⟩ hp
      simp only [S5, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, h3y, heq⟩ := hp
      have h3z : ¬ 3 ∣ z := by
        intro hz3
        have h1 : 3 ∣ y ^ 2 := by
          have : 3 ∣ 6 * M := ⟨2 * M, by ring⟩
          rw [← heq] at this
          exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hz3 (dvd_pow_self z (by omega))) 5)).mp this
        exact h3y (𝒪                        𝒲               h1)
      have h3y' : y % 3 ≠ 0 := fun h => h3y (𝒩                      h)
      have h3z' : z % 3 ≠ 0 := fun h => h3z (𝒩                      h)
      set z' : ℤ := if y % 3 = z % 3 then (z : ℤ) else -(z : ℤ)
      have h6b : (6 : ℤ) ∣ (y : ℤ) - z' := six_dvd_sub_of_odd_mod_three hyodd hzodd h3y' h3z'
      set v₀ : ℤ := ((y : ℤ) - z') / 6
      have hv₀ : 6 * v₀ = (y : ℤ) - z' := 𝒢                    h6b
      have h6a : (6 : ℤ) ∣ (y : ℤ) + 5 * z' := ⟨v₀ + z', by linarith⟩
      set u₀ : ℤ := ((y : ℤ) + 5 * z') / 6
      have hu₀ : 6 * u₀ = (y : ℤ) + 5 * z' := 𝒢                    h6a
      have hquad : u₀ ^ 2 + 5 * v₀ ^ 2 = M := by
        have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
        have heqZ : (y : ℤ) ^ 2 + 5 * (z : ℤ) ^ 2 = 6 * (M : ℤ) := by exact_mod_cast heq
        have h36 : (6 * u₀) ^ 2 + 5 * (6 * v₀) ^ 2 = 6 * ((y : ℤ) ^ 2 + 5 * z' ^ 2) := by
          rw [hu₀, hv₀]; ring
        rw [hz'2, heqZ] at h36
        linarith
      have hu0_ne : u₀ ≠ 0 := by
        intro h0; rw [h0] at hquad
        apply h5
        have : (5 : ℤ) ∣ (M : ℤ) := ⟨v₀ ^ 2, by linarith⟩
        exact_mod_cast this
      set s : ℤ := if 0 < u₀ then 1 else -1
      refine ⟨(s * u₀, s * v₀), ?_, ?_⟩
      · simp only [T5, 𝒜                , 𝒞                 , 𝒥             ]
        have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
        have hpos : 1 ≤ s * u₀ := by simp only [s]; split_ifs <;> omega
        have hq : (s * u₀) ^ 2 + 5 * (s * v₀) ^ 2 = (M : ℤ) := by
          calc (s * u₀) ^ 2 + 5 * (s * v₀) ^ 2 = s ^ 2 * (u₀ ^ 2 + 5 * v₀ ^ 2) := by ring
            _ = (M : ℤ) := by rw [hs2, one_mul, hquad]
        exact ⟨⟨⟨hpos, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hq⟩
      · ext
        · dsimp
          have : s * u₀ + 5 * (s * v₀) = s * (y : ℤ) := by
            have h : u₀ + 5 * v₀ = (y : ℤ) := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          rw [this, one_mul, 𝓇                 ]
        · dsimp
          have : s * u₀ - s * v₀ = s * z' := by
            have h : u₀ - v₀ = z' := by omega
            rw [← h]; ring
          rw [this, 𝒻             ]
          have hs1 : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          have hz1 : z'.natAbs = z := by simp only [z']; split_ifs <;> simp
          rw [hs1, one_mul, hz1]
  rw [hbij]
  rw [card_mod_two_of_involution (T5 M) (fun p => (p.1, -p.2))
    (by intro ⟨u, v⟩ hp; simp only [T5, 𝒜                , 𝒞                 , 𝒥             ] at hp ⊢
        exact ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by linarith⟩)
    (by intro ⟨u, v⟩ _; simp)]
  by_cases hsq : IsSquare M
  · rw [if_pos hsq]
    obtain ⟨r, hr⟩ := hsq
    have hrpos : 0 < r := 𝓂                  (by rintro rfl; omega)
    have hset : (T5 M).filter (fun p => (p.1, -p.2) = p) = {((r : ℤ), 0)} := by
      ext ⟨u, v⟩
      simp only [T5, 𝒜                , 𝒞                 , 𝒥             ,
        𝒽                   , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, _⟩, heq⟩, _, hv⟩
        have hv0 : v = 0 := by omega
        subst hv0
        have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
        exact ⟨by nlinarith, rfl⟩
      · rintro ⟨rfl, rfl⟩
        have : (M : ℤ) = (r : ℤ) ^ 2 := by rw [hr, sq]; push_cast; rfl
        exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, trivial, by simp⟩
    rw [hset, 𝓈                    ]
  · rw [if_neg hsq]
    have hset : (T5 M).filter (fun p => (p.1, -p.2) = p) = ∅ := by
      ext ⟨u, v⟩
      simp only [T5, 𝒜                , 𝒞                 , 𝒥             ,
        𝓃                  , iff_false, Prod.mk.injEq, not_and]
      rintro ⟨⟨⟨hu1, _⟩, _⟩, heq⟩ _ hv
      have hv0 : v = 0 := by omega
      subst hv0
      apply hsq
      refine ⟨u.natAbs, ?_⟩
      have : (u.natAbs : ℤ) * u.natAbs = M := by rw [← sq, 𝒬            ]; linarith
      exact_mod_cast this.symm
    rw [hset, 𝓉                ]

set_option maxHeartbeats 400000 in
lemma card_S5_three_mul_eq_U5 (M : ℕ) (hM : M % 2 = 1) : (S5 (3 * M)).card = (U5 M).card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    let z' : ℤ := if p.1 % 3 = p.2 % 3 then (p.2 : ℤ) else -(p.2 : ℤ)
    ((((p.1 : ℤ) + 5 * z') / 6).natAbs, (((p.1 : ℤ) - z') / 6).natAbs)
  have hf_mem : ∀ p ∈ S5 (3 * M), f p ∈ U5 M := by
    intro ⟨y, z⟩ hp
    simp only [S5, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, h3y, heq⟩ := hp
    dsimp only [f]
    have h3z : ¬ 3 ∣ z := by
      intro hz3
      have h1 : 3 ∣ y ^ 2 := by
        have : 3 ∣ 6 * (3 * M) := ⟨6 * M, by ring⟩
        rw [← heq] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hz3 (dvd_pow_self z (by omega))) 5)).mp this
      exact h3y (𝒪                        𝒲               h1)
    have h3y' : y % 3 ≠ 0 := fun h => h3y (𝒩                      h)
    have h3z' : z % 3 ≠ 0 := fun h => h3z (𝒩                      h)
    set z' : ℤ := if y % 3 = z % 3 then (z : ℤ) else -(z : ℤ)
    have h6b : (6 : ℤ) ∣ (y : ℤ) - z' := six_dvd_sub_of_odd_mod_three hyodd hzodd h3y' h3z'
    set v : ℤ := ((y : ℤ) - z') / 6
    have hv : 6 * v = (y : ℤ) - z' := 𝒢                    h6b
    have h6a : (6 : ℤ) ∣ (y : ℤ) + 5 * z' := ⟨v + z', by linarith⟩
    set u : ℤ := ((y : ℤ) + 5 * z') / 6
    have hu : 6 * u = (y : ℤ) + 5 * z' := 𝒢                    h6a
    have hq : u ^ 2 + 5 * v ^ 2 = 3 * (M : ℤ) := by
      have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
      have heqZ : (y : ℤ) ^ 2 + 5 * (z : ℤ) ^ 2 = 18 * (M : ℤ) := by
        exact_mod_cast (by linarith : y ^ 2 + 5 * z ^ 2 = 18 * M)
      have h36 : (6 * u) ^ 2 + 5 * (6 * v) ^ 2 = 6 * ((y : ℤ) ^ 2 + 5 * z' ^ 2) := by
        rw [hu, hv]; ring
      rw [hz'2, heqZ] at h36
      linarith
    have h3u : ¬ (3 : ℤ) ∣ u := by
      intro hu3
      have h3v : (3 : ℤ) ∣ v := by
        have h1 : (3 : ℤ) ∣ 5 * v ^ 2 := by
          have : 5 * v ^ 2 = 3 * (M : ℤ) - u ^ 2 := by linarith
          rw [this]
          exact dvd_sub (dvd_mul_right 3 _) (dvd_trans hu3 (dvd_pow_self u (by omega)))
        have : (3 : ℤ) ∣ v ^ 2 := by omega
        exact 𝓁.dvd_of_dvd_pow               this
      have : (3 : ℤ) ∣ (y : ℤ) := by
        have : (y : ℤ) = u + 5 * v := by omega
        rw [this]; exact dvd_add hu3 (dvd_mul_of_dvd_right h3v 5)
      exact h3y (by exact_mod_cast this)
    have h3v : ¬ (3 : ℤ) ∣ v := by
      intro hv3
      have : (3 : ℤ) ∣ u ^ 2 := by
        have : u ^ 2 = 3 * (M : ℤ) - 5 * v ^ 2 := by linarith
        rw [this]
        exact dvd_sub (dvd_mul_right 3 _) (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v (by omega))) 5)
      exact h3u (𝓁.dvd_of_dvd_pow               this)
    have hsum : u.natAbs ^ 2 + 5 * v.natAbs ^ 2 = 3 * M := by
      have : (u.natAbs : ℤ) ^ 2 + 5 * (v.natAbs : ℤ) ^ 2 = 3 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      exact_mod_cast this
    simp only [U5, 𝒜                , 𝒞                 , 𝒥             ]
    refine ⟨⟨⟨𝒯.mpr              (by intro h; exact h3u (by rw [h]; exact dvd_zero 3)), by nlinarith only [hsum]⟩,
      ⟨𝒯.mpr              (by intro h; exact h3v (by rw [h]; exact dvd_zero 3)), by nlinarith only [hsum]⟩⟩, ?_, hsum⟩
    intro hdvd; exact h3u (𝓅.mpr               hdvd)
  refine 𝒴               (fun p _ => f p) hf_mem ?_ ?_
  · intro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ hpair
    have hmem1 := hf_mem (y₁, z₁) hp₁
    simp only [S5, U5, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂ hmem1
    dsimp only [f] at hpair hmem1
    simp only [Prod.mk.injEq] at hpair
    have h3z₁ : ¬ 3 ∣ z₁ := by
      intro hz3
      have h1 : 3 ∣ y₁ ^ 2 := by
        have : 3 ∣ 6 * (3 * M) := ⟨6 * M, by ring⟩
        rw [← hp₁.2.2.2.2] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hz3 (dvd_pow_self z₁ (by omega))) 5)).mp this
      exact hp₁.2.2.2.1 (𝒪                        𝒲               h1)
    have h3z₂ : ¬ 3 ∣ z₂ := by
      intro hz3
      have h1 : 3 ∣ y₂ ^ 2 := by
        have : 3 ∣ 6 * (3 * M) := ⟨6 * M, by ring⟩
        rw [← hp₂.2.2.2.2] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hz3 (dvd_pow_self z₂ (by omega))) 5)).mp this
      exact hp₂.2.2.2.1 (𝒪                        𝒲               h1)
    have hy₁_odd : y₁ % 2 = 1 := hp₁.2.1
    have hz₁_odd : z₁ % 2 = 1 := hp₁.2.2.1
    have hy₂_odd : y₂ % 2 = 1 := hp₂.2.1
    have hz₂_odd : z₂ % 2 = 1 := hp₂.2.2.1
    have h3y₁' : y₁ % 3 ≠ 0 := fun h => hp₁.2.2.2.1 (𝒩                      h)
    have h3y₂' : y₂ % 3 ≠ 0 := fun h => hp₂.2.2.2.1 (𝒩                      h)
    have h3z₁' : z₁ % 3 ≠ 0 := fun h => h3z₁ (𝒩                      h)
    have h3z₂' : z₂ % 3 ≠ 0 := fun h => h3z₂ (𝒩                      h)
    set z₁' : ℤ := if y₁ % 3 = z₁ % 3 then (z₁ : ℤ) else -(z₁ : ℤ)
    set z₂' : ℤ := if y₂ % 3 = z₂ % 3 then (z₂ : ℤ) else -(z₂ : ℤ)
    set u₁ : ℤ := ((y₁ : ℤ) + 5 * z₁') / 6
    set v₁ : ℤ := ((y₁ : ℤ) - z₁') / 6
    set u₂ : ℤ := ((y₂ : ℤ) + 5 * z₂') / 6
    set v₂ : ℤ := ((y₂ : ℤ) - z₂') / 6
    have h6₁' : 6 * v₁ = (y₁ : ℤ) - z₁' :=
      𝒢                    (six_dvd_sub_of_odd_mod_three hy₁_odd hz₁_odd h3y₁' h3z₁')
    have h6₁ : 6 * u₁ = (y₁ : ℤ) + 5 * z₁' :=
      𝒢                    ⟨v₁ + z₁', by linarith⟩
    have h6₂' : 6 * v₂ = (y₂ : ℤ) - z₂' :=
      𝒢                    (six_dvd_sub_of_odd_mod_three hy₂_odd hz₂_odd h3y₂' h3z₂')
    have h6₂ : 6 * u₂ = (y₂ : ℤ) + 5 * z₂' :=
      𝒢                    ⟨v₂ + z₂', by linarith⟩
    have hq1 : u₁ ^ 2 + 5 * v₁ ^ 2 = 3 * (M : ℤ) := by
      have : (u₁.natAbs : ℤ) ^ 2 + 5 * (v₁.natAbs : ℤ) ^ 2 = 3 * (M : ℤ) := by exact_mod_cast hmem1.2.2
      rwa [𝒬            , 𝒬            ] at this
    have h3prod : (3 : ℤ) ∣ (u₁ - v₁) * (u₁ + v₁) := by
      refine ⟨(M : ℤ) - 2 * v₁ ^ 2, ?_⟩; linarith
    rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
      rcases 𝒦.mp                        hpair.2 with h2 | h2
    · have : (y₁ : ℤ) = y₂ := by omega
      have : z₁' = z₂' := by omega
      have hz : z₁ = z₂ := by
        have : z₁'.natAbs = z₂'.natAbs := congrArg 𝓒          this
        simp only [z₁', z₂'] at this; split_ifs at this <;> simpa using this
      exact Prod.ext (by omega) hz
    · exfalso
      have hy1_eq : (y₁ : ℤ) = u₁ + 5 * v₁ := by linarith
      have hy2_eq : (y₂ : ℤ) = u₁ - 5 * v₁ := by linarith
      rcases 𝓁.dvd_or_dvd               h3prod with hd | hd
      · have : (3 : ℤ) ∣ (y₁ : ℤ) := by rw [hy1_eq]; exact ⟨(u₁ - v₁) / 3 + 2 * v₁, by have := 𝒢                    hd; linarith⟩
        exact hp₁.2.2.2.1 (by exact_mod_cast this)
      · have : (3 : ℤ) ∣ (y₂ : ℤ) := by rw [hy2_eq]; exact ⟨(u₁ + v₁) / 3 - 2 * v₁, by have := 𝒢                    hd; linarith⟩
        exact hp₂.2.2.2.1 (by exact_mod_cast this)
    · exfalso
      have hy1_eq : (y₁ : ℤ) = u₁ + 5 * v₁ := by linarith
      have hy2_eq : (y₂ : ℤ) = -u₁ + 5 * v₁ := by linarith
      rcases 𝓁.dvd_or_dvd               h3prod with hd | hd
      · have : (3 : ℤ) ∣ (y₁ : ℤ) := by rw [hy1_eq]; exact ⟨(u₁ - v₁) / 3 + 2 * v₁, by have := 𝒢                    hd; linarith⟩
        exact hp₁.2.2.2.1 (by exact_mod_cast this)
      · have : (3 : ℤ) ∣ (y₂ : ℤ) := by rw [hy2_eq]; exact ⟨-((u₁ + v₁) / 3) + 2 * v₁, by have := 𝒢                    hd; linarith⟩
        exact hp₂.2.2.2.1 (by exact_mod_cast this)
    · exfalso
      have : (y₁ : ℤ) = -y₂ := by linarith
      omega
  · intro ⟨u, v⟩ hp
    simp only [U5, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, h3u, heq⟩ := hp
    have h3v : ¬ 3 ∣ v := by
      intro hv3
      have h1 : 3 ∣ u ^ 2 := by
        have : 3 ∣ 3 * M := dvd_mul_right 3 M
        rw [← heq] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v (by omega))) 5)).mp this
      exact h3u (𝒪                        𝒲               h1)
    have h3u' : u % 3 ≠ 0 := fun h => h3u (𝒩                      h)
    have h3v' : v % 3 ≠ 0 := fun h => h3v (𝒩                      h)
    set v' : ℤ := if u % 3 = v % 3 then -(v : ℤ) else (v : ℤ)
    set y₀ : ℤ := (u : ℤ) + 5 * v'
    set z₀ : ℤ := (u : ℤ) - v'
    have heqZ : (u : ℤ) ^ 2 + 5 * (v : ℤ) ^ 2 = 3 * (M : ℤ) := by exact_mod_cast heq
    have hyz_odd : y₀ % 2 = 1 ∧ z₀ % 2 = 1 := by
      have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
      have hmod : ((u : ℤ) ^ 2 + 5 * v' ^ 2) % 2 = 1 := by rw [hv'2, heqZ]; omega
      rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
      omega
    have h3y₀ : ¬ (3 : ℤ) ∣ y₀ := by simp only [y₀, v']; split_ifs <;> omega
    have hq : y₀ ^ 2 + 5 * z₀ ^ 2 = 18 * (M : ℤ) := by
      have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
      have h1 : y₀ ^ 2 + 5 * z₀ ^ 2 = 6 * ((u : ℤ) ^ 2 + 5 * v' ^ 2) := by simp only [y₀, z₀]; ring
      rw [hv'2, heqZ] at h1
      linarith
    have hsum : y₀.natAbs ^ 2 + 5 * z₀.natAbs ^ 2 = 6 * (3 * M) := by
      have h18Z : (y₀.natAbs : ℤ) ^ 2 + 5 * (z₀.natAbs : ℤ) ^ 2 = 18 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      have h18 : y₀.natAbs ^ 2 + 5 * z₀.natAbs ^ 2 = 18 * M := by exact_mod_cast h18Z
      omega
    refine ⟨(y₀.natAbs, z₀.natAbs), ?_, ?_⟩
    · simp only [S5, 𝒜                , 𝒞                 , 𝒥             ]
      refine ⟨⟨⟨𝒯.mpr              (by intro h; rw [h] at hyz_odd; norm_num at hyz_odd), by nlinarith only [hsum]⟩,
        ⟨𝒯.mpr              (by intro h; rw [h] at hyz_odd; norm_num at hyz_odd), by nlinarith only [hsum]⟩⟩,
        int_natAbs_emod_two_of_emod_two hyz_odd.1, int_natAbs_emod_two_of_emod_two hyz_odd.2, ?_, hsum⟩
      intro hdvd; exact h3y₀ (𝓅.mpr               hdvd)
    · dsimp only [f]
      have h3div : (3 : ℤ) ∣ y₀ - z₀ := by simp only [y₀, z₀]; exact ⟨2 * v', by ring⟩
      have hsign := int_sign_of_three_dvd_sub h3y₀ h3div
      rcases hsign with ⟨hy, hz⟩ | ⟨hy, hz⟩
      · rw [hy, hz]
        have hu_eq : (y₀ + 5 * z₀) / 6 = (u : ℤ) := by omega
        have hv_eq : (y₀ - z₀) / 6 = v' := by omega
        rw [hu_eq, hv_eq]
        ext
        · simp
        · simp only [v']; split_ifs <;> simp
      · rw [hy, hz]
        have hu_eq : (-y₀ + 5 * -z₀) / 6 = -(u : ℤ) := by omega
        have hv_eq : (-y₀ - -z₀) / 6 = -v' := by omega
        rw [hu_eq, hv_eq]
        ext
        · simp
        · simp only [v']; split_ifs <;> simp

lemma card_U5_not_dvd_three_even (M : ℕ) (hM : M % 2 = 1) (h3 : ¬ 3 ∣ M) (_h5 : ¬ 5 ∣ M) :
    (U5 M).card % 2 = 0 := by
  have hbij : (U5 M).card = (V5 M).card := by
    symm
    refine 𝒴              
      (fun p _ => (((p.1 + 5 * p.2) / 2).natAbs, ((p.1 - p.2) / 2).natAbs)) ?_ ?_ ?_
    · intro ⟨y, z⟩ hp
      simp only [V5, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, _⟩, hyodd, hzodd, heq⟩ := hp
      have h2a : 2 * ((y + 5 * z) / 2) = y + 5 * z := 𝒢                    (by omega)
      have h2b : 2 * ((y - z) / 2) = y - z := 𝒢                    (by omega)
      set u := (y + 5 * z) / 2
      set v := (y - z) / 2
      have hq : u ^ 2 + 5 * v ^ 2 = 3 * (M : ℤ) := by nlinarith
      have h3u : ¬ (3 : ℤ) ∣ u := by
        intro hu3
        have h3M : (3 : ℤ) ∣ (M : ℤ) := by
          have h1 : (3 : ℤ) ∣ y - z := by omega
          have h2 : 2 * (M : ℤ) = (y - z) * (y + z) + 6 * z ^ 2 := by linarith
          have h32M : (3 : ℤ) ∣ 2 * (M : ℤ) := by
            rw [h2]; exact dvd_add (dvd_mul_of_dvd_left h1 _) ⟨2 * z ^ 2, by ring⟩
          omega
        exact h3 (by exact_mod_cast h3M)
      have h3v : ¬ (3 : ℤ) ∣ v := by
        intro hv3
        have h3u2 : (3 : ℤ) ∣ u ^ 2 := by
          have : u ^ 2 = 3 * (M : ℤ) - 5 * v ^ 2 := by linarith
          rw [this]
          exact dvd_sub (dvd_mul_right 3 _) (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v (by omega))) 5)
        exact h3u (𝓁.dvd_of_dvd_pow               h3u2)
      have hsum : u.natAbs ^ 2 + 5 * v.natAbs ^ 2 = 3 * M := by
        have : (u.natAbs : ℤ) ^ 2 + 5 * (v.natAbs : ℤ) ^ 2 = 3 * (M : ℤ) := by
          rw [𝒬            , 𝒬            ]; exact hq
        exact_mod_cast this
      simp only [U5, 𝒜                , 𝒞                 , 𝒥             ]
      refine ⟨⟨⟨𝒯.mpr              (by intro h; exact h3u (by rw [h]; exact dvd_zero 3)), by nlinarith⟩,
        ⟨𝒯.mpr              (by intro h; exact h3v (by rw [h]; exact dvd_zero 3)), by nlinarith⟩⟩, ?_, hsum⟩
      intro hdvd; exact h3u (𝓅.mpr               hdvd)
    · intro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ hpair
      simp only [V5, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂
      simp only [Prod.mk.injEq] at hpair
      have h2a₁ : 2 * ((y₁ + 5 * z₁) / 2) = y₁ + 5 * z₁ := 𝒢                    (by omega)
      have h2b₁ : 2 * ((y₁ - z₁) / 2) = y₁ - z₁ := 𝒢                    (by omega)
      have h2a₂ : 2 * ((y₂ + 5 * z₂) / 2) = y₂ + 5 * z₂ := 𝒢                    (by omega)
      have h2b₂ : 2 * ((y₂ - z₂) / 2) = y₂ - z₂ := 𝒢                    (by omega)
      rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
        rcases 𝒦.mp                        hpair.2 with h2 | h2
      · ext <;> omega
      · exfalso
        have h3M : (3 : ℤ) ∣ (M : ℤ) := by
          have h1' : (3 : ℤ) ∣ y₂ - z₂ := by omega
          have h2' : 2 * (M : ℤ) = (y₂ - z₂) * (y₂ + z₂) + 6 * z₂ ^ 2 := by linarith [hp₂.2.2.2]
          have : (3 : ℤ) ∣ 2 * (M : ℤ) := by
            rw [h2']; exact dvd_add (dvd_mul_of_dvd_left h1' _) ⟨2 * z₂ ^ 2, by ring⟩
          omega
        exact h3 (by exact_mod_cast h3M)
      · exfalso
        have h3M : (3 : ℤ) ∣ (M : ℤ) := by
          have h1' : (3 : ℤ) ∣ y₂ - z₂ := by omega
          have h2' : 2 * (M : ℤ) = (y₂ - z₂) * (y₂ + z₂) + 6 * z₂ ^ 2 := by linarith [hp₂.2.2.2]
          have : (3 : ℤ) ∣ 2 * (M : ℤ) := by
            rw [h2']; exact dvd_add (dvd_mul_of_dvd_left h1' _) ⟨2 * z₂ ^ 2, by ring⟩
          omega
        exact h3 (by exact_mod_cast h3M)
      · exfalso; omega
    · intro ⟨u, v⟩ hp
      simp only [U5, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, h3u, heq⟩ := hp
      have h3v : ¬ 3 ∣ v := by
        intro hv3
        have h1 : 3 ∣ u ^ 2 := by
          have : 3 ∣ 3 * M := dvd_mul_right 3 M
          rw [← heq] at this
          exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v (by omega))) 5)).mp this
        exact h3u (𝒪                        𝒲               h1)
      have h3u' : u % 3 ≠ 0 := fun h => h3u (𝒩                      h)
      have h3v' : v % 3 ≠ 0 := fun h => h3v (𝒩                      h)
      set v' : ℤ := if u % 3 = v % 3 then (v : ℤ) else -(v : ℤ)
      have h3a : (3 : ℤ) ∣ (u : ℤ) + 5 * v' := by simp only [v']; split_ifs <;> omega
      have h3b : (3 : ℤ) ∣ (u : ℤ) - v' := by simp only [v']; split_ifs <;> omega
      set y₀ : ℤ := ((u : ℤ) + 5 * v') / 3
      set z₀ : ℤ := ((u : ℤ) - v') / 3
      have hy₀ : 3 * y₀ = (u : ℤ) + 5 * v' := 𝒢                    h3a
      have hz₀ : 3 * z₀ = (u : ℤ) - v' := 𝒢                    h3b
      have hquad : y₀ ^ 2 + 5 * z₀ ^ 2 = 2 * (M : ℤ) := by
        have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
        have heqZ : (u : ℤ) ^ 2 + 5 * (v : ℤ) ^ 2 = 3 * (M : ℤ) := by exact_mod_cast heq
        have h9 : (3 * y₀) ^ 2 + 5 * (3 * z₀) ^ 2 = 6 * ((u : ℤ) ^ 2 + 5 * v' ^ 2) := by
          rw [hy₀, hz₀]; ring
        rw [hv'2, heqZ] at h9
        linarith
      have hyz_odd : y₀ % 2 = 1 ∧ z₀ % 2 = 1 := by
        have hpar : y₀ % 2 = z₀ % 2 := by
          have hmod : (y₀ ^ 2 + 5 * z₀ ^ 2) % 2 = 0 := by omega
          rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
          omega
        by_contra hnot
        have hev : y₀ % 2 = 0 ∧ z₀ % 2 = 0 := by omega
        have h1 := 𝒢                    (𝒰                       hev.1)
        have h2 := 𝒢                    (𝒰                       hev.2)
        have h4 : 4 * ((y₀ / 2) ^ 2 + 5 * (z₀ / 2) ^ 2) = 2 * (M : ℤ) := by
          rw [← h1, ← h2] at hquad; linarith
        omega
      set s : ℤ := if 0 < y₀ then 1 else -1
      refine ⟨(s * y₀, s * z₀), ?_, ?_⟩
      · simp only [V5, 𝒜                , 𝒞                 , 𝒥             ]
        have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
        have hpos : 1 ≤ s * y₀ := by simp only [s]; split_ifs <;> omega
        have hq : (s * y₀) ^ 2 + 5 * (s * z₀) ^ 2 = 2 * (M : ℤ) := by
          calc (s * y₀) ^ 2 + 5 * (s * z₀) ^ 2 = s ^ 2 * (y₀ ^ 2 + 5 * z₀ ^ 2) := by ring
            _ = 2 * (M : ℤ) := by rw [hs2, one_mul, hquad]
        have hodd_s : (s * y₀) % 2 = 1 ∧ (s * z₀) % 2 = 1 := by
          simp only [s]; split_ifs <;> omega
        exact ⟨⟨⟨hpos, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hodd_s.1, hodd_s.2, hq⟩
      · ext
        · dsimp
          have : (s * y₀ + 5 * (s * z₀)) / 2 = s * (u : ℤ) := by
            have h : y₀ + 5 * z₀ = 2 * (u : ℤ) := by omega
            have : s * y₀ + 5 * (s * z₀) = 2 * (s * (u : ℤ)) := by
              rw [show s * y₀ + 5 * (s * z₀) = s * (y₀ + 5 * z₀) by ring, h]; ring
            omega
          rw [this, 𝒻             ]
          have : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          rw [this, one_mul, 𝓇                 ]
        · dsimp
          have : (s * y₀ - s * z₀) / 2 = s * v' := by
            have h : y₀ - z₀ = 2 * v' := by omega
            have : s * y₀ - s * z₀ = 2 * (s * v') := by
              rw [show s * y₀ - s * z₀ = s * (y₀ - z₀) by ring, h]; ring
            omega
          rw [this, 𝒻             ]
          have hs1 : s.natAbs = 1 := by simp only [s]; split_ifs <;> decide
          have hv1 : v'.natAbs = v := by simp only [v']; split_ifs <;> simp
          rw [hs1, one_mul, hv1]
  rw [hbij]
  rw [card_mod_two_of_involution (V5 M) (fun p => (p.1, -p.2))
    (by intro ⟨y, z⟩ hp; simp only [V5, 𝒜                , 𝒞                 , 𝒥             ] at hp ⊢
        exact ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, hp.2.1, by omega, by linarith⟩)
    (by intro ⟨y, z⟩ _; simp)]
  have hset : (V5 M).filter (fun p => (p.1, -p.2) = p) = ∅ := by
    ext ⟨y, z⟩
    simp only [V5, 𝒜                , 𝒞                 , 𝒥             ,
      𝓃                  , iff_false, Prod.mk.injEq, not_and]
    rintro ⟨_, _, hzodd, _⟩ _ hz
    omega
  rw [hset, 𝓉                ]

lemma card_U5_three_mul_eq_S5 (M : ℕ) (hM : M % 2 = 1) : (U5 (3 * M)).card = (S5 M).card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    let v' : ℤ := if p.1 % 3 = p.2 % 3 then (p.2 : ℤ) else -(p.2 : ℤ)
    ((((p.1 : ℤ) + 5 * v') / 3).natAbs, (((p.1 : ℤ) - v') / 3).natAbs)
  have hf_mem : ∀ p ∈ U5 (3 * M), f p ∈ S5 M := by
    intro ⟨u, v⟩ hp
    simp only [U5, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, h3u, heq⟩ := hp
    dsimp only [f]
    have h3v : ¬ 3 ∣ v := by
      intro hv3
      have h1 : 3 ∣ u ^ 2 := by
        have : 3 ∣ 3 * (3 * M) := ⟨3 * M, by ring⟩
        rw [← heq] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v (by omega))) 5)).mp this
      exact h3u (𝒪                        𝒲               h1)
    have h3u' : u % 3 ≠ 0 := fun h => h3u (𝒩                      h)
    have h3v' : v % 3 ≠ 0 := fun h => h3v (𝒩                      h)
    set v' : ℤ := if u % 3 = v % 3 then (v : ℤ) else -(v : ℤ)
    have h3a : (3 : ℤ) ∣ (u : ℤ) + 5 * v' := by simp only [v']; split_ifs <;> omega
    have h3b : (3 : ℤ) ∣ (u : ℤ) - v' := by simp only [v']; split_ifs <;> omega
    set y : ℤ := ((u : ℤ) + 5 * v') / 3
    set z : ℤ := ((u : ℤ) - v') / 3
    have hy : 3 * y = (u : ℤ) + 5 * v' := 𝒢                    h3a
    have hz : 3 * z = (u : ℤ) - v' := 𝒢                    h3b
    have hq : y ^ 2 + 5 * z ^ 2 = 6 * (M : ℤ) := by
      have hv'2 : v' ^ 2 = (v : ℤ) ^ 2 := by simp only [v']; split_ifs <;> ring
      have heqZ : (u : ℤ) ^ 2 + 5 * (v : ℤ) ^ 2 = 9 * (M : ℤ) := by
        exact_mod_cast (by linarith : u ^ 2 + 5 * v ^ 2 = 9 * M)
      have h9 : (3 * y) ^ 2 + 5 * (3 * z) ^ 2 = 6 * ((u : ℤ) ^ 2 + 5 * v' ^ 2) := by
        rw [hy, hz]; ring
      rw [hv'2, heqZ] at h9
      linarith
    have hyz_odd : y % 2 = 1 ∧ z % 2 = 1 := by
      have hpar : y % 2 = z % 2 := by
        have hmod : (y ^ 2 + 5 * z ^ 2) % 2 = 0 := by omega
        rw [𝒷           , 𝒳           , int_sq_emod_two, int_sq_emod_two] at hmod
        omega
      by_contra hnot
      have hev : y % 2 = 0 ∧ z % 2 = 0 := by omega
      have h1 := 𝒢                    (𝒰                       hev.1)
      have h2 := 𝒢                    (𝒰                       hev.2)
      have h4 : 4 * ((y / 2) ^ 2 + 5 * (z / 2) ^ 2) = 6 * (M : ℤ) := by
        rw [← h1, ← h2] at hq; linarith
      omega
    have h3y : ¬ (3 : ℤ) ∣ y := by
      intro hy3
      have h3z : (3 : ℤ) ∣ z := by
        have : (3 : ℤ) ∣ 5 * z ^ 2 := by
          have : 5 * z ^ 2 = 6 * (M : ℤ) - y ^ 2 := by linarith
          rw [this]
          exact dvd_sub ⟨2 * M, by ring⟩ (dvd_trans hy3 (dvd_pow_self y (by omega)))
        have : (3 : ℤ) ∣ z ^ 2 := by omega
        exact 𝓁.dvd_of_dvd_pow               this
      have : (3 : ℤ) ∣ 2 * (u : ℤ) := by
        have : 2 * (u : ℤ) = y + 5 * z := by omega
        rw [this]; exact dvd_add hy3 (dvd_mul_of_dvd_right h3z 5)
      exact h3u (by exact_mod_cast (by omega : (3 : ℤ) ∣ (u : ℤ)))
    have hsum : y.natAbs ^ 2 + 5 * z.natAbs ^ 2 = 6 * M := by
      have : (y.natAbs : ℤ) ^ 2 + 5 * (z.natAbs : ℤ) ^ 2 = 6 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      exact_mod_cast this
    simp only [S5, 𝒜                , 𝒞                 , 𝒥             ]
    refine ⟨⟨⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩,
      ⟨𝒯.mpr              (by omega), by nlinarith only [hsum]⟩⟩, by omega, by omega, ?_, hsum⟩
    intro hdvd; exact h3y (𝓅.mpr               hdvd)
  refine 𝒴               (fun p _ => f p) hf_mem ?_ ?_
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hpair
    have hmem1 := hf_mem (u₁, v₁) hp₁
    simp only [U5, S5, 𝒜                , 𝒞                 , 𝒥             ] at hp₁ hp₂ hmem1
    dsimp only [f] at hpair hmem1
    simp only [Prod.mk.injEq] at hpair
    have h3v₁ : ¬ 3 ∣ v₁ := by
      intro hv3
      have h1 : 3 ∣ u₁ ^ 2 := by
        have : 3 ∣ 3 * (3 * M) := ⟨3 * M, by ring⟩
        rw [← hp₁.2.2] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v₁ (by omega))) 5)).mp this
      exact hp₁.2.1 (𝒪                        𝒲               h1)
    have h3v₂ : ¬ 3 ∣ v₂ := by
      intro hv3
      have h1 : 3 ∣ u₂ ^ 2 := by
        have : 3 ∣ 3 * (3 * M) := ⟨3 * M, by ring⟩
        rw [← hp₂.2.2] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hv3 (dvd_pow_self v₂ (by omega))) 5)).mp this
      exact hp₂.2.1 (𝒪                        𝒲               h1)
    have h3u₁' : u₁ % 3 ≠ 0 := fun h => hp₁.2.1 (𝒩                      h)
    have h3u₂' : u₂ % 3 ≠ 0 := fun h => hp₂.2.1 (𝒩                      h)
    have h3v₁' : v₁ % 3 ≠ 0 := fun h => h3v₁ (𝒩                      h)
    have h3v₂' : v₂ % 3 ≠ 0 := fun h => h3v₂ (𝒩                      h)
    set v₁' : ℤ := if u₁ % 3 = v₁ % 3 then (v₁ : ℤ) else -(v₁ : ℤ)
    set v₂' : ℤ := if u₂ % 3 = v₂ % 3 then (v₂ : ℤ) else -(v₂ : ℤ)
    set y₁ : ℤ := ((u₁ : ℤ) + 5 * v₁') / 3
    set z₁ : ℤ := ((u₁ : ℤ) - v₁') / 3
    set y₂ : ℤ := ((u₂ : ℤ) + 5 * v₂') / 3
    set z₂ : ℤ := ((u₂ : ℤ) - v₂') / 3
    have h3₁ : 3 * y₁ = (u₁ : ℤ) + 5 * v₁' :=
      𝒢                    (by simp only [v₁']; split_ifs <;> omega)
    have h3₁' : 3 * z₁ = (u₁ : ℤ) - v₁' :=
      𝒢                    (by simp only [v₁']; split_ifs <;> omega)
    have h3₂ : 3 * y₂ = (u₂ : ℤ) + 5 * v₂' :=
      𝒢                    (by simp only [v₂']; split_ifs <;> omega)
    have h3₂' : 3 * z₂ = (u₂ : ℤ) - v₂' :=
      𝒢                    (by simp only [v₂']; split_ifs <;> omega)
    have hq1 : y₁ ^ 2 + 5 * z₁ ^ 2 = 6 * (M : ℤ) := by
      have : (y₁.natAbs : ℤ) ^ 2 + 5 * (z₁.natAbs : ℤ) ^ 2 = 6 * (M : ℤ) := by exact_mod_cast hmem1.2.2.2.2
      rwa [𝒬            , 𝒬            ] at this
    have h3prod : (3 : ℤ) ∣ (y₁ - z₁) * (y₁ + z₁) := by
      refine ⟨2 * (M : ℤ) - 2 * z₁ ^ 2, ?_⟩; linarith
    rcases 𝒦.mp                        hpair.1 with h1 | h1 <;>
      rcases 𝒦.mp                        hpair.2 with h2 | h2
    · have : (u₁ : ℤ) = u₂ := by omega
      have : v₁' = v₂' := by omega
      have hv : v₁ = v₂ := by
        have : v₁'.natAbs = v₂'.natAbs := congrArg 𝓒          this
        simp only [v₁', v₂'] at this; split_ifs at this <;> simpa using this
      exact Prod.ext (by omega) hv
    · exfalso
      have hu1_eq : 2 * (u₁ : ℤ) = y₁ + 5 * z₁ := by linarith
      have hu2_eq : 2 * (u₂ : ℤ) = y₁ - 5 * z₁ := by linarith
      rcases 𝓁.dvd_or_dvd               h3prod with hd | hd
      · have : (3 : ℤ) ∣ 2 * (u₁ : ℤ) := by rw [hu1_eq]; exact ⟨(y₁ - z₁) / 3 + 2 * z₁, by have := 𝒢                    hd; linarith⟩
        exact hp₁.2.1 (by exact_mod_cast (by omega : (3 : ℤ) ∣ (u₁ : ℤ)))
      · have : (3 : ℤ) ∣ 2 * (u₂ : ℤ) := by rw [hu2_eq]; exact ⟨(y₁ + z₁) / 3 - 2 * z₁, by have := 𝒢                    hd; linarith⟩
        exact hp₂.2.1 (by exact_mod_cast (by omega : (3 : ℤ) ∣ (u₂ : ℤ)))
    · exfalso
      have hu1_eq : 2 * (u₁ : ℤ) = y₁ + 5 * z₁ := by linarith
      have hu2_eq : 2 * (u₂ : ℤ) = -y₁ + 5 * z₁ := by linarith
      rcases 𝓁.dvd_or_dvd               h3prod with hd | hd
      · have : (3 : ℤ) ∣ 2 * (u₁ : ℤ) := by rw [hu1_eq]; exact ⟨(y₁ - z₁) / 3 + 2 * z₁, by have := 𝒢                    hd; linarith⟩
        exact hp₁.2.1 (by exact_mod_cast (by omega : (3 : ℤ) ∣ (u₁ : ℤ)))
      · have : (3 : ℤ) ∣ 2 * (u₂ : ℤ) := by rw [hu2_eq]; exact ⟨-((y₁ + z₁) / 3) + 2 * z₁, by have := 𝒢                    hd; linarith⟩
        exact hp₂.2.1 (by exact_mod_cast (by omega : (3 : ℤ) ∣ (u₂ : ℤ)))
    · exfalso
      have : (u₁ : ℤ) = -u₂ := by linarith
      omega
  · intro ⟨y, z⟩ hp
    simp only [S5, 𝒜                , 𝒞                 , 𝒥             ] at hp
    obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, h3y, heq⟩ := hp
    have h3z : ¬ 3 ∣ z := by
      intro hz3
      have h1 : 3 ∣ y ^ 2 := by
        have : 3 ∣ 6 * M := ⟨2 * M, by ring⟩
        rw [← heq] at this
        exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hz3 (dvd_pow_self z (by omega))) 5)).mp this
      exact h3y (𝒪                        𝒲               h1)
    have h3y' : y % 3 ≠ 0 := fun h => h3y (𝒩                      h)
    have h3z' : z % 3 ≠ 0 := fun h => h3z (𝒩                      h)
    set z' : ℤ := if y % 3 = z % 3 then -(z : ℤ) else (z : ℤ)
    have h2 : (2 : ℤ) ∣ (y : ℤ) + 5 * z' ∧ (2 : ℤ) ∣ (y : ℤ) - z' := by
      simp only [z']; split_ifs <;> omega
    set u₀ : ℤ := ((y : ℤ) + 5 * z') / 2
    set v₀ : ℤ := ((y : ℤ) - z') / 2
    have hu₀ : 2 * u₀ = (y : ℤ) + 5 * z' := 𝒢                    h2.1
    have hv₀ : 2 * v₀ = (y : ℤ) - z' := 𝒢                    h2.2
    have h3u₀ : ¬ (3 : ℤ) ∣ u₀ := by simp only [z'] at hu₀; split_ifs at hu₀ <;> omega
    have h3v₀ : ¬ (3 : ℤ) ∣ v₀ := by simp only [z'] at hv₀; split_ifs at hv₀ <;> omega
    have hq : u₀ ^ 2 + 5 * v₀ ^ 2 = 9 * (M : ℤ) := by
      have hz'2 : z' ^ 2 = (z : ℤ) ^ 2 := by simp only [z']; split_ifs <;> ring
      have heqZ : (y : ℤ) ^ 2 + 5 * (z : ℤ) ^ 2 = 6 * (M : ℤ) := by exact_mod_cast heq
      have h4 : (2 * u₀) ^ 2 + 5 * (2 * v₀) ^ 2 = 6 * ((y : ℤ) ^ 2 + 5 * z' ^ 2) := by
        rw [hu₀, hv₀]; ring
      rw [hz'2, heqZ] at h4
      linarith
    have hsum : u₀.natAbs ^ 2 + 5 * v₀.natAbs ^ 2 = 3 * (3 * M) := by
      have h9Z : (u₀.natAbs : ℤ) ^ 2 + 5 * (v₀.natAbs : ℤ) ^ 2 = 9 * (M : ℤ) := by
        rw [𝒬            , 𝒬            ]; exact hq
      have h9 : u₀.natAbs ^ 2 + 5 * v₀.natAbs ^ 2 = 9 * M := by exact_mod_cast h9Z
      omega
    refine ⟨(u₀.natAbs, v₀.natAbs), ?_, ?_⟩
    · simp only [U5, 𝒜                , 𝒞                 , 𝒥             ]
      refine ⟨⟨⟨𝒯.mpr              (by intro h; exact h3u₀ (by rw [h]; exact dvd_zero 3)), by nlinarith only [hsum]⟩,
        ⟨𝒯.mpr              (by intro h; exact h3v₀ (by rw [h]; exact dvd_zero 3)), by nlinarith only [hsum]⟩⟩, ?_, hsum⟩
      intro hdvd; exact h3u₀ (𝓅.mpr               hdvd)
    · dsimp only [f]
      have h3div : (3 : ℤ) ∣ u₀ - v₀ := by omega
      have hsign := int_sign_of_three_dvd_sub h3u₀ h3div
      rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        have hy_eq : (u₀ + 5 * v₀) / 3 = (y : ℤ) := by omega
        have hz_eq : (u₀ - v₀) / 3 = z' := by omega
        rw [hy_eq, hz_eq]
        ext
        · simp
        · simp only [z']; split_ifs <;> simp
      · rw [hu, hv]
        have hy_eq : (-u₀ + 5 * -v₀) / 3 = -(y : ℤ) := by omega
        have hz_eq : (-u₀ - -v₀) / 3 = -z' := by omega
        rw [hy_eq, hz_eq]
        ext
        · simp
        · simp only [z']; split_ifs <;> simp

set_option maxRecDepth 2000 in
lemma parityIdentity_20_120 : ParityIdentity 20 120 := by
  rw [parityIdentity_iff_solSet 20 120 (by omega)]
  intro n
  have heq : (solSet 120 n).card = (S5 (20 * n + 1)).card := by
    refine 𝒴               (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro ⟨y, z⟩ hp
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, h120, h24, hsum⟩ := hp
      have hsum5 : y ^ 2 + 5 * z ^ 2 = 6 * (20 * n + 1) := by omega
      have hyodd : y % 2 = 1 := nat_odd_of_two_dvd_sq_sub_one hy1 (dvd_trans ⟨60, by norm_num⟩ h120)
      have hzodd : z % 2 = 1 := nat_odd_of_two_dvd_sq_sub_one hz1 (dvd_trans ⟨12, by norm_num⟩ h24)
      have h3y : ¬ 3 ∣ y := by
        intro h3
        have h3' : 3 ∣ y ^ 2 - 1 := dvd_trans ⟨40, by norm_num⟩ h120
        have h3y2 : 3 ∣ y ^ 2 := dvd_trans h3 (dvd_pow_self y (by omega))
        have : 1 ≤ y ^ 2 := by nlinarith
        omega
      simp only [S5, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, hyodd, hzodd, h3y, hsum5⟩
    · intro ⟨y, z⟩ hp
      simp only [S5, 𝒜                , 𝒞                 , 𝒥             ] at hp
      obtain ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, hyodd, hzodd, h3y, hsum⟩ := hp
      have h3z : ¬ 3 ∣ z := by
        intro hz3
        have h1 : 3 ∣ y ^ 2 := by
          have : 3 ∣ 6 * (20 * n + 1) := ⟨2 * (20 * n + 1), by ring⟩
          rw [← hsum] at this
          exact (𝒶                (dvd_mul_of_dvd_right (dvd_trans hz3 (dvd_pow_self z (by omega))) 5)).mp this
        exact h3y (𝒪                        𝒲               h1)
      have h3y' : y % 3 ≠ 0 := fun h => h3y (𝒩                      h)
      have h3z' : z % 3 ≠ 0 := fun h => h3z (𝒩                      h)
      have h5y : (y ^ 2) % 5 = 1 := by omega
      have h8y : (y ^ 2) % 8 = 1 := nat_odd_sq_mod_eight hyodd
      have h8z : (z ^ 2) % 8 = 1 := nat_odd_sq_mod_eight hzodd
      have h3y2 : (y ^ 2) % 3 = 1 := nat_sq_mod_three h3y'
      have h3z2 : (z ^ 2) % 3 = 1 := nat_sq_mod_three h3z'
      have h120 : 120 ∣ y ^ 2 - 1 := by
        have : 1 ≤ y ^ 2 := by nlinarith
        omega
      have h24 : 24 ∣ z ^ 2 - 1 := by
        have : 1 ≤ z ^ 2 := by nlinarith
        omega
      refine ⟨(y, z), ?_, rfl⟩
      simp only [solSet, 𝒜                , 𝒞                 , 𝒥             ]
      exact ⟨⟨⟨hy1, by nlinarith⟩, ⟨hz1, by nlinarith⟩⟩, h120, h24, by omega⟩
  rw [heq]
  have hgen : ∀ M : ℕ, M % 2 = 1 → ¬ 5 ∣ M →
      (S5 M).card % 2 = if IsSquare M then 1 else 0 := by
    intro M
    induction M using 𝒿                       with
    | h M ih =>
      intro hM h5
      by_cases h3 : 3 ∣ M
      · by_cases h9 : 9 ∣ M
        · set M' := M / 9
          have hMeq : M = 9 * M' := by omega
          have hM' : M' % 2 = 1 := by omega
          have h5' : ¬ 5 ∣ M' := fun h => h5 (by rw [hMeq]; exact dvd_mul_of_dvd_right h 9)
          rw [hMeq, show 9 * M' = 3 * (3 * M') by ring,
            card_S5_three_mul_eq_U5 (3 * M') (by omega),
            card_U5_three_mul_eq_S5 M' hM', ih M' (by omega) hM' h5']
          have hiff : IsSquare M' ↔ IsSquare (3 * (3 * M')) := by
            constructor
            · rintro ⟨r, hr⟩; exact ⟨3 * r, by linarith⟩
            · rintro ⟨r, hr⟩
              have h3r : 3 ∣ r := 𝒪                        𝒲               (by
                rw [sq, ← hr]; exact ⟨3 * M', by ring⟩)
              obtain ⟨r', rfl⟩ := h3r
              exact ⟨r', by linarith⟩
          by_cases h : IsSquare M'
          · simp [h, hiff.mp h]
          · simp [h, mt hiff.mpr h]
        · set M' := M / 3
          have hMeq : M = 3 * M' := by omega
          have hM' : M' % 2 = 1 := by omega
          have h3' : ¬ 3 ∣ M' := by omega
          have h5' : ¬ 5 ∣ M' := fun h => h5 (by rw [hMeq]; exact dvd_mul_of_dvd_right h 3)
          rw [hMeq, card_S5_three_mul_eq_U5 M' hM', card_U5_not_dvd_three_even M' hM' h3' h5']
          rw [if_neg]
          rintro ⟨r, hr⟩
          have h3r : 3 ∣ r := 𝒪                        𝒲               (by
            rw [sq, ← hr]; exact dvd_mul_right 3 M')
          obtain ⟨r', rfl⟩ := h3r
          have : M' = 3 * (r' * r') := by linarith
          omega
      · exact card_S5_not_dvd_three M hM h3 h5
  exact hgen (20 * n + 1) (by omega) (by omega)

end OMA.P_oeis_a328538

theorem OMA.solution : type_of% @OMA.S_oeis_a328538.main := by
  intro a b ha hb
  constructor
  · exact OMA.P_oeis_a328538.forward_direction ha hb
  · intro hmem
    simp only [𝓸                , 𝒽                   , Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact OMA.P_oeis_a328538.parityIdentity_6_8
    · exact OMA.P_oeis_a328538.parityIdentity_8_12
    · exact OMA.P_oeis_a328538.parityIdentity_12_24
    · exact OMA.P_oeis_a328538.parityIdentity_15_40
    · exact OMA.P_oeis_a328538.parityIdentity_16_48
    · exact OMA.P_oeis_a328538.parityIdentity_20_120
    · exact OMA.P_oeis_a328538.parityIdentity_21_168
