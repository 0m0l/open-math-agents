import OMAStatements.S_mo_510595
open ENNReal renaming toReal_ofReal → 𝓌,toReal_mono → 𝓎,toReal_sum → 𝓙,toReal_nonneg → 𝓢,add_right_inj → 𝓵,sum_ne_top → 𝓽,one_ne_top → 𝓾,ofReal → 𝔔,toReal_natCast → 𝔜,toReal_prod → 𝔨,toReal_pow → 𝔪,toReal_inv → 𝔫,toReal_zero → 𝕙,toReal_mul → 𝕚,ofReal_mul → 𝕛,natCast_ne_top → 𝕜,inv_mul_cancel → 𝕝
open Filter.Eventually renaming of_forall → 𝓛
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_univ → 𝒥,mem_image → 𝒪,card_univ → 𝒰,countable_toSet → 𝒲,mem_sdiff → 𝒴,card → 𝒵,mem_singleton → 𝒶,mem_image_of_mem → 𝒸,mem_map → 𝒻,le_sup → 𝒿,mem_insert → 𝓀,sum_const → 𝓁,sup_le → 𝓃,card_image_of_injective → 𝓅,mem_powersetCard → 𝓇,powersetCard → 𝓈,card_le_card → 𝓉,card_le_card_of_injOn → 𝓋,card_le_univ → 𝓏,mem_union_right → 𝓐,sum_le_sum → 𝓒,sum_congr → 𝓔,mem_singleton_self → 𝓖,card_map → 𝓘,exists_max_image → 𝓚,mem_union → 𝓧,card_insert_of_notMem → 𝓨,notMem_empty → 𝓬,mem_product → 𝓭,prod_congr → 𝓯,card_powersetCard → 𝓰,mem_compl → 𝓳,sum_add_distrib → 𝓴,mem_union_left → 𝓷,card_union_le → 𝓸,card_image_le → 𝓹,mem_powerset → 𝓻,card_product → 𝓼,subset_univ → 𝔀,prod_nonneg → 𝔁,range → 𝔃,prod_const → 𝔄,card_compl → 𝔅,card_sdiff_add_card_inter → 𝔇,sum_boole → 𝔊,mem_range → 𝔍,mem_inter → 𝔎,card_union_of_disjoint → 𝔒,mul_sum → 𝔘,card_image_of_injOn → 𝔙,mem_insert_self → 𝔟,mem_map_of_mem → 𝔣,card_filter_le → 𝔤,disjoint_left → 𝔧,sum_ite_mem → 𝔭,univ_inter → 𝔯,mem_erase → 𝔴,sum_comm → 𝔷,prod_pow → 𝔸,card_bij → 𝔹,sum_pair → 𝕞,sum_nonneg → 𝕟,sum_le_sum_of_subset_of_nonneg → 𝕠,sum_div → 𝕡,prod_mul_prod_compl → 𝕢,prod_le_prod → 𝕣,prod_image → 𝕤,prod_eq_one → 𝕥,mem_biUnion → 𝕦,measurable_sum → 𝕧,inter_subset_right → 𝕨,exists_subset_card_eq → 𝕩,exists_mem_eq_sup → 𝕪,eq_of_subset_of_card_le → 𝕫,card_sdiff_of_subset → 𝕬,card_powerset → 𝕭,card_erase_of_mem → 𝕮,card_empty → 𝕯,card_biUnion_le → 𝕰
open Fintype renaming card_fin → 𝒬,card_perm → 𝓑,equivFinOfCardEq → 𝓗,card → 𝓩,card_coe → 𝓲,card_prod → 𝔂,sum_prod_type → 𝔞,card_finset → 𝔦,prod_prod_type → 𝕕,card_le_of_injective → 𝕖,card_fun → 𝕗,bijective_iff_injective_and_card → 𝕘
open Function renaming Injective → 𝒦,onFun → 𝓶,Bijective → 𝔥,Involutive → 𝕔
open Nat renaming factorial → 𝒩,cast_nonneg → 𝒯,factorial_pos → 𝒽,descFactorial_eq_factorial_mul_choose → 𝓓,floor → 𝓜,lt_floor_add_one → 𝓫,floor_le → 𝔏,cast_pos → 𝔐,cast_mul → 𝔑,ceil → 𝔛,descFactorial_le_pow → 𝔢,cast → 𝔮,mul_le_mul_left → 𝔳,succ_le_of_lt → 𝕁,le_of_lt_succ → 𝕂,mul_le_mul → 𝕆,floor_mono → 𝕊,le_floor → 𝕏,cast_one → 𝕐,zero_le → 𝕒,le_ceil → 𝕓
open Real renaming sqrt → 𝒢,exp → 𝒹,sqrt_le_sqrt → 𝓱,log → 𝓺,sq_sqrt → 𝔈,exp_pos → 𝔉,norm_eq_abs → 𝔓,pow_div_factorial_le_exp → 𝔖,volume_Ioo → 𝔗,mul_self_sqrt → 𝔱,exp_one_lt_d9 → 𝔲,rpow_natCast → 𝔶,sqrt_nonneg → 𝔾,exp_nat_mul → 𝕀,sqrt_pos → 𝕄,sqrt_sq → 𝕍,log_pos → 𝕎,volume_Icc → 𝕲,sqrt_div → 𝕳,rpow_one → 𝕴,rpow_nonneg → 𝕵,rpow_mul → 𝕶,norm_of_nonneg → 𝕷,geom_mean_le_arith_mean_weighted → 𝕸,exp_mul → 𝕹,exp_log → 𝕺,exp_le_exp → 𝕻,exp_add → 𝕼,continuous_exp → 𝕽,add_one_le_exp → 𝕾
open Set renaming mem_prod → 𝒱,mem_ofPred_eq → 𝒳,mem_Ico → 𝒷,mem_univ → 𝒾,mem_iUnion → 𝓂,disjoint_left → 𝓆,indicator → 𝓊,mem_preimage → 𝓍,indicator_of_notMem → 𝓠,univ → 𝓣,mem_inter_iff → 𝓥,mem_compl_iff → 𝓦,indicator_of_mem → 𝓪,mem_iInter → 𝓮,InjOn → 𝓿,mem_biUnion → 𝔚,biUnion_of_singleton → 𝔡,inter_subset_right → 𝔩,mem_singleton_iff → 𝔬,mem_pi → 𝔵,to_countable → 𝕃,mem_union → 𝕌


-- Credit: @kent234535

/-!
# Proof of `OMA.S_mo_510595.main`

We prove that for a uniformly random permutation `π ∈ S_n`, the expected number of longest
increasing subsequences `EM n` satisfies `Real.exp (c * Real.sqrt n) ≤ EM n` for an explicit
constant `c > 0` and all sufficiently large `n`.

Architecture (100% elementary, self-contained):
1. Elementary combinatorial & real inequalities: `b! ≥ (b/3)^b`, `choose A B ≤ (3A/B)^B`,
   AM-GM on `Fin d`, Erdős–Szekeres `lis π * lds π ≥ n`, Stirling upper tail
   `P(lis ≥ 3√n) ≤ (8/9)^{3√n}`, and window lower bound `P(√n/2 ≤ lis < 3√n) ≥ 1/12`.
2. Continuous-to-discrete bridge on `([0,1]²)ⁿ` with `μ n = Measure.pi (fun _ => u2)`:
   open simplex cells `Cell σ τ` give `∫ numLISPts P d(μ n) = EM n` and transfer the
   `lis` window bound to `μ n`.
3. Product rectangle bounds and `Fin n` coordinate-splitting `MeasurePreserving` lemmas.
4. Two-scale grid lemma (`M = 8, C₀ = 10⁸, r = 3, S = 2`): on an event of probability `≥ 1/20`,
   an `n'`-point configuration has `≥ d₀ = ⌊√n'/80⌋` distinct empty fine cells strictly bracketed
   by two elements of an LIS separated by `≤ 7` intermediate LIS points.
5. Super-highway diamond insertion (`s = 34` points in a fine cell): deterministic `2^{K(P)} ≤ numLISPts P`
   and `t = 1` coupling `∫ K d(μ n) ≥ c₁ √n`.
6. Jensen's inequality for `exp` yields `EM n ≥ exp((log 2 * c₁) √n)`.
-/

namespace OMA.P_mo_510595

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_510595
open scoped ENNReal BigOperators

/-! ## Section 1: Elementary Combinatorial & Real Inequalities -/

lemma exp_one_le_three : 𝒹        1 ≤ 3 :=
  le_trans 𝔲.le                  (by norm_num)

lemma pow_div_three_le_factorial (b : ℕ) : ((b : ℝ) / 3) ^ b ≤ (b.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast 𝒽                 b
  have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ 𝒹        (b : ℝ) :=
    𝔖                             (b : ℝ) (𝒯               b) b
  have hexp3 : 𝒹        (b : ℝ) ≤ 3 ^ b := by
    rw [show (b : ℝ) = (b : ℕ) * (1 : ℝ) by ring, 𝕀               ]
    exact pow_le_pow_left₀ (𝔉            1).le exp_one_le_three b
  have h1 : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ 3 ^ b := le_trans hexp hexp3
  have h2 : (b : ℝ) ^ b ≤ 3 ^ b * (b.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp h1
  rw [div_pow]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ b)).mpr (by linarith)

lemma choose_le_three_mul_div_pow (A B : ℕ) (hB : 1 ≤ B) :
    (A.choose B : ℝ) ≤ (3 * (A : ℝ) / (B : ℝ)) ^ B := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hfac_pos : (0 : ℝ) < (B.factorial : ℝ) := by exact_mod_cast 𝒽                 B
  have hdesc : (A.choose B : ℝ) * (B.factorial : ℝ) ≤ (A : ℝ) ^ B := by
    have h1 : B.factorial * A.choose B = A.descFactorial B :=
      𝓓                                         A B |>.symm
    have h2 : A.descFactorial B ≤ A ^ B := 𝔢                        A B
    have h3 : (B.factorial * A.choose B : ℕ) ≤ A ^ B := h1 ▸ h2
    have h4 : (B.factorial : ℝ) * (A.choose B : ℝ) ≤ (A : ℝ) ^ B := by exact_mod_cast h3
    linarith
  have hfac_lb : ((B : ℝ) / 3) ^ B ≤ (B.factorial : ℝ) := pow_div_three_le_factorial B
  have h3B_pos : (0 : ℝ) < ((B : ℝ) / 3) ^ B := by positivity
  have hmul : (A.choose B : ℝ) * ((B : ℝ) / 3) ^ B ≤ (A : ℝ) ^ B :=
    le_trans (mul_le_mul_of_nonneg_left hfac_lb (𝒯               _)) hdesc
  have hdiv : (A.choose B : ℝ) ≤ (A : ℝ) ^ B / ((B : ℝ) / 3) ^ B :=
    (le_div_iff₀ h3B_pos).mpr hmul
  refine le_trans hdiv (le_of_eq ?_)
  rw [← div_pow]
  congr 1
  field_simp [hB_pos.ne']

lemma prod_le_sum_div_pow {d : ℕ} (hd : 1 ≤ d) (f : Fin d → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∏ t : Fin d, f t) ≤ ((∑ t : Fin d, f t) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hw_nn : ∀ t ∈ (𝒞           : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ := fun _ _ => by positivity
  have hw_sum : ∑ _t ∈ (𝒞           : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
    simp [𝓁               , 𝒰               , 𝒬               , mul_inv_cancel₀ hd_pos.ne']
  have hgm := 𝕸                                     𝒞           (fun _ => (d : ℝ)⁻¹) f
    hw_nn hw_sum (fun t _ => hf t)
  have hpow := pow_le_pow_left₀ (𝔁                  fun t _ => 𝕵                (hf t) _) hgm d
  have hlhs : (∏ t : Fin d, f t ^ (d : ℝ)⁻¹) ^ d = ∏ t : Fin d, f t := by
    rw [← 𝔸              ]
    refine 𝓯                 rfl fun t _ => ?_
    rw [← 𝔶                , ← 𝕶             (hf t), inv_mul_cancel₀ hd_pos.ne', 𝕴            ]
  have hrhs : ∑ t : Fin d, (d : ℝ)⁻¹ * f t = (∑ t : Fin d, f t) / (d : ℝ) := by
    rw [← 𝔘             , div_eq_inv_mul]
  rwa [hlhs, hrhs] at hpow

/-- Decreasing subsequence predicate for permutations (used for Erdős–Szekeres). -/
abbrev IsDecr {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → π j < π i

/-- Length of a longest decreasing subsequence. -/
def lds {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((𝒞           : Finset (Finset (Fin n))).filter (IsDecr π)).sup 𝒵          

lemma card_le_lis {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)} (hs : IsIncr π s) :
    s.card ≤ lis π :=
  𝒿             (f := 𝒵          ) (𝒜.mpr                 ⟨𝒥               s, hs⟩)

lemma card_le_lds {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)} (hs : IsDecr π s) :
    s.card ≤ lds π :=
  𝒿             (f := 𝒵          ) (𝒜.mpr                 ⟨𝒥               s, hs⟩)

/-- Reversing input indices swaps `lis` and `lds`. -/
def revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π

lemma revPerm_involutive {n : ℕ} : 𝕔                   (@revPerm n) := by
  intro π
  ext i
  simp [revPerm, Equiv.trans_apply, Fin.revPerm_apply]

lemma lds_eq_lis_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : lds π = lis (revPerm π) := by
  apply le_antisymm
  · refine 𝓃             fun s hs => ?_
    have hdec : IsDecr π s := (𝒜.mp                 hs).2
    let t := s.map Fin.revPerm.toEmbedding
    have hinc : IsIncr (revPerm π) t := by
      intro i hi j hj hij
      rcases 𝒻.mp              hi with ⟨a, ha, rfl⟩
      rcases 𝒻.mp              hj with ⟨b, hb, rfl⟩
      simp only [Equiv.toEmbedding_apply, revPerm, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
      have hba : b < a := by
        have := Fin.rev_lt_rev.mpr hij
        simpa [Fin.revPerm_apply] using this
      exact hdec b hb a ha hba
    calc s.card = t.card := (𝓘               _).symm
      _ ≤ lis (revPerm π) := card_le_lis hinc
  · refine 𝓃             fun s hs => ?_
    have hinc : IsIncr (revPerm π) s := (𝒜.mp                 hs).2
    let t := s.map Fin.revPerm.toEmbedding
    have hdec : IsDecr π t := by
      intro i hi j hj hij
      rcases 𝒻.mp              hi with ⟨a, ha, rfl⟩
      rcases 𝒻.mp              hj with ⟨b, hb, rfl⟩
      have hba : b < a := by
        have := Fin.rev_lt_rev.mpr hij
        simpa [Fin.revPerm_apply] using this
      have hlt := hinc b hb a ha hba
      simpa [Equiv.toEmbedding_apply, revPerm, Equiv.trans_apply, Fin.revPerm_apply] using hlt
    calc s.card = t.card := (𝓘               _).symm
      _ ≤ lds π := card_le_lds hdec

/-- Erdős–Szekeres theorem on `Equiv.Perm (Fin n)`: `n ≤ lis π * lds π`. -/
lemma erdos_szekeres {n : ℕ} (π : Equiv.Perm (Fin n)) : n ≤ lis π * lds π := by
  let incEnd (i : Fin n) : ℕ :=
    ((𝒞           : Finset (Finset (Fin n))).filter
      (fun s => IsIncr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)).sup 𝒵          
  let decEnd (i : Fin n) : ℕ :=
    ((𝒞           : Finset (Finset (Fin n))).filter
      (fun s => IsDecr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)).sup 𝒵          
  have hinc_pos : ∀ i : Fin n, 1 ≤ incEnd i := fun i => by
    have hmem : ({i} : Finset (Fin n)) ∈ (𝒞           : Finset (Finset (Fin n))).filter
        (fun s => IsIncr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i) := by
      refine 𝒜.mpr                 ⟨𝒥               _, ?_, 𝓖                         i, fun j hj => ?_⟩
      · intro a ha b hb hab
        rw [𝒶.mp                    ha, 𝒶.mp                    hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (𝒶.mp                    hj).le
    exact 𝒿             (f := 𝒵          ) hmem
  have hdec_pos : ∀ i : Fin n, 1 ≤ decEnd i := fun i => by
    have hmem : ({i} : Finset (Fin n)) ∈ (𝒞           : Finset (Finset (Fin n))).filter
        (fun s => IsDecr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i) := by
      refine 𝒜.mpr                 ⟨𝒥               _, ?_, 𝓖                         i, fun j hj => ?_⟩
      · intro a ha b hb hab
        rw [𝒶.mp                    ha, 𝒶.mp                    hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (𝒶.mp                    hj).le
    exact 𝒿             (f := 𝒵          ) hmem
  have hinc_le : ∀ i : Fin n, incEnd i ≤ lis π := fun i =>
    𝓃             fun s hs => card_le_lis (𝒜.mp                 hs).2.1
  have hdec_le : ∀ i : Fin n, decEnd i ≤ lds π := fun i =>
    𝓃             fun s hs => card_le_lds (𝒜.mp                 hs).2.1
  have hinc_att : ∀ i : Fin n, ∃ s : Finset (Fin n),
      IsIncr π s ∧ i ∈ s ∧ (∀ j ∈ s, j ≤ i) ∧ s.card = incEnd i := by
    intro i
    let F := (𝒞           : Finset (Finset (Fin n))).filter
      (fun s => IsIncr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)
    have hne : F.Nonempty := ⟨{i}, by
      refine 𝒜.mpr                 ⟨𝒥               _, ?_, 𝓖                         i, fun j hj => ?_⟩
      · intro a ha b hb hab; rw [𝒶.mp                    ha, 𝒶.mp                    hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (𝒶.mp                    hj).le⟩
    obtain ⟨s, hsF, hmax⟩ := 𝓚                       F 𝒵           hne
    refine ⟨s, (𝒜.mp                 hsF).2.1, (𝒜.mp                 hsF).2.2.1,
      (𝒜.mp                 hsF).2.2.2, ?_⟩
    exact le_antisymm (𝒿             (f := 𝒵          ) hsF) (𝓃             hmax)
  have hdec_att : ∀ i : Fin n, ∃ s : Finset (Fin n),
      IsDecr π s ∧ i ∈ s ∧ (∀ j ∈ s, j ≤ i) ∧ s.card = decEnd i := by
    intro i
    let F := (𝒞           : Finset (Finset (Fin n))).filter
      (fun s => IsDecr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)
    have hne : F.Nonempty := ⟨{i}, by
      refine 𝒜.mpr                 ⟨𝒥               _, ?_, 𝓖                         i, fun j hj => ?_⟩
      · intro a ha b hb hab; rw [𝒶.mp                    ha, 𝒶.mp                    hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (𝒶.mp                    hj).le⟩
    obtain ⟨s, hsF, hmax⟩ := 𝓚                       F 𝒵           hne
    refine ⟨s, (𝒜.mp                 hsF).2.1, (𝒜.mp                 hsF).2.2.1,
      (𝒜.mp                 hsF).2.2.2, ?_⟩
    exact le_antisymm (𝒿             (f := 𝒵          ) hsF) (𝓃             hmax)
  let φ : Fin n → Fin (lis π) × Fin (lds π) := fun i =>
    (⟨incEnd i - 1, by have := hinc_pos i; have := hinc_le i; omega⟩,
     ⟨decEnd i - 1, by have := hdec_pos i; have := hdec_le i; omega⟩)
  have hinj : 𝒦                  φ := by
    have hlt_ne : ∀ {i j : Fin n}, i < j → φ i ≠ φ j := by
      intro i j hlt hij
      have h1 : incEnd i = incEnd j := by
        have := congrArg (fun p => p.1.val) hij
        dsimp only [φ] at this
        have hi := hinc_pos i; have hj := hinc_pos j; omega
      have h2 : decEnd i = decEnd j := by
        have := congrArg (fun p => p.2.val) hij
        dsimp only [φ] at this
        have hi := hdec_pos i; have hj := hdec_pos j; omega
      rcases lt_or_gt_of_ne (π.injective.ne hlt.ne) with hpi | hpi
      · obtain ⟨s, hs_inc, hi_s, hs_le, hs_card⟩ := hinc_att i
        have hj_not : j ∉ s := fun hj => not_lt.mpr (hs_le j hj) hlt
        have hs'_inc : IsIncr π (insert j s) := by
          intro a ha b hb hab
          rcases 𝓀.mp                 ha with rfl | ha'
          · rcases 𝓀.mp                 hb with rfl | hb'
            · exact (lt_irrefl _ hab).elim
            · exact (not_lt.mpr (le_trans (hs_le b hb') hlt.le) hab).elim
          · rcases 𝓀.mp                 hb with rfl | hb'
            · rcases eq_or_lt_of_le (hs_le a ha') with rfl | hal
              · exact hpi
              · exact lt_trans (hs_inc a ha' i hi_s hal) hpi
            · exact hs_inc a ha' b hb' hab
        have hs'_mem : insert j s ∈ (𝒞           : Finset (Finset (Fin n))).filter
            (fun t => IsIncr π t ∧ j ∈ t ∧ ∀ k ∈ t, k ≤ j) := by
          refine 𝒜.mpr                 ⟨𝒥               _, hs'_inc, 𝔟                      j s,
            fun k hk => ?_⟩
          rcases 𝓀.mp                 hk with rfl | hk'
          · exact le_rfl
          · exact le_trans (hs_le k hk') hlt.le
        have hge : (insert j s).card ≤ incEnd j := 𝒿             (f := 𝒵          ) hs'_mem
        rw [𝓨                            hj_not, hs_card] at hge
        omega
      · obtain ⟨s, hs_dec, hi_s, hs_le, hs_card⟩ := hdec_att i
        have hj_not : j ∉ s := fun hj => not_lt.mpr (hs_le j hj) hlt
        have hs'_dec : IsDecr π (insert j s) := by
          intro a ha b hb hab
          rcases 𝓀.mp                 ha with rfl | ha'
          · rcases 𝓀.mp                 hb with rfl | hb'
            · exact (lt_irrefl _ hab).elim
            · exact (not_lt.mpr (le_trans (hs_le b hb') hlt.le) hab).elim
          · rcases 𝓀.mp                 hb with rfl | hb'
            · rcases eq_or_lt_of_le (hs_le a ha') with rfl | hal
              · exact hpi
              · exact lt_trans hpi (hs_dec a ha' i hi_s hal)
            · exact hs_dec a ha' b hb' hab
        have hs'_mem : insert j s ∈ (𝒞           : Finset (Finset (Fin n))).filter
            (fun t => IsDecr π t ∧ j ∈ t ∧ ∀ k ∈ t, k ≤ j) := by
          refine 𝒜.mpr                 ⟨𝒥               _, hs'_dec, 𝔟                      j s,
            fun k hk => ?_⟩
          rcases 𝓀.mp                 hk with rfl | hk'
          · exact le_rfl
          · exact le_trans (hs_le k hk') hlt.le
        have hge : (insert j s).card ≤ decEnd j := 𝒿             (f := 𝒵          ) hs'_mem
        rw [𝓨                            hj_not, hs_card] at hge
        omega
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_ne hlt hij
    · exact hlt_ne hlt hij.symm
  have hcard := 𝕖                            φ hinj
  simpa [𝒬               , 𝔂                ] using hcard

lemma avg_lis_ge_sqrt (n : ℕ) :
    𝒢         (n : ℝ) ≤ (∑ π : Equiv.Perm (Fin n), (lis π : ℝ)) / (𝒩             n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (𝒩             n : ℝ) := by exact_mod_cast 𝒽                 n
  have hsum_eq : ∑ π : Equiv.Perm (Fin n), (lds π : ℝ) =
      ∑ π : Equiv.Perm (Fin n), (lis π : ℝ) := by
    simp_rw [lds_eq_lis_revPerm]
    exact Equiv.sum_comp (Equiv.ofBijective revPerm revPerm_involutive.bijective)
      (fun π : Equiv.Perm (Fin n) => (lis π : ℝ))
  have hpt : ∀ π : Equiv.Perm (Fin n), 2 * 𝒢         (n : ℝ) ≤ (lis π : ℝ) + (lds π : ℝ) := by
    intro π
    have hes : (n : ℝ) ≤ (lis π : ℝ) * (lds π : ℝ) := by exact_mod_cast erdos_szekeres π
    have hsq : (2 * 𝒢         (n : ℝ)) ^ 2 ≤ ((lis π : ℝ) + (lds π : ℝ)) ^ 2 := by
      have h0 : (𝒢         (n : ℝ)) ^ 2 = (n : ℝ) := 𝔈            (𝒯               n)
      nlinarith [sq_nonneg ((lis π : ℝ) - (lds π : ℝ)), h0, hes]
    nlinarith [𝔾                (n : ℝ), (𝒯               (lis π) : (0 : ℝ) ≤ lis π),
      (𝒯               (lds π) : (0 : ℝ) ≤ lds π)]
  have hsum_lb : (𝒩             n : ℝ) * (2 * 𝒢         (n : ℝ)) ≤
      ∑ π : Equiv.Perm (Fin n), ((lis π : ℝ) + (lds π : ℝ)) := by
    calc (𝒩             n : ℝ) * (2 * 𝒢         (n : ℝ))
        = ∑ _π : Equiv.Perm (Fin n), 2 * 𝒢         (n : ℝ) := by
          rw [𝓁               , 𝒰               , 𝓑                , 𝒬               , nsmul_eq_mul]
      _ ≤ ∑ π : Equiv.Perm (Fin n), ((lis π : ℝ) + (lds π : ℝ)) :=
          𝓒                 fun π _ => hpt π
  rw [𝓴                     , hsum_eq] at hsum_lb
  rw [le_div_iff₀ hfac_pos]
  linarith

/-- Any strictly monotone function `Fin k → Fin k` is the identity. -/
lemma strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) (a : Fin k) : f a = a := by
  cases k with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hge : ∀ x : Fin (m + 1), x ≤ f x := by
      intro x
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ x ih =>
        have hlt : f x.castSucc < f x.succ := hf Fin.castSucc_lt_succ
        have h1 : x.castSucc.val ≤ (f x.castSucc).val := ih
        have h2 : (f x.castSucc).val < (f x.succ).val := hlt
        exact Fin.mk_le_mk.mpr (𝕁                 (lt_of_le_of_lt (by simpa using h1) h2))
    have hbij : 𝔥                  f := ⟨hf.injective, Finite.injective_iff_surjective.mp hf.injective⟩
    let e : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective f hbij
    have hinv_sm : StrictMono e.symm := by
      intro x y hxy
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
      · exact hxy.ne (e.symm.injective heq).symm
      · have h1 : e (e.symm y) < e (e.symm x) := hf hlt
        simp only [Equiv.apply_symm_apply] at h1
        exact lt_asymm hxy h1
    have hge_inv : ∀ x : Fin (m + 1), x ≤ e.symm x := by
      intro x
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ x ih =>
        have hlt : e.symm x.castSucc < e.symm x.succ := hinv_sm Fin.castSucc_lt_succ
        have h1 : x.castSucc.val ≤ (e.symm x.castSucc).val := ih
        have h2 : (e.symm x.castSucc).val < (e.symm x.succ).val := hlt
        exact Fin.mk_le_mk.mpr (𝕁                 (lt_of_le_of_lt (by simpa using h1) h2))
    have hle : f a ≤ a := by
      have := hge_inv (f a)
      have he : e.symm (f a) = a := by
        change e.symm (e a) = a
        exact e.symm_apply_apply a
      rwa [he] at this
    exact le_antisymm hle (hge a)

/-- Number of permutations of `Fin n` mapping a `k`-subset `I` increasingly onto a `k`-subset `J`
is `(n - k)!`. -/
lemma card_perm_fixing_subset {n k : ℕ} (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
    ((𝒞           : Finset (Equiv.Perm (Fin n))).filter
      (fun π : Equiv.Perm (Fin n) => I.image π = J ∧ IsIncr π I)).card = (n - k).factorial := by
  let eI : Fin k ≃o I := I.orderIsoOfFin hI
  let eJ : Fin k ≃o J := J.orderIsoOfFin hJ
  have hchar : ∀ π : Equiv.Perm (Fin n),
      (I.image π = J ∧ IsIncr π I) ↔
        ∀ a : Fin k, π (eI a).1 = (eJ a).1 := by
    intro π
    constructor
    · rintro ⟨him, hinc⟩
      have hmem : ∀ x : I, π x.1 ∈ J := fun x => him ▸ 𝒸                       π x.2
      let f : Fin k → Fin k := fun a => eJ.symm ⟨π (eI a).1, hmem (eI a)⟩
      have hf_sm : StrictMono f := by
        intro a b hab
        have h1 : (eI a).1 < (eI b).1 := eI.strictMono hab
        have h2 : π (eI a).1 < π (eI b).1 := hinc _ (eI a).2 _ (eI b).2 h1
        exact eJ.symm.strictMono h2
      intro a
      have hfa : f a = a := strictMono_fin_eq_id hf_sm a
      have := congrArg (fun x => (eJ x).1) hfa
      simpa [f] using this
    · intro hfix
      constructor
      · ext y
        simp only [𝒪               ]
        constructor
        · rintro ⟨x, hx, rfl⟩
          let a := eI.symm ⟨x, hx⟩
          have ha : (eI a).1 = x := congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
          rw [← ha, hfix a]
          exact (eJ a).2
        · intro hy
          let a := eJ.symm ⟨y, hy⟩
          refine ⟨(eI a).1, (eI a).2, ?_⟩
          rw [hfix a]
          exact congrArg Subtype.val (eJ.apply_symm_apply ⟨y, hy⟩)
      · intro x hx y hy hxy
        let a := eI.symm ⟨x, hx⟩
        let b := eI.symm ⟨y, hy⟩
        have ha : (eI a).1 = x := congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
        have hb : (eI b).1 = y := congrArg Subtype.val (eI.apply_symm_apply ⟨y, hy⟩)
        have hab : a < b := by
          have : (⟨x, hx⟩ : I) < ⟨y, hy⟩ := hxy
          exact eI.symm.strictMono this
        rw [← ha, ← hb, hfix a, hfix b]
        exact eJ.strictMono hab
  have hfilt : (𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π : Equiv.Perm (Fin n) => I.image π = J ∧ IsIncr π I) =
      (𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π : Equiv.Perm (Fin n) => ∀ a : Fin k, π (eI a).1 = (eJ a).1) := by
    ext π; simp [hchar]
  rw [hfilt]
  have hIc : (Iᶜ : Finset (Fin n)).card = n - k := by
    rw [𝔅                , 𝒬               , hI]
  have hJc : (Jᶜ : Finset (Fin n)).card = n - k := by
    rw [𝔅                , 𝒬               , hJ]
  have hcardI : 𝓩            {x : Fin n // x ∈ Iᶜ} = n - k := by
    rw [𝓲               ]; exact hIc
  have hcardJ : 𝓩            {x : Fin n // x ∈ Jᶜ} = n - k := by
    rw [𝓲               ]; exact hJc
  let eIc : Fin (n - k) ≃ {x : Fin n // x ∉ I} :=
    (𝓗                        hcardI).symm.trans
      (Equiv.subtypeEquivRight fun x => 𝓳               )
  let eJc : Fin (n - k) ≃ {x : Fin n // x ∉ J} :=
    (𝓗                        hcardJ).symm.trans
      (Equiv.subtypeEquivRight fun x => 𝓳               )
  let toPerm : Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) := fun σ =>
    let f : Fin n → Fin n := fun x =>
      if hx : x ∈ I then (eJ (eI.symm ⟨x, hx⟩)).1
      else (eJc (σ (eIc.symm ⟨x, hx⟩))).1
    let g : Fin n → Fin n := fun y =>
      if hy : y ∈ J then (eI (eJ.symm ⟨y, hy⟩)).1
      else (eIc (σ.symm (eJc.symm ⟨y, hy⟩))).1
    { toFun := f
      invFun := g
      left_inv := fun x => by
        dsimp only [f, g]
        by_cases hx : x ∈ I
        · simp only [dif_pos hx]
          have hmem : (eJ (eI.symm ⟨x, hx⟩)).1 ∈ J := (eJ _).2
          simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply]
          exact congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
        · simp only [dif_neg hx]
          have hnot : (eJc (σ (eIc.symm ⟨x, hx⟩))).1 ∉ J := (eJc _).2
          simp only [dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
          exact congrArg Subtype.val (eIc.apply_symm_apply ⟨x, hx⟩)
      right_inv := fun y => by
        dsimp only [f, g]
        by_cases hy : y ∈ J
        · simp only [dif_pos hy]
          have hmem : (eI (eJ.symm ⟨y, hy⟩)).1 ∈ I := (eI _).2
          simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply]
          exact congrArg Subtype.val (eJ.apply_symm_apply ⟨y, hy⟩)
        · simp only [dif_neg hy]
          have hnot : (eIc (σ.symm (eJc.symm ⟨y, hy⟩))).1 ∉ I := (eIc _).2
          simp only [dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply] }
  have hbij : Set.BijOn toPerm (𝒞           : Finset (Equiv.Perm (Fin (n - k))))
      ((𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π => ∀ a : Fin k, π (eI a).1 = (eJ a).1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro σ _
      refine 𝒜.mpr                 ⟨𝒥               _, fun a => ?_⟩
      change (if hx : (eI a).1 ∈ I then (eJ (eI.symm ⟨(eI a).1, hx⟩)).1 else _) = (eJ a).1
      rw [dif_pos (eI a).2]
      simp
    · intro σ₁ _ σ₂ _ heq
      apply Equiv.ext
      intro t
      have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π (eIc t).1) heq
      change (if hx : (eIc t).1 ∈ I then _ else (eJc (σ₁ (eIc.symm ⟨(eIc t).1, hx⟩))).1) =
        (if hx : (eIc t).1 ∈ I then _ else (eJc (σ₂ (eIc.symm ⟨(eIc t).1, hx⟩))).1) at h1
      rw [dif_neg (eIc t).2, dif_neg (eIc t).2] at h1
      have h2 : σ₁ (eIc.symm (eIc t)) = σ₂ (eIc.symm (eIc t)) := eJc.injective (Subtype.ext h1)
      simpa using h2
    · intro π hπ
      have hfix := (𝒜.mp                 hπ).2
      have hmaps : ∀ x : Fin n, x ∈ I ↔ π x ∈ J := by
        intro x
        constructor
        · intro hx
          let a := eI.symm ⟨x, hx⟩
          have ha : (eI a).1 = x := congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
          rw [← ha, hfix a]; exact (eJ a).2
        · intro hy
          let a := eJ.symm ⟨π x, hy⟩
          have ha : (eJ a).1 = π x := congrArg Subtype.val (eJ.apply_symm_apply ⟨π x, hy⟩)
          have heq : π (eI a).1 = π x := (hfix a).trans ha
          rw [← π.injective heq]; exact (eI a).2
      let σ : Equiv.Perm (Fin (n - k)) :=
        { toFun := fun t => eJc.symm ⟨π (eIc t).1, fun h => (eIc t).2 ((hmaps _).mpr h)⟩
          invFun := fun u => eIc.symm ⟨π.symm (eJc u).1, fun h => (eJc u).2 (by
            have := (hmaps _).mp h; simpa using this)⟩
          left_inv := fun t => by simp
          right_inv := fun u => by simp }
      refine ⟨σ, 𝒥               _, ?_⟩
      apply Equiv.ext
      intro x
      change (if hx : x ∈ I then (eJ (eI.symm ⟨x, hx⟩)).1
        else (eJc (σ (eIc.symm ⟨x, hx⟩))).1) = π x
      by_cases hx : x ∈ I
      · rw [dif_pos hx]
        have := hfix (eI.symm ⟨x, hx⟩)
        simpa using this.symm
      · rw [dif_neg hx]
        simp [σ]
  have hcard : (𝒞           : Finset (Equiv.Perm (Fin (n - k)))).card =
      ((𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π => ∀ a : Fin k, π (eI a).1 = (eJ a).1)).card :=
    𝔹               (fun σ _ => toPerm σ)
      (fun σ hσ => hbij.mapsTo hσ)
      (fun a ha b hb h => hbij.injOn ha hb h)
      (fun π hπ => by obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn hπ; exact ⟨σ, hσ, rfl⟩)
  simpa [𝓑                , 𝒬               ] using hcard.symm

/-- Elementary first-moment upper tail for `lis`:
`#{π | L ≤ lis π} / n! ≤ (n ^ L) / (L!)^2`. -/
lemma card_lis_ge_le (n L : ℕ) :
    (((𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card : ℝ) ≤
      (𝒩             n : ℝ) * ((n : ℝ) ^ L / ((L.factorial : ℝ) ^ 2)) := by
  by_cases hLn : L ≤ n
  · have hsub : (𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π) ⊆
        (𝓈                   L (𝒞           : Finset (Fin n)) ×ˢ
          𝓈                   L (𝒞           : Finset (Fin n))).biUnion
        (fun p => (𝒞           : Finset (Equiv.Perm (Fin n))).filter
          (fun π => p.1.image π = p.2 ∧ IsIncr π p.1)) := by
      intro π hπ
      have hL : L ≤ lis π := (𝒜.mp                 hπ).2
      have hex : ∃ s : Finset (Fin n), IsIncr π s ∧ s.card = lis π := by
        let F := (𝒞           : Finset (Finset (Fin n))).filter (IsIncr π)
        have hne : F.Nonempty := ⟨∅, 𝒜.mpr                 ⟨𝒥               _,
          fun a ha => (𝓬                   a ha).elim⟩⟩
        obtain ⟨s, hsF, hmax⟩ := 𝓚                       F 𝒵           hne
        exact ⟨s, (𝒜.mp                 hsF).2,
          le_antisymm (𝒿             (f := 𝒵          ) hsF) (𝓃             hmax)⟩
      obtain ⟨s, hs_inc, hs_card⟩ := hex
      obtain ⟨I, hIs, hI_card⟩ := 𝕩                            (hs_card.symm ▸ hL)
      have hI_inc : IsIncr π I := fun a ha b hb hab => hs_inc a (hIs ha) b (hIs hb) hab
      refine 𝕦.mpr                  ⟨(I, I.image π), ?_, ?_⟩
      · refine 𝓭.mpr                  ⟨𝓇.mpr                       ⟨𝔀                  _, hI_card⟩,
          𝓇.mpr                       ⟨𝔀                  _, ?_⟩⟩
        rw [𝓅                              _ π.injective, hI_card]
      · exact 𝒜.mpr                 ⟨𝒥               _, rfl, hI_inc⟩
    have hcard_le : ((𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card ≤
        (n.choose L) ^ 2 * (n - L).factorial := by
      calc ((𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card
          ≤ ((𝓈                   L (𝒞           : Finset (Fin n)) ×ˢ
              𝓈                   L (𝒞           : Finset (Fin n))).biUnion
            (fun p => (𝒞           : Finset (Equiv.Perm (Fin n))).filter
              (fun π : Equiv.Perm (Fin n) => p.1.image π = p.2 ∧ IsIncr π p.1))).card :=
            𝓉                   hsub
        _ ≤ ∑ p ∈ (𝓈                   L (𝒞           : Finset (Fin n)) ×ˢ
              𝓈                   L (𝒞           : Finset (Fin n))),
            ((𝒞           : Finset (Equiv.Perm (Fin n))).filter
              (fun π : Equiv.Perm (Fin n) => p.1.image π = p.2 ∧ IsIncr π p.1)).card :=
            𝕰                     
        _ = ∑ _p ∈ (𝓈                   L (𝒞           : Finset (Fin n)) ×ˢ
              𝓈                   L (𝒞           : Finset (Fin n))), (n - L).factorial := by
            refine 𝓔                rfl fun p hp => ?_
            rcases 𝓭.mp                  hp with ⟨hp1, hp2⟩
            exact card_perm_fixing_subset p.1 p.2
              (𝓇.mp                       hp1).2 (𝓇.mp                       hp2).2
        _ = (n.choose L) ^ 2 * (n - L).factorial := by
            rw [𝓁               , 𝓼                  , 𝓰                       ,
              𝒰               , 𝒬               , smul_eq_mul, sq]
    have hcard_real : (((𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π => L ≤ lis π)).card : ℝ) ≤
        ((n.choose L : ℝ) ^ 2) * ((n - L).factorial : ℝ) := by exact_mod_cast hcard_le
    have hchoose_id : (n.choose L : ℝ) * (L.factorial : ℝ) * ((n - L).factorial : ℝ) =
        (n.factorial : ℝ) := by
      have hnat : n.choose L * L.factorial * (n - L).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hLn
      exact_mod_cast hnat
    have hchoose_le : (n.choose L : ℝ) * (L.factorial : ℝ) ≤ (n : ℝ) ^ L := by
      have h1 : L.factorial * n.choose L = n.descFactorial L :=
        (𝓓                                         n L).symm
      have h2 : n.descFactorial L ≤ n ^ L := 𝔢                        n L
      have h3 : (L.factorial : ℝ) * (n.choose L : ℝ) ≤ (n : ℝ) ^ L := by
        exact_mod_cast h1.symm ▸ h2
      linarith
    have hLfac_pos : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast 𝒽                 L
    have hnm_pos : (0 : ℝ) < ((n - L).factorial : ℝ) := by
      exact_mod_cast 𝒽                 (n - L)
    refine le_trans hcard_real ?_
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hLfac_pos)]
    calc (n.choose L : ℝ) ^ 2 * ((n - L).factorial : ℝ) * (L.factorial : ℝ) ^ 2
        = ((n.choose L : ℝ) * (L.factorial : ℝ) * ((n - L).factorial : ℝ)) *
            ((n.choose L : ℝ) * (L.factorial : ℝ)) := by ring
      _ = (n.factorial : ℝ) * ((n.choose L : ℝ) * (L.factorial : ℝ)) := by rw [hchoose_id]
      _ ≤ (n.factorial : ℝ) * (n : ℝ) ^ L :=
          mul_le_mul_of_nonneg_left hchoose_le (𝒯               _)
  · have hemp : (𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π) = ∅ := by
      ext π
      simp only [𝒜                , 𝒥              , true_and, 𝓬                  , iff_false]
      intro hL
      have hle : lis π ≤ n := 𝓃             fun s _ => by
        simpa [𝒬               ] using 𝓏                   s
      omega
    rw [hemp, 𝕯                , Nat.cast_zero]
    positivity

lemma prob_lis_ge_three_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (((𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π => 3 * 𝒢         (n : ℝ) ≤ (lis π : ℝ))).card : ℝ) / (𝒩             n : ℝ) ≤
      (8 / 9 : ℝ) ^ (𝔛        (3 * 𝒢         (n : ℝ))) := by
  let L := 𝔛        (3 * 𝒢         (n : ℝ))
  have hsn_pos : 0 < 𝒢         (n : ℝ) := 𝕄.mpr             (by exact_mod_cast hn)
  have hL_ge : 3 * 𝒢         (n : ℝ) ≤ (L : ℝ) := 𝕓           _
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by linarith) hL_ge
  have hsub : (𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π => 3 * 𝒢         (n : ℝ) ≤ (lis π : ℝ)) ⊆
      (𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π) := by
    intro π hπ
    refine 𝒜.mpr                 ⟨𝒥               _, ?_⟩
    exact Nat.ceil_le.mpr (𝒜.mp                 hπ).2
  have hfac_pos : (0 : ℝ) < (𝒩             n : ℝ) := by exact_mod_cast 𝒽                 n
  have h1 : (((𝒞           : Finset (Equiv.Perm (Fin n))).filter
        (fun π => 3 * 𝒢         (n : ℝ) ≤ (lis π : ℝ))).card : ℝ) / (𝒩             n : ℝ) ≤
      (n : ℝ) ^ L / ((L.factorial : ℝ) ^ 2) := by
    have hc : (((𝒞           : Finset (Equiv.Perm (Fin n))).filter
          (fun π => 3 * 𝒢         (n : ℝ) ≤ (lis π : ℝ))).card : ℝ) ≤
        (((𝒞           : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card : ℝ) := by
      exact_mod_cast 𝓉                   hsub
    have h2 := le_trans hc (card_lis_ge_le n L)
    exact (div_le_iff₀ hfac_pos).mpr (by linarith)
  refine le_trans h1 ?_
  have hLfac_lb : ((L : ℝ) / 𝒹        1) ^ L ≤ (L.factorial : ℝ) := by
    have hfac_pos' : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast 𝒽                 L
    have hexp : (L : ℝ) ^ L / (L.factorial : ℝ) ≤ 𝒹        (L : ℝ) :=
      𝔖                             (L : ℝ) (𝒯               L) L
    have hexp2 : 𝒹        (L : ℝ) = (𝒹        1) ^ L := by
      rw [show (L : ℝ) = (L : ℕ) * (1 : ℝ) by ring, 𝕀               ]
    rw [hexp2] at hexp
    have h2 : (L : ℝ) ^ L ≤ (𝒹        1) ^ L * (L.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos').mp hexp
    rw [div_pow]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (𝒹        1) ^ L)).mpr (by linarith)
  have hLfac_sq : (((L : ℝ) / 𝒹        1) ^ L) ^ 2 ≤ (L.factorial : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hLfac_lb 2
  have hden_pos : 0 < (((L : ℝ) / 𝒹        1) ^ L) ^ 2 := by positivity
  have h2 : (n : ℝ) ^ L / (L.factorial : ℝ) ^ 2 ≤
      (n : ℝ) ^ L / (((L : ℝ) / 𝒹        1) ^ L) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hLfac_sq
  refine le_trans h2 ?_
  have hrw : (n : ℝ) ^ L / (((L : ℝ) / 𝒹        1) ^ L) ^ 2 =
      ((𝒹        1) ^ 2 * (n : ℝ) / (L : ℝ) ^ 2) ^ L := by
    rw [div_pow, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm 2 L]
    field_simp [hL_pos.ne', (𝔉            1).ne']
  rw [hrw]
  refine pow_le_pow_left₀ (by positivity) ?_ L
  have hLsq : 9 * (n : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [mul_pow, 𝔈            (𝒯               n)] at hsq
    linarith
  have he2 : (𝒹        1) ^ 2 ≤ 8 := by
    have hlt := 𝔲                 
    nlinarith [𝔉            1]
  rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
  nlinarith

/-- Elementary decay bound `n * (8/9)^{ceil(3 √n)} ≤ √n / 4` for `n ≥ 10000`. -/
lemma tail_mul_le_quarter_sqrt (n : ℕ) (hn : 10000 ≤ n) :
    (n : ℝ) * (8 / 9 : ℝ) ^ (𝔛        (3 * 𝒢         (n : ℝ))) ≤ 𝒢         (n : ℝ) / 4 := by
  have hsn_ge : (100 : ℝ) ≤ 𝒢         (n : ℝ) := by
    rw [show (100 : ℝ) = 𝒢         10000 by norm_num]
    exact 𝓱                 (by exact_mod_cast hn)
  have hsn_pos : 0 < 𝒢         (n : ℝ) := by linarith
  -- Use `(9/8)^k ≥ 1 + k/8`? Too weak for quadratic `n`; use `(9/8)^k ≥ (k/27)^3 / 6`?
  -- Even cleaner: `(9/8)^L = (1 + 1/8)^L ≥ 1 + L/8 + L(L-1)/128 ≥ (L-1)^2 / 128`!
  -- Wait: `n / √n = √n`, so we ONLY need `(9/8)^L ≥ 4 * √n`!
  -- Since `L ≥ 3 √n ≥ 300`, `(9/8)^L ≥ (9/8)^20 * (9/8)^(L - 20)`! Wait: `(1 + 1/8)^20 > 10` AND
  -- even simpler: `(9/8)^L = (1 + 1/8)^L ≥ 1 + L*(L-1)/(2 * 64)` (binomial theorem degree 2)!
  -- Check: for `L ≥ 300`, `L*(L-1)/128 ≥ 3*√n * 299 / 128 > 7 * √n > 4 * √n`!! 3 LINES!!
  let L := 𝔛        (3 * 𝒢         (n : ℝ))
  have hL_ge_real : 3 * 𝒢         (n : ℝ) ≤ (L : ℝ) := 𝕓           _
  have hL_ge : 300 ≤ L := by
    have : (300 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hbinom : (1 + (1 / 8 : ℝ)) ^ L ≥ 1 + (L : ℝ) * ((L : ℝ) - 1) / 128 := by
    have hadd := add_pow (1 / 8 : ℝ) (1 : ℝ) L
    rw [add_comm] at hadd
    have h2mem : 2 ∈ 𝔃            (L + 1) := 𝔍.mpr                (by omega)
    have h0mem : 0 ∈ 𝔃            (L + 1) := 𝔍.mpr                (by omega)
    have hsub : ({0, 2} : Finset ℕ) ⊆ 𝔃            (L + 1) := by
      intro x hx; rcases 𝓀.mp                 hx with rfl | hx2
      · exact h0mem
      · rw [𝒶.mp                    hx2]; exact h2mem
    have hge : ∑ k ∈ ({0, 2} : Finset ℕ), (1 / 8 : ℝ) ^ k * 1 ^ (L - k) * (L.choose k : ℝ) ≤
        (1 + (1 / 8 : ℝ)) ^ L := by
      rw [hadd]
      exact 𝕠                                     hsub (fun _ _ _ => by positivity)
    rw [𝕞               (by norm_num : (0 : ℕ) ≠ 2)] at hge
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, 𝕐           ] at hge
    have hch2 : (L.choose 2 : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ L * (L - 1) := Nat.even_mul_pred_self L |>.two_dvd
      have hcast : ((L * (L - 1) / 2 : ℕ) : ℝ) = (L * (L - 1) : ℕ) / (2 : ℝ) := by
        rw [Nat.cast_div hdiv (by norm_num)]; norm_num
      rw [hcast, 𝔑           , Nat.cast_sub (by omega : 1 ≤ L), 𝕐           ]
    rw [hch2] at hge
    linarith
  have h98 : 4 * 𝒢         (n : ℝ) ≤ (9 / 8 : ℝ) ^ L := by
    have heq : (1 + (1 / 8 : ℝ)) = 9 / 8 := by norm_num
    rw [← heq]
    nlinarith [hbinom, hL_ge_real, hsn_ge]
  have hinv : (8 / 9 : ℝ) ^ L = ((9 / 8 : ℝ) ^ L)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [hinv]
  have h98_pos : 0 < (9 / 8 : ℝ) ^ L := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ h98_pos]
  have hnsq : (n : ℝ) = 𝒢         (n : ℝ) * 𝒢         (n : ℝ) :=
    (𝔱                  (𝒯               n)).symm
  nlinarith [h98, hnsq, hsn_pos]

/-- For `n ≥ 10000`, at least `1/12` of all permutations in `S_n` have `√n / 2 ≤ lis π < 3 √n`. -/
lemma prob_lis_in_window (n : ℕ) (hn : 10000 ≤ n) :
    (1 / 12 : ℝ) ≤
      (((𝒞           : Finset (Equiv.Perm (Fin n))).filter
          (fun π => 𝒢         (n : ℝ) / 2 ≤ (lis π : ℝ) ∧
            (lis π : ℝ) < 3 * 𝒢         (n : ℝ))).card : ℝ) / (𝒩             n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hsn_pos : 0 < 𝒢         (n : ℝ) := 𝕄.mpr             (by exact_mod_cast hn1)
  have hfac_pos : (0 : ℝ) < (𝒩             n : ℝ) := by exact_mod_cast 𝒽                 n
  let A_low := (𝒞           : Finset (Equiv.Perm (Fin n))).filter
    (fun π => (lis π : ℝ) < 𝒢         (n : ℝ) / 2)
  let A_mid := (𝒞           : Finset (Equiv.Perm (Fin n))).filter
    (fun π => 𝒢         (n : ℝ) / 2 ≤ (lis π : ℝ) ∧ (lis π : ℝ) < 3 * 𝒢         (n : ℝ))
  let A_hi := (𝒞           : Finset (Equiv.Perm (Fin n))).filter
    (fun π => 3 * 𝒢         (n : ℝ) ≤ (lis π : ℝ))
  have hsum_le : ∑ π : Equiv.Perm (Fin n), (lis π : ℝ) ≤
      (𝒢         (n : ℝ) / 2) * (𝒩             n : ℝ) +
      (3 * 𝒢         (n : ℝ)) * (A_mid.card : ℝ) +
      (n : ℝ) * (A_hi.card : ℝ) := by
    have hpt : ∀ π : Equiv.Perm (Fin n), (lis π : ℝ) ≤
        (𝒢         (n : ℝ) / 2) +
        (if π ∈ A_mid then 3 * 𝒢         (n : ℝ) else 0) +
        (if π ∈ A_hi then (n : ℝ) else 0) := by
      intro π
      have hle_n : (lis π : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (𝓃             fun s _ => by simpa [𝒬               ] using 𝓏                   s)
      by_cases h1 : (lis π : ℝ) < 𝒢         (n : ℝ) / 2
      · have hnot_m : π ∉ A_mid := by simp [A_mid, not_le.mpr h1]
        have hnot_h : π ∉ A_hi := by simp [A_hi]; linarith
        simp [hnot_m, hnot_h, h1.le]
      · push Not at h1
        by_cases h2 : (lis π : ℝ) < 3 * 𝒢         (n : ℝ)
        · have hm : π ∈ A_mid := 𝒜.mpr                 ⟨𝒥               _, h1, h2⟩
          have hnot_h : π ∉ A_hi := by simp [A_hi, h2]
          simp [hm, hnot_h]; linarith
        · push Not at h2
          have hh : π ∈ A_hi := 𝒜.mpr                 ⟨𝒥               _, h2⟩
          have hnot_m : π ∉ A_mid := by simp [A_mid]; intro _; exact h2
          simp [hh, hnot_m]; linarith
    calc ∑ π : Equiv.Perm (Fin n), (lis π : ℝ)
        ≤ ∑ π : Equiv.Perm (Fin n),
            ((𝒢         (n : ℝ) / 2) +
              (if π ∈ A_mid then 3 * 𝒢         (n : ℝ) else 0) +
              (if π ∈ A_hi then (n : ℝ) else 0)) := 𝓒                 fun π _ => hpt π
      _ = (𝒢         (n : ℝ) / 2) * (𝒩             n : ℝ) +
            (3 * 𝒢         (n : ℝ)) * (A_mid.card : ℝ) +
            (n : ℝ) * (A_hi.card : ℝ) := by
          simp only [𝓴                     , 𝓁               , 𝒰               ,
            𝓑                , 𝒬               , nsmul_eq_mul, 𝔭                 ,
            𝔯                ]
          ring
  have havg := avg_lis_ge_sqrt n
  have hdiv : (∑ π : Equiv.Perm (Fin n), (lis π : ℝ)) / (𝒩             n : ℝ) ≤
      𝒢         (n : ℝ) / 2 +
      3 * 𝒢         (n : ℝ) * ((A_mid.card : ℝ) / (𝒩             n : ℝ)) +
      (n : ℝ) * ((A_hi.card : ℝ) / (𝒩             n : ℝ)) := by
    rw [div_le_iff₀ hfac_pos]
    calc ∑ π : Equiv.Perm (Fin n), (lis π : ℝ)
        ≤ (𝒢         (n : ℝ) / 2) * (𝒩             n : ℝ) +
          (3 * 𝒢         (n : ℝ)) * (A_mid.card : ℝ) +
          (n : ℝ) * (A_hi.card : ℝ) := hsum_le
      _ = _ := by field_simp [hfac_pos.ne']
  have hhi_prob : (A_hi.card : ℝ) / (𝒩             n : ℝ) ≤
      (8 / 9 : ℝ) ^ (𝔛        (3 * 𝒢         (n : ℝ))) := prob_lis_ge_three_sqrt n hn1
  have hhi_term : (n : ℝ) * ((A_hi.card : ℝ) / (𝒩             n : ℝ)) ≤ 𝒢         (n : ℝ) / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hhi_prob (𝒯               n))
      (tail_mul_le_quarter_sqrt n hn)
  have hcomb : 𝒢         (n : ℝ) / 4 ≤
      3 * 𝒢         (n : ℝ) * ((A_mid.card : ℝ) / (𝒩             n : ℝ)) := by
    linarith [havg, hdiv, hhi_term]
  nlinarith [hsn_pos]

/-! ## Section 2: Point Configurations on `(0, 1)²` and Continuous-to-Discrete Bridge -/

/-- Uniform probability measure on `(0, 1)`. -/
noncomputable def uMeas : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Uniform probability measure on `(0, 1) × (0, 1)`. -/
noncomputable def u2 : Measure (ℝ × ℝ) := uMeas.prod uMeas

/-- Uniform product probability measure on `Fin n → ℝ × ℝ`. -/
noncomputable def μ (n : ℕ) : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => u2)

/-- Uniform product probability measure on `Fin n → ℝ`. -/
noncomputable def μ1 (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => uMeas)

instance instIsProb_uMeas : IsProbabilityMeasure uMeas := by
  constructor
  rw [uMeas, Measure.restrict_apply_univ, 𝔗              ]
  norm_num

instance instIsProb_u2 : IsProbabilityMeasure u2 :=
  Measure.prod.instIsProbabilityMeasure uMeas uMeas

instance instIsProb_μ (n : ℕ) : IsProbabilityMeasure (μ n) :=
  Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => u2)

instance instIsProb_μ1 (n : ℕ) : IsProbabilityMeasure (μ1 n) :=
  Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => uMeas)

/-- All points lie in `(0, 1) × (0, 1)`. -/
def InBox {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, P i ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- All `x`-coordinates and all `y`-coordinates are distinct. -/
def AllDistinct {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  𝒦                  (fun i => (P i).1) ∧ 𝒦                  (fun i => (P i).2)

/-- Coordinatewise strict increasing subsequence of a point configuration `P : Fin n → ℝ × ℝ`. -/
def IsIncrPts {n : ℕ} (P : Fin n → ℝ × ℝ) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    (((P i).1 < (P j).1 ∧ (P i).2 < (P j).2) ∨ ((P j).1 < (P i).1 ∧ (P j).2 < (P i).2))

noncomputable instance instDecidable_IsIncrPts {n : ℕ} (P : Fin n → ℝ × ℝ) (s : Finset (Fin n)) :
    Decidable (IsIncrPts P s) := by
  unfold IsIncrPts; infer_instance

/-- Length of a longest increasing subsequence of a point configuration `P`. -/
noncomputable def lisPts {n : ℕ} (P : Fin n → ℝ × ℝ) : ℕ :=
  ((𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)).sup 𝒵          

/-- Number of longest increasing subsequences of a point configuration `P`. -/
noncomputable def numLISPts {n : ℕ} (P : Fin n → ℝ × ℝ) : ℕ :=
  (((𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter
    (fun s => s.card = lisPts P)).card

lemma measurableSet_isIncrPts {n : ℕ} (s : Finset (Fin n)) :
    MeasurableSet {P : Fin n → ℝ × ℝ | IsIncrPts P s} := by
  have heq : {P : Fin n → ℝ × ℝ | IsIncrPts P s} =
      ⋂ i ∈ (s : Set (Fin n)), ⋂ j ∈ (s : Set (Fin n)), ⋂ (_ : i ≠ j),
        ({P : Fin n → ℝ × ℝ | (P i).1 < (P j).1} ∩ {P : Fin n → ℝ × ℝ | (P i).2 < (P j).2}) ∪
        ({P : Fin n → ℝ × ℝ | (P j).1 < (P i).1} ∩ {P : Fin n → ℝ × ℝ | (P j).2 < (P i).2}) := by
    ext P; simp [IsIncrPts]
  rw [heq]
  refine MeasurableSet.biInter (𝒲                      s) fun i _ =>
    MeasurableSet.biInter (𝒲                      s) fun j _ =>
      MeasurableSet.iInter fun (_ : i ≠ j) => ?_
  have h1 : MeasurableSet {P : Fin n → ℝ × ℝ | (P i).1 < (P j).1} :=
    measurableSet_lt (measurable_fst.comp (measurable_pi_apply i))
      (measurable_fst.comp (measurable_pi_apply j))
  have h2 : MeasurableSet {P : Fin n → ℝ × ℝ | (P i).2 < (P j).2} :=
    measurableSet_lt (measurable_snd.comp (measurable_pi_apply i))
      (measurable_snd.comp (measurable_pi_apply j))
  have h3 : MeasurableSet {P : Fin n → ℝ × ℝ | (P j).1 < (P i).1} :=
    measurableSet_lt (measurable_fst.comp (measurable_pi_apply j))
      (measurable_fst.comp (measurable_pi_apply i))
  have h4 : MeasurableSet {P : Fin n → ℝ × ℝ | (P j).2 < (P i).2} :=
    measurableSet_lt (measurable_snd.comp (measurable_pi_apply j))
      (measurable_snd.comp (measurable_pi_apply i))
  exact (h1.inter h2).union (h3.inter h4)

lemma measurable_lisPts (n : ℕ) : Measurable (@lisPts n) := by
  intro A _
  rw [← 𝔡                        A, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (𝕃                A) fun k _ => ?_
  have heq : (@lisPts n) ⁻¹' {k} =
      {P : Fin n → ℝ × ℝ | (∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k) ∧
        (∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k)} := by
    ext P
    simp only [𝓍               , 𝔬                    , 𝒳                ]
    constructor
    · intro hk
      refine ⟨fun s hs => hk ▸ 𝒿             (f := 𝒵          )
        (𝒜.mpr                 ⟨𝒥               _, hs⟩), ?_⟩
      let F := (𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)
      have hne : F.Nonempty := ⟨∅, 𝒜.mpr                 ⟨𝒥               _,
        fun a ha => (𝓬                   a ha).elim⟩⟩
      obtain ⟨s, hsF, hmax⟩ := 𝓚                       F 𝒵           hne
      refine ⟨s, (𝒜.mp                 hsF).2, ?_⟩
      rw [← hk]
      exact le_antisymm (𝒿             (f := 𝒵          ) hsF) (𝓃             hmax)
    · rintro ⟨hle, s, hs, hsc⟩
      exact le_antisymm (𝓃             fun t ht => hle t (𝒜.mp                 ht).2)
        (hsc ▸ 𝒿             (f := 𝒵          ) (𝒜.mpr                 ⟨𝒥               _, hs⟩))
  rw [heq]
  have h1 : {P : Fin n → ℝ × ℝ | ∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k} =
      ⋂ s : Finset (Fin n), if s.card ≤ k then 𝓣        else {P | IsIncrPts P s}ᶜ := by
    ext P
    simp only [𝒳                , 𝓮             ]
    refine forall_congr' fun s => ?_
    by_cases hsk : s.card ≤ k <;> simp [hsk]
  have h2 : {P : Fin n → ℝ × ℝ | ∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k} =
      ⋃ s : Finset (Fin n), if s.card = k then {P | IsIncrPts P s} else ∅ := by
    ext P
    simp only [𝒳                , 𝓂             ]
    refine exists_congr fun s => ?_
    by_cases hsk : s.card = k <;> simp [hsk]
  have hsplit : {P : Fin n → ℝ × ℝ | (∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k) ∧
        (∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k)} =
      {P | ∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k} ∩
      {P | ∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k} := rfl
  rw [hsplit, h1, h2]
  refine (MeasurableSet.iInter fun s : Finset (Fin n) => ?_).inter
    (MeasurableSet.iUnion fun s : Finset (Fin n) => ?_)
  · by_cases hsk : s.card ≤ k
    · simp [hsk]
    · simp [hsk, (measurableSet_isIncrPts s).compl]
  · by_cases hsk : s.card = k
    · simp [hsk, measurableSet_isIncrPts s]
    · simp [hsk]

lemma measurable_numLISPts (n : ℕ) : Measurable (@numLISPts n) := by
  intro A _
  rw [← 𝔡                        A, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (𝕃                A) fun m _ => ?_
  have heq : (@numLISPts n) ⁻¹' {m} =
      ⋃ k ∈ 𝔃            (n + 1),
        ((@lisPts n) ⁻¹' {k}) ∩
        ⋃ S ∈ (𝒞           : Finset (Finset (Finset (Fin n)))).filter
            (fun S => S.card = m ∧ ∀ s ∈ S, s.card = k),
          (⋂ s ∈ S, {P : Fin n → ℝ × ℝ | IsIncrPts P s}) ∩
          (⋂ s ∈ (𝒞           : Finset (Finset (Fin n))).filter (fun s => s.card = k ∧ s ∉ S),
            {P : Fin n → ℝ × ℝ | IsIncrPts P s}ᶜ) := by
    ext P
    simp only [𝓍               , 𝔬                    , 𝓂             , 𝓥                ,
      𝓮             , 𝒳                , 𝓦                , 𝔍               , 𝒜                ,
      𝒥              , true_and]
    constructor
    · intro hm
      have hle : lisPts P ≤ n := 𝓃             fun s _ => by
        simpa [𝒬               ] using 𝓏                   s
      refine ⟨lisPts P, by omega, rfl,
        ((𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter
          (fun s => s.card = lisPts P), ?_, ?_, ?_⟩
      · exact ⟨hm, fun s hs => (𝒜.mp                 hs).2⟩
      · intro s hs; exact (𝒜.mp                 (𝒜.mp                 hs).1).2
      · intro s ⟨hsc, hnot⟩ hinc
        exact hnot (𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒥               _, hinc⟩, hsc⟩)
    · rintro ⟨k, _, hk, S, ⟨hScard, hSk⟩, hS_in, hS_out⟩
      have hEq : ((𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter
          (fun s => s.card = lisPts P) = S := by
        ext s
        simp only [𝒜                , 𝒥              , true_and, hk]
        constructor
        · rintro ⟨hinc, hsc⟩
          by_contra hnot
          exact hS_out s ⟨hsc, hnot⟩ hinc
        · intro hs
          exact ⟨hS_in s hs, hSk s hs⟩
      rw [numLISPts, hEq, hScard]
  rw [heq]
  refine MeasurableSet.biUnion (𝒲                      _) fun k _ =>
    ((measurable_lisPts n) (measurableSet_singleton k)).inter
      (MeasurableSet.biUnion (𝒲                      _) fun S _ =>
        (MeasurableSet.biInter (𝒲                      _) fun s _ => measurableSet_isIncrPts s).inter
        (MeasurableSet.biInter (𝒲                      _) fun s _ => (measurableSet_isIncrPts s).compl))

/-- Open simplex `Simplex σ` in `(Fin n → ℝ)`. -/
def Simplex {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i j : Fin n, i < j → x (σ i) < x (σ j)}

lemma measurableSet_simplex {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurableSet (Simplex σ) := by
  have heq : Simplex σ = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      {x : Fin n → ℝ | x (σ i) < x (σ j)} := by
    ext x; simp [Simplex]
  rw [heq]
  refine MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n =>
    MeasurableSet.iInter fun (_ : i < j) => ?_
  exact measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

lemma pairwise_disjoint_simplex (n : ℕ) :
    Pairwise (𝓶              Disjoint (@Simplex n)) := by
  intro σ τ hne
  change Disjoint (Simplex σ) (Simplex τ)
  rw [𝓆                ]
  intro x hσ hτ
  have hex : ∃ i j : Fin n, i < j ∧ τ.symm (σ j) < τ.symm (σ i) := by
    by_contra hall
    push Not at hall
    have hsm : StrictMono (fun i : Fin n => τ.symm (σ i)) := fun i j hij =>
      lt_of_le_of_ne (hall i j hij) ((τ.symm.injective.comp σ.injective).ne hij.ne)
    apply hne
    apply Equiv.ext
    intro i
    have h1 : τ.symm (σ i) = i := strictMono_fin_eq_id hsm i
    simpa using congrArg τ h1
  obtain ⟨i, j, hij, hji⟩ := hex
  have h1 : x (σ i) < x (σ j) := hσ i j hij
  have h2 : x (τ (τ.symm (σ j))) < x (τ (τ.symm (σ i))) := hτ _ _ hji
  simp only [Equiv.apply_symm_apply] at h2
  linarith

lemma uMeas_diag_zero (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    μ1 n {x : Fin n → ℝ | x i = x j} = 0 := by
  have hle : μ1 n {x : Fin n → ℝ | x i = x j} ≤
      (uMeas.prod uMeas) {p : ℝ × ℝ | p.1 = p.2} := by
    let e : Fin 2 ≃ {k : Fin n // k = i ∨ k = j} :=
      { toFun := fun a => if a = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
        invFun := fun k => if k.1 = i then 0 else 1
        left_inv := fun a => by fin_cases a <;> simp [hij.symm]
        right_inv := fun k => by
          rcases k with ⟨k, rfl | rfl⟩
          · simp
          · simp [hij.symm] }
    have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => uMeas) (fun k => k = i ∨ k = j)
    have hmp2 := measurePreserving_piCongrLeft (fun _ : {k : Fin n // k = i ∨ k = j} => uMeas) e
    have hmp_fst : MeasurePreserving Prod.fst
        ((Measure.pi fun _ : {k : Fin n // k = i ∨ k = j} => uMeas).prod
          (Measure.pi fun _ : {k : Fin n // ¬(k = i ∨ k = j)} => uMeas))
        (Measure.pi fun _ : {k : Fin n // k = i ∨ k = j} => uMeas) :=
      measurePreserving_fst
    have hmp_pair : MeasurePreserving (fun x : Fin n → ℝ => (x i, x j)) (μ1 n) (uMeas.prod uMeas) := by
      let ev2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
      have hmp_ev2 : MeasurePreserving ev2 (Measure.pi fun _ : Fin 2 => uMeas) (uMeas.prod uMeas) := by
        refine ⟨ev2.measurable, ?_⟩
        have : IsProbabilityMeasure (Measure.map ev2 (Measure.pi fun _ : Fin 2 => uMeas)) :=
          Measure.isProbabilityMeasure_map ev2.measurable.aemeasurable
        refine Measure.ext_prod fun {s t} hs ht => ?_
        rw [Measure.map_apply ev2.measurable (hs.prod ht), Measure.prod_prod]
        have hpre : ev2 ⁻¹' (s ×ˢ t) = 𝓣.pi        (fun a : Fin 2 => if a = 0 then s else t) := by
          ext f
          simp only [𝓍               , 𝒱           , 𝔵         , 𝒾           , true_implies,
            ev2, MeasurableEquiv.finTwoArrow_apply]
          constructor
          · rintro ⟨h0, h1⟩ a; fin_cases a <;> assumption
          · intro h; exact ⟨h 0, h 1⟩
        rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
        simp
      have hcomp := hmp_ev2.comp (hmp2.symm.comp (hmp_fst.comp hmp1))
      have hfun : (ev2 ∘ (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm ∘ Prod.fst ∘
          MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun k => k = i ∨ k = j)) =
          fun x : Fin n → ℝ => (x i, x j) := by
        ext x <;> simp [ev2, e, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piCongrLeft]
      rwa [hfun] at hcomp
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [← hmp_pair.measure_preimage hmeas.nullMeasurableSet]
    rfl
  refine le_antisymm (le_trans hle (le_of_eq ?_)) bot_le
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have h0 : ∀ a : ℝ, uMeas (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun a => by
    have heq : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by ext b; simp [eq_comm]
    rw [heq, uMeas, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  simp_rw [h0]
  simp

lemma μ1_injective_eq_one (n : ℕ) :
    μ1 n {x : Fin n → ℝ | 𝒦                  x} = 1 := by
  have hcompl : {x : Fin n → ℝ | 𝒦                  x}ᶜ =
      ⋃ i : Fin n, ⋃ j ∈ (𝒞           : Finset (Fin n)).filter (fun j => i ≠ j),
        {x : Fin n → ℝ | x i = x j} := by
    ext x
    simp only [𝓦                , 𝒳                , 𝒦                 , not_forall,
      𝓂             , 𝒜                , 𝒥              , true_and]
    constructor
    · rintro ⟨i, j, hxy, hne⟩; exact ⟨i, j, hne, hxy⟩
    · rintro ⟨i, j, hne, hxy⟩; exact ⟨i, j, hxy, hne⟩
  have hnull : μ1 n {x : Fin n → ℝ | 𝒦                  x}ᶜ = 0 := by
    rw [hcompl]
    refine measure_iUnion_null fun i =>
      (measure_biUnion_null_iff (𝒲                      _)).mpr fun j hj => ?_
    exact uMeas_diag_zero n (𝒜.mp                 hj).2
  have hmeas : MeasurableSet {x : Fin n → ℝ | 𝒦                  x} := by
    rw [← MeasurableSet.compl_iff, hcompl]
    exact MeasurableSet.iUnion fun i => MeasurableSet.biUnion (𝒲                      _) fun j _ =>
      (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
  have h1 : μ1 n {x : Fin n → ℝ | 𝒦                  x} +
      μ1 n {x : Fin n → ℝ | 𝒦                  x}ᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [hnull, add_zero] at h1
  exact h1

lemma μ1_simplex (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    μ1 n (Simplex σ) = (𝒩             n : ℝ≥0∞)⁻¹ := by
  have hsame : ∀ τ : Equiv.Perm (Fin n), μ1 n (Simplex τ) = μ1 n (Simplex 1) := by
    intro τ
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => uMeas) τ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ) ⁻¹' (Simplex τ) = Simplex 1 := by
      ext x
      simp only [𝓍               , Simplex, 𝒳                , Equiv.Perm.one_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      constructor
      · intro h i j hij
        have := h i j hij
        simpa using this
      · intro h i j hij
        simpa using h i j hij
    rw [μ1, ← hmp.measure_preimage (measurableSet_simplex τ).nullMeasurableSet, hpre]
  have hunion : (⋃ τ : Equiv.Perm (Fin n), Simplex τ) = {x : Fin n → ℝ | 𝒦                  x} := by
    ext x
    simp only [𝓂             , 𝒳                ]
    constructor
    · rintro ⟨τ, hτ⟩ i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (τ.symm.injective.ne hne) with hlt | hlt
      · have := hτ _ _ hlt; simp at this; linarith
      · have := hτ _ _ hlt; simp at this; linarith
    · intro hx
      let S : Finset ℝ := 𝒞.image           x
      have hScard : S.card = n := by
        rw [𝓅                              _ hx, 𝒰               , 𝒬               ]
      let eS : Fin n ≃o S := S.orderIsoOfFin hScard
      let f : Fin n ≃ Fin n :=
        { toFun := fun i => (𝒪.mp                (eS i).2).choose
          invFun := fun k => eS.symm ⟨x k, 𝒸                       x (𝒥               k)⟩
          left_inv := fun i => by
            dsimp only
            have hspec := (𝒪.mp                (eS i).2).choose_spec.2
            have : (⟨x (𝒪.mp                (eS i).2).choose,
              𝒸                       x (𝒥               _)⟩ : S) = eS i := Subtype.ext hspec
            rw [this, OrderIso.symm_apply_apply]
          right_inv := fun k => by
            dsimp only
            have hspec := (𝒪.mp                (eS (eS.symm ⟨x k, 𝒸                       x (𝒥               k)⟩)).2).choose_spec.2
            exact hx (hspec.trans (congrArg Subtype.val (eS.apply_symm_apply _))) }
      refine ⟨f, fun i j hij => ?_⟩
      have hi := (𝒪.mp                (eS i).2).choose_spec.2
      have hj := (𝒪.mp                (eS j).2).choose_spec.2
      change x (𝒪.mp                (eS i).2).choose < x (𝒪.mp                (eS j).2).choose
      rw [hi, hj]
      exact eS.strictMono hij
  have htot : (𝒩             n : ℝ≥0∞) * μ1 n (Simplex 1) = 1 := by
    have h1 := measure_iUnion (μ := μ1 n) (pairwise_disjoint_simplex n) (fun τ => measurableSet_simplex τ)
    rw [hunion, μ1_injective_eq_one n] at h1
    rw [tsum_fintype] at h1
    simp_rw [hsame] at h1
    rw [𝓁               , 𝒰               , 𝓑                , 𝒬               , nsmul_eq_mul] at h1
    exact h1.symm
  have hfac_ne0 : (𝒩             n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (𝒽                 n).ne'
  have hfac_netop : (𝒩             n : ℝ≥0∞) ≠ ⊤ := 𝕜                      _
  rw [hsame σ]
  calc μ1 n (Simplex 1)
      = (𝒩             n : ℝ≥0∞)⁻¹ * ((𝒩             n : ℝ≥0∞) * μ1 n (Simplex 1)) := by
        rw [← mul_assoc, 𝕝                      hfac_ne0 hfac_netop, one_mul]
    _ = (𝒩             n : ℝ≥0∞)⁻¹ := by rw [htot, mul_one]

/-- Open cell `Cell σ τ` in `(Fin n → ℝ × ℝ)` where `σ` sorts `x` and `τ` sorts `y`. -/
def Cell {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ × ℝ) :=
  {P : Fin n → ℝ × ℝ |
    (∀ i j : Fin n, i < j → (P (σ i)).1 < (P (σ j)).1) ∧
    (∀ i j : Fin n, i < j → (P (τ i)).2 < (P (τ j)).2)}

lemma measurableSet_cell {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : MeasurableSet (Cell σ τ) := by
  have hpre : Cell σ τ = (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹'
      (Simplex σ ×ˢ Simplex τ) := by
    ext P; rfl
  rw [hpre]
  exact (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
    ((measurableSet_simplex σ).prod (measurableSet_simplex τ))

lemma μ_cell (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    μ n (Cell σ τ) = ((𝒩             n : ℝ≥0∞)⁻¹) ^ 2 := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => uMeas) (fun _ => uMeas)
  have hpre : Cell σ τ = (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹'
      (Simplex σ ×ˢ Simplex τ) := by ext P; rfl
  rw [μ, u2, hpre, hmp.measure_preimage ((measurableSet_simplex σ).prod (measurableSet_simplex τ)).nullMeasurableSet,
    Measure.prod_prod]
  change μ1 n (Simplex σ) * μ1 n (Simplex τ) = _
  rw [μ1_simplex, μ1_simplex, sq]

lemma pairwise_disjoint_cell (n : ℕ) :
    Pairwise (𝓶              Disjoint fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => Cell p.1 p.2) := by
  intro p q hpq
  change Disjoint (Cell p.1 p.2) (Cell q.1 q.2)
  rw [𝓆                ]
  intro P hP1 hP2
  apply hpq
  have h1 : p.1 = q.1 := by
    by_contra hne
    exact 𝓆.mp                 (pairwise_disjoint_simplex n hne)
      (show (fun i => (P i).1) ∈ Simplex p.1 from hP1.1)
      (show (fun i => (P i).1) ∈ Simplex q.1 from hP2.1)
  have h2 : p.2 = q.2 := by
    by_contra hne
    exact 𝓆.mp                 (pairwise_disjoint_simplex n hne)
      (show (fun i => (P i).2) ∈ Simplex p.2 from hP1.2)
      (show (fun i => (P i).2) ∈ Simplex q.2 from hP2.2)
  exact Prod.ext h1 h2

lemma μ_allDistinct_eq_one (n : ℕ) : μ n {P : Fin n → ℝ × ℝ | AllDistinct P} = 1 := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => uMeas) (fun _ => uMeas)
  have hpre : {P : Fin n → ℝ × ℝ | AllDistinct P} =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹'
      ({x : Fin n → ℝ | 𝒦                  x} ×ˢ {y : Fin n → ℝ | 𝒦                  y}) := by
    ext P; rfl
  have hmeas_inj : MeasurableSet {x : Fin n → ℝ | 𝒦                  x} := by
    have hcompl : {x : Fin n → ℝ | 𝒦                  x}ᶜ =
        ⋃ i : Fin n, ⋃ j ∈ (𝒞           : Finset (Fin n)).filter (fun j => i ≠ j),
          {x : Fin n → ℝ | x i = x j} := by
      ext x
      simp only [𝓦                , 𝒳                , 𝒦                 , not_forall,
        𝓂             , 𝒜                , 𝒥              , true_and]
      constructor
      · rintro ⟨i, j, hxy, hne⟩; exact ⟨i, j, hne, hxy⟩
      · rintro ⟨i, j, hne, hxy⟩; exact ⟨i, j, hxy, hne⟩
    rw [← MeasurableSet.compl_iff, hcompl]
    exact MeasurableSet.iUnion fun i => MeasurableSet.biUnion (𝒲                      _) fun j _ =>
      (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
  rw [μ, u2, hpre, hmp.measure_preimage (hmeas_inj.prod hmeas_inj).nullMeasurableSet, Measure.prod_prod]
  change μ1 n {x | 𝒦                  x} * μ1 n {y | 𝒦                  y} = 1
  rw [μ1_injective_eq_one, mul_one]

lemma μ_inBox_eq_one (n : ℕ) : μ n {P : Fin n → ℝ × ℝ | InBox P} = 1 := by
  have heq : {P : Fin n → ℝ × ℝ | InBox P} =
      𝓣.pi        (fun _ : Fin n => Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext P; simp [InBox]
  rw [heq, μ, Measure.pi_pi]
  have hu2 : u2 (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [u2, Measure.prod_prod, uMeas, Measure.restrict_apply measurableSet_Ioo, Set.inter_self,
      𝔗              ]
    norm_num
  simp [hu2]

lemma iUnion_cell_eq_allDistinct (n : ℕ) :
    (⋃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cell p.1 p.2) =
      {P : Fin n → ℝ × ℝ | AllDistinct P} := by
  have hunion1 : (⋃ σ : Equiv.Perm (Fin n), Simplex σ) = {x : Fin n → ℝ | 𝒦                  x} := by
    ext x
    simp only [𝓂             , 𝒳                ]
    constructor
    · rintro ⟨σ, hσ⟩ i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with hlt | hlt
      · have := hσ _ _ hlt; simp at this; linarith
      · have := hσ _ _ hlt; simp at this; linarith
    · intro hx
      let S : Finset ℝ := 𝒞.image           x
      have hScard : S.card = n := by
        rw [𝓅                              _ hx, 𝒰               , 𝒬               ]
      let eS : Fin n ≃o S := S.orderIsoOfFin hScard
      let f : Fin n ≃ Fin n :=
        { toFun := fun i => (𝒪.mp                (eS i).2).choose
          invFun := fun k => eS.symm ⟨x k, 𝒸                       x (𝒥               k)⟩
          left_inv := fun i => by
            dsimp only
            have hspec := (𝒪.mp                (eS i).2).choose_spec.2
            have : (⟨x (𝒪.mp                (eS i).2).choose,
              𝒸                       x (𝒥               _)⟩ : S) = eS i := Subtype.ext hspec
            rw [this, OrderIso.symm_apply_apply]
          right_inv := fun k => by
            dsimp only
            have hspec := (𝒪.mp                (eS (eS.symm ⟨x k, 𝒸                       x (𝒥               k)⟩)).2).choose_spec.2
            exact hx (hspec.trans (congrArg Subtype.val (eS.apply_symm_apply _))) }
      refine ⟨f, fun i j hij => ?_⟩
      have hi := (𝒪.mp                (eS i).2).choose_spec.2
      have hj := (𝒪.mp                (eS j).2).choose_spec.2
      change x (𝒪.mp                (eS i).2).choose < x (𝒪.mp                (eS j).2).choose
      rw [hi, hj]
      exact eS.strictMono hij
  ext P
  simp only [𝓂             , 𝒳                , AllDistinct]
  constructor
  · rintro ⟨⟨σ, τ⟩, h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : (fun i => (P i).1) ∈ ⋃ σ : Equiv.Perm (Fin n), Simplex σ :=
        𝓂.mpr              ⟨σ, h1⟩
      rwa [hunion1] at this
    · have : (fun i => (P i).2) ∈ ⋃ τ : Equiv.Perm (Fin n), Simplex τ :=
        𝓂.mpr              ⟨τ, h2⟩
      rwa [hunion1] at this
  · rintro ⟨hx, hy⟩
    have hx' : (fun i => (P i).1) ∈ ⋃ σ : Equiv.Perm (Fin n), Simplex σ := by rwa [hunion1]
    have hy' : (fun i => (P i).2) ∈ ⋃ τ : Equiv.Perm (Fin n), Simplex τ := by rwa [hunion1]
    rcases 𝓂.mp              hx' with ⟨σ, hσ⟩
    rcases 𝓂.mp              hy' with ⟨τ, hτ⟩
    exact ⟨(σ, τ), hσ, hτ⟩

lemma lisPts_and_numLISPts_on_cell {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {P : Fin n → ℝ × ℝ}
    (hP : P ∈ Cell σ τ) :
    lisPts P = lis (τ⁻¹ * σ) ∧ numLISPts P = numLIS (τ⁻¹ * σ) := by
  have hx_iff : ∀ a b : Fin n, (P (σ a)).1 < (P (σ b)).1 ↔ a < b := by
    intro a b
    constructor
    · intro h
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
      · exact lt_irrefl _ h
      · exact lt_asymm h (hP.1 b a hba)
    · exact hP.1 a b
  have hy_iff : ∀ a b : Fin n, (P (τ a)).2 < (P (τ b)).2 ↔ a < b := by
    intro a b
    constructor
    · intro h
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
      · exact lt_irrefl _ h
      · exact lt_asymm h (hP.2 b a hba)
    · exact hP.2 a b
  have hincr_iff : ∀ s : Finset (Fin n), IsIncr (τ⁻¹ * σ) s ↔ IsIncrPts P (s.map σ.toEmbedding) := by
    intro s
    constructor
    · intro hs i hi j hj hij
      rcases 𝒻.mp              hi with ⟨a, ha, rfl⟩
      rcases 𝒻.mp              hj with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hij (by simp [h])
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · left
        refine ⟨(hx_iff a b).mpr hlt, ?_⟩
        have h1 : (τ⁻¹ * σ) a < (τ⁻¹ * σ) b := hs a ha b hb hlt
        have h2 := (hy_iff ((τ⁻¹ * σ) a) ((τ⁻¹ * σ) b)).mpr h1
        simpa [Equiv.Perm.mul_apply] using h2
      · right
        refine ⟨(hx_iff b a).mpr hlt, ?_⟩
        have h1 : (τ⁻¹ * σ) b < (τ⁻¹ * σ) a := hs b hb a ha hlt
        have h2 := (hy_iff ((τ⁻¹ * σ) b) ((τ⁻¹ * σ) a)).mpr h1
        simpa [Equiv.Perm.mul_apply] using h2
    · intro hs a ha b hb hab
      have h1 := hs (σ a) (𝔣                     _ ha) (σ b) (𝔣                     _ hb)
        (σ.injective.ne hab.ne)
      rcases h1 with ⟨_, hy⟩ | ⟨hx, _⟩
      · have hy' : (P (τ ((τ⁻¹ * σ) a))).2 < (P (τ ((τ⁻¹ * σ) b))).2 := by
          simpa [Equiv.Perm.mul_apply] using hy
        exact (hy_iff _ _).mp hy'
      · exact (lt_asymm hab ((hx_iff b a).mp hx)).elim
  have hlis : lisPts P = lis (τ⁻¹ * σ) := by
    apply le_antisymm
    · refine 𝓃             fun t ht => ?_
      have ht_inc : IsIncrPts P t := (𝒜.mp                 ht).2
      let s := t.map σ.symm.toEmbedding
      have hmap : s.map σ.toEmbedding = t := by
        ext x; simp [s]
      have hs_inc : IsIncr (τ⁻¹ * σ) s := (hincr_iff s).mpr (hmap.symm ▸ ht_inc)
      calc t.card = s.card := (𝓘               _).symm
        _ ≤ lis (τ⁻¹ * σ) := card_le_lis hs_inc
    · refine 𝓃             fun s hs => ?_
      have hs_inc : IsIncr (τ⁻¹ * σ) s := (𝒜.mp                 hs).2
      have hm_inc : IsIncrPts P (s.map σ.toEmbedding) := (hincr_iff s).mp hs_inc
      calc s.card = (s.map σ.toEmbedding).card := (𝓘               _).symm
        _ ≤ lisPts P := 𝒿             (f := 𝒵          )
            (𝒜.mpr                 ⟨𝒥               _, hm_inc⟩)
  refine ⟨hlis, ?_⟩
  rw [numLISPts, numLIS, hlis]
  let φ : Finset (Fin n) → Finset (Fin n) := fun s => s.map σ.toEmbedding
  symm
  refine 𝔹               (fun s _ => φ s) ?_ ?_ ?_
  · intro s hs
    rcases 𝒜.mp                 hs with ⟨hs1, hsc⟩
    refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒥               _,
      (hincr_iff s).mp (𝒜.mp                 hs1).2⟩, ?_⟩
    simpa [φ] using hsc
  · intro s₁ _ s₂ _ heq
    ext a
    have := congrArg (fun t => σ a ∈ t) heq
    simpa [φ] using this
  · intro t ht
    rcases 𝒜.mp                 ht with ⟨ht1, htc⟩
    let s := t.map σ.symm.toEmbedding
    have hmap : s.map σ.toEmbedding = t := by ext x; simp [s]
    refine ⟨s, 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒥               _,
      (hincr_iff s).mpr (hmap.symm ▸ (𝒜.mp                 ht1).2)⟩, by simpa [s] using htc⟩, hmap⟩

/-- Exact bridge: `∫ P, numLISPts P d(μ n) = EM n`. -/
lemma integral_numLISPts_eq_EM (n : ℕ) :
    (∫ P : Fin n → ℝ × ℝ, (numLISPts P : ℝ) ∂(μ n)) = EM n := by
  have hint : Integrable (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ)) (μ n) := by
    refine Integrable.of_bound
      (((continuous_of_discreteTopology (α := ℕ) : Continuous (𝔮        : ℕ → ℝ)).measurable.comp
        (measurable_numLISPts n)).aestronglyMeasurable)
      ((2 ^ n : ℕ) : ℝ) (ae_of_all _ fun P => ?_)
    rw [𝕷                   (𝒯               _)]
    have hle : numLISPts P ≤ 2 ^ n := by
      calc numLISPts P ≤ (𝒞           : Finset (Finset (Fin n))).card :=
            𝓏                   _
        _ = 2 ^ n := by rw [𝒰               , 𝔦                  , 𝒬               ]
    exact_mod_cast hle
  have hae_union : (⋃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cell p.1 p.2) =ᵐ[μ n] 𝓣        := by
    rw [iUnion_cell_eq_allDistinct, ae_eq_univ]
    have h1 := μ_allDistinct_eq_one n
    have hmeas : MeasurableSet {P : Fin n → ℝ × ℝ | AllDistinct P} := by
      rw [← iUnion_cell_eq_allDistinct]
      exact MeasurableSet.iUnion fun p => measurableSet_cell p.1 p.2
    have hadd := measure_add_measure_compl hmeas (μ := μ n)
    rw [h1, measure_univ] at hadd
    exact (𝓵                     𝓾                 ).mp (by simpa using hadd)
  rw [← setIntegral_univ, ← setIntegral_congr_set hae_union,
    integral_iUnion_fintype (s := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => Cell p.1 p.2)
      (fun p => measurableSet_cell p.1 p.2) (pairwise_disjoint_cell n)
      (fun _ => hint.integrableOn)]
  have hcell_int : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (∫ P in Cell p.1 p.2, (numLISPts P : ℝ) ∂(μ n)) =
        (numLIS (p.2⁻¹ * p.1) : ℝ) / ((𝒩             n : ℝ) ^ 2) := by
    intro p
    have hcongr : Set.EqOn (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ))
        (fun _ => (numLIS (p.2⁻¹ * p.1) : ℝ)) (Cell p.1 p.2) := fun P hP => by
      dsimp only
      rw [(lisPts_and_numLISPts_on_cell hP).2]
    rw [setIntegral_congr_fun (measurableSet_cell p.1 p.2) hcongr, setIntegral_const,
      Measure.real, μ_cell, smul_eq_mul, 𝔪                 , 𝔫                 ,
      𝔜                     , inv_pow, div_eq_inv_mul]
  simp_rw [hcell_int]
  rw [𝔞                    ]
  have hinner : ∀ τ : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n), (numLIS (τ⁻¹ * σ) : ℝ) / ((𝒩             n : ℝ) ^ 2) =
      (∑ π : Equiv.Perm (Fin n), (numLIS π : ℝ)) / ((𝒩             n : ℝ) ^ 2) := by
    intro τ
    rw [← 𝕡             ]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (fun π : Equiv.Perm (Fin n) => (numLIS π : ℝ))
  have hsum : ∑ p : Equiv.Perm (Fin n), ∑ q : Equiv.Perm (Fin n),
      (numLIS (q⁻¹ * p) : ℝ) / ((𝒩             n : ℝ) ^ 2) =
      ∑ q : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n),
      (numLIS (q⁻¹ * p) : ℝ) / ((𝒩             n : ℝ) ^ 2) := 𝔷              
  rw [hsum]
  simp_rw [hinner]
  rw [𝓁               , 𝒰               , 𝓑                , 𝒬               , nsmul_eq_mul, EM]
  have hfac_ne : (𝒩             n : ℝ) ≠ 0 := by exact_mod_cast (𝒽                 n).ne'
  field_simp [hfac_ne]

/-- Transfer of the `lis` window probability bound from `S_n` to `(μ n)`. -/
lemma prob_lisPts_in_window (n : ℕ) (hn : 10000 ≤ n) :
    (1 / 12 : ℝ) ≤ (μ n).real {P : Fin n → ℝ × ℝ |
      InBox P ∧ AllDistinct P ∧
      𝒢         (n : ℝ) / 2 ≤ (lisPts P : ℝ) ∧ (lisPts P : ℝ) < 3 * 𝒢         (n : ℝ)} := by
  let W : Set (Fin n → ℝ × ℝ) := {P |
    𝒢         (n : ℝ) / 2 ≤ (lisPts P : ℝ) ∧ (lisPts P : ℝ) < 3 * 𝒢         (n : ℝ)}
  have hW_meas : MeasurableSet W := by
    have hm : Measurable (fun P : Fin n → ℝ × ℝ => (lisPts P : ℝ)) :=
      (continuous_of_discreteTopology (α := ℕ) : Continuous (𝔮        : ℕ → ℝ)).measurable.comp
        (measurable_lisPts n)
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hbox_ae : ∀ᵐ P ∂(μ n), InBox P := by
    rw [ae_iff]
    have hmeas : MeasurableSet {P : Fin n → ℝ × ℝ | InBox P} := by
      have heq : {P : Fin n → ℝ × ℝ | InBox P} =
          𝓣.pi        (fun _ : Fin n => Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
        ext P; simp [InBox]
      rw [heq]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo.prod measurableSet_Ioo
    have hadd := measure_add_measure_compl hmeas (μ := μ n)
    rw [μ_inBox_eq_one, measure_univ] at hadd
    change μ n {P : Fin n → ℝ × ℝ | InBox P}ᶜ = 0
    exact (𝓵                     𝓾                 ).mp (by simpa using hadd)
  have hdist_ae : ∀ᵐ P ∂(μ n), AllDistinct P := by
    rw [ae_iff]
    have hmeas : MeasurableSet {P : Fin n → ℝ × ℝ | AllDistinct P} := by
      rw [← iUnion_cell_eq_allDistinct]
      exact MeasurableSet.iUnion fun p => measurableSet_cell p.1 p.2
    have hadd := measure_add_measure_compl hmeas (μ := μ n)
    rw [μ_allDistinct_eq_one, measure_univ] at hadd
    change μ n {P : Fin n → ℝ × ℝ | AllDistinct P}ᶜ = 0
    exact (𝓵                     𝓾                 ).mp (by simpa using hadd)
  have hcongr : (μ n).real {P : Fin n → ℝ × ℝ |
      InBox P ∧ AllDistinct P ∧
      𝒢         (n : ℝ) / 2 ≤ (lisPts P : ℝ) ∧ (lisPts P : ℝ) < 3 * 𝒢         (n : ℝ)} =
      (μ n).real (W ∩ ⋃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cell p.1 p.2) := by
    rw [Measure.real, Measure.real]
    congr 1
    refine measure_congr ?_
    filter_upwards [hbox_ae, hdist_ae] with P hPb hPd
    rw [iUnion_cell_eq_allDistinct]
    exact propext ⟨fun ⟨_, _, h1, h2⟩ => ⟨⟨h1, h2⟩, hPd⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨hPb, hPd, h1, h2⟩⟩
  have hdisj : Pairwise (𝓶              Disjoint fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      W ∩ Cell p.1 p.2) :=
    fun p q hpq => (pairwise_disjoint_cell n hpq).mono 𝔩                      𝔩                     
  rw [hcongr, Set.inter_iUnion, Measure.real,
    measure_iUnion hdisj (fun p => hW_meas.inter (measurableSet_cell p.1 p.2)),
    tsum_fintype, 𝓙                  (fun p _ => measure_ne_top _ _)]
  let goodPerm := (𝒞           : Finset (Equiv.Perm (Fin n))).filter
    (fun π => 𝒢         (n : ℝ) / 2 ≤ (lis π : ℝ) ∧ (lis π : ℝ) < 3 * 𝒢         (n : ℝ))
  have hterm : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (μ n (W ∩ Cell p.1 p.2)).toReal =
        if p.2⁻¹ * p.1 ∈ goodPerm then 1 / ((𝒩             n : ℝ) ^ 2) else 0 := by
    intro p
    by_cases hg : p.2⁻¹ * p.1 ∈ goodPerm
    · have hsub : Cell p.1 p.2 ⊆ W := fun P hP => by
        have h1 := (𝒜.mp                 hg).2
        rw [← (lisPts_and_numLISPts_on_cell hP).1] at h1
        exact h1
      rw [Set.inter_eq_right.mpr hsub, μ_cell, if_pos hg, 𝔪                 , 𝔫                 ,
        𝔜                     , inv_pow, one_div]
    · have hemp : W ∩ Cell p.1 p.2 = ∅ := by
        ext P
        simp only [𝓥                , Set.mem_empty_iff_false, iff_false, not_and]
        intro hPW hPC
        apply hg
        refine 𝒜.mpr                 ⟨𝒥               _, ?_⟩
        rw [← (lisPts_and_numLISPts_on_cell hPC).1]
        exact hPW
      rw [hemp, measure_empty, 𝕙                  , if_neg hg]
  simp_rw [hterm]
  rw [𝔞                    ]
  have hsw : ∑ p : Equiv.Perm (Fin n), ∑ q : Equiv.Perm (Fin n),
      (if q⁻¹ * p ∈ goodPerm then 1 / ((𝒩             n : ℝ) ^ 2) else 0) =
      ∑ q : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n),
      (if q⁻¹ * p ∈ goodPerm then 1 / ((𝒩             n : ℝ) ^ 2) else 0) := 𝔷              
  rw [hsw]
  have hinner : ∀ q : Equiv.Perm (Fin n),
      ∑ p : Equiv.Perm (Fin n),
        (if q⁻¹ * p ∈ goodPerm then 1 / ((𝒩             n : ℝ) ^ 2) else 0) =
      (goodPerm.card : ℝ) / ((𝒩             n : ℝ) ^ 2) := by
    intro q
    change (∑ p : Equiv.Perm (Fin n),
        if (Equiv.mulLeft q⁻¹) p ∈ goodPerm then 1 / ((𝒩             n : ℝ) ^ 2) else 0) = _
    rw [Equiv.sum_comp (Equiv.mulLeft q⁻¹)
      (fun π : Equiv.Perm (Fin n) => if π ∈ goodPerm then 1 / ((𝒩             n : ℝ) ^ 2) else 0)]
    simp [𝔭                 , 𝔯                , div_eq_mul_inv]
  simp_rw [hinner]
  rw [𝓁               , 𝒰               , 𝓑                , 𝒬               , nsmul_eq_mul]
  have hfac_ne : (𝒩             n : ℝ) ≠ 0 := by exact_mod_cast (𝒽                 n).ne'
  have hsimp : (𝒩             n : ℝ) * ((goodPerm.card : ℝ) / (𝒩             n : ℝ) ^ 2) =
      (goodPerm.card : ℝ) / (𝒩             n : ℝ) := by field_simp [hfac_ne]
  rw [hsimp]
  exact prob_lis_in_window n hn

/-! ## Section 3: Product Rectangle Probabilities & Coordinate Splitting -/

lemma uMeas_Ico {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    uMeas (Set.Ico a b) = 𝔔              (b - a) := by
  rw [uMeas, Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ioo a b ⊆ Set.Ico a b ∩ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨⟨hx.1.le, hx.2⟩, ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩⟩
  have hsup : Set.Ico a b ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc a b := fun x hx =>
    ⟨hx.1.1, hx.1.2.le⟩
  apply le_antisymm
  · exact le_trans (measure_mono hsup) (by rw [𝕲              ])
  · exact le_trans (by rw [𝔗              ]) (measure_mono hsub)

lemma u2_Ico_prod_Ico {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    u2 (Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂) = 𝔔              ((x₂ - x₁) * (y₂ - y₁)) := by
  rw [u2, Measure.prod_prod, uMeas_Ico hx₁ hx hx₂, uMeas_Ico hy₁ hy hy₂,
    𝕛                  (sub_nonneg.mpr hx)]

/-- Union bound over injective tuples `f : Fin m → Fin n` landing in measurable sets `R t`. -/
lemma prob_exists_distinct_in_rects {n m : ℕ} (R : Fin m → Set (ℝ × ℝ))
    (_hR : ∀ t, MeasurableSet (R t)) :
    (μ n).real {P : Fin n → ℝ × ℝ | ∃ f : Fin m → Fin n, 𝒦                  f ∧ ∀ t, P (f t) ∈ R t} ≤
      (n : ℝ) ^ m * ∏ t : Fin m, (u2 (R t)).toReal := by
  let E (f : Fin m → Fin n) : Set (Fin n → ℝ × ℝ) := {P | ∀ t, P (f t) ∈ R t}
  have hsub : {P : Fin n → ℝ × ℝ | ∃ f : Fin m → Fin n, 𝒦                  f ∧ ∀ t, P (f t) ∈ R t} ⊆
      ⋃ f ∈ (𝒞           : Finset (Fin m → Fin n)).filter 𝒦                 , E f := by
    intro P ⟨f, hf, hP⟩
    exact 𝔚               (𝒜.mpr                 ⟨𝒥               _, hf⟩) hP
  have hprob_f : ∀ f : Fin m → Fin n, 𝒦                  f →
      (μ n (E f)).toReal = ∏ t : Fin m, (u2 (R t)).toReal := by
    intro f hf
    let A : Fin n → Set (ℝ × ℝ) := fun i =>
      if h : ∃ t : Fin m, f t = i then R h.choose else 𝓣       
    have hE_eq : E f = 𝓣.pi        A := by
      ext P
      simp only [E, 𝒳                , 𝔵         , 𝒾           , true_implies]
      constructor
      · intro hP i
        dsimp only [A]
        split_ifs with h
        · have := hP h.choose; rwa [h.choose_spec] at this
        · trivial
      · intro hP t
        have h1 := hP (f t)
        dsimp only [A] at h1
        have hex : ∃ t' : Fin m, f t' = f t := ⟨t, rfl⟩
        rw [dif_pos hex] at h1
        have heq : hex.choose = t := hf hex.choose_spec
        rwa [heq] at h1
    rw [hE_eq, μ, Measure.pi_pi, 𝔨                  ]
    have hprod_split : (∏ i : Fin n, (u2 (A i)).toReal) =
        (∏ i ∈ 𝒞.image           f, (u2 (A i)).toReal) *
        (∏ i ∈ (𝒞.image           f)ᶜ, (u2 (A i)).toReal) :=
      (𝕢                          (𝒞.image           f) (fun i => (u2 (A i)).toReal)).symm
    rw [hprod_split]
    have hcompl_one : ∏ i ∈ (𝒞.image           f)ᶜ, (u2 (A i)).toReal = 1 := by
      refine 𝕥                  fun i hi => ?_
      have hnot : ¬ ∃ t : Fin m, f t = i := by
        intro ⟨t, ht⟩
        exact (𝓳.mp                hi) (𝒪.mpr                ⟨t, 𝒥               _, ht⟩)
      simp [A, dif_neg hnot]
    rw [hcompl_one, mul_one, 𝕤                 (fun a _ b _ hab => hf hab)]
    refine 𝓯                 rfl fun t _ => ?_
    have hex : ∃ t' : Fin m, f t' = f t := ⟨t, rfl⟩
    simp only [A, dif_pos hex]
    rw [hf hex.choose_spec]
  calc (μ n).real {P | ∃ f : Fin m → Fin n, 𝒦                  f ∧ ∀ t, P (f t) ∈ R t}
      ≤ (μ n (⋃ f ∈ (𝒞           : Finset (Fin m → Fin n)).filter 𝒦                 , E f)).toReal :=
        𝓎                   (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ f ∈ (𝒞           : Finset (Fin m → Fin n)).filter 𝒦                 , (μ n (E f)).toReal := by
        rw [← 𝓙                  (fun _ _ => measure_ne_top _ _)]
        exact 𝓎                   (𝓽.mpr                  fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ = ∑ _f ∈ (𝒞           : Finset (Fin m → Fin n)).filter 𝒦                 ,
          ∏ t : Fin m, (u2 (R t)).toReal :=
        𝓔                rfl fun f hf => hprob_f f (𝒜.mp                 hf).2
    _ = (((𝒞           : Finset (Fin m → Fin n)).filter 𝒦                 ).card : ℝ) *
          ∏ t : Fin m, (u2 (R t)).toReal := by
        rw [𝓁               , nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ m * ∏ t : Fin m, (u2 (R t)).toReal := by
        refine mul_le_mul_of_nonneg_right ?_ (𝔁                  fun _ _ => 𝓢                    )
        have hle : ((𝒞           : Finset (Fin m → Fin n)).filter 𝒦                 ).card ≤ n ^ m := by
          calc _ ≤ (𝒞           : Finset (Fin m → Fin n)).card := 𝓏                   _
            _ = n ^ m := by rw [𝒰               , 𝕗               , 𝒬               , 𝒬               ]
        exact_mod_cast hle

/-- Splitting `Fin n` along an `s`-element subset `S` via an equivalence `Fin s ⊕ Fin (n - s) ≃ Fin n`
is measure-preserving from `μ n` to `(μ s).prod (μ (n - s))`. -/
lemma measurePreserving_split {n s : ℕ} (e : Fin s ⊕ Fin (n - s) ≃ Fin n) :
    MeasurePreserving (fun P : Fin n → ℝ × ℝ => (fun i : Fin s => P (e (Sum.inl i)),
      fun j : Fin (n - s) => P (e (Sum.inr j)))) (μ n) ((μ s).prod (μ (n - s))) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin n => u2) e
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin s ⊕ Fin (n - s) => u2)
  have hcomp := h2.comp h1.symm
  have hfun : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin (n - s) => ℝ × ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) e).symm) =
      fun P : Fin n → ℝ × ℝ => (fun i : Fin s => P (e (Sum.inl i)),
        fun j : Fin (n - s) => P (e (Sum.inr j))) := by
    ext P i <;> rfl
  rwa [hfun] at hcomp

/-- Coordinate swap `(x, y) ↦ (y, x)` on all `n` points is measure-preserving on `μ n`. -/
lemma measurePreserving_swap_pts (n : ℕ) :
    MeasurePreserving (fun P : Fin n → ℝ × ℝ => fun i => (P i).swap) (μ n) (μ n) := by
  have hswap1 : MeasurePreserving Prod.swap u2 u2 := Measure.measurePreserving_swap
  have hm : Measurable (fun P : Fin n → ℝ × ℝ => fun i => (P i).swap) :=
    measurable_pi_lambda _ fun i => measurable_swap.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun P : Fin n → ℝ × ℝ => fun i => (P i).swap) ⁻¹' 𝓣.pi        s =
      𝓣.pi        (fun i => Prod.swap ⁻¹' s i) := by
    ext P; simp
  rw [hpre, μ, Measure.pi_pi]
  refine 𝓯                 rfl fun i _ => ?_
  exact hswap1.measure_preimage (hs i).nullMeasurableSet

/-! ## Section 4: Two-Scale Grid Lemma (`M = 8, C₀ = 10⁸, r = 3, S = 2`) -/

def C0 : ℕ := 10 ^ 8
noncomputable def k0 (n' : ℕ) : ℕ := C0 * 𝓜         (𝒢         (n' : ℝ))
noncomputable def d0 (n' : ℕ) : ℕ := 𝓜         (𝒢         (n' : ℝ) / 80)
noncomputable def kFine (n' : ℕ) : ℕ := 2 * k0 n'

lemma param_bounds (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    1000 ≤ 𝒢         (n' : ℝ) ∧
    1 ≤ k0 n' ∧
    (C0 : ℝ) * 𝒢         (n' : ℝ) / 2 ≤ (k0 n' : ℝ) ∧
    (k0 n' : ℝ) ≤ (C0 : ℝ) * 𝒢         (n' : ℝ) ∧
    12 ≤ d0 n' ∧
    𝒢         (n' : ℝ) / 160 ≤ (d0 n' : ℝ) ∧
    (d0 n' : ℝ) ≤ 𝒢         (n' : ℝ) / 80 ∧
    2 * d0 n' ≤ k0 n' := by
  have hn'_r : (1000 : ℝ) ^ 2 ≤ (n' : ℝ) := by
    have : (10 ^ 6 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    linarith
  have hsqrt : (1000 : ℝ) ≤ 𝒢         (n' : ℝ) := by
    have h1 := 𝓱                 hn'_r
    rwa [𝕍            (by norm_num : (0 : ℝ) ≤ 1000)] at h1
  have hr_ge : 1000 ≤ 𝓜         (𝒢         (n' : ℝ)) :=
    𝕏            (by exact_mod_cast hsqrt)
  have hr_le : (𝓜         (𝒢         (n' : ℝ)) : ℝ) ≤ 𝒢         (n' : ℝ) :=
    𝔏            (𝔾                _)
  have hr_lt : 𝒢         (n' : ℝ) < (𝓜         (𝒢         (n' : ℝ)) : ℝ) + 1 :=
    𝓫                    _
  have hr_ge_r : (1000 : ℝ) ≤ (𝓜         (𝒢         (n' : ℝ)) : ℝ) := by exact_mod_cast hr_ge
  have hk0_ge1 : 1 ≤ k0 n' := by
    dsimp only [k0, C0]
    omega
  have hk0_lb : (C0 : ℝ) * 𝒢         (n' : ℝ) / 2 ≤ (k0 n' : ℝ) := by
    rw [k0, 𝔑           ]
    have hC0 : (0 : ℝ) ≤ (C0 : ℝ) := 𝒯               _
    have h1 : 𝒢         (n' : ℝ) / 2 ≤ (𝓜         (𝒢         (n' : ℝ)) : ℝ) := by linarith
    nlinarith
  have hk0_ub : (k0 n' : ℝ) ≤ (C0 : ℝ) * 𝒢         (n' : ℝ) := by
    rw [k0, 𝔑           ]
    exact mul_le_mul_of_nonneg_left hr_le (𝒯               _)
  have hd0_ge : 12 ≤ d0 n' := by
    refine 𝕏            ?_
    change (12 : ℝ) ≤ 𝒢         (n' : ℝ) / 80
    linarith
  have hd0_ge_r : (12 : ℝ) ≤ (d0 n' : ℝ) := by exact_mod_cast hd0_ge
  have hd0_ub : (d0 n' : ℝ) ≤ 𝒢         (n' : ℝ) / 80 :=
    𝔏            (by positivity)
  have hd0_lt : 𝒢         (n' : ℝ) / 80 < (d0 n' : ℝ) + 1 := 𝓫                    _
  have hd0_lb : 𝒢         (n' : ℝ) / 160 ≤ (d0 n' : ℝ) := by linarith
  have h2d_le_k : 2 * d0 n' ≤ k0 n' := by
    have h1 : (2 * d0 n' : ℝ) ≤ (k0 n' : ℝ) := by
      have hC0 : (C0 : ℝ) = 10 ^ 8 := by norm_num [C0]
      have hk0_lb' : (10 ^ 8 : ℝ) * 𝒢         (n' : ℝ) / 2 ≤ (k0 n' : ℝ) := by rwa [hC0] at hk0_lb
      linarith
    exact_mod_cast h1
  exact ⟨hsqrt, hk0_ge1, hk0_lb, hk0_ub, hd0_ge, hd0_lb, hd0_ub, h2d_le_k⟩

/-- Grid cell `[a/k, (a+1)/k) × [b/k, (b+1)/k)`. -/
def gridCell (k a b : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((a : ℝ) / (k : ℝ)) (((a + 1 : ℕ) : ℝ) / (k : ℝ)) ×ˢ
  Set.Ico ((b : ℝ) / (k : ℝ)) (((b + 1 : ℕ) : ℝ) / (k : ℝ))

lemma measurableSet_gridCell (k a b : ℕ) : MeasurableSet (gridCell k a b) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma u2_gridCell {k a b : ℕ} (ha : a < k) (hb : b < k) :
    u2 (gridCell k a b) = 𝔔              (1 / ((k : ℝ) ^ 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (𝕒           a) ha)
  have ha1 : (((a + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast ha)
  have hb1 : (((b + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast hb)
  have hax : (a : ℝ) / (k : ℝ) ≤ (((a + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hk_pos.le
    push_cast; linarith
  have hby : (b : ℝ) / (k : ℝ) ≤ (((b + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hk_pos.le
    push_cast; linarith
  rw [gridCell, u2_Ico_prod_Ico (by positivity) hax ha1 (by positivity) hby hb1]
  congr 1
  push_cast
  field_simp [hk_pos.ne']
  ring

lemma disjoint_gridCell {k a₁ b₁ a₂ b₂ : ℕ} (hk : 0 < k) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (gridCell k a₁ b₁) (gridCell k a₂ b₂) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [𝓆                ]
  intro z hz1 hz2
  have hIco : ∀ {u v : ℕ} {x : ℝ},
      x ∈ Set.Ico ((u : ℝ) / (k : ℝ)) (((u + 1 : ℕ) : ℝ) / (k : ℝ)) →
      x ∈ Set.Ico ((v : ℝ) / (k : ℝ)) (((v + 1 : ℕ) : ℝ) / (k : ℝ)) → u = v := by
    intro u v x hu hv
    have h1 : (u : ℝ) < (v + 1 : ℕ) := by
      have := lt_of_le_of_lt hu.1 hv.2
      exact (div_lt_div_iff_of_pos_right hk_pos).mp this
    have h2 : (v : ℝ) < (u + 1 : ℕ) := by
      have := lt_of_le_of_lt hv.1 hu.2
      exact (div_lt_div_iff_of_pos_right hk_pos).mp this
    have h1' : u < v + 1 := by exact_mod_cast h1
    have h2' : v < u + 1 := by exact_mod_cast h2
    omega
  exact hne (Prod.ext (hIco hz1.1 hz2.1) (hIco hz1.2 hz2.2))

lemma fineCell_subset_coarseCell {k a b da db : ℕ} (hk : 0 < k) (hda : da < 2) (hdb : db < 2) :
    gridCell (2 * k) (2 * a + da) (2 * b + db) ⊆ gridCell k a b := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  intro z hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : (a : ℝ) / (k : ℝ) ≤ ((2 * a + da : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      push_cast
      nlinarith
    exact le_trans h1 hz.1.1
  · have h1 : (((2 * a + da + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ (((a + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hda_r : (da : ℝ) ≤ 1 := by exact_mod_cast (𝕂                 hda)
      push_cast
      nlinarith
    exact lt_of_lt_of_le hz.1.2 h1
  · have h1 : (b : ℝ) / (k : ℝ) ≤ ((2 * b + db : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      push_cast
      nlinarith
    exact le_trans h1 hz.2.1
  · have h1 : (((2 * b + db + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ (((b + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hdb_r : (db : ℝ) ≤ 1 := by exact_mod_cast (𝕂                 hdb)
      push_cast
      nlinarith
    exact lt_of_lt_of_le hz.2.2 h1

/-- Wrapper around `prob_exists_distinct_in_rects` for `Fin d × Fin r` indices. -/
lemma prob_exists_distinct_in_rects_prod {n d r : ℕ} (R : Fin d → Set (ℝ × ℝ))
    (hR : ∀ t, MeasurableSet (R t)) :
    (μ n).real {P : Fin n → ℝ × ℝ |
      ∃ f : Fin d × Fin r → Fin n, 𝒦                  f ∧ ∀ t j, P (f (t, j)) ∈ R t} ≤
      (n : ℝ) ^ (d * r) * (∏ t : Fin d, (u2 (R t)).toReal) ^ r := by
  let R' : Fin (d * r) → Set (ℝ × ℝ) := fun idx => R (finProdFinEquiv.symm idx).1
  have hR' : ∀ idx, MeasurableSet (R' idx) := fun idx => hR _
  have heq : {P : Fin n → ℝ × ℝ |
      ∃ f : Fin d × Fin r → Fin n, 𝒦                  f ∧ ∀ t j, P (f (t, j)) ∈ R t} =
      {P : Fin n → ℝ × ℝ |
      ∃ g : Fin (d * r) → Fin n, 𝒦                  g ∧ ∀ idx, P (g idx) ∈ R' idx} := by
    ext P
    simp only [𝒳                ]
    constructor
    · rintro ⟨f, hf, hP⟩
      refine ⟨fun idx => f (finProdFinEquiv.symm idx),
        hf.comp finProdFinEquiv.symm.injective, fun idx => ?_⟩
      exact hP _ _
    · rintro ⟨g, hg, hP⟩
      refine ⟨fun p => g (finProdFinEquiv p), hg.comp finProdFinEquiv.injective, fun t j => ?_⟩
      have := hP (finProdFinEquiv (t, j))
      simpa only [R', Equiv.symm_apply_apply] using this
  rw [heq]
  refine le_trans (prob_exists_distinct_in_rects R' hR') (le_of_eq ?_)
  congr 1
  have hprod : (∏ idx : Fin (d * r), (u2 (R' idx)).toReal) =
      ∏ p : Fin d × Fin r, (u2 (R p.1)).toReal := by
    have := Equiv.prod_comp finProdFinEquiv (fun idx : Fin (d * r) => (u2 (R' idx)).toReal)
    rw [← this]
    refine 𝓯                 rfl fun p _ => ?_
    simp only [R', Equiv.symm_apply_apply]
  rw [hprod, 𝕕                     ]
  simp [𝔄                , 𝒰               , 𝒬               , 𝔸              ]

/-- Stars-and-bars bound: the number of monotone maps `Fin d → Fin k` is at most `(k + d).choose d`. -/
lemma card_monotone_fin_le (d k : ℕ) :
    ((𝒞           : Finset (Fin d → Fin k)).filter Monotone).card ≤ (k + d).choose d := by
  let enc : (Fin d → Fin k) → Finset (Fin (k + d)) := fun a =>
    𝒞.image           (fun t : Fin d => ⟨(a t).1 + t.1, by omega⟩)
  have hmaps : ∀ a ∈ (𝒞           : Finset (Fin d → Fin k)).filter Monotone,
      enc a ∈ (𝒞           : Finset (Fin (k + d))).powersetCard d := by
    intro a ha
    have hmon : Monotone a := (𝒜.mp                 ha).2
    refine 𝓇.mpr                       ⟨𝔀                  _, ?_⟩
    have hinj : 𝒦                  (fun t : Fin d => (⟨(a t).1 + t.1, by omega⟩ : Fin (k + d))) := by
      intro t₁ t₂ h
      have hval : (a t₁).1 + t₁.1 = (a t₂).1 + t₂.1 := congrArg Fin.val h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (a t₁).1 ≤ (a t₂).1 := hmon hlt.le
        have : t₁.1 < t₂.1 := hlt
        omega
      · have : (a t₂).1 ≤ (a t₁).1 := hmon hlt.le
        have : t₂.1 < t₁.1 := hlt
        omega
    rw [𝓅                              _ hinj, 𝒰               , 𝒬               ]
  have hinj : 𝓿         enc ((𝒞           : Finset (Fin d → Fin k)).filter Monotone) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hmon₁ : Monotone a₁ := (𝒜.mp                 ha₁).2
    have hmon₂ : Monotone a₂ := (𝒜.mp                 ha₂).2
    let f₁ : Fin d → Fin (k + d) := fun t => ⟨(a₁ t).1 + t.1, by omega⟩
    let f₂ : Fin d → Fin (k + d) := fun t => ⟨(a₂ t).1 + t.1, by omega⟩
    have hsm₁ : StrictMono f₁ := fun t₁ t₂ hlt => by
      have : (a₁ t₁).1 ≤ (a₁ t₂).1 := hmon₁ hlt.le
      have : t₁.1 < t₂.1 := hlt
      exact Fin.mk_lt_mk.mpr (by omega)
    have hsm₂ : StrictMono f₂ := fun t₁ t₂ hlt => by
      have : (a₂ t₁).1 ≤ (a₂ t₂).1 := hmon₂ hlt.le
      have : t₁.1 < t₂.1 := hlt
      exact Fin.mk_lt_mk.mpr (by omega)
    have hmem : ∀ t : Fin d, f₁ t ∈ 𝒞.image           f₂ := fun t => by
      have : f₁ t ∈ enc a₁ := 𝒸                       f₁ (𝒥               t)
      rwa [heq] at this
    let g : Fin d → Fin d := fun t => (𝒪.mp                (hmem t)).choose
    have hg_eq : ∀ t : Fin d, f₂ (g t) = f₁ t := fun t =>
      (𝒪.mp                (hmem t)).choose_spec.2
    have hg_sm : StrictMono g := by
      intro t₁ t₂ hlt
      by_contra hnot
      have hle : g t₂ ≤ g t₁ := not_lt.mp hnot
      have hf2 : f₂ (g t₂) ≤ f₂ (g t₁) := hsm₂.monotone hle
      rw [hg_eq, hg_eq] at hf2
      exact (lt_irrefl _ (lt_of_lt_of_le (hsm₁ hlt) hf2))
    funext t
    have hgt : g t = t := strictMono_fin_eq_id hg_sm t
    have hft : f₂ t = f₁ t := by simpa [hgt] using hg_eq t
    have hval : (a₂ t).1 + t.1 = (a₁ t).1 + t.1 := congrArg Fin.val hft
    exact Fin.ext (by omega)
  calc ((𝒞           : Finset (Fin d → Fin k)).filter Monotone).card
      ≤ ((𝒞           : Finset (Fin (k + d))).powersetCard d).card :=
        𝓋                            enc hmaps hinj
    _ = (k + d).choose d := by rw [𝓰                       , 𝒰               , 𝒬               ]

/-- Telescoping bound on non-overlapping ordered intervals `[b t, b' t]` inside `{0, ..., k-1}`. -/
lemma sum_ordered_interval_lengths {d k : ℕ} (b b' : Fin d → Fin k)
    (_hle : ∀ t : Fin d, b t ≤ b' t)
    (hstep : ∀ t₁ t₂ : Fin d, t₁ < t₂ → b' t₁ ≤ b t₂) :
    (∑ t : Fin d, ((((b' t).1 + 1 : ℕ) : ℝ) - ((b t).1 : ℝ))) ≤ (k : ℝ) + (d : ℝ) := by
  have hdiff : (∑ t : Fin d, (((b' t).1 : ℝ) - ((b t).1 : ℝ))) ≤ (k : ℝ) := by
    induction d with
    | zero => simp
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        rw [Fin.sum_univ_one]
        have hb' : ((b' 0).1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (b' 0).2.le
        have hb : (0 : ℝ) ≤ ((b 0).1 : ℝ) := 𝒯               _
        linarith
      · have htele : ∀ (q : ℕ) (hq : q ≤ m),
            (∑ t : Fin (q + 1), (((b' ⟨t.1, by omega⟩).1 : ℝ) - ((b ⟨t.1, by omega⟩).1 : ℝ))) ≤
              ((b' ⟨q, by omega⟩).1 : ℝ) := by
          intro q
          induction q with
          | zero =>
            intro _
            rw [Fin.sum_univ_one]
            simp only [Fin.val_zero]
            have : (0 : ℝ) ≤ ((b ⟨0, by omega⟩).1 : ℝ) := 𝒯               _
            linarith
          | succ r ihr =>
            intro hr
            rw [Fin.sum_univ_castSucc]
            have hprev := ihr (by omega)
            have hst : ((b' ⟨r, by omega⟩).1 : ℝ) ≤ ((b ⟨r + 1, by omega⟩).1 : ℝ) := by
              have hlt : (⟨r, by omega⟩ : Fin (m + 1)) < ⟨r + 1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (by omega)
              exact_mod_cast hstep _ _ hlt
            have hcast : ∀ t : Fin (r + 1),
                (((b' ⟨t.castSucc.1, by omega⟩).1 : ℝ) - ((b ⟨t.castSucc.1, by omega⟩).1 : ℝ)) =
                (((b' ⟨t.1, by omega⟩).1 : ℝ) - ((b ⟨t.1, by omega⟩).1 : ℝ)) := fun _ => rfl
            simp_rw [hcast]
            change (∑ t : Fin (r + 1), (((b' ⟨t.1, by omega⟩).1 : ℝ) - ((b ⟨t.1, by omega⟩).1 : ℝ))) +
              (((b' ⟨r + 1, by omega⟩).1 : ℝ) - ((b ⟨r + 1, by omega⟩).1 : ℝ)) ≤ _
            linarith
        have htop := htele m (le_refl m)
        have hbk : ((b' ⟨m, by omega⟩).1 : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (b' ⟨m, by omega⟩).2.le
        exact le_trans htop hbk
  have hsplit : (∑ t : Fin d, ((((b' t).1 + 1 : ℕ) : ℝ) - ((b t).1 : ℝ))) =
      (∑ t : Fin d, (((b' t).1 : ℝ) - ((b t).1 : ℝ))) + (d : ℝ) := by
    have : ∀ t : Fin d, ((((b' t).1 + 1 : ℕ) : ℝ) - ((b t).1 : ℝ)) =
        (((b' t).1 : ℝ) - ((b t).1 : ℝ)) + 1 := fun t => by push_cast; ring
    simp_rw [this, 𝓴                     , 𝓁               , 𝒰               , 𝒬               ,
      nsmul_eq_mul, mul_one]
  linarith

/-- Valid `(a, b, b')` coarse-grid index tuple for `d` X-bad segments. -/
def ValidXTuple {k d : ℕ}
    (T : (Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) : Prop :=
  Monotone T.1 ∧ (∀ t : Fin d, T.2.1 t ≤ T.2.2 t) ∧
    (∀ t₁ t₂ : Fin d, t₁ < t₂ → T.2.2 t₁ ≤ T.2.1 t₂)

open Classical in
lemma card_validXTuple_le (k d : ℕ) :
    (((𝒞           : Finset ((Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k))).filter
      ValidXTuple).card : ℝ) ≤
      ((k + d).choose d : ℝ) * ((k + 2 * d).choose (2 * d) : ℝ) := by
  let enc : ((Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) →
      (Fin d → Fin k) × (Fin (2 * d) → Fin k) :=
    fun T => (T.1, fun u => if u.1 % 2 = 0 then T.2.1 ⟨u.1 / 2, by omega⟩ else T.2.2 ⟨u.1 / 2, by omega⟩)
  let tgt := ((𝒞           : Finset (Fin d → Fin k)).filter Monotone) ×ˢ
    ((𝒞           : Finset (Fin (2 * d) → Fin k)).filter Monotone)
  have hmaps : ∀ T ∈ (𝒞.filter           (@ValidXTuple k d)), enc T ∈ tgt := by
    intro T hT
    rcases (𝒜.mp                 hT).2 with ⟨hmon, hle, hstep⟩
    refine 𝓭.mpr                  ⟨𝒜.mpr                 ⟨𝒥               _, hmon⟩,
      𝒜.mpr                 ⟨𝒥               _, ?_⟩⟩
    intro u v huv
    dsimp only [enc]
    have huv_val : u.1 ≤ v.1 := huv
    by_cases hdiv : u.1 / 2 = v.1 / 2
    · by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0
      · simp only [if_pos hu, if_pos hv]
        exact le_of_eq (congrArg T.2.1 (Fin.ext hdiv))
      · simp only [if_pos hu, if_neg hv]
        have heq : (⟨u.1 / 2, by omega⟩ : Fin d) = ⟨v.1 / 2, by omega⟩ := Fin.ext hdiv
        rw [heq]; exact hle _
      · omega
      · simp only [if_neg hu, if_neg hv]
        exact le_of_eq (congrArg T.2.2 (Fin.ext hdiv))
    · have hlt : (⟨u.1 / 2, by omega⟩ : Fin d) < ⟨v.1 / 2, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hmid := hstep _ _ hlt
      split_ifs
      · exact le_trans (hle _) hmid
      · exact le_trans (hle _) (le_trans hmid (hle _))
      · exact hmid
      · exact le_trans hmid (hle _)
  have hinj : 𝓿         enc (𝒞.filter           (@ValidXTuple k d)) := by
    intro T₁ _ T₂ _ heq
    have h1 : T₁.1 = T₂.1 :=
      congrArg (fun p : (Fin d → Fin k) × (Fin (2 * d) → Fin k) => p.1) heq
    have h2 : (enc T₁).2 = (enc T₂).2 :=
      congrArg (fun p : (Fin d → Fin k) × (Fin (2 * d) → Fin k) => p.2) heq
    have hb : T₁.2.1 = T₂.2.1 := by
      funext t
      have := congrFun h2 ⟨2 * t.1, by omega⟩
      dsimp only [enc] at this
      have hmod : (2 * t.1) % 2 = 0 := by omega
      have hdiv : (2 * t.1) / 2 = t.1 := by omega
      simp only [if_pos hmod] at this
      simpa [hdiv] using this
    have hb' : T₁.2.2 = T₂.2.2 := by
      funext t
      have := congrFun h2 ⟨2 * t.1 + 1, by omega⟩
      dsimp only [enc] at this
      have hmod : (2 * t.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * t.1 + 1) / 2 = t.1 := by omega
      simp only [if_neg hmod] at this
      simpa [hdiv] using this
    exact Prod.ext h1 (Prod.ext hb hb')
  have hle_nat : ((𝒞.filter           (@ValidXTuple k d)).card) ≤
      (k + d).choose d * (k + 2 * d).choose (2 * d) := by
    calc (𝒞.filter           (@ValidXTuple k d)).card
        ≤ tgt.card := 𝓋                            enc hmaps hinj
      _ = ((𝒞           : Finset (Fin d → Fin k)).filter Monotone).card *
            ((𝒞           : Finset (Fin (2 * d) → Fin k)).filter Monotone).card :=
          𝓼                   _ _
      _ ≤ (k + d).choose d * (k + 2 * d).choose (2 * d) :=
          𝕆              (card_monotone_fin_le d k) (card_monotone_fin_le (2 * d) k)
  exact_mod_cast hle_nat

/-- Rectangle for an X-bad segment with coarse x-index `a` and y-range `[b, b']`. -/
def xRect (k : ℕ) (a b b' : Fin k) : Set (ℝ × ℝ) :=
  Set.Ico ((a.1 : ℝ) / (k : ℝ)) (min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1) ×ˢ
  Set.Ico ((b.1 : ℝ) / (k : ℝ)) (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ))

lemma measurableSet_xRect (k : ℕ) (a b b' : Fin k) : MeasurableSet (xRect k a b b') :=
  measurableSet_Ico.prod measurableSet_Ico

lemma u2_xRect_le {k : ℕ} (a b b' : Fin k) (hbb' : b ≤ b') :
    (u2 (xRect k a b b')).toReal ≤
      (2 / (k : ℝ)) * (((((b'.1 + 1 : ℕ) : ℝ) - (b.1 : ℝ)) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (𝕒           a.1) a.2)
  have hx1 : (0 : ℝ) ≤ (a.1 : ℝ) / (k : ℝ) := by positivity
  have hx_le : (a.1 : ℝ) / (k : ℝ) ≤ min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 := by
    refine le_min ?_ ?_
    · apply div_le_div_of_nonneg_right _ hk_pos.le
      push_cast; linarith
    · exact (div_le_one hk_pos).mpr (by exact_mod_cast a.2.le)
  have hx2 : min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 ≤ 1 := min_le_right _ _
  have hy1 : (0 : ℝ) ≤ (b.1 : ℝ) / (k : ℝ) := by positivity
  have hy_le : (b.1 : ℝ) / (k : ℝ) ≤ (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hk_pos.le
    have : (b.1 : ℝ) ≤ (b'.1 : ℝ) := by exact_mod_cast hbb'
    push_cast; linarith
  have hy2 : (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast b'.2)
  rw [xRect, u2_Ico_prod_Ico hx1 hx_le hx2 hy1 hy_le hy2, 𝓌                    ]
  · have hw : min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 - (a.1 : ℝ) / (k : ℝ) ≤ 2 / (k : ℝ) := by
      have h1 : min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 ≤ (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) :=
        min_le_left _ _
      have h2 : (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) - (a.1 : ℝ) / (k : ℝ) = 2 / (k : ℝ) := by
        push_cast; ring
      linarith
    have hh_eq : (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ)) - (b.1 : ℝ) / (k : ℝ) =
        ((((b'.1 + 1 : ℕ) : ℝ) - (b.1 : ℝ)) / (k : ℝ)) := by ring
    rw [hh_eq]
    have hh_nn : 0 ≤ ((((b'.1 + 1 : ℕ) : ℝ) - (b.1 : ℝ)) / (k : ℝ)) := by
      rw [← hh_eq]; linarith
    exact mul_le_mul_of_nonneg_right hw hh_nn
  · exact mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hy_le)

/-- X-bad event: `d₀` ordered thin vertical strips each contain 7 distinct points of `P'`. -/
def BadX (n' : ℕ) (P' : Fin n' → ℝ × ℝ) : Prop :=
  ∃ T : (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')),
    ValidXTuple T ∧
    ∃ f : Fin (d0 n') × Fin 7 → Fin n', 𝒦                  f ∧
      ∀ t j, P' (f (t, j)) ∈ xRect (k0 n') (T.1 t) (T.2.1 t) (T.2.2 t)

lemma measurableSet_badX (n' : ℕ) : MeasurableSet {P' : Fin n' → ℝ × ℝ | BadX n' P'} := by
  have heq : {P' : Fin n' → ℝ × ℝ | BadX n' P'} =
      ⋃ T : (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')),
      ⋃ (_ : ValidXTuple T),
      ⋃ f : Fin (d0 n') × Fin 7 → Fin n',
      ⋃ (_ : 𝒦                  f),
      ⋂ t : Fin (d0 n'), ⋂ j : Fin 7,
        (fun P' : Fin n' → ℝ × ℝ => P' (f (t, j))) ⁻¹' xRect (k0 n') (T.1 t) (T.2.1 t) (T.2.2 t) := by
    ext P'; simp [BadX]
  rw [heq]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun j =>
      (measurable_pi_apply (f (t, j))) (measurableSet_xRect _ _ _ _)

lemma prob_badX_le (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (μ n').real {P' : Fin n' → ℝ × ℝ | BadX n' P'} ≤ 1 / 1000 := by
  classical
  obtain ⟨hsqrt, hk0_ge1, hk0_lb, hk0_ub, hd0_ge, hd0_lb, hd0_ub, h2d_le_k⟩ := param_bounds n' hn'
  set k := k0 n'
  set d := d0 n'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 12) hd0_ge)
  have hC0_val : (C0 : ℝ) = 10 ^ 8 := by norm_num [C0]
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by linarith
  let E (T : (Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) : Set (Fin n' → ℝ × ℝ) :=
    {P' | ∃ f : Fin d × Fin 7 → Fin n', 𝒦                  f ∧
      ∀ t j, P' (f (t, j)) ∈ xRect k (T.1 t) (T.2.1 t) (T.2.2 t)}
  have hsub : {P' : Fin n' → ℝ × ℝ | BadX n' P'} ⊆
      ⋃ T ∈ (𝒞.filter           (@ValidXTuple k d)), E T := by
    intro P' ⟨T, hT, f, hf, hP⟩
    exact 𝔚               (𝒜.mpr                 ⟨𝒥               _, hT⟩) ⟨f, hf, hP⟩
  have hper : ∀ T ∈ (𝒞.filter           (@ValidXTuple k d)),
      (μ n').real (E T) ≤ ((1280 / (C0 : ℝ)) ^ 7) ^ d := by
    intro T hT
    rcases (𝒜.mp                 hT).2 with ⟨_, hle, hstep⟩
    have h1 := prob_exists_distinct_in_rects_prod (n := n') (d := d) (r := 7)
      (fun t => xRect k (T.1 t) (T.2.1 t) (T.2.2 t))
      (fun t => measurableSet_xRect k (T.1 t) (T.2.1 t) (T.2.2 t))
    have hsum_le : (∑ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ≤ 4 / (k : ℝ) := by
      have hterm : ∀ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal ≤
          (2 / (k : ℝ)) * (((((T.2.2 t).1 + 1 : ℕ) : ℝ) - ((T.2.1 t).1 : ℝ)) / (k : ℝ)) :=
        fun t => u2_xRect_le (T.1 t) (T.2.1 t) (T.2.2 t) (hle t)
      calc ∑ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal
          ≤ ∑ t : Fin d, (2 / (k : ℝ)) * (((((T.2.2 t).1 + 1 : ℕ) : ℝ) - ((T.2.1 t).1 : ℝ)) / (k : ℝ)) :=
            𝓒                 fun t _ => hterm t
        _ = (2 / ((k : ℝ) ^ 2)) * ∑ t : Fin d, ((((T.2.2 t).1 + 1 : ℕ) : ℝ) - ((T.2.1 t).1 : ℝ)) := by
            rw [𝔘             ]
            refine 𝓔                rfl fun t _ => by ring
        _ ≤ (2 / ((k : ℝ) ^ 2)) * ((k : ℝ) + (d : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_ordered_interval_lengths T.2.1 T.2.2 hle hstep) (by positivity)
        _ ≤ (2 / ((k : ℝ) ^ 2)) * (2 * (k : ℝ)) := by
            have hdk : (d : ℝ) ≤ (k : ℝ) := by
              have : d ≤ k := by omega
              exact_mod_cast this
            nlinarith [show (0 : ℝ) ≤ 2 / ((k : ℝ) ^ 2) by positivity]
        _ = 4 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    have hprod_le : (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ≤
        (4 / ((k : ℝ) * (d : ℝ))) ^ d := by
      have hgm := prod_le_sum_div_pow (by omega : 1 ≤ d)
        (fun t : Fin d => (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal)
        (fun _ => 𝓢                    )
      refine le_trans hgm (pow_le_pow_left₀ (by positivity) ?_ d)
      rw [← div_div]
      exact div_le_div_of_nonneg_right hsum_le hd_pos.le
    have hpow7 : (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ^ 7 ≤
        ((4 / ((k : ℝ) * (d : ℝ))) ^ 7) ^ d := by
      calc (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ^ 7
          ≤ ((4 / ((k : ℝ) * (d : ℝ))) ^ d) ^ 7 :=
            pow_le_pow_left₀ (𝔁                  fun _ _ => 𝓢                    ) hprod_le 7
        _ = ((4 / ((k : ℝ) * (d : ℝ))) ^ 7) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm d 7]
    have hratio : (n' : ℝ) * (4 / ((k : ℝ) * (d : ℝ))) ≤ 1280 / (C0 : ℝ) := by
      have hkd : (C0 : ℝ) * (n' : ℝ) / 320 ≤ (k : ℝ) * (d : ℝ) := by
        have hsq : 𝒢         (n' : ℝ) * 𝒢         (n' : ℝ) = (n' : ℝ) :=
          𝔱                  (𝒯               n')
        have hmul := mul_le_mul hk0_lb hd0_lb (by positivity) (by positivity)
        have hrew : (C0 : ℝ) * 𝒢         (n' : ℝ) / 2 * (𝒢         (n' : ℝ) / 160) =
            (C0 : ℝ) * (𝒢         (n' : ℝ) * 𝒢         (n' : ℝ)) / 320 := by ring
        rw [hrew, hsq] at hmul
        exact hmul
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hC0_pos]
      nlinarith
    calc (μ n').real (E T)
        ≤ (n' : ℝ) ^ (d * 7) * (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ^ 7 := h1
      _ ≤ (n' : ℝ) ^ (d * 7) * ((4 / ((k : ℝ) * (d : ℝ))) ^ 7) ^ d :=
          mul_le_mul_of_nonneg_left hpow7 (by positivity)
      _ = (((n' : ℝ) * (4 / ((k : ℝ) * (d : ℝ)))) ^ 7) ^ d := by
          rw [mul_comm d 7, pow_mul, ← mul_pow, ← mul_pow]
      _ ≤ ((1280 / (C0 : ℝ)) ^ 7) ^ d :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hratio 7) d
  have hkd_ub : (k : ℝ) / (d : ℝ) ≤ 160 * (C0 : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc (k : ℝ) ≤ (C0 : ℝ) * 𝒢         (n' : ℝ) := hk0_ub
      _ = 160 * (C0 : ℝ) * (𝒢         (n' : ℝ) / 160) := by ring
      _ ≤ 160 * (C0 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd0_lb (by positivity)
  have hcount : (((𝒞.filter           (@ValidXTuple k d)).card : ℝ)) ≤
      (10 ^ 9 * (C0 : ℝ) ^ 3) ^ d := by
    have hch1 : ((k + d).choose d : ℝ) ≤ (6 * (k : ℝ) / (d : ℝ)) ^ d := by
      refine le_trans (choose_le_three_mul_div_pow (k + d) d (by omega))
        (pow_le_pow_left₀ (by positivity) ?_ d)
      have hkd : ((k + d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : k + d ≤ 2 * k := by omega
        exact_mod_cast this
      rw [div_le_div_iff_of_pos_right hd_pos]
      linarith
    have hch2 : ((k + 2 * d).choose (2 * d) : ℝ) ≤ (9 * ((k : ℝ) / (d : ℝ)) ^ 2) ^ d := by
      have h1 := choose_le_three_mul_div_pow (k + 2 * d) (2 * d) (by omega)
      have hbase : 3 * ((k + 2 * d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) ≤ 3 * ((k : ℝ) / (d : ℝ)) := by
        have hkd2 : ((k + 2 * d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          have : k + 2 * d ≤ 2 * k := by omega
          exact_mod_cast this
        have hrew : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
        rw [hrew, div_le_iff₀ (by positivity)]
        have : 3 * ((k : ℝ) / (d : ℝ)) * (2 * (d : ℝ)) = 6 * (k : ℝ) := by
          field_simp [hd_pos.ne']; ring
        linarith
      calc ((k + 2 * d).choose (2 * d) : ℝ)
          ≤ (3 * ((k + 2 * d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)) ^ (2 * d) := h1
        _ ≤ (3 * ((k : ℝ) / (d : ℝ))) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hbase (2 * d)
        _ = ((3 * ((k : ℝ) / (d : ℝ))) ^ 2) ^ d := by rw [pow_mul]
        _ = (9 * ((k : ℝ) / (d : ℝ)) ^ 2) ^ d := by congr 1; ring
    calc (((𝒞.filter           (@ValidXTuple k d)).card : ℝ))
        ≤ ((k + d).choose d : ℝ) * ((k + 2 * d).choose (2 * d) : ℝ) := card_validXTuple_le k d
      _ ≤ (6 * (k : ℝ) / (d : ℝ)) ^ d * (9 * ((k : ℝ) / (d : ℝ)) ^ 2) ^ d :=
          mul_le_mul hch1 hch2 (by positivity) (by positivity)
      _ = (54 * ((k : ℝ) / (d : ℝ)) ^ 3) ^ d := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (54 * (160 * (C0 : ℝ)) ^ 3) ^ d :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkd_ub 3) (by norm_num)) d
      _ ≤ (10 ^ 9 * (C0 : ℝ) ^ 3) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have hC3 : (0 : ℝ) ≤ (C0 : ℝ) ^ 3 := by positivity
          nlinarith
  have hbase_half : (10 ^ 9 * (C0 : ℝ) ^ 3) * (1280 / (C0 : ℝ)) ^ 7 ≤ 1 / 2 := by
    rw [hC0_val]; norm_num
  calc (μ n').real {P' : Fin n' → ℝ × ℝ | BadX n' P'}
      ≤ (μ n' (⋃ T ∈ (𝒞.filter           (@ValidXTuple k d)), E T)).toReal :=
        𝓎                   (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ T ∈ (𝒞.filter           (@ValidXTuple k d)), (μ n').real (E T) := by
        simp only [Measure.real]
        rw [← 𝓙                  (fun _ _ => measure_ne_top _ _)]
        exact 𝓎                   (𝓽.mpr                  fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _T ∈ (𝒞.filter           (@ValidXTuple k d)), ((1280 / (C0 : ℝ)) ^ 7) ^ d :=
        𝓒                 hper
    _ = (((𝒞.filter           (@ValidXTuple k d)).card : ℝ)) * ((1280 / (C0 : ℝ)) ^ 7) ^ d := by
        rw [𝓁               , nsmul_eq_mul]
    _ ≤ (10 ^ 9 * (C0 : ℝ) ^ 3) ^ d * ((1280 / (C0 : ℝ)) ^ 7) ^ d :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((10 ^ 9 * (C0 : ℝ) ^ 3) * (1280 / (C0 : ℝ)) ^ 7) ^ d := by rw [← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase_half d
    _ ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd0_ge
    _ ≤ 1 / 1000 := by norm_num

/-- Y-bad event: symmetric image of `BadX` under coordinate swap `(x, y) ↦ (y, x)`. -/
def BadY (n' : ℕ) (P' : Fin n' → ℝ × ℝ) : Prop :=
  BadX n' (fun i => (P' i).swap)

lemma measurableSet_badY (n' : ℕ) : MeasurableSet {P' : Fin n' → ℝ × ℝ | BadY n' P'} :=
  (measurePreserving_swap_pts n').measurable (measurableSet_badX n')

lemma prob_badY_le (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (μ n').real {P' : Fin n' → ℝ × ℝ | BadY n' P'} ≤ 1 / 1000 := by
  have hpre : {P' : Fin n' → ℝ × ℝ | BadY n' P'} =
      (fun P' : Fin n' → ℝ × ℝ => fun i => (P' i).swap) ⁻¹' {P' | BadX n' P'} := rfl
  rw [Measure.real, hpre,
    (measurePreserving_swap_pts n').measure_preimage (measurableSet_badX n').nullMeasurableSet]
  exact prob_badX_le n' hn'

/-- Heavy coarse chain event: `d₀` strictly increasing coarse squares each contain ≥ 3 points. -/
def Heavy (n' : ℕ) (P' : Fin n' → ℝ × ℝ) : Prop :=
  ∃ (a b : Fin (d0 n') → Fin (k0 n')), StrictMono a ∧ StrictMono b ∧
    ∃ f : Fin (d0 n') × Fin 3 → Fin n', 𝒦                  f ∧
      ∀ t j, P' (f (t, j)) ∈ gridCell (k0 n') (a t).1 (b t).1

lemma measurableSet_heavy (n' : ℕ) : MeasurableSet {P' : Fin n' → ℝ × ℝ | Heavy n' P'} := by
  have heq : {P' : Fin n' → ℝ × ℝ | Heavy n' P'} =
      ⋃ a : Fin (d0 n') → Fin (k0 n'), ⋃ b : Fin (d0 n') → Fin (k0 n'),
      ⋃ (_ : StrictMono a ∧ StrictMono b),
      ⋃ f : Fin (d0 n') × Fin 3 → Fin n', ⋃ (_ : 𝒦                  f),
      ⋂ t : Fin (d0 n'), ⋂ j : Fin 3,
        (fun P' : Fin n' → ℝ × ℝ => P' (f (t, j))) ⁻¹' gridCell (k0 n') (a t).1 (b t).1 := by
    ext P'; simp [Heavy]
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun f =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun j => (measurable_pi_apply (f (t, j))) (measurableSet_gridCell _ _ _)

lemma prob_heavy_le (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (μ n').real {P' : Fin n' → ℝ × ℝ | Heavy n' P'} ≤ 1 / 1000 := by
  classical
  obtain ⟨_, hk0_ge1, hk0_lb, hk0_ub, hd0_ge, hd0_lb, _, h2d_le_k⟩ := param_bounds n' hn'
  set k := k0 n'
  set d := d0 n'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 12) hd0_ge)
  have hC0_val : (C0 : ℝ) = 10 ^ 8 := by norm_num [C0]
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by linarith
  let Chains : Finset ((Fin d → Fin k) × (Fin d → Fin k)) :=
    ((𝒞           : Finset (Fin d → Fin k)).filter Monotone) ×ˢ
    ((𝒞           : Finset (Fin d → Fin k)).filter Monotone)
  let E (p : (Fin d → Fin k) × (Fin d → Fin k)) : Set (Fin n' → ℝ × ℝ) :=
    {P' | ∃ f : Fin d × Fin 3 → Fin n', 𝒦                  f ∧
      ∀ t j, P' (f (t, j)) ∈ gridCell k (p.1 t).1 (p.2 t).1}
  have hsub : {P' : Fin n' → ℝ × ℝ | Heavy n' P'} ⊆ ⋃ p ∈ Chains, E p := by
    intro P' hP'
    rcases hP' with ⟨a, b, ha, hb, f, hf, hP⟩
    have hmem : (a, b) ∈ Chains :=
      𝓭.mpr                  ⟨𝒜.mpr                 ⟨𝒥               _, ha.monotone⟩,
        𝒜.mpr                 ⟨𝒥               _, hb.monotone⟩⟩
    exact 𝔚               hmem (show P' ∈ E (a, b) from ⟨f, hf, hP⟩)
  have hper : ∀ p ∈ Chains, (μ n').real (E p) ≤ (64 / (C0 : ℝ) ^ 6) ^ d := by
    intro p _
    have h1 := prob_exists_distinct_in_rects_prod (n := n') (d := d) (r := 3)
      (fun t => gridCell k (p.1 t).1 (p.2 t).1)
      (fun t => measurableSet_gridCell k (p.1 t).1 (p.2 t).1)
    have hprod : ∏ t : Fin d, (u2 (gridCell k (p.1 t).1 (p.2 t).1)).toReal =
        (1 / ((k : ℝ) ^ 2)) ^ d := by
      have hterm : ∀ t : Fin d, (u2 (gridCell k (p.1 t).1 (p.2 t).1)).toReal = 1 / ((k : ℝ) ^ 2) := by
        intro t
        rw [u2_gridCell (p.1 t).2 (p.2 t).2, 𝓌                     (by positivity)]
      simp_rw [hterm]
      simp [𝔄                , 𝒰               , 𝒬               ]
    have hnk2 : (n' : ℝ) / ((k : ℝ) ^ 2) ≤ 4 / ((C0 : ℝ) ^ 2) := by
      have hsq : (C0 : ℝ) ^ 2 * (n' : ℝ) / 4 ≤ (k : ℝ) ^ 2 := by
        have h2 := pow_le_pow_left₀ (by positivity) hk0_lb 2
        have hsr : 𝒢         (n' : ℝ) ^ 2 = (n' : ℝ) := 𝔈            (𝒯               n')
        have hrew : ((C0 : ℝ) * 𝒢         (n' : ℝ) / 2) ^ 2 =
            (C0 : ℝ) ^ 2 * 𝒢         (n' : ℝ) ^ 2 / 4 := by ring
        rw [hrew, hsr] at h2
        exact h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (μ n').real (E p)
        ≤ (n' : ℝ) ^ (d * 3) * ((1 / ((k : ℝ) ^ 2)) ^ d) ^ 3 := by rwa [hprod] at h1
      _ = (((n' : ℝ) / ((k : ℝ) ^ 2)) ^ 3) ^ d := by
          rw [pow_mul (n' : ℝ) d 3, ← mul_pow, ← mul_pow, ← pow_mul, mul_comm d 3, pow_mul]
          congr 2; ring
      _ ≤ ((4 / ((C0 : ℝ) ^ 2)) ^ 3) ^ d :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnk2 3) d
      _ = (64 / (C0 : ℝ) ^ 6) ^ d := by congr 1; ring
  have hkd_ub : (k : ℝ) / (d : ℝ) ≤ 160 * (C0 : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc (k : ℝ) ≤ (C0 : ℝ) * 𝒢         (n' : ℝ) := hk0_ub
      _ = 160 * (C0 : ℝ) * (𝒢         (n' : ℝ) / 160) := by ring
      _ ≤ 160 * (C0 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd0_lb (by positivity)
  have hcount : (Chains.card : ℝ) ≤ (10 ^ 6 * (C0 : ℝ) ^ 2) ^ d := by
    have hch1 : ((k + d).choose d : ℝ) ≤ (960 * (C0 : ℝ)) ^ d := by
      refine le_trans (choose_le_three_mul_div_pow (k + d) d (by omega))
        (pow_le_pow_left₀ (by positivity) ?_ d)
      have hkd : ((k + d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : k + d ≤ 2 * k := by omega
        exact_mod_cast this
      calc 3 * ((k + d : ℕ) : ℝ) / (d : ℝ)
          ≤ 6 * ((k : ℝ) / (d : ℝ)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
        _ ≤ 6 * (160 * (C0 : ℝ)) := mul_le_mul_of_nonneg_left hkd_ub (by norm_num)
        _ = 960 * (C0 : ℝ) := by ring
    have hcard_nat : Chains.card ≤ (k + d).choose d * (k + d).choose d := by
      rw [𝓼                  ]
      exact 𝕆              (card_monotone_fin_le d k) (card_monotone_fin_le d k)
    calc (Chains.card : ℝ)
        ≤ ((k + d).choose d : ℝ) * ((k + d).choose d : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (960 * (C0 : ℝ)) ^ d * (960 * (C0 : ℝ)) ^ d :=
          mul_le_mul hch1 hch1 (by positivity) (by positivity)
      _ = ((960 * (C0 : ℝ)) ^ 2) ^ d := by rw [← mul_pow, sq]
      _ ≤ (10 ^ 6 * (C0 : ℝ) ^ 2) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have : (0 : ℝ) ≤ (C0 : ℝ) ^ 2 := by positivity
          nlinarith
  have hbase_half : (10 ^ 6 * (C0 : ℝ) ^ 2) * (64 / (C0 : ℝ) ^ 6) ≤ 1 / 2 := by
    rw [hC0_val]; norm_num
  calc (μ n').real {P' : Fin n' → ℝ × ℝ | Heavy n' P'}
      ≤ (μ n' (⋃ p ∈ Chains, E p)).toReal :=
        𝓎                   (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ p ∈ Chains, (μ n').real (E p) := by
        simp only [Measure.real]
        rw [← 𝓙                  (fun _ _ => measure_ne_top _ _)]
        exact 𝓎                   (𝓽.mpr                  fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ Chains, (64 / (C0 : ℝ) ^ 6) ^ d := 𝓒                 hper
    _ = (Chains.card : ℝ) * (64 / (C0 : ℝ) ^ 6) ^ d := by rw [𝓁               , nsmul_eq_mul]
    _ ≤ (10 ^ 6 * (C0 : ℝ) ^ 2) ^ d * (64 / (C0 : ℝ) ^ 6) ^ d :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((10 ^ 6 * (C0 : ℝ) ^ 2) * (64 / (C0 : ℝ) ^ 6)) ^ d := by rw [← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase_half d
    _ ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd0_ge
    _ ≤ 1 / 1000 := by norm_num

/-- An empty fine cell `B` strictly bracketed by two LIS points `u, v` with at most 7
intermediate LIS points between `u` and `v`. -/
def EmptyAndBracketed (n' : ℕ) (B : Fin (kFine n') × Fin (kFine n'))
    (P' : Fin n' → ℝ × ℝ) : Prop :=
  (∀ i : Fin n', P' i ∉ gridCell (kFine n') B.1.1 B.2.1) ∧
  ∃ I : Finset (Fin n'), IsIncrPts P' I ∧ I.card = lisPts P' ∧
    ∃ u ∈ I, ∃ v ∈ I,
      (P' u).1 < (B.1.1 : ℝ) / (kFine n' : ℝ) ∧
      (P' u).2 < (B.2.1 : ℝ) / (kFine n' : ℝ) ∧
      (((B.1.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).1 ∧
      (((B.2.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).2 ∧
      ∃ J : Finset (Fin n'), J.card ≤ 7 ∧
        ∀ w ∈ I, (P' u).1 < (P' w).1 → (P' w).1 < (P' v).1 → w ∈ J

lemma measurableSet_emptyAndBracketed (n' : ℕ) (B : Fin (kFine n') × Fin (kFine n')) :
    MeasurableSet {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} := by
  have heq : {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} =
      (⋂ i : Fin n', ((fun P' : Fin n' → ℝ × ℝ => P' i) ⁻¹' gridCell (kFine n') B.1.1 B.2.1)ᶜ) ∩
      (⋃ I : Finset (Fin n'),
        {P' | IsIncrPts P' I} ∩ {P' | lisPts P' = I.card} ∩
        (⋃ u ∈ I, ⋃ v ∈ I,
          {P' | (P' u).1 < (B.1.1 : ℝ) / (kFine n' : ℝ)} ∩
          {P' | (P' u).2 < (B.2.1 : ℝ) / (kFine n' : ℝ)} ∩
          {P' | (((B.1.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).1} ∩
          {P' | (((B.2.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).2} ∩
          (⋃ J : Finset (Fin n'), ⋃ (_ : J.card ≤ 7),
            ⋂ w ∈ I, ⋂ (_ : w ∉ J),
              {P' | (P' w).1 ≤ (P' u).1} ∪ {P' | (P' v).1 ≤ (P' w).1}))) := by
    ext P'
    simp only [𝒳                , EmptyAndBracketed, 𝓥                , 𝓮             ,
      𝓦                , 𝓍               , 𝓂             , 𝕌            , exists_prop, and_assoc]
    refine and_congr_right fun _ => exists_congr fun I => and_congr_right fun _ => ?_
    refine and_congr eq_comm ?_
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun J => and_congr_right fun _ => ?_
    constructor
    · intro h w hw hwnJ
      by_contra hnot
      push Not at hnot
      exact hwnJ (h w hw hnot.1 hnot.2)
    · intro h w hw h1 h2
      by_contra hwnJ
      rcases h w hw hwnJ with hle | hle <;> linarith
  rw [heq]
  refine (MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i) (measurableSet_gridCell _ _ _)).compl).inter ?_
  refine MeasurableSet.iUnion fun I => ?_
  refine ((measurableSet_isIncrPts I).inter
    ((measurable_lisPts n') (MeasurableSet.singleton I.card))).inter ?_
  refine MeasurableSet.biUnion (𝒲                      _) fun u _ =>
    MeasurableSet.biUnion (𝒲                      _) fun v _ => ?_
  have hux : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have huy : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' u).2) :=
    measurable_snd.comp (measurable_pi_apply u)
  have hvx : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' v).1) :=
    measurable_fst.comp (measurable_pi_apply v)
  have hvy : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' v).2) :=
    measurable_snd.comp (measurable_pi_apply v)
  refine ((((measurableSet_lt hux measurable_const).inter
    (measurableSet_lt huy measurable_const)).inter
    (measurableSet_le measurable_const hvx)).inter
    (measurableSet_le measurable_const hvy)).inter ?_
  refine MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun _ =>
    MeasurableSet.biInter (𝒲                      _) fun w _ =>
    MeasurableSet.iInter fun _ => ?_
  have hwx : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' w).1) :=
    measurable_fst.comp (measurable_pi_apply w)
  exact (measurableSet_le hwx hux).union (measurableSet_le hvx hwx)

lemma exists_lisPts_finset {n : ℕ} (P : Fin n → ℝ × ℝ) :
    ∃ I : Finset (Fin n), IsIncrPts P I ∧ I.card = lisPts P := by
  classical
  have hne : ((𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)).Nonempty :=
    ⟨∅, 𝒜.mpr                 ⟨𝒥               _, fun _ hi => (𝓬                   _ hi).elim⟩⟩
  obtain ⟨I, hI, hmax⟩ := 𝕪                        _ hne 𝒵          
  exact ⟨I, (𝒜.mp                 hI).2, hmax.symm⟩

open Classical in
/-- Deterministic two-scale grid lemma: on the good event (in-box, distinct coords, `L ≥ √n'/2`,
and avoiding `BadX`, `BadY`, `Heavy`), at least `d₀(n')` fine cells satisfy `EmptyAndBracketed`. -/
lemma card_emptyAndBracketed_ge (n' : ℕ) (hn' : 10 ^ 6 ≤ n') (P' : Fin n' → ℝ × ℝ)
    (hBox : InBox P') (hDist : AllDistinct P')
    (hL : 𝒢         (n' : ℝ) / 2 ≤ (lisPts P' : ℝ))
    (hBX : ¬BadX n' P') (hBY : ¬BadY n' P') (hH : ¬Heavy n' P') :
    d0 n' ≤ ((𝒞           : Finset (Fin (kFine n') × Fin (kFine n'))).filter
      (fun B => EmptyAndBracketed n' B P')).card := by
  obtain ⟨hsqrt, hk0_ge1, _, _, hd0_ge, _, hd0_ub, _⟩ := param_bounds n' hn'
  set k := k0 n'
  set d := d0 n'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0_ge1
  obtain ⟨I, hI_inc, hI_card⟩ := exists_lisPts_finset P'
  set L := lisPts P'
  have h32d_lt_L : 32 * d < L := by
    have h1 : (32 * d : ℝ) < (L : ℝ) := by
      have : (d : ℝ) ≤ 𝒢         (n' : ℝ) / 80 := hd0_ub
      linarith
    exact_mod_cast h1
  -- Sort `I` by increasing x-coordinate as `q : Fin L → Fin n'`.
  let X : Finset ℝ := I.image (fun i => (P' i).1)
  have hXcard : X.card = L := by
    rw [𝓅                              _ hDist.1, hI_card]
  let eX : Fin L ≃o X := X.orderIsoOfFin hXcard
  let q : Fin L → Fin n' := fun r => (𝒪.mp                (eX r).2).choose
  have hq_mem : ∀ r : Fin L, q r ∈ I := fun r => (𝒪.mp                (eX r).2).choose_spec.1
  have hq_x : ∀ r : Fin L, (P' (q r)).1 = (eX r).1 := fun r =>
    (𝒪.mp                (eX r).2).choose_spec.2
  have hq_inj : 𝒦                  q := fun r₁ r₂ h => by
    apply eX.injective
    apply Subtype.ext
    rw [← hq_x r₁, ← hq_x r₂, h]
  have hq_lt : ∀ {r₁ r₂ : Fin L}, r₁ < r₂ →
      (P' (q r₁)).1 < (P' (q r₂)).1 ∧ (P' (q r₁)).2 < (P' (q r₂)).2 := by
    intro r₁ r₂ hlt
    have hx : (P' (q r₁)).1 < (P' (q r₂)).1 := by
      rw [hq_x r₁, hq_x r₂]
      exact eX.strictMono hlt
    rcases hI_inc (q r₁) (hq_mem r₁) (q r₂) (hq_mem r₂) (hq_inj.ne hlt.ne) with
      ⟨_, hy⟩ | ⟨hx', _⟩
    · exact ⟨hx, hy⟩
    · linarith
  have hI_eq_img : I = 𝒞.image           q := by
    refine (𝕫                              ?_ ?_).symm
    · intro i hi
      rcases 𝒪.mp                hi with ⟨r, _, rfl⟩
      exact hq_mem r
    · rw [𝓅                              _ hq_inj, 𝒰               , 𝒬               , hI_card]
  -- Coarse grid indices `(ax r, ay r)` of `P' (q r)`.
  have hfloor_lt : ∀ x : ℝ, 0 < x → x < 1 → 𝓜         (x * (k : ℝ)) < k := by
    intro x hx0 hx1
    have hlt : x * (k : ℝ) < (k : ℝ) := by nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hlt
  let ax : Fin L → Fin k := fun r =>
    ⟨𝓜         ((P' (q r)).1 * (k : ℝ)), hfloor_lt _ (hBox (q r)).1.1 (hBox (q r)).1.2⟩
  let ay : Fin L → Fin k := fun r =>
    ⟨𝓜         ((P' (q r)).2 * (k : ℝ)), hfloor_lt _ (hBox (q r)).2.1 (hBox (q r)).2.2⟩
  have hax_mem : ∀ r : Fin L,
      ((ax r).1 : ℝ) / (k : ℝ) ≤ (P' (q r)).1 ∧ (P' (q r)).1 < (((ax r).1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro r
    have h1 := 𝔏            (show 0 ≤ (P' (q r)).1 * (k : ℝ) by
      exact mul_nonneg (hBox (q r)).1.1.le hk_pos.le)
    have h2 := 𝓫                    ((P' (q r)).1 * (k : ℝ))
    constructor
    · exact (div_le_iff₀ hk_pos).mpr h1
    · rw [lt_div_iff₀ hk_pos]; push_cast; linarith
  have hay_mem : ∀ r : Fin L,
      ((ay r).1 : ℝ) / (k : ℝ) ≤ (P' (q r)).2 ∧ (P' (q r)).2 < (((ay r).1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro r
    have h1 := 𝔏            (show 0 ≤ (P' (q r)).2 * (k : ℝ) by
      exact mul_nonneg (hBox (q r)).2.1.le hk_pos.le)
    have h2 := 𝓫                    ((P' (q r)).2 * (k : ℝ))
    constructor
    · exact (div_le_iff₀ hk_pos).mpr h1
    · rw [lt_div_iff₀ hk_pos]; push_cast; linarith
  have hax_mono : Monotone ax := fun r₁ r₂ hle => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact Fin.mk_le_mk.mpr (𝕊              (mul_le_mul_of_nonneg_right (hq_lt hlt).1.le hk_pos.le))
  have hay_mono : Monotone ay := fun r₁ r₂ hle => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact Fin.mk_le_mk.mpr (𝕊              (mul_le_mul_of_nonneg_right (hq_lt hlt).2.le hk_pos.le))
  -- Define `m = 4 * d` disjoint 8-step segments `j : Fin (4 * d)` from `8 * j` to `8 * (j + 1)`.
  set m := 4 * d
  let r0 : Fin m → Fin L := fun j => ⟨8 * j.1, by omega⟩
  let r1 : Fin m → Fin L := fun j => ⟨8 * (j.1 + 1), by omega⟩
  let segBadX : Fin m → Prop := fun j => (ax (r1 j)).1 ≤ (ax (r0 j)).1 + 1
  let segBadY : Fin m → Prop := fun j => (ay (r1 j)).1 ≤ (ay (r0 j)).1 + 1
  -- Claim 4a: fewer than `d` segments are X-bad.
  have hcard_badX : ((𝒞           : Finset (Fin m)).filter segBadX).card < d := by
    by_contra hge
    have hd_le : d ≤ ((𝒞           : Finset (Fin m)).filter segBadX).card := not_lt.mp hge
    let eS := ((𝒞           : Finset (Fin m)).filter segBadX).orderIsoOfFin rfl
    let s : Fin d → Fin m := fun t => (eS ⟨t.1, by omega⟩).1
    have hs_sm : StrictMono s := fun t₁ t₂ hlt => eS.strictMono (Fin.mk_lt_mk.mpr hlt)
    have hs_bad : ∀ t : Fin d, segBadX (s t) := fun t =>
      (𝒜.mp                 (eS ⟨t.1, by omega⟩).2).2
    apply hBX
    let a : Fin d → Fin k := fun t => ax (r0 (s t))
    let b : Fin d → Fin k := fun t => ay (r0 (s t))
    let b' : Fin d → Fin k := fun t => ay (r1 (s t))
    refine ⟨(a, b, b'), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t₁ t₂ hle
      exact hax_mono (Fin.mk_le_mk.mpr (𝔳                   8 (hs_sm.monotone hle)))
    · intro t
      exact hay_mono (Fin.mk_le_mk.mpr (by omega))
    · intro t₁ t₂ hlt
      have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
      exact hay_mono (Fin.mk_le_mk.mpr (by omega))
    · let f : Fin d × Fin 7 → Fin n' := fun p => q ⟨8 * (s p.1).1 + p.2.1 + 1, by omega⟩
      refine ⟨f, ?_, ?_⟩
      · intro p₁ p₂ hfeq
        have hidx : (⟨8 * (s p₁.1).1 + p₁.2.1 + 1, by omega⟩ : Fin L) =
            ⟨8 * (s p₂.1).1 + p₂.2.1 + 1, by omega⟩ := hq_inj hfeq
        have hval : 8 * (s p₁.1).1 + p₁.2.1 + 1 = 8 * (s p₂.1).1 + p₂.2.1 + 1 :=
          congrArg Fin.val hidx
        have h1 : (s p₁.1).1 = (s p₂.1).1 := by omega
        have h2 : p₁.2.1 = p₂.2.1 := by omega
        exact Prod.ext (hs_sm.injective (Fin.ext h1)) (Fin.ext h2)
      · intro t u
        have hr_lo : r0 (s t) < ⟨8 * (s t).1 + u.1 + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have hr_hi : (⟨8 * (s t).1 + u.1 + 1, by omega⟩ : Fin L) < r1 (s t) :=
          Fin.mk_lt_mk.mpr (by omega)
        have hlo := hq_lt hr_lo
        have hhi := hq_lt hr_hi
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact le_trans (hax_mem (r0 (s t))).1 hlo.1.le
        · refine lt_min ?_ (hBox _).1.2
          have h1 : (P' (q (r1 (s t)))).1 < (((ax (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) :=
            (hax_mem (r1 (s t))).2
          have h2 : (((ax (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤
              (((ax (r0 (s t))).1 + 2 : ℕ) : ℝ) / (k : ℝ) := by
            apply div_le_div_of_nonneg_right _ hk_pos.le
            have : (ax (r1 (s t))).1 + 1 ≤ (ax (r0 (s t))).1 + 2 := by
              have := hs_bad t; dsimp only [segBadX] at this; omega
            exact_mod_cast this
          exact lt_of_lt_of_le (lt_trans hhi.1 h1) h2
        · exact le_trans (hay_mem (r0 (s t))).1 hlo.2.le
        · exact lt_trans hhi.2 (hay_mem (r1 (s t))).2
  -- Claim 4b: fewer than `d` segments are Y-bad.
  have hcard_badY : ((𝒞           : Finset (Fin m)).filter segBadY).card < d := by
    by_contra hge
    have hd_le : d ≤ ((𝒞           : Finset (Fin m)).filter segBadY).card := not_lt.mp hge
    let eS := ((𝒞           : Finset (Fin m)).filter segBadY).orderIsoOfFin rfl
    let s : Fin d → Fin m := fun t => (eS ⟨t.1, by omega⟩).1
    have hs_sm : StrictMono s := fun t₁ t₂ hlt => eS.strictMono (Fin.mk_lt_mk.mpr hlt)
    have hs_bad : ∀ t : Fin d, segBadY (s t) := fun t =>
      (𝒜.mp                 (eS ⟨t.1, by omega⟩).2).2
    apply hBY
    let a : Fin d → Fin k := fun t => ay (r0 (s t))
    let b : Fin d → Fin k := fun t => ax (r0 (s t))
    let b' : Fin d → Fin k := fun t => ax (r1 (s t))
    refine ⟨(a, b, b'), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t₁ t₂ hle
      exact hay_mono (Fin.mk_le_mk.mpr (𝔳                   8 (hs_sm.monotone hle)))
    · intro t
      exact hax_mono (Fin.mk_le_mk.mpr (by omega))
    · intro t₁ t₂ hlt
      have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
      exact hax_mono (Fin.mk_le_mk.mpr (by omega))
    · let f : Fin d × Fin 7 → Fin n' := fun p => q ⟨8 * (s p.1).1 + p.2.1 + 1, by omega⟩
      refine ⟨f, ?_, ?_⟩
      · intro p₁ p₂ hfeq
        have hidx : (⟨8 * (s p₁.1).1 + p₁.2.1 + 1, by omega⟩ : Fin L) =
            ⟨8 * (s p₂.1).1 + p₂.2.1 + 1, by omega⟩ := hq_inj hfeq
        have hval : 8 * (s p₁.1).1 + p₁.2.1 + 1 = 8 * (s p₂.1).1 + p₂.2.1 + 1 :=
          congrArg Fin.val hidx
        have h1 : (s p₁.1).1 = (s p₂.1).1 := by omega
        have h2 : p₁.2.1 = p₂.2.1 := by omega
        exact Prod.ext (hs_sm.injective (Fin.ext h1)) (Fin.ext h2)
      · intro t u
        have hr_lo : r0 (s t) < ⟨8 * (s t).1 + u.1 + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have hr_hi : (⟨8 * (s t).1 + u.1 + 1, by omega⟩ : Fin L) < r1 (s t) :=
          Fin.mk_lt_mk.mpr (by omega)
        have hlo := hq_lt hr_lo
        have hhi := hq_lt hr_hi
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact le_trans (hay_mem (r0 (s t))).1 hlo.2.le
        · refine lt_min ?_ (hBox _).2.2
          have h1 : (P' (q (r1 (s t)))).2 < (((ay (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) :=
            (hay_mem (r1 (s t))).2
          have h2 : (((ay (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤
              (((ay (r0 (s t))).1 + 2 : ℕ) : ℝ) / (k : ℝ) := by
            apply div_le_div_of_nonneg_right _ hk_pos.le
            have : (ay (r1 (s t))).1 + 1 ≤ (ay (r0 (s t))).1 + 2 := by
              have := hs_bad t; dsimp only [segBadY] at this; omega
            exact_mod_cast this
          exact lt_of_lt_of_le (lt_trans hhi.2 h1) h2
        · exact le_trans (hax_mem (r0 (s t))).1 hlo.1.le
        · exact lt_trans hhi.1 (hax_mem (r1 (s t))).2
  -- At least `2 * d` segments are GOOD (`ax(r1 j) ≥ ax(r0 j) + 2` and `ay(r1 j) ≥ ay(r0 j) + 2`).
  let GoodSeg : Finset (Fin m) :=
    (𝒞           : Finset (Fin m)).filter (fun j => ¬segBadX j ∧ ¬segBadY j)
  have hGood_card : 2 * d ≤ GoodSeg.card := by
    have hcov : (𝒞           : Finset (Fin m)) ⊆
        GoodSeg ∪ ((𝒞.filter           segBadX) ∪ (𝒞.filter           segBadY)) := by
      intro j _
      by_cases hx : segBadX j
      · exact 𝓐                      _ (𝓷                     _ (𝒜.mpr                 ⟨𝒥               _, hx⟩))
      · by_cases hy : segBadY j
        · exact 𝓐                      _ (𝓐                      _ (𝒜.mpr                 ⟨𝒥               _, hy⟩))
        · exact 𝓷                     _ (𝒜.mpr                 ⟨𝒥               _, hx, hy⟩)
    have hle := 𝓉                   hcov
    have hu1 := 𝓸                    GoodSeg ((𝒞.filter           segBadX) ∪ (𝒞.filter           segBadY))
    have hu2 := 𝓸                    (𝒞.filter           segBadX) (𝒞.filter           segBadY)
    rw [𝒰               , 𝒬               ] at hle
    omega
  -- Intermediate coarse cell `(cx j, cy j) = (ax(r0 j) + 1, ay(r0 j) + 1)` for `j ∈ GoodSeg`.
  let isHeavySeg : Fin m → Prop := fun j =>
    3 ≤ ((𝒞           : Finset (Fin n')).filter
      (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1))).card
  -- Claim 4c: fewer than `d` GOOD segments have heavy intermediate coarse cells.
  have hcard_heavySeg : (GoodSeg.filter isHeavySeg).card < d := by
    by_contra hge
    have hd_le : d ≤ (GoodSeg.filter isHeavySeg).card := not_lt.mp hge
    let eS := (GoodSeg.filter isHeavySeg).orderIsoOfFin rfl
    let s : Fin d → Fin m := fun t => (eS ⟨t.1, by omega⟩).1
    have hs_sm : StrictMono s := fun t₁ t₂ hlt => eS.strictMono (Fin.mk_lt_mk.mpr hlt)
    have hs_good : ∀ t : Fin d, ¬segBadX (s t) ∧ ¬segBadY (s t) := fun t =>
      (𝒜.mp                 (𝒜.mp                 (eS ⟨t.1, by omega⟩).2).1).2
    have hs_heavy : ∀ t : Fin d, isHeavySeg (s t) := fun t =>
      (𝒜.mp                 (eS ⟨t.1, by omega⟩).2).2
    apply hH
    let a : Fin d → Fin k := fun t => ⟨(ax (r0 (s t))).1 + 1, by
      have h1 : ¬((ax (r1 (s t))).1 ≤ (ax (r0 (s t))).1 + 1) := (hs_good t).1
      have h2 := (ax (r1 (s t))).2
      omega⟩
    let b : Fin d → Fin k := fun t => ⟨(ay (r0 (s t))).1 + 1, by
      have h1 : ¬((ay (r1 (s t))).1 ≤ (ay (r0 (s t))).1 + 1) := (hs_good t).2
      have h2 := (ay (r1 (s t))).2
      omega⟩
    have ha_sm : StrictMono a := by
      intro t₁ t₂ hlt
      have h1 : (ax (r0 (s t₁))).1 + 2 ≤ (ax (r1 (s t₁))).1 := by
        have := (hs_good t₁).1; dsimp only [segBadX] at this; omega
      have h2 : (ax (r1 (s t₁))).1 ≤ (ax (r0 (s t₂))).1 := by
        have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
        exact hax_mono (Fin.mk_le_mk.mpr (by omega))
      exact Fin.mk_lt_mk.mpr (by omega)
    have hb_sm : StrictMono b := by
      intro t₁ t₂ hlt
      have h1 : (ay (r0 (s t₁))).1 + 2 ≤ (ay (r1 (s t₁))).1 := by
        have := (hs_good t₁).2; dsimp only [segBadY] at this; omega
      have h2 : (ay (r1 (s t₁))).1 ≤ (ay (r0 (s t₂))).1 := by
        have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
        exact hay_mono (Fin.mk_le_mk.mpr (by omega))
      exact Fin.mk_lt_mk.mpr (by omega)
    let pts (t : Fin d) : Finset (Fin n') :=
      (𝒞           : Finset (Fin n')).filter (fun i => P' i ∈ gridCell k (a t).1 (b t).1)
    have hpts_card : ∀ t : Fin d, 3 ≤ (pts t).card := fun t => hs_heavy t
    let f : Fin d × Fin 3 → Fin n' := fun p =>
      ((pts p.1).orderIsoOfFin rfl ⟨p.2.1, lt_of_lt_of_le p.2.2 (hpts_card p.1)⟩).1
    refine ⟨a, b, ha_sm, hb_sm, f, ?_, ?_⟩
    · intro p₁ p₂ hfeq
      have hmem1 : P' (f p₁) ∈ gridCell k (a p₁.1).1 (b p₁.1).1 :=
        (𝒜.mp                 ((pts p₁.1).orderIsoOfFin rfl _).2).2
      have hmem2 : P' (f p₂) ∈ gridCell k (a p₂.1).1 (b p₂.1).1 :=
        (𝒜.mp                 ((pts p₂.1).orderIsoOfFin rfl _).2).2
      have ht : p₁.1 = p₂.1 := by
        by_contra hne
        have hdisj := disjoint_gridCell hk0_ge1
          (show ((a p₁.1).1, (b p₁.1).1) ≠ ((a p₂.1).1, (b p₂.1).1) from
            fun h => hne (ha_sm.injective (Fin.ext (congrArg Prod.fst h))))
        rw [hfeq] at hmem1
        exact 𝓆.mp                 hdisj hmem1 hmem2
      rcases p₁ with ⟨t₁, j₁⟩
      rcases p₂ with ⟨t₂, j₂⟩
      dsimp only at ht
      subst ht
      have heq_sub : ((pts t₁).orderIsoOfFin rfl ⟨j₁.1, lt_of_lt_of_le j₁.2 (hpts_card t₁)⟩) =
          ((pts t₁).orderIsoOfFin rfl ⟨j₂.1, lt_of_lt_of_le j₂.2 (hpts_card t₁)⟩) :=
        Subtype.ext hfeq
      have heq_idx := ((pts t₁).orderIsoOfFin rfl).injective heq_sub
      have heq_val : j₁.1 = j₂.1 := congrArg (fun x : Fin (pts t₁).card => x.1) heq_idx
      exact Prod.ext rfl (Fin.ext heq_val)
    · intro t j
      exact (𝒜.mp                 ((pts t).orderIsoOfFin rfl _).2).2
  -- At least `d` GOOD segments have light (`≤ 2` points) intermediate coarse cells!
  let LightGood : Finset (Fin m) := GoodSeg.filter (fun j => ¬isHeavySeg j)
  have hLight_card : d ≤ LightGood.card := by
    have hcov : GoodSeg ⊆ (GoodSeg.filter isHeavySeg) ∪ LightGood := fun j hj => by
      by_cases hh : isHeavySeg j
      · exact 𝓷                     _ (𝒜.mpr                 ⟨hj, hh⟩)
      · exact 𝓐                      _ (𝒜.mpr                 ⟨hj, hh⟩)
    have h1 := le_trans (𝓉                   hcov) (𝓸                    _ _)
    omega
  -- Each `j ∈ LightGood` yields an `EmptyAndBracketed` fine cell `B_j` inside `(ax(r0 j)+1, ay(r0 j)+1)`.
  have hex_fine : ∀ j ∈ LightGood,
      ∃ B : Fin (kFine n') × Fin (kFine n'),
        B.1.1 / 2 = (ax (r0 j)).1 + 1 ∧ B.2.1 / 2 = (ay (r0 j)).1 + 1 ∧
        EmptyAndBracketed n' B P' := by
    intro j hj
    have hj_good := (𝒜.mp                 (𝒜.mp                 hj).1).2
    have hj_light : ((𝒞           : Finset (Fin n')).filter
        (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1))).card ≤ 2 := by
      have := (𝒜.mp                 hj).2
      dsimp only [isHeavySeg] at this
      omega
    have hax_lt : (ax (r0 j)).1 + 1 < k := by
      have h1 : ¬((ax (r1 j)).1 ≤ (ax (r0 j)).1 + 1) := hj_good.1
      have h2 := (ax (r1 j)).2
      omega
    have hay_lt : (ay (r0 j)).1 + 1 < k := by
      have h1 : ¬((ay (r1 j)).1 ≤ (ay (r0 j)).1 + 1) := hj_good.2
      have h2 := (ay (r1 j)).2
      omega
    -- Pigeonhole over the 4 fine sub-cells `(da, db) : Fin 2 × Fin 2`!
    have hex_empty : ∃ p : Fin 2 × Fin 2,
        ∀ i : Fin n', P' i ∉ gridCell (2 * k) (2 * ((ax (r0 j)).1 + 1) + p.1.1)
          (2 * ((ay (r0 j)).1 + 1) + p.2.1) := by
      by_contra hall
      push Not at hall
      let pick : Fin 2 × Fin 2 → Fin n' := fun p => (hall p).choose
      have hpick_mem : ∀ p : Fin 2 × Fin 2,
          P' (pick p) ∈ gridCell (2 * k) (2 * ((ax (r0 j)).1 + 1) + p.1.1)
            (2 * ((ay (r0 j)).1 + 1) + p.2.1) := fun p => (hall p).choose_spec
      have hpick_coarse : ∀ p : Fin 2 × Fin 2,
          pick p ∈ (𝒞           : Finset (Fin n')).filter
            (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1)) := fun p =>
        𝒜.mpr                 ⟨𝒥               _,
          fineCell_subset_coarseCell hk0_ge1 p.1.2 p.2.2 (hpick_mem p)⟩
      have hpick_inj : 𝒦                  pick := by
        intro p₁ p₂ heq
        by_contra hne
        have hpair_ne : (2 * ((ax (r0 j)).1 + 1) + p₁.1.1, 2 * ((ay (r0 j)).1 + 1) + p₁.2.1) ≠
            (2 * ((ax (r0 j)).1 + 1) + p₂.1.1, 2 * ((ay (r0 j)).1 + 1) + p₂.2.1) := by
          intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        have hdisj := disjoint_gridCell (by omega : 0 < 2 * k) hpair_ne
        have hm1 := hpick_mem p₁
        rw [heq] at hm1
        exact 𝓆.mp                 hdisj hm1 (hpick_mem p₂)
      have h4 : 4 ≤ ((𝒞           : Finset (Fin n')).filter
          (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1))).card := by
        have := 𝓋                            (s := (𝒞           : Finset (Fin 2 × Fin 2))) pick
          (fun p _ => hpick_coarse p) (fun _ _ _ _ h => hpick_inj h)
        simpa using this
      omega
    obtain ⟨⟨da, db⟩, hempty⟩ := hex_empty
    let B : Fin (kFine n') × Fin (kFine n') :=
      (⟨2 * ((ax (r0 j)).1 + 1) + da.1, by dsimp only [kFine]; omega⟩,
       ⟨2 * ((ay (r0 j)).1 + 1) + db.1, by dsimp only [kFine]; omega⟩)
    refine ⟨B, by dsimp only [B]; omega, by dsimp only [B]; omega, ?_⟩
    refine ⟨hempty, I, hI_inc, hI_card, q (r0 j), hq_mem _, q (r1 j), hq_mem _, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := (hax_mem (r0 j)).2
      have h2 : (((ax (r0 j)).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (B.1.1 : ℝ) / (kFine n' : ℝ) := by
        rw [div_le_div_iff₀ hk_pos (by dsimp only [kFine]; positivity)]
        have : 2 * ((ax (r0 j)).1 + 1) ≤ B.1.1 := by dsimp only [B]; omega
        have h3 : (2 * ((ax (r0 j)).1 + 1) : ℝ) ≤ (B.1.1 : ℝ) := by exact_mod_cast this
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; push_cast; nlinarith
      exact lt_of_lt_of_le h1 h2
    · have h1 := (hay_mem (r0 j)).2
      have h2 : (((ay (r0 j)).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (B.2.1 : ℝ) / (kFine n' : ℝ) := by
        rw [div_le_div_iff₀ hk_pos (by dsimp only [kFine]; positivity)]
        have : 2 * ((ay (r0 j)).1 + 1) ≤ B.2.1 := by dsimp only [B]; omega
        have h3 : (2 * ((ay (r0 j)).1 + 1) : ℝ) ≤ (B.2.1 : ℝ) := by exact_mod_cast this
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; push_cast; nlinarith
      exact lt_of_lt_of_le h1 h2
    · have h1 := (hax_mem (r1 j)).1
      have h2 : (((B.1.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ ((ax (r1 j)).1 : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by dsimp only [kFine]; positivity) hk_pos]
        have hgap : (ax (r0 j)).1 + 2 ≤ (ax (r1 j)).1 := by
          have := hj_good.1; dsimp only [segBadX] at this; omega
        have hle : B.1.1 + 1 ≤ 2 * (ax (r1 j)).1 := by dsimp only [B]; omega
        have h3 : ((B.1.1 + 1 : ℕ) : ℝ) ≤ 2 * ((ax (r1 j)).1 : ℝ) := by exact_mod_cast hle
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; nlinarith
      exact le_trans h2 h1
    · have h1 := (hay_mem (r1 j)).1
      have h2 : (((B.2.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ ((ay (r1 j)).1 : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by dsimp only [kFine]; positivity) hk_pos]
        have hgap : (ay (r0 j)).1 + 2 ≤ (ay (r1 j)).1 := by
          have := hj_good.2; dsimp only [segBadY] at this; omega
        have hle : B.2.1 + 1 ≤ 2 * (ay (r1 j)).1 := by dsimp only [B]; omega
        have h3 : ((B.2.1 + 1 : ℕ) : ℝ) ≤ 2 * ((ay (r1 j)).1 : ℝ) := by exact_mod_cast hle
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; nlinarith
      exact le_trans h2 h1
    · let Jmid : Finset (Fin n') :=
        𝒞.image           (fun u : Fin 7 => q ⟨8 * j.1 + u.1 + 1, by omega⟩)
      refine ⟨Jmid, ?_, ?_⟩
      · calc Jmid.card ≤ (𝒞           : Finset (Fin 7)).card := 𝓹                   
          _ = 7 := by simp
      · intro w hw hlo hhi
        rw [hI_eq_img] at hw
        rcases 𝒪.mp                hw with ⟨r, _, rfl⟩
        have hr_gt : r0 j < r := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
          · exact lt_irrefl _ hlo
          · exact lt_asymm hlo (hq_lt hlt).1
        have hr_lt : r < r1 j := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
          · exact lt_irrefl _ hhi
          · exact lt_asymm hhi (hq_lt hlt).1
        have hr_lo_val : 8 * j.1 < r.1 := hr_gt
        have hr_hi_val : r.1 < 8 * (j.1 + 1) := hr_lt
        refine 𝒪.mpr                ⟨⟨r.1 - (8 * j.1 + 1), by omega⟩, 𝒥               _, ?_⟩
        congr 1
        exact Fin.ext (by dsimp only; omega)
  -- Injection from `LightGood` into `{B | EmptyAndBracketed n' B P'}`.
  let pickB : Fin m → Fin (kFine n') × Fin (kFine n') := fun j =>
    if hj : j ∈ LightGood then (hex_fine j hj).choose else (⟨0, by dsimp only [kFine]; omega⟩, ⟨0, by dsimp only [kFine]; omega⟩)
  have hmaps : ∀ j ∈ LightGood,
      pickB j ∈ (𝒞           : Finset (Fin (kFine n') × Fin (kFine n'))).filter
        (fun B => EmptyAndBracketed n' B P') := by
    intro j hj
    simp only [pickB, dif_pos hj]
    exact 𝒜.mpr                 ⟨𝒥               _, (hex_fine j hj).choose_spec.2.2⟩
  have hinj : 𝓿         pickB LightGood := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ LightGood := hj₁
    have hj₂' : j₂ ∈ LightGood := hj₂
    dsimp only [pickB] at heq
    rw [dif_pos hj₁', dif_pos hj₂'] at heq
    have hx1 := (hex_fine j₁ hj₁).choose_spec.1
    have hx2 := (hex_fine j₂ hj₂).choose_spec.1
    have hax_eq : (ax (r0 j₁)).1 = (ax (r0 j₂)).1 := by
      have : ((hex_fine j₁ hj₁).choose).1.1 / 2 = ((hex_fine j₂ hj₂).choose).1.1 / 2 :=
        congrArg (fun B => B.1.1 / 2) heq
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hj1_good := (𝒜.mp                 (𝒜.mp                 hj₁).1).2.1
      have hgap : (ax (r0 j₁)).1 + 2 ≤ (ax (r1 j₁)).1 := by dsimp only [segBadX] at hj1_good; omega
      have hstep : (ax (r1 j₁)).1 ≤ (ax (r0 j₂)).1 :=
        hax_mono (Fin.mk_le_mk.mpr (by have : j₁.1 + 1 ≤ j₂.1 := hlt; omega))
      omega
    · have hj2_good := (𝒜.mp                 (𝒜.mp                 hj₂).1).2.1
      have hgap : (ax (r0 j₂)).1 + 2 ≤ (ax (r1 j₂)).1 := by dsimp only [segBadX] at hj2_good; omega
      have hstep : (ax (r1 j₂)).1 ≤ (ax (r0 j₁)).1 :=
        hax_mono (Fin.mk_le_mk.mpr (by have : j₂.1 + 1 ≤ j₁.1 := hlt; omega))
      omega
  exact le_trans hLight_card (𝓋                            pickB hmaps hinj)

/-- Expected number of `EmptyAndBracketed` fine cells is at least `d₀(n') / 20`. -/
lemma sum_prob_emptyAndBracketed_ge (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (d0 n' : ℝ) / 20 ≤
      ∑ B : Fin (kFine n') × Fin (kFine n'),
        (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} := by
  classical
  let W : Set (Fin n' → ℝ × ℝ) := {P' |
    InBox P' ∧ AllDistinct P' ∧
    𝒢         (n' : ℝ) / 2 ≤ (lisPts P' : ℝ) ∧ (lisPts P' : ℝ) < 3 * 𝒢         (n' : ℝ)}
  let Bad : Set (Fin n' → ℝ × ℝ) :=
    {P' | BadX n' P'} ∪ ({P' | BadY n' P'} ∪ {P' | Heavy n' P'})
  let Good : Set (Fin n' → ℝ × ℝ) := W \ Bad
  have hGood_prob : (1 / 20 : ℝ) ≤ (μ n').real Good := by
    have hW : (1 / 12 : ℝ) ≤ (μ n').real W := prob_lisPts_in_window n' (by omega)
    have hBad : (μ n').real Bad ≤ 3 / 1000 := by
      have h1 : (μ n').real Bad ≤ (μ n').real {P' | BadX n' P'} +
          (μ n').real ({P' | BadY n' P'} ∪ {P' | Heavy n' P'}) := measureReal_union_le _ _
      have h2 : (μ n').real ({P' | BadY n' P'} ∪ {P' | Heavy n' P'}) ≤
          (μ n').real {P' | BadY n' P'} + (μ n').real {P' | Heavy n' P'} := measureReal_union_le _ _
      have hx := prob_badX_le n' hn'
      have hy := prob_badY_le n' hn'
      have hh := prob_heavy_le n' hn'
      linarith
    have hW_le : (μ n').real W ≤ (μ n').real Good + (μ n').real Bad := by
      have hsub : W ⊆ Good ∪ Bad := fun P' hP' => by
        by_cases hB : P' ∈ Bad
        · exact Or.inr hB
        · exact Or.inl ⟨hP', hB⟩
      exact le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
    linarith
  let N_cnt (P' : Fin n' → ℝ × ℝ) : ℝ :=
    ∑ B : Fin (kFine n') × Fin (kFine n'),
      𝓊             {Q | EmptyAndBracketed n' B Q} (fun _ => (1 : ℝ)) P'
  have hint_ind : ∀ B : Fin (kFine n') × Fin (kFine n'),
      Integrable (𝓊             {Q : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B Q} (fun _ => (1 : ℝ)))
        (μ n') := fun B =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_emptyAndBracketed n' B)
  have hint_N : Integrable N_cnt (μ n') := integrable_finsetSum _ fun B _ => hint_ind B
  have hsum_eq : (∑ B : Fin (kFine n') × Fin (kFine n'),
      (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'}) =
      ∫ P', N_cnt P' ∂(μ n') := by
    rw [integral_finsetSum _ (fun B _ => hint_ind B)]
    refine 𝓔                rfl fun B _ => ?_
    rw [integral_indicator_const (1 : ℝ) (measurableSet_emptyAndBracketed n' B), smul_eq_mul, mul_one]
  have hGood_meas : MeasurableSet Good := by
    have hW_meas : MeasurableSet W := by
      have hm_box : MeasurableSet {P' : Fin n' → ℝ × ℝ | InBox P'} := by
        have : {P' : Fin n' → ℝ × ℝ | InBox P'} =
            𝓣.pi        (fun _ : Fin n' => Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
          ext P'; simp [InBox]
        rw [this]
        exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo.prod measurableSet_Ioo
      have hm_dist : MeasurableSet {P' : Fin n' → ℝ × ℝ | AllDistinct P'} := by
        rw [← iUnion_cell_eq_allDistinct]
        exact MeasurableSet.iUnion fun p => measurableSet_cell p.1 p.2
      have hm_lis : Measurable (fun P' : Fin n' → ℝ × ℝ => (lisPts P' : ℝ)) :=
        (continuous_of_discreteTopology (α := ℕ) : Continuous (𝔮        : ℕ → ℝ)).measurable.comp
          (measurable_lisPts n')
      have hWeq : W = {P' | InBox P'} ∩ {P' | AllDistinct P'} ∩
          {P' | 𝒢         (n' : ℝ) / 2 ≤ (lisPts P' : ℝ)} ∩
          {P' | (lisPts P' : ℝ) < 3 * 𝒢         (n' : ℝ)} := by
        ext P'; simp [W, and_assoc]
      rw [hWeq]
      exact ((hm_box.inter hm_dist).inter (measurableSet_le measurable_const hm_lis)).inter
        (measurableSet_lt hm_lis measurable_const)
    have hBad_meas : MeasurableSet Bad :=
      (measurableSet_badX n').union ((measurableSet_badY n').union (measurableSet_heavy n'))
    exact hW_meas.diff hBad_meas
  have hpt : ∀ P' : Fin n' → ℝ × ℝ,
      𝓊             Good (fun _ => (d0 n' : ℝ)) P' ≤ N_cnt P' := by
    intro P'
    by_cases hG : P' ∈ Good
    · rw [𝓪                    hG]
      rcases hG with ⟨⟨hBox, hDist, hL, _⟩, hnotBad⟩
      have hBX : ¬BadX n' P' := fun h => hnotBad (Or.inl h)
      have hBY : ¬BadY n' P' := fun h => hnotBad (Or.inr (Or.inl h))
      have hH : ¬Heavy n' P' := fun h => hnotBad (Or.inr (Or.inr h))
      have hcard := card_emptyAndBracketed_ge n' hn' P' hBox hDist hL hBX hBY hH
      have hN_eq : N_cnt P' =
          (((𝒞           : Finset (Fin (kFine n') × Fin (kFine n'))).filter
            (fun B => EmptyAndBracketed n' B P')).card : ℝ) := by
        dsimp only [N_cnt]
        have : ∀ B : Fin (kFine n') × Fin (kFine n'),
            𝓊             {Q | EmptyAndBracketed n' B Q} (fun _ => (1 : ℝ)) P' =
              if EmptyAndBracketed n' B P' then 1 else 0 := fun B => by
          by_cases h : EmptyAndBracketed n' B P'
          · rw [𝓪                    (show P' ∈ {Q | EmptyAndBracketed n' B Q} from h), if_pos h]
          · rw [𝓠                       (show P' ∉ {Q | EmptyAndBracketed n' B Q} from h), if_neg h]
        simp_rw [this]
        rw [𝔊               ]
      rw [hN_eq]
      exact_mod_cast hcard
    · rw [𝓠                       hG]
      exact 𝕟                 fun B _ => Set.indicator_nonneg (fun _ _ => zero_le_one) P'
  have hint_lhs : Integrable (𝓊             Good (fun _ => (d0 n' : ℝ))) (μ n') :=
    (integrable_const _).indicator hGood_meas
  rw [hsum_eq]
  calc (d0 n' : ℝ) / 20
      = (d0 n' : ℝ) * (1 / 20) := by ring
    _ ≤ (d0 n' : ℝ) * (μ n').real Good :=
        mul_le_mul_of_nonneg_left hGood_prob (𝒯               _)
    _ = ∫ P', 𝓊             Good (fun _ => (d0 n' : ℝ)) P' ∂(μ n') := by
        rw [integral_indicator_const _ hGood_meas, smul_eq_mul, mul_comm]
    _ ≤ ∫ P', N_cnt P' ∂(μ n') := integral_mono hint_lhs hint_N hpt

/-! ## Section 5: Super-Highway Diamond (`s = 34`), `2^K ≤ numLISPts`, and `t = 1` Coupling -/

def subBL (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico x0 (x0 + h / 3) ×ˢ Set.Ico y0 (y0 + h / 3)

def subMidTL (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico (x0 + h / 3) (x0 + h / 2) ×ˢ Set.Ico (y0 + h / 2) (y0 + 2 * h / 3)

def subMidBR (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico (x0 + h / 2) (x0 + 2 * h / 3) ×ˢ Set.Ico (y0 + h / 3) (y0 + h / 2)

def subTR (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico (x0 + 2 * h / 3) (x0 + h) ×ˢ Set.Ico (y0 + 2 * h / 3) (y0 + h)

/-- The 34 disjoint rectangular slots of a super-highway diamond inside fine cell `B`:
`0..15` form a 16-point diagonal chain in `subBL`, `16` and `17` form a 2-point antichain in
`subMidTL`/`subMidBR`, and `18..33` form a 16-point diagonal chain in `subTR`. -/
def shBox (k : ℕ) (B : Fin k × Fin k) (j : Fin 34) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  if j.1 < 16 then
    Set.Ico (x0 + (j.1 : ℝ) * h / 48) (x0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48) ×ˢ
    Set.Ico (y0 + (j.1 : ℝ) * h / 48) (y0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48)
  else if j.1 = 16 then
    subMidTL k B
  else if j.1 = 17 then
    subMidBR k B
  else
    let r : ℕ := j.1 - 18
    Set.Ico (x0 + 2 * h / 3 + (r : ℝ) * h / 48) (x0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48) ×ˢ
    Set.Ico (y0 + 2 * h / 3 + (r : ℝ) * h / 48) (y0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48)

def SuperHighwayTuple (k : ℕ) (B : Fin k × Fin k) : Set (Fin 34 → ℝ × ℝ) :=
  𝓣.pi        (shBox k B)

lemma measurableSet_subBL (k : ℕ) (B : Fin k × Fin k) : MeasurableSet (subBL k B) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_subTR (k : ℕ) (B : Fin k × Fin k) : MeasurableSet (subTR k B) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_shBox (k : ℕ) (B : Fin k × Fin k) (j : Fin 34) : MeasurableSet (shBox k B j) := by
  unfold shBox subMidTL subMidBR
  split_ifs <;> exact measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_superHighwayTuple (k : ℕ) (B : Fin k × Fin k) :
    MeasurableSet (SuperHighwayTuple k B) :=
  MeasurableSet.univ_pi fun j => measurableSet_shBox k B j

lemma gridCell_eq_Ico_add {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) :
    gridCell k B.1.1 B.2.1 =
      Set.Ico ((B.1.1 : ℝ) / (k : ℝ)) ((B.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ)) ×ˢ
      Set.Ico ((B.2.1 : ℝ) / (k : ℝ)) ((B.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hx : (((B.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (B.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
    push_cast; field_simp [hk_ne]
  have hy : (((B.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (B.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
    push_cast; field_simp [hk_ne]
  rw [gridCell, hx, hy]

lemma shBox_subset_subBL {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) {j : Fin 34} (hj : j.1 < 16) :
    shBox k B j ⊆ subBL k B := by
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (𝔐.mpr            hk)
  intro z hz
  simp only [shBox, if_pos hj, 𝒱           , 𝒷          ] at hz
  have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show j.1 + 1 ≤ 16 by omega)
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := 𝒯               _
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma shBox_subset_subTR {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) {j : Fin 34} (hj : 18 ≤ j.1) :
    shBox k B j ⊆ subTR k B := by
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (𝔐.mpr            hk)
  intro z hz
  have h1 : ¬(j.1 < 16) := by omega
  have h2 : ¬(j.1 = 16) := by omega
  have h3 : ¬(j.1 = 17) := by omega
  simp only [shBox, if_neg h1, if_neg h2, if_neg h3, 𝒱           , 𝒷          ] at hz
  have hr1 : (((j.1 - 18 + 1 : ℕ) : ℝ)) ≤ 16 := by exact_mod_cast (show j.1 - 18 + 1 ≤ 16 by omega)
  have hr0 : (0 : ℝ) ≤ ((j.1 - 18 : ℕ) : ℝ) := 𝒯               _
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma shBox_subset_gridCell {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) (j : Fin 34) :
    shBox k B j ⊆ gridCell k B.1.1 B.2.1 := by
  rw [gridCell_eq_Ico_add hk B]
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (𝔐.mpr            hk)
  intro z hz
  by_cases h1 : j.1 < 16
  · have h := shBox_subset_subBL hk B h1 hz
    simp only [subBL, 𝒱           , 𝒷          ] at h
    exact ⟨⟨h.1.1, by linarith⟩, ⟨h.2.1, by linarith⟩⟩
  · by_cases h2 : j.1 = 16
    · simp only [shBox, if_neg h1, if_pos h2, subMidTL, 𝒱           , 𝒷          ] at hz
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · by_cases h3 : j.1 = 17
      · simp only [shBox, if_neg h1, if_neg h2, if_pos h3, subMidBR, 𝒱           , 𝒷          ] at hz
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · have h := shBox_subset_subTR hk B (by omega) hz
        simp only [subTR, 𝒱           , 𝒷          ] at h
        exact ⟨⟨by linarith, h.1.2⟩, ⟨by linarith, h.2.2⟩⟩

lemma shBox_lt_of_lt {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) {j₁ j₂ : Fin 34}
    (hlt : j₁ < j₂) (hnot : ¬(j₁.1 = 16 ∧ j₂.1 = 17)) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ shBox k B j₁) (hz₂ : z₂ ∈ shBox k B j₂) :
    z₁.1 < z₂.1 ∧ z₁.2 < z₂.2 := by
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (𝔐.mpr            hk)
  have hlt_v : j₁.1 < j₂.1 := hlt
  by_cases h1 : j₁.1 < 16
  · by_cases h2 : j₂.1 < 16
    · simp only [shBox, if_pos h1, 𝒱           , 𝒷          ] at hz₁
      simp only [shBox, if_pos h2, 𝒱           , 𝒷          ] at hz₂
      have hle : ((j₁.1 + 1 : ℕ) : ℝ) ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt_v
      exact ⟨by nlinarith, by nlinarith⟩
    · have hbl := shBox_subset_subBL hk B h1 hz₁
      simp only [subBL, 𝒱           , 𝒷          ] at hbl
      by_cases h2a : j₂.1 = 16
      · simp only [shBox, if_neg h2, if_pos h2a, subMidTL, 𝒱           , 𝒷          ] at hz₂
        exact ⟨by linarith, by linarith⟩
      · by_cases h2b : j₂.1 = 17
        · simp only [shBox, if_neg h2, if_neg h2a, if_pos h2b, subMidBR, 𝒱           , 𝒷          ] at hz₂
          exact ⟨by linarith, by linarith⟩
        · have htr := shBox_subset_subTR hk B (by omega) hz₂
          simp only [subTR, 𝒱           , 𝒷          ] at htr
          exact ⟨by linarith, by linarith⟩
  · by_cases h1a : j₁.1 = 16
    · have h2ge : 18 ≤ j₂.1 := by omega
      simp only [shBox, if_neg h1, if_pos h1a, subMidTL, 𝒱           , 𝒷          ] at hz₁
      have htr := shBox_subset_subTR hk B h2ge hz₂
      simp only [subTR, 𝒱           , 𝒷          ] at htr
      exact ⟨by linarith, by linarith⟩
    · by_cases h1b : j₁.1 = 17
      · have h2ge : 18 ≤ j₂.1 := by omega
        simp only [shBox, if_neg h1, if_neg h1a, if_pos h1b, subMidBR, 𝒱           , 𝒷          ] at hz₁
        have htr := shBox_subset_subTR hk B h2ge hz₂
        simp only [subTR, 𝒱           , 𝒷          ] at htr
        exact ⟨by linarith, by linarith⟩
      · have h1ge : 18 ≤ j₁.1 := by omega
        have h2ge : 18 ≤ j₂.1 := by omega
        have h2a : ¬(j₂.1 < 16) := by omega
        have h2b : ¬(j₂.1 = 16) := by omega
        have h2c : ¬(j₂.1 = 17) := by omega
        simp only [shBox, if_neg h1, if_neg h1a, if_neg h1b, 𝒱           , 𝒷          ] at hz₁
        simp only [shBox, if_neg h2a, if_neg h2b, if_neg h2c, 𝒱           , 𝒷          ] at hz₂
        have hle : (((j₁.1 - 18 + 1 : ℕ) : ℝ)) ≤ ((j₂.1 - 18 : ℕ) : ℝ) := by
          exact_mod_cast (show j₁.1 - 18 + 1 ≤ j₂.1 - 18 by omega)
        exact ⟨by nlinarith, by nlinarith⟩

lemma shBox_16_17_incomp {k : ℕ} (_hk : 0 < k) (B : Fin k × Fin k) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ shBox k B ⟨16, by omega⟩) (hz₂ : z₂ ∈ shBox k B ⟨17, by omega⟩) :
    z₁.1 < z₂.1 ∧ z₂.2 < z₁.2 := by
  simp only [shBox, show ¬(16 < 16) by omega, ↓reduceIte, show ¬(17 < 16) by omega,
    show ¬(17 = 16) by omega, subMidTL, subMidBR, 𝒱           , 𝒷          ] at hz₁ hz₂
  exact ⟨by linarith, by linarith⟩

lemma u2_shBox_ge {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) (j : Fin 34) :
    (1 / (48 * (k : ℝ))) ^ 2 ≤ (u2 (shBox k B j)).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  set y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  set h : ℝ := 1 / (k : ℝ)
  have hh_pos : 0 < h := by positivity
  have hx0_nn : 0 ≤ x0 := by positivity
  have hy0_nn : 0 ≤ y0 := by positivity
  have hx1_le : x0 + h ≤ 1 := by
    have : ((B.1.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast B.1.2
    have heq : x0 + h = ((B.1.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [x0, h]; push_cast; field_simp [hk_pos.ne']
    rw [heq]; exact (div_le_one hk_pos).mpr this
  have hy1_le : y0 + h ≤ 1 := by
    have : ((B.2.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast B.2.2
    have heq : y0 + h = ((B.2.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [y0, h]; push_cast; field_simp [hk_pos.ne']
    rw [heq]; exact (div_le_one hk_pos).mpr this
  have h48 : h / 48 = 1 / (48 * (k : ℝ)) := by dsimp only [h]; ring
  by_cases h1 : j.1 < 16
  · have hdef : shBox k B j =
        Set.Ico (x0 + (j.1 : ℝ) * h / 48) (x0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48) ×ˢ
        Set.Ico (y0 + (j.1 : ℝ) * h / 48) (y0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48) := by
      simp [shBox, if_pos h1, x0, y0, h]
    rw [hdef]
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := 𝒯               _
    have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show j.1 + 1 ≤ 16 by omega)
    have hdiff : ((j.1 + 1 : ℕ) : ℝ) - (j.1 : ℝ) = 1 := by push_cast; ring
    rw [u2_Ico_prod_Ico (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
        (by nlinarith) (by push_cast; nlinarith) (by nlinarith),
      𝓌                     (by push_cast; nlinarith)]
    apply le_of_eq
    rw [← h48]
    push_cast; ring
  · by_cases h2 : j.1 = 16
    · have hdef : shBox k B j =
          Set.Ico (x0 + h / 3) (x0 + h / 2) ×ˢ Set.Ico (y0 + h / 2) (y0 + 2 * h / 3) := by
        simp [shBox, if_neg h1, if_pos h2, subMidTL, x0, y0, h]
      rw [hdef, u2_Ico_prod_Ico (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith),
        𝓌                     (by nlinarith)]
      rw [← h48]; nlinarith
    · by_cases h3 : j.1 = 17
      · have hdef : shBox k B j =
            Set.Ico (x0 + h / 2) (x0 + 2 * h / 3) ×ˢ Set.Ico (y0 + h / 3) (y0 + h / 2) := by
          simp [shBox, if_neg h1, if_neg h2, if_pos h3, subMidBR, x0, y0, h]
        rw [hdef, u2_Ico_prod_Ico (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith),
          𝓌                     (by nlinarith)]
        rw [← h48]; nlinarith
      · set r : ℕ := j.1 - 18
        have hdef : shBox k B j =
            Set.Ico (x0 + 2 * h / 3 + (r : ℝ) * h / 48) (x0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48) ×ˢ
            Set.Ico (y0 + 2 * h / 3 + (r : ℝ) * h / 48) (y0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48) := by
          simp [shBox, if_neg h1, if_neg h2, if_neg h3, x0, y0, h, r]
        rw [hdef]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := 𝒯               _
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show j.1 - 18 + 1 ≤ 16 by omega)
        rw [u2_Ico_prod_Ico (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
            (by nlinarith) (by push_cast; nlinarith) (by nlinarith),
          𝓌                     (by push_cast; nlinarith)]
        apply le_of_eq
        rw [← h48]
        push_cast; ring

lemma μ34_superHighwayTuple_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n)
    (B : Fin (kFine (n - 34)) × Fin (kFine (n - 34))) :
    (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) ^ 34 ≤
      (μ 34).real (SuperHighwayTuple (kFine (n - 34)) B) := by
  obtain ⟨_, hk0_ge1, _, hk0_ub, _, _, _, _⟩ := param_bounds (n - 34) (by omega)
  have hk_pos : 0 < kFine (n - 34) := by dsimp only [kFine]; omega
  have hk_ub : (kFine (n - 34) : ℝ) ≤ 2 * (C0 : ℝ) * 𝒢         (n : ℝ) := by
    have h1 : 𝒢         ((n - 34 : ℕ) : ℝ) ≤ 𝒢         (n : ℝ) :=
      𝓱                 (by exact_mod_cast (Nat.sub_le n 34))
    have h2 : (kFine (n - 34) : ℝ) = 2 * (k0 (n - 34) : ℝ) := by dsimp only [kFine]; push_cast; ring
    have hC0 : (0 : ℝ) ≤ (C0 : ℝ) := 𝒯               _
    rw [h2]
    nlinarith
  have hsingle : 1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ)) ≤ (1 / (48 * (kFine (n - 34) : ℝ))) ^ 2 := by
    have hden : 48 * (kFine (n - 34) : ℝ) ≤ 96 * (C0 : ℝ) * 𝒢         (n : ℝ) := by linarith
    have h48_pos : (0 : ℝ) < 48 * (kFine (n - 34) : ℝ) := by
      have : (0 : ℝ) < (kFine (n - 34) : ℝ) := by exact_mod_cast hk_pos
      positivity
    have hsq : (48 * (kFine (n - 34) : ℝ)) ^ 2 ≤ (96 * (C0 : ℝ)) ^ 2 * (n : ℝ) := by
      have h1 := pow_le_pow_left₀ h48_pos.le hden 2
      have hsr : 𝒢         (n : ℝ) ^ 2 = (n : ℝ) := 𝔈            (𝒯               n)
      have hrew : (96 * (C0 : ℝ) * 𝒢         (n : ℝ)) ^ 2 =
          (96 * (C0 : ℝ)) ^ 2 * 𝒢         (n : ℝ) ^ 2 := by ring
      rwa [hrew, hsr] at h1
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hsq
  rw [Measure.real, SuperHighwayTuple, μ, Measure.pi_pi, 𝔨                  ]
  calc (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) ^ 34
      = ∏ _j : Fin 34, (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) := by
        simp [𝔄                , 𝒰               , 𝒬               ]
    _ ≤ ∏ j : Fin 34, (u2 (shBox (kFine (n - 34)) B j)).toReal :=
        𝕣                   (fun _ _ => by positivity) fun j _ =>
          le_trans hsingle (u2_shBox_ge hk_pos B j)

/-- Fine cell `B` contains exactly 34 points of `P` arranged as a super-highway diamond. -/
def HasSuperHighway {n : ℕ} (k : ℕ) (B : Fin k × Fin k) (P : Fin n → ℝ × ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = 34 ∧
    (∀ i : Fin n, P i ∈ gridCell k B.1.1 B.2.1 ↔ i ∈ S) ∧
    ∃ e : Fin 34 ≃ S, (fun j => P (e j).1) ∈ SuperHighwayTuple k B

/-- Fine cell `B` is counted for `P` if it contains a super-highway diamond AND every LIS of `P`
intersects both `subBL k B` and `subTR k B`. -/
def CountedCell {n : ℕ} (k : ℕ) (B : Fin k × Fin k) (P : Fin n → ℝ × ℝ) : Prop :=
  HasSuperHighway k B P ∧
    ∀ J : Finset (Fin n), IsIncrPts P J → J.card = lisPts P →
      (∃ i ∈ J, P i ∈ subBL k B) ∧ (∃ i ∈ J, P i ∈ subTR k B)

lemma measurableSet_countedCell {n : ℕ} (k : ℕ) (B : Fin k × Fin k) :
    MeasurableSet {P : Fin n → ℝ × ℝ | CountedCell k B P} := by
  have hSH : MeasurableSet {P : Fin n → ℝ × ℝ | HasSuperHighway k B P} := by
    have heq : {P : Fin n → ℝ × ℝ | HasSuperHighway k B P} =
        ⋃ S : Finset (Fin n), ⋃ (_ : S.card = 34),
          (⋂ i : Fin n,
            if i ∈ S then (fun P : Fin n → ℝ × ℝ => P i) ⁻¹' gridCell k B.1.1 B.2.1
            else ((fun P : Fin n → ℝ × ℝ => P i) ⁻¹' gridCell k B.1.1 B.2.1)ᶜ) ∩
          (⋃ e : Fin 34 ≃ S,
            ⋂ j : Fin 34, (fun P : Fin n → ℝ × ℝ => P (e j).1) ⁻¹' shBox k B j) := by
      ext P
      simp only [𝒳                , HasSuperHighway, SuperHighwayTuple, 𝓂             ,
        𝓥                , 𝓮             , 𝔵         , 𝒾           , true_implies, exists_prop]
      refine exists_congr fun S => and_congr_right fun _ => and_congr ?_ (by simp)
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [heq]
    refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => ?_
    refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iUnion fun e =>
      MeasurableSet.iInter fun j => (measurable_pi_apply (e j).1) (measurableSet_shBox k B j))
    split_ifs
    · exact (measurable_pi_apply i) (measurableSet_gridCell _ _ _)
    · exact ((measurable_pi_apply i) (measurableSet_gridCell _ _ _)).compl
  have hHit : MeasurableSet {P : Fin n → ℝ × ℝ |
      ∀ J : Finset (Fin n), IsIncrPts P J → J.card = lisPts P →
        (∃ i ∈ J, P i ∈ subBL k B) ∧ (∃ i ∈ J, P i ∈ subTR k B)} := by
    have heq : {P : Fin n → ℝ × ℝ |
        ∀ J : Finset (Fin n), IsIncrPts P J → J.card = lisPts P →
          (∃ i ∈ J, P i ∈ subBL k B) ∧ (∃ i ∈ J, P i ∈ subTR k B)} =
        ⋂ J : Finset (Fin n),
          ({P : Fin n → ℝ × ℝ | IsIncrPts P J}ᶜ ∪ {P | lisPts P = J.card}ᶜ ∪
            ((⋃ i ∈ J, (fun P : Fin n → ℝ × ℝ => P i) ⁻¹' subBL k B) ∩
             (⋃ i ∈ J, (fun P : Fin n → ℝ × ℝ => P i) ⁻¹' subTR k B))) := by
      ext P
      simp only [𝒳                , 𝓮             , 𝕌            , 𝓦                ,
        𝓥                , 𝓂             , 𝓍               , exists_prop]
      refine forall_congr' fun J => ?_
      constructor
      · intro h
        by_cases h1 : IsIncrPts P J
        · by_cases h2 : lisPts P = J.card
          · exact Or.inr (h h1 h2.symm)
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
      · rintro ((h1 | h2) | h3) hinc hcard
        · exact (h1 hinc).elim
        · exact (h2 hcard.symm).elim
        · exact h3
    rw [heq]
    refine MeasurableSet.iInter fun J => ?_
    refine ((measurableSet_isIncrPts J).compl.union
      (((measurable_lisPts n) (MeasurableSet.singleton J.card)).compl)).union ?_
    exact (MeasurableSet.biUnion (𝒲                      _) fun i _ =>
      (measurable_pi_apply i) (measurableSet_subBL k B)).inter
      (MeasurableSet.biUnion (𝒲                      _) fun i _ =>
        (measurable_pi_apply i) (measurableSet_subTR k B))
  exact hSH.inter hHit

open Classical in
/-- Number of counted super-highway fine cells in `P`. -/
noncomputable def K_cnt (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  ((𝒞           : Finset (Fin (kFine (n - 34)) × Fin (kFine (n - 34)))).filter
    (fun B => CountedCell (kFine (n - 34)) B P)).card

/-- Deterministic exponential multiplicity lower bound: `2 ^ K_cnt n P ≤ numLISPts P`. -/
lemma two_pow_K_cnt_le_numLISPts (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n) (P : Fin n → ℝ × ℝ) :
    2 ^ K_cnt n P ≤ numLISPts P := by
  classical
  obtain ⟨_, hk0_ge1, _, _, _, _, _, _⟩ := param_bounds (n - 34) (by omega)
  set k := kFine (n - 34)
  have hk_pos : 0 < k := by dsimp only [k, kFine]; omega
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let counted : Finset (Fin k × Fin k) :=
    (𝒞           : Finset (Fin k × Fin k)).filter (fun B => CountedCell k B P)
  have hK_eq : K_cnt n P = counted.card := by
    dsimp only [K_cnt, counted]
  rw [hK_eq]
  -- Fix one longest increasing subsequence `J₀` of `P`.
  obtain ⟨J₀, hJ0_inc, hJ0_card⟩ := exists_lisPts_finset P
  -- For each `B ∈ counted`, extract the active middle point `c_in B ∈ J₀` and its partner `c_out B ∉ J₀`.
  have hcell_data : ∀ B ∈ counted,
      ∃ (c_in c_out : Fin n),
        c_in ∈ J₀ ∧ c_out ∉ J₀ ∧
        P c_in ∈ gridCell k B.1.1 B.2.1 ∧ P c_out ∈ gridCell k B.1.1 B.2.1 ∧
        (∀ w ∈ J₀, w ≠ c_in →
          ((P w).1 < (P c_out).1 ∧ (P w).2 < (P c_out).2) ∨
          ((P c_out).1 < (P w).1 ∧ (P c_out).2 < (P w).2)) := by
    intro B hB
    rcases (𝒜.mp                 hB).2 with ⟨⟨S, hScard, hSiff, e, he⟩, hHit⟩
    have hHit0 := hHit J₀ hJ0_inc hJ0_card
    obtain ⟨u, huJ, huBL⟩ := hHit0.1
    obtain ⟨v, hvJ, hvTR⟩ := hHit0.2
    let a : Fin n := (e ⟨16, by omega⟩).1
    let b : Fin n := (e ⟨17, by omega⟩).1
    have ha_sh : P a ∈ shBox k B ⟨16, by omega⟩ := he ⟨16, by omega⟩ (𝒾            _)
    have hb_sh : P b ∈ shBox k B ⟨17, by omega⟩ := he ⟨17, by omega⟩ (𝒾            _)
    have ha_cell : P a ∈ gridCell k B.1.1 B.2.1 := shBox_subset_gridCell hk_pos B _ ha_sh
    have hb_cell : P b ∈ gridCell k B.1.1 B.2.1 := shBox_subset_gridCell hk_pos B _ hb_sh
    have hcomp : ∀ w ∈ J₀, w ≠ a → w ≠ b →
        (((P w).1 < (P a).1 ∧ (P w).2 < (P a).2) ∧ ((P w).1 < (P b).1 ∧ (P w).2 < (P b).2)) ∨
        (((P a).1 < (P w).1 ∧ (P a).2 < (P w).2) ∧ ((P b).1 < (P w).1 ∧ (P b).2 < (P w).2)) := by
      intro w hwJ hwa hwb
      have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have ha_mid : P a ∈ subMidTL k B := by
        simpa [shBox, show ¬(16 < 16) by omega] using ha_sh
      have hb_mid : P b ∈ subMidBR k B := by
        simpa [shBox, show ¬(17 < 16) by omega, show ¬(17 = 16) by omega] using hb_sh
      simp only [subBL, 𝒱           , 𝒷          ] at huBL
      simp only [subTR, 𝒱           , 𝒷          ] at hvTR
      simp only [subMidTL, 𝒱           , 𝒷          ] at ha_mid
      simp only [subMidBR, 𝒱           , 𝒷          ] at hb_mid
      by_cases hwu : w = u
      · subst hwu; left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · by_cases hwv : w = v
        · subst hwv; right; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rcases hJ0_inc w hwJ u huJ hwu with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
          · left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          · rcases hJ0_inc w hwJ v hvJ hwv with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
            · -- `P u < P w < P v`, so `P w ∈ gridCell k B.1.1 B.2.1`, hence `w ∈ S`!
              have hw_cell : P w ∈ gridCell k B.1.1 B.2.1 := by
                rw [gridCell_eq_Ico_add hk_pos B]
                exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
              have hwS : w ∈ S := (hSiff w).mp hw_cell
              let j : Fin 34 := e.symm ⟨w, hwS⟩
              have hjw : (e j).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS⟩)
              have hw_sh : P w ∈ shBox k B j := by
                have htmp := he j (𝒾            _)
                dsimp only at htmp
                rwa [hjw] at htmp
              have hj16 : j.1 ≠ 16 := fun h => hwa (by
                rw [← hjw]; dsimp only [a]; congr 1; congr 1; exact Fin.ext h)
              have hj17 : j.1 ≠ 17 := fun h => hwb (by
                rw [← hjw]; dsimp only [b]; congr 1; congr 1; exact Fin.ext h)
              by_cases hj_lo : j.1 < 16
              · left
                exact ⟨shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) hw_sh ha_sh,
                  shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) hw_sh hb_sh⟩
              · right
                exact ⟨shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) ha_sh hw_sh,
                  shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) hb_sh hw_sh⟩
            · right; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hnot_both : ¬(a ∈ J₀ ∧ b ∈ J₀) := by
      rintro ⟨haJ, hbJ⟩
      have hab_incomp := shBox_16_17_incomp hk_pos B ha_sh hb_sh
      have hab_ne : a ≠ b := fun h => by rw [h] at hab_incomp; linarith
      rcases hJ0_inc a haJ b hbJ hab_ne with ⟨_, hy⟩ | ⟨hx, _⟩ <;> linarith
    have hex_one : a ∈ J₀ ∨ b ∈ J₀ := by
      by_contra hnone
      push Not at hnone
      have hins_inc : IsIncrPts P (insert a J₀) := by
        intro x hx y hy hxy
        rcases 𝓀.mp                 hx with rfl | hxJ
        · rcases 𝓀.mp                 hy with rfl | hyJ
          · exact (hxy rfl).elim
          · have hyb : y ≠ b := fun h => hnone.2 (h ▸ hyJ)
            rcases hcomp y hyJ hxy.symm hyb with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
        · rcases 𝓀.mp                 hy with rfl | hyJ
          · have hxb : x ≠ b := fun h => hnone.2 (h ▸ hxJ)
            rcases hcomp x hxJ hxy hxb with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
          · exact hJ0_inc x hxJ y hyJ hxy
      have hcard_le : (insert a J₀).card ≤ lisPts P :=
        𝒿             (f := 𝒵          ) (𝒜.mpr                 ⟨𝒥               _, hins_inc⟩)
      rw [𝓨                            hnone.1, hJ0_card] at hcard_le
      omega
    by_cases haJ : a ∈ J₀
    · have hbJ : b ∉ J₀ := fun h => hnot_both ⟨haJ, h⟩
      refine ⟨a, b, haJ, hbJ, ha_cell, hb_cell, fun w hwJ hwa => ?_⟩
      have hwb : w ≠ b := fun h => hbJ (h ▸ hwJ)
      rcases hcomp w hwJ hwa hwb with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · have hbJ : b ∈ J₀ := hex_one.resolve_left haJ
      refine ⟨b, a, hbJ, haJ, hb_cell, ha_cell, fun w hwJ hwb => ?_⟩
      have hwa : w ≠ a := fun h => haJ (h ▸ hwJ)
      rcases hcomp w hwJ hwa hwb with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
  -- Define `c_in B` and `c_out B` via choice on `counted`.
  let dummy : Fin n := ⟨0, by omega⟩
  let c_in : Fin k × Fin k → Fin n := fun B =>
    if hB : B ∈ counted then (hcell_data B hB).choose else dummy
  let c_out : Fin k × Fin k → Fin n := fun B =>
    if hB : B ∈ counted then (hcell_data B hB).choose_spec.choose else dummy
  have hc_in_J0 : ∀ B ∈ counted, c_in B ∈ J₀ := fun B hB => by
    simp only [c_in, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.1
  have hc_out_notJ0 : ∀ B ∈ counted, c_out B ∉ J₀ := fun B hB => by
    simp only [c_out, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.2.1
  have hc_in_cell : ∀ B ∈ counted, P (c_in B) ∈ gridCell k B.1.1 B.2.1 := fun B hB => by
    simp only [c_in, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.2.2.1
  have hc_out_cell : ∀ B ∈ counted, P (c_out B) ∈ gridCell k B.1.1 B.2.1 := fun B hB => by
    simp only [c_out, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.2.2.2.1
  have hc_out_comp : ∀ B ∈ counted, ∀ w ∈ J₀, w ≠ c_in B →
      ((P w).1 < (P (c_out B)).1 ∧ (P w).2 < (P (c_out B)).2) ∨
      ((P (c_out B)).1 < (P w).1 ∧ (P (c_out B)).2 < (P w).2) := fun B hB => by
    simp only [c_in, c_out, dif_pos hB]
    exact (hcell_data B hB).choose_spec.choose_spec.2.2.2.2
  have hc_in_inj : 𝓿         c_in counted := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hpair_ne : (B₁.1.1, B₁.2.1) ≠ (B₂.1.1, B₂.2.1) := fun h =>
      hne (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    have hdisj := disjoint_gridCell hk_pos hpair_ne
    have h1 := hc_in_cell B₁ hB₁
    rw [heq] at h1
    exact 𝓆.mp                 hdisj h1 (hc_in_cell B₂ hB₂)
  have hc_out_inj : 𝓿         c_out counted := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hpair_ne : (B₁.1.1, B₁.2.1) ≠ (B₂.1.1, B₂.2.1) := fun h =>
      hne (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    have hdisj := disjoint_gridCell hk_pos hpair_ne
    have h1 := hc_out_cell B₁ hB₁
    rw [heq] at h1
    exact 𝓆.mp                 hdisj h1 (hc_out_cell B₂ hB₂)
  -- Distinct counted cells are strictly ordered in BOTH grid coordinates!
  have hcell_strict : ∀ B₁ ∈ counted, ∀ B₂ ∈ counted, B₁ ≠ B₂ →
      (B₁.1.1 < B₂.1.1 ∧ B₁.2.1 < B₂.2.1) ∨ (B₂.1.1 < B₁.1.1 ∧ B₂.2.1 < B₁.2.1) := by
    intro B₁ hB₁ B₂ hB₂ hne
    have hcin_ne : c_in B₁ ≠ c_in B₂ := fun h => hne (hc_in_inj hB₁ hB₂ h)
    have haux : ∀ A₁ ∈ counted, ∀ A₂ ∈ counted, A₁ ≠ A₂ →
        (P (c_in A₁)).1 < (P (c_in A₂)).1 → (P (c_in A₁)).2 < (P (c_in A₂)).2 →
        A₁.1.1 < A₂.1.1 ∧ A₁.2.1 < A₂.2.1 := by
      intro A₁ hA₁ A₂ hA₂ hAne hltX hltY
      have hc1 := hc_in_cell A₁ hA₁
      have hc2 := hc_in_cell A₂ hA₂
      have hx_le : A₁.1.1 ≤ A₂.1.1 := by
        have h1 : (A₁.1.1 : ℝ) / (k : ℝ) < (((A₂.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          lt_of_le_of_lt hc1.1.1 (lt_trans hltX hc2.1.2)
        have h2 : (A₁.1.1 : ℝ) < ((A₂.1.1 + 1 : ℕ) : ℝ) := (div_lt_div_iff_of_pos_right hk_pos_r).mp h1
        have h3 : A₁.1.1 < A₂.1.1 + 1 := by exact_mod_cast h2
        omega
      have hy_le : A₁.2.1 ≤ A₂.2.1 := by
        have h1 : (A₁.2.1 : ℝ) / (k : ℝ) < (((A₂.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          lt_of_le_of_lt hc1.2.1 (lt_trans hltY hc2.2.2)
        have h2 : (A₁.2.1 : ℝ) < ((A₂.2.1 + 1 : ℕ) : ℝ) := (div_lt_div_iff_of_pos_right hk_pos_r).mp h1
        have h3 : A₁.2.1 < A₂.2.1 + 1 := by exact_mod_cast h2
        omega
      obtain ⟨_, hvTR⟩ := ((𝒜.mp                 hA₁).2.2 J₀ hJ0_inc hJ0_card)
      obtain ⟨v₁, hv1J, hv1TR⟩ := hvTR
      obtain ⟨huBL, _⟩ := ((𝒜.mp                 hA₂).2.2 J₀ hJ0_inc hJ0_card)
      obtain ⟨u₂, hu2J, hu2BL⟩ := huBL
      simp only [subTR, 𝒱           , 𝒷          ] at hv1TR
      simp only [subBL, 𝒱           , 𝒷          ] at hu2BL
      have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have hx_lt : A₁.1.1 < A₂.1.1 := by
        rcases eq_or_lt_of_le hx_le with hx_eq | hx_lt
        · exfalso
          have hy_lt : A₁.2.1 < A₂.2.1 := by
            rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
            · exact (hAne (Prod.ext (Fin.ext hx_eq) (Fin.ext hy_eq))).elim
            · exact hy_lt
          have hx_rev : (P u₂).1 < (P v₁).1 := by
            have : (A₂.1.1 : ℝ) / (k : ℝ) = (A₁.1.1 : ℝ) / (k : ℝ) := by rw [hx_eq]
            linarith
          have hy_rev : (P v₁).2 < (P u₂).2 := by
            have hstep : (A₁.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ (A₂.2.1 : ℝ) / (k : ℝ) := by
              have h1 : ((A₁.2.1 + 1 : ℕ) : ℝ) ≤ (A₂.2.1 : ℝ) := by exact_mod_cast hy_lt
              have h2 := div_le_div_of_nonneg_right h1 hk_pos_r.le
              have h3 : (((A₁.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (A₁.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
                push_cast; field_simp [hk_pos_r.ne']
              linarith
            linarith
          have huv_ne : u₂ ≠ v₁ := fun h => by rw [h] at hx_rev; linarith
          rcases hJ0_inc u₂ hu2J v₁ hv1J huv_ne with ⟨_, hy⟩ | ⟨hx, _⟩ <;> linarith
        · exact hx_lt
      have hy_lt : A₁.2.1 < A₂.2.1 := by
        rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
        · exfalso
          have hy_rev : (P u₂).2 < (P v₁).2 := by
            have : (A₂.2.1 : ℝ) / (k : ℝ) = (A₁.2.1 : ℝ) / (k : ℝ) := by rw [hy_eq]
            linarith
          have hx_rev : (P v₁).1 < (P u₂).1 := by
            have hstep : (A₁.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ (A₂.1.1 : ℝ) / (k : ℝ) := by
              have h1 : ((A₁.1.1 + 1 : ℕ) : ℝ) ≤ (A₂.1.1 : ℝ) := by exact_mod_cast hx_lt
              have h2 := div_le_div_of_nonneg_right h1 hk_pos_r.le
              have h3 : (((A₁.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (A₁.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
                push_cast; field_simp [hk_pos_r.ne']
              linarith
            linarith
          have huv_ne : u₂ ≠ v₁ := fun h => by rw [h] at hx_rev; linarith
          rcases hJ0_inc u₂ hu2J v₁ hv1J huv_ne with ⟨hx, _⟩ | ⟨_, hy⟩ <;> linarith
        · exact hy_lt
      exact ⟨hx_lt, hy_lt⟩
    rcases hJ0_inc (c_in B₁) (hc_in_J0 B₁ hB₁) (c_in B₂) (hc_in_J0 B₂ hB₂) hcin_ne with
      ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (haux B₁ hB₁ B₂ hB₂ hne hx hy)
    · exact Or.inr (haux B₂ hB₂ B₁ hB₁ hne.symm hx hy)
  -- Map each subset `T ⊆ counted` to `swapSet T := (J₀ \ T.image c_in) ∪ T.image c_out`.
  let swapSet : Finset (Fin k × Fin k) → Finset (Fin n) := fun T =>
    (J₀ \ T.image c_in) ∪ T.image c_out
  let LIS_set : Finset (Finset (Fin n)) :=
    ((𝒞           : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter (fun s => s.card = lisPts P)
  have hmaps : ∀ T ∈ counted.powerset, swapSet T ∈ LIS_set := by
    intro T hT
    have hTsub : T ⊆ counted := 𝓻.mp                   hT
    have hcard : (swapSet T).card = lisPts P := by
      have hdisj : Disjoint (J₀ \ T.image c_in) (T.image c_out) := by
        rw [𝔧                   ]
        intro x hx1 hx2
        rcases 𝒪.mp                hx2 with ⟨B, hBT, rfl⟩
        exact hc_out_notJ0 B (hTsub hBT) (𝒴.mp                hx1).1
      have hsub_in : T.image c_in ⊆ J₀ := fun x hx => by
        rcases 𝒪.mp                hx with ⟨B, hBT, rfl⟩
        exact hc_in_J0 B (hTsub hBT)
      have hc1 : (T.image c_in).card = T.card :=
        𝔙                          (hc_in_inj.mono hTsub)
      have hc2 : (T.image c_out).card = T.card :=
        𝔙                          (hc_out_inj.mono hTsub)
      rw [𝔒                             hdisj, 𝕬                           hsub_in, hc1, hc2]
      have hTle : T.card ≤ J₀.card := by
        rw [← hc1]; exact 𝓉                   hsub_in
      omega
    have hinc : IsIncrPts P (swapSet T) := by
      intro x hx y hy hxy
      rcases 𝓧.mp                hx with hx1 | hx2 <;>
      rcases 𝓧.mp                hy with hy1 | hy2
      · exact hJ0_inc x (𝒴.mp                hx1).1 y (𝒴.mp                hy1).1 hxy
      · rcases 𝒪.mp                hy2 with ⟨B, hBT, rfl⟩
        have hxJ : x ∈ J₀ := (𝒴.mp                hx1).1
        have hxne : x ≠ c_in B := fun h =>
          (𝒴.mp                hx1).2 (h ▸ 𝒸                       c_in hBT)
        exact hc_out_comp B (hTsub hBT) x hxJ hxne
      · rcases 𝒪.mp                hx2 with ⟨B, hBT, rfl⟩
        have hyJ : y ∈ J₀ := (𝒴.mp                hy1).1
        have hyne : y ≠ c_in B := fun h =>
          (𝒴.mp                hy1).2 (h ▸ 𝒸                       c_in hBT)
        exact (hc_out_comp B (hTsub hBT) y hyJ hyne).symm
      · rcases 𝒪.mp                hx2 with ⟨B₁, hB1T, rfl⟩
        rcases 𝒪.mp                hy2 with ⟨B₂, hB2T, rfl⟩
        have hBne : B₁ ≠ B₂ := fun h => hxy (congrArg c_out h)
        have hcell1 := hc_out_cell B₁ (hTsub hB1T)
        have hcell2 := hc_out_cell B₂ (hTsub hB2T)
        rcases hcell_strict B₁ (hTsub hB1T) B₂ (hTsub hB2T) hBne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hx_le : (((B₁.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₂.1.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hk_pos_r.le
          have hy_le : (((B₁.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₂.2.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h2) hk_pos_r.le
          exact ⟨lt_of_lt_of_le hcell1.1.2 (le_trans hx_le hcell2.1.1),
            lt_of_lt_of_le hcell1.2.2 (le_trans hy_le hcell2.2.1)⟩
        · right
          have hx_le : (((B₂.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₁.1.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hk_pos_r.le
          have hy_le : (((B₂.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₁.2.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h2) hk_pos_r.le
          exact ⟨lt_of_lt_of_le hcell2.1.2 (le_trans hx_le hcell1.1.1),
            lt_of_lt_of_le hcell2.2.2 (le_trans hy_le hcell1.2.1)⟩
    exact 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒥               _, hinc⟩, hcard⟩
  have hinj : 𝓿         swapSet counted.powerset := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hsub1 : T₁ ⊆ counted := 𝓻.mp                   hT₁
    have hsub2 : T₂ ⊆ counted := 𝓻.mp                   hT₂
    have hmem_iff : ∀ T ⊆ counted, ∀ B ∈ counted, c_out B ∈ swapSet T ↔ B ∈ T := by
      intro T hT B hB
      constructor
      · intro h
        rcases 𝓧.mp                h with h1 | h2
        · exact (hc_out_notJ0 B hB (𝒴.mp                h1).1).elim
        · rcases 𝒪.mp                h2 with ⟨B', hB'T, hce⟩
          have : B' = B := hc_out_inj (hT hB'T) hB hce
          rwa [← this]
      · intro hBT
        exact 𝓐                      _ (𝒸                       c_out hBT)
    ext B
    constructor
    · intro hB1
      have hBc := hsub1 hB1
      have h1 : c_out B ∈ swapSet T₁ := (hmem_iff T₁ hsub1 B hBc).mpr hB1
      rw [heq] at h1
      exact (hmem_iff T₂ hsub2 B hBc).mp h1
    · intro hB2
      have hBc := hsub2 hB2
      have h1 : c_out B ∈ swapSet T₂ := (hmem_iff T₂ hsub2 B hBc).mpr hB2
      rw [← heq] at h1
      exact (hmem_iff T₁ hsub1 B hBc).mp h1
  have hle := 𝓋                            swapSet hmaps hinj
  simpa [𝕭                   , numLISPts, LIS_set] using hle

/-- Explicit positive constant for the `t = 1` super-highway coupling. -/
noncomputable def p0 : ℝ :=
  1 / ((𝒩             34 : ℝ) * (2 * (96 * (C0 : ℝ)) ^ 2) ^ 34)

lemma p0_pos : 0 < p0 := by
  unfold p0 C0; positivity

lemma choose_34_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n) :
    ((n : ℝ) / 2) ^ 34 / (𝒩             34 : ℝ) ≤ (n.choose 34 : ℝ) := by
  have hdesc : ∀ r : ℕ, r ≤ 34 → ((n : ℝ) / 2) ^ r ≤ (n.descFactorial r : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [pow_succ, Nat.descFactorial_succ, 𝔑           ]
      have hstep : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
        have h1 : n ≤ 2 * (n - m) := by omega
        have h2 : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hprev := ih (by omega)
      nlinarith [show (0 : ℝ) ≤ ((n : ℝ) / 2) ^ m by positivity]
  have hfac_pos : (0 : ℝ) < (𝒩             34 : ℝ) := by exact_mod_cast 𝒽                 34
  rw [div_le_iff₀ hfac_pos]
  have heq : (n.choose 34 : ℝ) * (𝒩             34 : ℝ) = (n.descFactorial 34 : ℝ) := by
    have := 𝓓                                         n 34
    have hcast : ((n.descFactorial 34 : ℕ) : ℝ) = ((𝒩             34 * n.choose 34 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    linarith
  rw [heq]
  exact hdesc 34 (le_refl 34)

/-- `t = 1` coupling lemma: planting a 34-point super-highway diamond into any `EmptyAndBracketed`
fine cell `B` produces a `CountedCell` with probability at least `p0` times the base probability. -/
lemma prob_countedCell_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n)
    (B : Fin (kFine (n - 34)) × Fin (kFine (n - 34))) :
    p0 * (μ (n - 34)).real {P' : Fin (n - 34) → ℝ × ℝ | EmptyAndBracketed (n - 34) B P'} ≤
      (μ n).real {P : Fin n → ℝ × ℝ | CountedCell (kFine (n - 34)) B P} := by
  classical
  let n' := n - 34
  let k := kFine n'
  obtain ⟨_, hk0_ge1, _, _, _, _, _, _⟩ := param_bounds n' (by omega)
  have hk_pos : 0 < k := by dsimp only [k, kFine]; omega
  let Sub34 : Finset (Finset (Fin n)) := (𝒞           : Finset (Fin n)).powersetCard 34
  -- For each 34-element subset `S`, build a canonical equivalence `eS : Fin 34 ⊕ Fin n' ≃ Fin n`.
  have hex_equiv : ∀ S ∈ Sub34, ∃ e : Fin 34 ⊕ Fin n' ≃ Fin n,
      (∀ i : Fin 34, e (Sum.inl i) ∈ S) ∧ (∀ j : Fin n', e (Sum.inr j) ∉ S) := by
    intro S hS
    have hScard : S.card = 34 := (𝓇.mp                       hS).2
    have hSccard : Sᶜ.card = n' := by
      rw [𝔅                , 𝒬               , hScard]
    have hcardS : 𝓩            {x : Fin n // x ∈ S} = 34 := by rw [𝓲               , hScard]
    have hcardSc : 𝓩            {x : Fin n // x ∈ Sᶜ} = n' := by rw [𝓲               , hSccard]
    let e1 : Fin 34 ≃ {x : Fin n // x ∈ S} :=
      (𝓗                        hcardS).symm
    let e2 : Fin n' ≃ {x : Fin n // x ∉ S} :=
      (𝓗                        hcardSc).symm.trans
        (Equiv.subtypeEquivRight fun _ => 𝓳               )
    let e : Fin 34 ⊕ Fin n' ≃ Fin n :=
      (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun x : Fin n => x ∈ S))
    refine ⟨e, fun i => ?_, fun j => ?_⟩
    · exact (e1 i).2
    · exact (e2 j).2
  let eS : ∀ S ∈ Sub34, Fin 34 ⊕ Fin n' ≃ Fin n := fun S hS => (hex_equiv S hS).choose
  have heS_in : ∀ S (hS : S ∈ Sub34) (i : Fin 34), eS S hS (Sum.inl i) ∈ S :=
    fun S hS => (hex_equiv S hS).choose_spec.1
  have heS_out : ∀ S (hS : S ∈ Sub34) (j : Fin n'), eS S hS (Sum.inr j) ∉ S :=
    fun S hS => (hex_equiv S hS).choose_spec.2
  let E (S : Finset (Fin n)) : Set (Fin n → ℝ × ℝ) :=
    if hS : S ∈ Sub34 then
      (fun P : Fin n → ℝ × ℝ =>
        (fun i : Fin 34 => P (eS S hS (Sum.inl i)),
         fun j : Fin n' => P (eS S hS (Sum.inr j)))) ⁻¹'
        (SuperHighwayTuple k B ×ˢ {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'})
    else ∅
  have hE_meas : ∀ S ∈ Sub34, MeasurableSet (E S) := by
    intro S hS
    simp only [E, dif_pos hS]
    exact (measurePreserving_split (eS S hS)).measurable
      ((measurableSet_superHighwayTuple k B).prod (measurableSet_emptyAndBracketed n' B))
  have hE_prob : ∀ S ∈ Sub34,
      (μ n).real (E S) =
        (μ 34).real (SuperHighwayTuple k B) *
        (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} := by
    intro S hS
    simp only [E, dif_pos hS, Measure.real]
    have hmp := measurePreserving_split (eS S hS)
    have hprod_meas := (measurableSet_superHighwayTuple k B).prod (measurableSet_emptyAndBracketed n' B)
    rw [hmp.measure_preimage hprod_meas.nullMeasurableSet, Measure.prod_prod, 𝕚                 ]
  have hE_exact_S : ∀ S ∈ Sub34, ∀ P ∈ E S,
      ∀ x : Fin n, P x ∈ gridCell k B.1.1 B.2.1 ↔ x ∈ S := by
    intro S hS P hP x
    simp only [E, dif_pos hS, 𝓍               , 𝒱           , 𝒳                ] at hP
    rcases hP with ⟨hQ, hP'⟩
    have hx_eq : eS S hS ((eS S hS).symm x) = x := (eS S hS).apply_symm_apply x
    cases hsum : (eS S hS).symm x with
    | inl i =>
      have hx : x = eS S hS (Sum.inl i) := by rw [← hx_eq, hsum]
      rw [hx]
      have hmem_cell : P (eS S hS (Sum.inl i)) ∈ gridCell k B.1.1 B.2.1 :=
        shBox_subset_gridCell hk_pos B i (hQ i (𝒾            _))
      exact ⟨fun _ => heS_in S hS i, fun _ => hmem_cell⟩
    | inr j =>
      have hx : x = eS S hS (Sum.inr j) := by rw [← hx_eq, hsum]
      rw [hx]
      have hnot_cell : P (eS S hS (Sum.inr j)) ∉ gridCell k B.1.1 B.2.1 := hP'.1 j
      exact ⟨fun h => (hnot_cell h).elim, fun h => (heS_out S hS j h).elim⟩
  have hE_disj : Set.PairwiseDisjoint (Sub34 : Set (Finset (Fin n))) E := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [𝓶             , 𝓆                ]
    intro P hP1 hP2
    apply hne
    ext x
    rw [← hE_exact_S S₁ hS₁ P hP1 x, hE_exact_S S₂ hS₂ P hP2 x]
  have hE_sub : ∀ S ∈ Sub34, E S ⊆ {P : Fin n → ℝ × ℝ | CountedCell k B P} := by
    intro S hS P hP
    have hSiff := hE_exact_S S hS P hP
    have hScard : S.card = 34 := (𝓇.mp                       hS).2
    simp only [E, dif_pos hS, 𝓍               , 𝒱           , 𝒳                ] at hP
    rcases hP with ⟨hQ, hP'⟩
    let Q : Fin 34 → ℝ × ℝ := fun i => P (eS S hS (Sum.inl i))
    let P' : Fin n' → ℝ × ℝ := fun j => P (eS S hS (Sum.inr j))
    -- 1. `HasSuperHighway k B P`.
    have hHas : HasSuperHighway k B P := by
      let f_in : Fin 34 → S := fun i => ⟨eS S hS (Sum.inl i), heS_in S hS i⟩
      have hf_inj : 𝒦                  f_in := fun i₁ i₂ h => by
        have h1 : eS S hS (Sum.inl i₁) = eS S hS (Sum.inl i₂) := congrArg Subtype.val h
        have h2 := (eS S hS).injective h1
        exact Sum.inl.inj h2
      have hf_bij : 𝔥                  f_in := by
        refine ⟨hf_inj, ?_⟩
        have hcard_eq : 𝓩            (Fin 34) = 𝓩            S := by simp [hScard]
        exact (𝕘                                        f_in).mpr ⟨hf_inj, hcard_eq⟩ |>.2
      refine ⟨S, hScard, hSiff, Equiv.ofBijective f_in hf_bij, fun j _ => hQ j (𝒾            _)⟩
    -- 2. Lower bound `lisPts P' + 26 ≤ lisPts P` by splicing 33 super-highway points into `I`.
    rcases hP' with ⟨_, I, hI_inc, hI_card, u, huI, v, hvI, hux, huy, hvx, hvy, Jmid, hJmid_card, hJmid⟩
    have hlis_lb : lisPts P' + 26 ≤ lisPts P := by
      let embIn : Fin 34 ↪ Fin n :=
        ⟨fun i => eS S hS (Sum.inl i), fun _ _ h => Sum.inl.inj ((eS S hS).injective h)⟩
      let embOut : Fin n' ↪ Fin n :=
        ⟨fun j => eS S hS (Sum.inr j), fun _ _ h => Sum.inr.inj ((eS S hS).injective h)⟩
      let Iout : Finset (Fin n) := (I \ Jmid).map embOut
      let Ish : Finset (Fin n) := (𝒞.erase           (⟨17, by omega⟩ : Fin 34)).map embIn
      have hdisj_io : Disjoint Iout Ish := by
        rw [𝔧                   ]
        intro x hx1 hx2
        rcases 𝒻.mp              hx1 with ⟨j, _, rfl⟩
        rcases 𝒻.mp              hx2 with ⟨i, _, hi⟩
        have := (eS S hS).injective hi
        cases this
      have hinc_union : IsIncrPts P (Iout ∪ Ish) := by
        intro x hx y hy hxy
        rcases 𝓧.mp                hx with hx1 | hx2 <;>
        rcases 𝓧.mp                hy with hy1 | hy2
        · rcases 𝒻.mp              hx1 with ⟨w₁, hw1, rfl⟩
          rcases 𝒻.mp              hy1 with ⟨w₂, hw2, rfl⟩
          have hwne : w₁ ≠ w₂ := fun h => hxy (congrArg embOut h)
          exact hI_inc w₁ (𝒴.mp                hw1).1 w₂ (𝒴.mp                hw2).1 hwne
        · rcases 𝒻.mp              hx1 with ⟨w, hw, rfl⟩
          rcases 𝒻.mp              hy2 with ⟨i, _, rfl⟩
          have hwI : w ∈ I := (𝒴.mp                hw).1
          have hwnJ : w ∉ Jmid := (𝒴.mp                hw).2
          have hi_cell : P (embIn i) ∈ gridCell k B.1.1 B.2.1 :=
            shBox_subset_gridCell hk_pos B i (hQ i (𝒾            _))
          by_cases hwu_le : (P' w).1 ≤ (P' u).1
          · left
            have hwy : (P' w).2 ≤ (P' u).2 := by
              by_cases hwu : w = u
              · rw [hwu]
              · rcases hI_inc w hwI u huI hwu with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_le_of_lt hwu_le (lt_of_lt_of_le hux hi_cell.1.1),
              lt_of_le_of_lt hwy (lt_of_lt_of_le huy hi_cell.2.1)⟩
          · have hvw_le : (P' v).1 ≤ (P' w).1 := by
              by_contra hnot
              exact hwnJ (hJmid w hwI (not_le.mp hwu_le) (not_le.mp hnot))
            right
            have hwy : (P' v).2 ≤ (P' w).2 := by
              by_cases hwv : w = v
              · rw [hwv]
              · rcases hI_inc v hvI w hwI (Ne.symm hwv) with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_lt_of_le hi_cell.1.2 (le_trans hvx hvw_le),
              lt_of_lt_of_le hi_cell.2.2 (le_trans hvy hwy)⟩
        · rcases 𝒻.mp              hx2 with ⟨i, _, rfl⟩
          rcases 𝒻.mp              hy1 with ⟨w, hw, rfl⟩
          have hwI : w ∈ I := (𝒴.mp                hw).1
          have hwnJ : w ∉ Jmid := (𝒴.mp                hw).2
          have hi_cell : P (embIn i) ∈ gridCell k B.1.1 B.2.1 :=
            shBox_subset_gridCell hk_pos B i (hQ i (𝒾            _))
          by_cases hwu_le : (P' w).1 ≤ (P' u).1
          · right
            have hwy : (P' w).2 ≤ (P' u).2 := by
              by_cases hwu : w = u
              · rw [hwu]
              · rcases hI_inc w hwI u huI hwu with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_le_of_lt hwu_le (lt_of_lt_of_le hux hi_cell.1.1),
              lt_of_le_of_lt hwy (lt_of_lt_of_le huy hi_cell.2.1)⟩
          · have hvw_le : (P' v).1 ≤ (P' w).1 := by
              by_contra hnot
              exact hwnJ (hJmid w hwI (not_le.mp hwu_le) (not_le.mp hnot))
            left
            have hwy : (P' v).2 ≤ (P' w).2 := by
              by_cases hwv : w = v
              · rw [hwv]
              · rcases hI_inc v hvI w hwI (Ne.symm hwv) with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_lt_of_le hi_cell.1.2 (le_trans hvx hvw_le),
              lt_of_lt_of_le hi_cell.2.2 (le_trans hvy hwy)⟩
        · rcases 𝒻.mp              hx2 with ⟨i₁, hi1, rfl⟩
          rcases 𝒻.mp              hy2 with ⟨i₂, hi2, rfl⟩
          have hi1_ne17 : i₁.1 ≠ 17 := fun h => (𝔴.mp                hi1).1 (Fin.ext h)
          have hi2_ne17 : i₂.1 ≠ 17 := fun h => (𝔴.mp                hi2).1 (Fin.ext h)
          have hine : i₁ ≠ i₂ := fun h => hxy (congrArg embIn h)
          rcases lt_or_gt_of_ne hine with hlt | hlt
          · exact Or.inl (shBox_lt_of_lt hk_pos B hlt (fun h => hi2_ne17 h.2)
              (hQ i₁ (𝒾            _)) (hQ i₂ (𝒾            _)))
          · exact Or.inr (shBox_lt_of_lt hk_pos B hlt (fun h => hi1_ne17 h.2)
              (hQ i₂ (𝒾            _)) (hQ i₁ (𝒾            _)))
      have hcard_le : (Iout ∪ Ish).card ≤ lisPts P :=
        𝒿             (f := 𝒵          ) (𝒜.mpr                 ⟨𝒥               _, hinc_union⟩)
      have hIsh_card : Ish.card = 33 := by
        rw [𝓘              , 𝕮                        (𝒥               _), 𝒰               , 𝒬               ]
      have hIout_card : Iout.card = (I \ Jmid).card := 𝓘               _
      have hsdiff_lb : I.card ≤ (I \ Jmid).card + Jmid.card := by
        have h1 := 𝔇                                I Jmid
        have h2 : (I ∩ Jmid).card ≤ Jmid.card := 𝓉                   𝕨                        
        omega
      rw [𝔒                             hdisj_io, hIsh_card, hIout_card] at hcard_le
      change I.card = lisPts P' at hI_card
      omega
    -- 3. Every LIS `J` of `P` hits BOTH `subBL k B` and `subTR k B`.
    refine ⟨hHas, fun J hJ_inc hJ_card => ?_⟩
    have hJout_le : (J \ S).card ≤ lisPts P' := by
      let J' : Finset (Fin n') := (𝒞           : Finset (Fin n')).filter (fun j => eS S hS (Sum.inr j) ∈ J \ S)
      have hJ'_inc : IsIncrPts P' J' := fun j₁ hj1 j₂ hj2 hjne =>
        hJ_inc (eS S hS (Sum.inr j₁)) (𝒴.mp                (𝒜.mp                 hj1).2).1
          (eS S hS (Sum.inr j₂)) (𝒴.mp                (𝒜.mp                 hj2).2).1
          (fun h => hjne (Sum.inr.inj ((eS S hS).injective h)))
      have hJ'_card_ge : (J \ S).card ≤ J'.card := by
        have hsub_map : J \ S ⊆ J'.image (fun j => eS S hS (Sum.inr j)) := by
          intro x hx
          have hxnotS : x ∉ S := (𝒴.mp                hx).2
          cases hsum : (eS S hS).symm x with
          | inl i =>
            have hx_eq : x = eS S hS (Sum.inl i) := by rw [← (eS S hS).apply_symm_apply x, hsum]
            exact (hxnotS (hx_eq ▸ heS_in S hS i)).elim
          | inr j =>
            have hx_eq : x = eS S hS (Sum.inr j) := by rw [← (eS S hS).apply_symm_apply x, hsum]
            refine 𝒪.mpr                ⟨j, 𝒜.mpr                 ⟨𝒥               _, ?_⟩, hx_eq.symm⟩
            rwa [← hx_eq]
        exact le_trans (𝓉                   hsub_map) 𝓹                   
      have hJ'_le : J'.card ≤ lisPts P' :=
        𝒿             (f := 𝒵          ) (𝒜.mpr                 ⟨𝒥               _, hJ'_inc⟩)
      exact le_trans hJ'_card_ge hJ'_le
    have hnot1617 : ¬(eS S hS (Sum.inl ⟨16, by omega⟩) ∈ J ∧ eS S hS (Sum.inl ⟨17, by omega⟩) ∈ J) := by
      rintro ⟨h16, h17⟩
      have hinc := shBox_16_17_incomp hk_pos B (hQ ⟨16, by omega⟩ (𝒾            _))
        (hQ ⟨17, by omega⟩ (𝒾            _))
      have hne : eS S hS (Sum.inl ⟨16, by omega⟩) ≠ eS S hS (Sum.inl ⟨17, by omega⟩) := by
        intro h
        have hval := congrArg Fin.val (Sum.inl.inj ((eS S hS).injective h))
        simp at hval
      rcases hJ_inc _ h16 _ h17 hne with ⟨_, hy⟩ | ⟨hx, _⟩ <;> linarith
    have hsplit_J : J.card = (J \ S).card + (J ∩ S).card := (𝔇                                J S).symm
    have hJin_sub : ∀ (A : Finset (Fin 34)),
        (∀ i : Fin 34, eS S hS (Sum.inl i) ∈ J ∩ S → i ∈ A) → (J ∩ S).card ≤ A.card := by
      intro A hA
      have hcov : J ∩ S ⊆ A.image (fun i => eS S hS (Sum.inl i)) := by
        intro x hx
        have hxS : x ∈ S := (𝔎.mp                hx).2
        cases hsum : (eS S hS).symm x with
        | inl i =>
          have hx_eq : x = eS S hS (Sum.inl i) := by rw [← (eS S hS).apply_symm_apply x, hsum]
          exact 𝒪.mpr                ⟨i, hA i (hx_eq ▸ hx), hx_eq.symm⟩
        | inr j =>
          have hx_eq : x = eS S hS (Sum.inr j) := by rw [← (eS S hS).apply_symm_apply x, hsum]
          exact (heS_out S hS j (hx_eq ▸ hxS)).elim
      exact le_trans (𝓉                   hcov) 𝓹                   
    constructor
    · by_contra hnoBL
      push Not at hnoBL
      let A : Finset (Fin 34) :=
        if eS S hS (Sum.inl ⟨16, by omega⟩) ∈ J then
          (𝒞           : Finset (Fin 34)).filter (fun i => 16 ≤ i.1 ∧ i.1 ≠ 17)
        else
          (𝒞           : Finset (Fin 34)).filter (fun i => 17 ≤ i.1)
      have hA_card : A.card ≤ 17 := by
        dsimp only [A]
        split_ifs <;> decide
      have hJin_le : (J ∩ S).card ≤ 17 := le_trans (hJin_sub A fun i hi => by
        have hiJ : eS S hS (Sum.inl i) ∈ J := (𝔎.mp                hi).1
        have hi_ge16 : 16 ≤ i.1 := by
          by_contra hlt
          exact hnoBL _ hiJ (shBox_subset_subBL hk_pos B (not_le.mp hlt) (hQ i (𝒾            _)))
        dsimp only [A]
        split_ifs with h16
        · refine 𝒜.mpr                 ⟨𝒥               _, hi_ge16, fun h17 => ?_⟩
          have hi17 : i = ⟨17, by omega⟩ := Fin.ext h17
          exact hnot1617 ⟨h16, hi17 ▸ hiJ⟩
        · refine 𝒜.mpr                 ⟨𝒥               _, ?_⟩
          have hi_ne16 : i.1 ≠ 16 := fun h => h16 ((Fin.ext h : i = ⟨16, by omega⟩) ▸ hiJ)
          omega) hA_card
      omega
    · by_contra hnoTR
      push Not at hnoTR
      let A : Finset (Fin 34) :=
        if eS S hS (Sum.inl ⟨16, by omega⟩) ∈ J then
          (𝒞           : Finset (Fin 34)).filter (fun i => i.1 ≤ 16)
        else
          (𝒞           : Finset (Fin 34)).filter (fun i => i.1 < 18 ∧ i.1 ≠ 16)
      have hA_card : A.card ≤ 17 := by
        dsimp only [A]
        split_ifs <;> decide
      have hJin_le : (J ∩ S).card ≤ 17 := le_trans (hJin_sub A fun i hi => by
        have hiJ : eS S hS (Sum.inl i) ∈ J := (𝔎.mp                hi).1
        have hi_lt18 : i.1 < 18 := by
          by_contra hge
          exact hnoTR _ hiJ (shBox_subset_subTR hk_pos B (not_lt.mp hge) (hQ i (𝒾            _)))
        dsimp only [A]
        split_ifs with h16
        · refine 𝒜.mpr                 ⟨𝒥               _, ?_⟩
          have hi_ne17 : i.1 ≠ 17 := fun h => hnot1617 ⟨h16, (Fin.ext h : i = ⟨17, by omega⟩) ▸ hiJ⟩
          omega
        · refine 𝒜.mpr                 ⟨𝒥               _, hi_lt18, fun h => ?_⟩
          exact h16 ((Fin.ext h : i = ⟨16, by omega⟩) ▸ hiJ)) hA_card
      omega
  -- Sum over all `S ∈ Sub34` using disjointness and `choose_34_ge`.
  have hunion_sub : (⋃ S ∈ Sub34, E S) ⊆ {P : Fin n → ℝ × ℝ | CountedCell k B P} :=
    Set.iUnion₂_subset hE_sub
  have hsum_eq : (μ n).real (⋃ S ∈ Sub34, E S) = ∑ S ∈ Sub34, (μ n).real (E S) := by
    rw [Measure.real, measure_biUnion_finset hE_disj hE_meas,
      𝓙                  (fun _ _ => measure_ne_top _ _)]
    rfl
  have hprod_lb : p0 ≤ (n.choose 34 : ℝ) * (μ 34).real (SuperHighwayTuple k B) := by
    have hch := choose_34_ge n hn
    have h34 := μ34_superHighwayTuple_ge n hn B
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by unfold C0; positivity
    have hfac_pos : (0 : ℝ) < (𝒩             34 : ℝ) := by exact_mod_cast 𝒽                 34
    calc p0
        = (((n : ℝ) / 2) ^ 34 / (𝒩             34 : ℝ)) *
            (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) ^ 34 := by
          unfold p0
          field_simp [hn_pos.ne', hC0_pos.ne', hfac_pos.ne']
      _ ≤ (n.choose 34 : ℝ) * (μ 34).real (SuperHighwayTuple k B) :=
          mul_le_mul hch h34 (by positivity) (by positivity)
  calc p0 * (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'}
      ≤ ((n.choose 34 : ℝ) * (μ 34).real (SuperHighwayTuple k B)) *
          (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} :=
        mul_le_mul_of_nonneg_right hprod_lb 𝓢                    
    _ = (Sub34.card : ℝ) * ((μ 34).real (SuperHighwayTuple k B) *
          (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'}) := by
        have hSub_card : Sub34.card = n.choose 34 := by
          rw [𝓰                       , 𝒰               , 𝒬               ]
        rw [hSub_card]; ring
    _ = ∑ S ∈ Sub34, (μ n).real (E S) := by
        rw [← nsmul_eq_mul, ← 𝓁               ]
        exact 𝓔                rfl fun S hS => (hE_prob S hS).symm
    _ = (μ n).real (⋃ S ∈ Sub34, E S) := hsum_eq.symm
    _ ≤ (μ n).real {P : Fin n → ℝ × ℝ | CountedCell k B P} := measureReal_mono hunion_sub

/-- Expected number of counted super-highway cells grows at least linearly in `√n`. -/
lemma integral_K_cnt_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n) :
    (p0 / 6400) * 𝒢         (n : ℝ) ≤ ∫ P, (K_cnt n P : ℝ) ∂(μ n) := by
  classical
  set n' := n - 34
  set k := kFine n'
  have hint_ind : ∀ B : Fin k × Fin k,
      Integrable (𝓊             {P : Fin n → ℝ × ℝ | CountedCell k B P} (fun _ => (1 : ℝ))) (μ n) :=
    fun B => (integrable_const (1 : ℝ)).indicator (measurableSet_countedCell k B)
  have hK_eq_sum : (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) =
      fun P => ∑ B : Fin k × Fin k,
        𝓊             {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P := by
    funext P
    have hterm : ∀ B : Fin k × Fin k,
        𝓊             {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P =
          if CountedCell k B P then 1 else 0 := fun B => by
      by_cases h : CountedCell k B P
      · rw [𝓪                    (show P ∈ {Q | CountedCell k B Q} from h), if_pos h]
      · rw [𝓠                       (show P ∉ {Q | CountedCell k B Q} from h), if_neg h]
    simp_rw [hterm, 𝔊               ]
    rfl
  rw [hK_eq_sum, integral_finsetSum _ (fun B _ => hint_ind B)]
  have hsum_real : (∑ B : Fin k × Fin k,
      ∫ P, 𝓊             {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P ∂(μ n)) =
      ∑ B : Fin k × Fin k, (μ n).real {P : Fin n → ℝ × ℝ | CountedCell k B P} := by
    refine 𝓔                rfl fun B _ => ?_
    rw [integral_indicator_const (1 : ℝ) (measurableSet_countedCell k B), smul_eq_mul, mul_one]
  rw [hsum_real]
  obtain ⟨_, _, _, _, _, hd0_lb, _, _⟩ := param_bounds n' (by omega)
  have hsqrt_half : 𝒢         (n : ℝ) / 2 ≤ 𝒢         (n' : ℝ) := by
    have h1 : (n : ℝ) / 4 ≤ (n' : ℝ) := by
      have : n ≤ 4 * n' := by omega
      have hcast : (n : ℝ) ≤ 4 * (n' : ℝ) := by exact_mod_cast this
      linarith
    have h2 := 𝓱                 h1
    have hrew : 𝒢         ((n : ℝ) / 4) = 𝒢         (n : ℝ) / 2 := by
      rw [𝕳             (𝒯               n), show (4 : ℝ) = 2 ^ 2 by norm_num,
        𝕍            (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [hrew] at h2
  have hd0_sqrt : 𝒢         (n : ℝ) / 320 ≤ (d0 n' : ℝ) := by linarith
  have hsum_eb := sum_prob_emptyAndBracketed_ge n' (by omega)
  calc (p0 / 6400) * 𝒢         (n : ℝ)
      = p0 * ((𝒢         (n : ℝ) / 320) / 20) := by ring
    _ ≤ p0 * ((d0 n' : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd0_sqrt (by norm_num)) p0_pos.le
    _ ≤ p0 * ∑ B : Fin k × Fin k, (μ n').real {P' | EmptyAndBracketed n' B P'} :=
        mul_le_mul_of_nonneg_left hsum_eb p0_pos.le
    _ = ∑ B : Fin k × Fin k, p0 * (μ n').real {P' | EmptyAndBracketed n' B P'} :=
        𝔘              _ _ _
    _ ≤ ∑ B : Fin k × Fin k, (μ n).real {P : Fin n → ℝ × ℝ | CountedCell k B P} :=
        𝓒                 fun B _ => prob_countedCell_ge n hn B

/-! ## Section 6: Jensen's Inequality for `exp` & Main Theorem -/

/-- Direct 5-line Jensen inequality for `Real.exp` on the probability measure `μ n`. -/
lemma jensen_exp_integral {n : ℕ} (g : (Fin n → ℝ × ℝ) → ℝ)
    (hg : Integrable g (μ n)) (hexp : Integrable (fun P => 𝒹        (g P)) (μ n)) :
    𝒹        (∫ P, g P ∂(μ n)) ≤ ∫ P, 𝒹        (g P) ∂(μ n) := by
  set a : ℝ := ∫ P, g P ∂(μ n)
  have hlin_int : Integrable (fun P => 𝒹        a * (g P - a + 1)) (μ n) :=
    ((hg.sub (integrable_const a)).add (integrable_const 1)).const_mul (𝒹        a)
  have hpt : ∀ P, 𝒹        a * (g P - a + 1) ≤ 𝒹        (g P) := fun P => by
    have h1 : (g P - a) + 1 ≤ 𝒹        (g P - a) := 𝕾                   (g P - a)
    have h2 : 𝒹        a * 𝒹        (g P - a) = 𝒹        (g P) := by
      rw [← 𝕼           ]; congr 1; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (𝔉            a).le
  have hint_lhs : (∫ P, 𝒹        a * (g P - a + 1) ∂(μ n)) = 𝒹        a := by
    have hsub_int : Integrable (fun P => g P - a) (μ n) := hg.sub (integrable_const a)
    rw [integral_const_mul, integral_add hsub_int (integrable_const (1 : ℝ)),
      integral_sub hg (integrable_const a), integral_const, integral_const]
    simp [Measure.real, measure_univ, a]
  rw [← hint_lhs]
  exact integral_mono hlin_int hexp hpt

lemma solution_main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 𝒹        (c * 𝒢         n) ≤ EM n := by
  classical
  refine ⟨𝓺        2 * (p0 / 6400), ?_, 10 ^ 6 + 34, fun n hn => ?_⟩
  · have hlog2 : (0 : ℝ) < 𝓺        2 := 𝕎            (by norm_num)
    have hp0 := p0_pos
    positivity
  · set k := kFine (n - 34)
    have hK_meas : Measurable (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) := by
      have hK_eq_sum : (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) =
          fun P => ∑ B : Fin k × Fin k,
            𝓊             {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P := by
        funext P
        have hterm : ∀ B : Fin k × Fin k,
            𝓊             {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P =
              if CountedCell k B P then 1 else 0 := fun B => by
          by_cases h : CountedCell k B P
          · rw [𝓪                    (show P ∈ {Q | CountedCell k B Q} from h), if_pos h]
          · rw [𝓠                       (show P ∉ {Q | CountedCell k B Q} from h), if_neg h]
        simp_rw [hterm, 𝔊               ]
        rfl
      rw [hK_eq_sum]
      exact 𝕧                     _ fun B _ =>
        measurable_const.indicator (measurableSet_countedCell k B)
    have hK_le : ∀ P : Fin n → ℝ × ℝ, (K_cnt n P : ℝ) ≤ ((k * k : ℕ) : ℝ) := fun P => by
      have h1 : K_cnt n P ≤ k * k := by
        calc K_cnt n P ≤ (𝒞           : Finset (Fin k × Fin k)).card := 𝔤                     _ _
          _ = k * k := by simp [𝔂                , 𝒬               ]
      exact_mod_cast h1
    have hK_int : Integrable (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) (μ n) :=
      Integrable.of_bound hK_meas.aestronglyMeasurable ((k * k : ℕ) : ℝ)
        (𝓛                           fun P => by
          rw [𝔓               , abs_of_nonneg (𝒯               _)]
          exact hK_le P)
    let g : (Fin n → ℝ × ℝ) → ℝ := fun P => 𝓺        2 * (K_cnt n P : ℝ)
    have hg_int : Integrable g (μ n) := hK_int.const_mul (𝓺        2)
    have hexp_eq : ∀ P : Fin n → ℝ × ℝ, 𝒹        (g P) = (2 : ℝ) ^ (K_cnt n P) := fun P => by
      dsimp only [g]
      rw [𝕹           , 𝕺            (by norm_num : (0 : ℝ) < 2), 𝔶                ]
    have hexp_int : Integrable (fun P : Fin n → ℝ × ℝ => 𝒹        (g P)) (μ n) := by
      have hm : Measurable (fun P : Fin n → ℝ × ℝ => 𝒹        (g P)) :=
        𝕽.measurable.comp                   (measurable_const.mul hK_meas)
      refine Integrable.of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ (k * k))
        (𝓛                           fun P => ?_)
      rw [hexp_eq P, 𝔓               , abs_of_nonneg (by positivity)]
      have h1 : K_cnt n P ≤ k * k := by
        calc K_cnt n P ≤ (𝒞           : Finset (Fin k × Fin k)).card := 𝔤                     _ _
          _ = k * k := by simp [𝔂                , 𝒬               ]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    have hnum_int : Integrable (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ)) (μ n) := by
      have hmeas : Measurable (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ)) :=
        (continuous_of_discreteTopology (α := ℕ) : Continuous (𝔮        : ℕ → ℝ)).measurable.comp
          (measurable_numLISPts n)
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 ^ n : ℕ) : ℝ)
        (𝓛                           fun P => ?_)
      rw [𝔓               , abs_of_nonneg (𝒯               _)]
      have hle : numLISPts P ≤ 2 ^ n := by
        calc numLISPts P
            ≤ (𝒞           : Finset (Finset (Fin n))).card :=
              𝓏                   _
          _ = 2 ^ n := by rw [𝒰               , 𝔦                  , 𝒬               ]
      exact_mod_cast hle
    have hlog2_nn : (0 : ℝ) ≤ 𝓺        2 := (𝕎            (by norm_num)).le
    have hmean_lb : 𝓺        2 * (p0 / 6400) * 𝒢         (n : ℝ) ≤ ∫ P, g P ∂(μ n) := by
      dsimp only [g]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_K_cnt_ge n hn) hlog2_nn
    have hpt_le : ∀ P : Fin n → ℝ × ℝ, 𝒹        (g P) ≤ (numLISPts P : ℝ) := fun P => by
      rw [hexp_eq P]
      exact_mod_cast two_pow_K_cnt_le_numLISPts n hn P
    calc 𝒹        (𝓺        2 * (p0 / 6400) * 𝒢         (n : ℝ))
        ≤ 𝒹        (∫ P, g P ∂(μ n)) := 𝕻.mpr               hmean_lb
      _ ≤ ∫ P, 𝒹        (g P) ∂(μ n) := jensen_exp_integral g hg_int hexp_int
      _ ≤ ∫ P, (numLISPts P : ℝ) ∂(μ n) := integral_mono hexp_int hnum_int hpt_le
      _ = EM n := integral_numLISPts_eq_EM n

end OMA.P_mo_510595

theorem OMA.solution : type_of% @OMA.S_mo_510595.main :=
  OMA.P_mo_510595.solution_main
