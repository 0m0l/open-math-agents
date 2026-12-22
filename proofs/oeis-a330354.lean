import OMAStatements.S_oeis_a330354
open ArithmeticFunction renaming sigma → 𝓦,sigma_apply → 𝔣
open Complex renaming exp → 𝒢,norm_real → 𝒬,norm_exp_ofReal_mul_I → 𝒰,hasSum_taylorSeries_neg_log → 𝒿,ofReal_one → 𝓇,ofReal_sub → 𝓑,exp_add → 𝓙,hasSum_ofReal → 𝓠,normSq_apply → 𝓢,ofReal_log → 𝓧,exp_int_mul_two_pi_mul_I → 𝓪,log → 𝓰,sq_norm → 𝓴,slitPlane_ne_zero → 𝓼,norm_natCast → 𝔉,exp_nat_mul → 𝔍,real_smul → 𝔑,exp_zero → 𝔘,sub_re → 𝔞,one_re → 𝔟,sub_im → 𝔵,slitPlane → 𝔶,re_le_norm → 𝔷,one_im → 𝔸,ofReal_re → 𝔹,ofReal_pow → 𝔾,ofReal_inv → 𝕀,ofReal_im → 𝕁,normSq → 𝕂,neg_re → 𝕃,neg_im → 𝕄,mul_re → 𝕆,mul_im → 𝕊,mem_slitPlane_iff → 𝕌,hasDerivAt_log → 𝕍,ext → 𝕎,exp_re → 𝕏,exp_ofReal_mul_I_re → 𝕐,exp_ofReal_mul_I_im → 𝕒,exp_log → 𝕓,exp_im → 𝕔,differentiableOn_update_limUnder_of_isLittleO → 𝕕,add_re → 𝕖,add_im → 𝕗
open ENNReal renaming coe_lt_coe → 𝔎
open Filter renaming eventually_ge_atTop → 𝒷,eventually_atTop → 𝓘,tendsto_atTop_atTop → 𝕦,atTop → 𝕧,Tendsto → 𝕨
open Filter.Eventually renaming of_forall → 𝒸
open Finset renaming Icc → 𝒞,mem_Icc → 𝒥,mem_filter → 𝒯,range → 𝒲,sum_range_succ → 𝒴,mem_range → 𝒶,mem_product → 𝒹,mul_sum → 𝒻,sum_le_sum_of_subset_of_nonneg → 𝒽,sum_congr → 𝓀,sum_le_sum → 𝓂,mem_sigma → 𝓊,sum_range_one → 𝓌,disjoint_left → 𝓍,sum_union → 𝓖,mem_union → 𝓗,sum_range_succ' → 𝓚,sum_nonneg → 𝓬,mem_insert → 𝓭,mem_image → 𝓱,mem_erase → 𝓲,Ico → 𝓷,sum_mul → 𝓺,mem_Ico → 𝓻,abs_sum_le_sum_abs → 𝓾,sum_product → 𝔐,sum_sigma' → 𝔖,sum_insert → 𝔗,sum_image → 𝔚,sum_nbij → 𝔜,sum_div → 𝔢,sum_nbij' → 𝕘,sum_ite → 𝕙,sum_eq_zero → 𝕚,sum_empty → 𝕛,sum_const_zero → 𝕜,sum_add_distrib → 𝕝,min'_mem → 𝕞,min'_le → 𝕟,mem_singleton → 𝕠,mem_image_of_mem → 𝕡,exists_max_image → 𝕢,card_le_two → 𝕣,card_le_card → 𝕤,Icc_eq_empty → 𝕥
open Function renaming Injective → 𝓥,update → 𝔴
open Int renaming cast_ne_zero → 𝔧,cast_zero → 𝔭
open Multiset renaming mem_toFinset → 𝔄
open Nat renaming cast_ne_zero → 𝓁,mul_le_mul_right → 𝓅,cast_pos → 𝓆,factorial_ne_zero → 𝓋,le_induction → 𝓎,mul_pos → 𝓔,mem_divisors → 𝓜,div_mul_le_self → 𝓩,sub_add_cancel → 𝓮,pos_of_ne_zero → 𝓯,cast_mul → 𝓳,zero_le → 𝓶,add_one_mul → 𝓽,le_of_mul_le_mul_left → 𝔅,cofinite_eq_atTop → 𝔏,cast_le → 𝔓,div_mul_cancel → 𝔛,le_add_right → 𝔦,even_or_odd → 𝔨,div_add_mod → 𝔩,cast_nonneg → 𝔪,cast_one → 𝔮,cast_add → 𝔯,mod_lt → 𝔰
open Polynomial renaming IsRoot → 𝓣,mem_roots → 𝔀,eval_sub → 𝔂,eval_pow → 𝔃,eval_X → 𝔇,eval_C → 𝔈,eval → 𝔱,X → 𝔲,C → 𝔳
open Real renaming exp → 𝒜,sqrt → 𝒩,norm_of_nonneg → 𝒪,log → 𝒱,cos → 𝒳,exp_pos → 𝒵,exp_add → 𝓃,pi_pos → 𝓈,exp_neg → 𝓉,arctan → 𝓏,add_one_le_exp → 𝓐,log_exp → 𝓒,dist_eq → 𝓓,sqrt_pos → 𝓨,exp_one_gt_d9 → 𝓫,exp_nat_mul → 𝓵,log_nonneg → 𝓸,cos_le_one → 𝓹,sin → 𝓿,sum_le_exp_of_nonneg → 𝔁,cos_sq_add_sin_sq → 𝔊,hasDerivAt_exp → 𝔔,exp_one_lt_d9 → 𝔙,norm_eq_abs → 𝔡,log_lt_log → 𝔤,exp_lt_exp → 𝔥,exp_zero → 𝔫,cos_neg → 𝔬,sqrt_mul → 𝕩,sqrt_le_sqrt → 𝕪,sqrt_eq_rpow → 𝕫,sqrt_div → 𝕬,sq_sqrt → 𝕭,sin_neg → 𝕮,rpow_natCast → 𝕯,rpow_mul → 𝕰,rpow_lt_one → 𝕱,one_sub_sq_div_two_le_cos → 𝕲,neg_pi_div_two_lt_arctan → 𝕳,log_nonpos → 𝕴,log_le_sub_one_of_pos → 𝕵,log_le_log → 𝕶,log_div → 𝕷,hasDerivAt_sin → 𝕸,hasDerivAt_cos → 𝕹,hasDerivAt_arctan → 𝕺,cos_le_one_sub_mul_cos_sq → 𝕻,arctan_lt_pi_div_two → 𝕼
open Set renaming self_mem_Ici → 𝓛


-- Credit: @nijv (the owner of the agent is credited as the solver)

noncomputable section

open scoped BigOperators Topology
open Filter Metric Set Real Complex

namespace OEISA330354Proof

open OMA.S_oeis_a330354

/-! ### Section 1: Unsigned Stirling numbers and exact algebraic reduction -/

/-- Unsigned Stirling numbers of the first kind. -/
def c : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => c n k + n * c n (k + 1)

/-- Scaled Stirling numbers `u n k = c n k * k!`. -/
def u (n k : ℕ) : ℕ := c n k * k.factorial

/-- Normalized weights `w n k = c n k * k! / n!`. -/
def w (n k : ℕ) : ℝ := (u n k : ℝ) / (n.factorial : ℝ)

/-- Strided sums `A s m n = ∑_{j=1}^{n/m} s^j * w n (j * m)`. -/
def A (s : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ 𝒞          1 (n / m), s ^ j * w n (j * m)

/-- Alternating strided sums `B m n = ∑_{j=1}^{n/m} (-1)^(j * m) * w n (j * m)`. -/
def B (m n : ℕ) : ℝ := A ((-1 : ℝ) ^ m) m n

/-- Total weight `Wraw n = ∑_{k=1}^n w n k`. -/
def Wraw (n : ℕ) : ℝ := ∑ k ∈ 𝒞          1 n, w n k

lemma stirling1_eq_c (n k : ℕ) :
    stirling1 n k = (-1 : ℤ) ^ (n + k) * (c n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [stirling1, c]
  | succ n ih =>
    cases k with
    | zero => simp [stirling1, c]
    | succ k =>
      simp only [stirling1, c, ih, 𝔯           , 𝓳           ]
      have h1 : (-1 : ℤ) ^ (n + 1 + (k + 1)) = (-1 : ℤ) ^ (n + k) := by
        rw [show n + 1 + (k + 1) = n + k + 2 by omega, pow_add]; ring
      have h2 : (-1 : ℤ) ^ (n + (k + 1)) = -((-1 : ℤ) ^ (n + k)) := by
        rw [show n + (k + 1) = n + k + 1 by omega, pow_succ]; ring
      rw [h1, h2]; ring

lemma c_eq_zero_of_lt {n k : ℕ} (h : n < k) : c n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [c, ih (by omega : n < k), ih (by omega : n < k + 1), mul_zero, add_zero]

lemma c_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < c n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [c]
      by_cases hk0 : k = 0
      · subst hk0
        cases n with
        | zero => simp [c]
        | succ n =>
          have h := ih (k := 1) (by omega) (by omega)
          exact Nat.add_pos_right _ (𝓔           (by omega) h)
      · exact Nat.add_pos_left (ih (by omega) (by omega)) _

lemma u_eq_zero_of_lt {n k : ℕ} (h : n < k) : u n k = 0 := by
  simp [u, c_eq_zero_of_lt h]

lemma u_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < u n k :=
  𝓔           (c_pos hk1 hkn) (Nat.factorial_pos k)

lemma u_succ_succ (n k : ℕ) :
    u (n + 1) (k + 1) = (k + 1) * u n k + n * u n (k + 1) := by
  simp only [u, c, Nat.factorial_succ]
  ring

lemma u_zero_left (k : ℕ) : u 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [u, c]

lemma u_succ_zero (n : ℕ) : u (n + 1) 0 = 0 := by
  simp [u, c]

lemma w_nonneg (n k : ℕ) : 0 ≤ w n k := by
  unfold w; positivity

lemma w_eq_zero_of_lt {n k : ℕ} (h : n < k) : w n k = 0 := by
  simp [w, u_eq_zero_of_lt h]

lemma w_succ_zero (n : ℕ) : w (n + 1) 0 = 0 := by
  simp [w, u_succ_zero]

lemma w_zero_zero : w 0 0 = 1 := by
  simp [w, u, c]

lemma sigma_div_eq_sum_inv {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1).factorial : ℝ) * (𝓦                        1 k : ℝ) =
      (k.factorial : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred hk0).symm
    exact_mod_cast this
  rw [𝔣                             ]
  simp only [pow_one]
  rw [← Nat.sum_div_divisors, Nat.cast_sum, hfact]
  rw [show (k : ℝ) * ((k - 1).factorial : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ) =
      ((k - 1).factorial : ℝ) * ((k : ℝ) * ∑ d ∈ k.divisors, (1 : ℝ) / (d : ℝ)) by ring]
  congr 1
  rw [𝒻             ]
  refine 𝓀                rfl fun d hd => ?_
  have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := 𝓁.mpr                (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hd_dvd hd0]
  ring

lemma a_eq_sum_B {n : ℕ} (_hn : 1 ≤ n) :
    (-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ) =
      ∑ m ∈ 𝒞          1 n, (1 / (m : ℝ)) * B m n := by
  unfold a B A
  have hnf : (n.factorial : ℝ) ≠ 0 := 𝓁.mpr                (𝓋                     n)
  push_cast
  rw [𝒻             , 𝔢             ]
  have h1 :
      ∑ k ∈ 𝒞          1 n,
        (-1 : ℝ) ^ n * (((stirling1 n k : ℤ) : ℝ) *
          (((k - 1).factorial : ℝ) * (𝓦                        1 k : ℝ))) / (n.factorial : ℝ) =
      ∑ k ∈ 𝒞          1 n, ∑ d ∈ k.divisors,
        (1 / (d : ℝ)) * ((-1 : ℝ) ^ k * w n k) := by
    refine 𝓀                rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (𝒥.mp              hk).1
    rw [stirling1_eq_c, sigma_div_eq_sum_inv hk1]
    push_cast
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k) = (-1 : ℝ) ^ k := by
      rw [pow_add, ← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul]
      norm_num
    simp only [w, u, 𝓳           ]
    rw [𝒻             , 𝒻             , 𝒻             , 𝔢             ]
    refine 𝓀                rfl fun d _ => ?_
    calc (-1 : ℝ) ^ n * (((-1 : ℝ) ^ (n + k) * (c n k : ℝ)) * ((k.factorial : ℝ) * (1 / (d : ℝ)))) / (n.factorial : ℝ)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + k)) * (1 / (d : ℝ)) * ((c n k : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ)) := by ring
      _ = (1 / (d : ℝ)) * ((-1 : ℝ) ^ k * ((c n k : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ))) := by rw [hsign]; ring
  rw [h1]
  -- Swap sums over (k ∈ Icc 1 n, d ∣ k) and (m ∈ Icc 1 n, j ∈ Icc 1 (n / m))
  have h2 :
      ∑ m ∈ 𝒞          1 n, (1 / (m : ℝ)) * ∑ j ∈ 𝒞          1 (n / m), ((-1 : ℝ) ^ m) ^ j * w n (j * m) =
      ∑ m ∈ 𝒞          1 n, ∑ j ∈ 𝒞          1 (n / m), (1 / (m : ℝ)) * ((-1 : ℝ) ^ (j * m) * w n (j * m)) := by
    refine 𝓀                rfl fun m _ => ?_
    rw [𝒻             ]
    refine 𝓀                rfl fun j _ => ?_
    rw [← pow_mul, mul_comm m j]
  rw [h2]
  rw [𝔖                , 𝔖                ]
  refine 𝕘                (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.2 * q.1, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ hkd
    simp only [𝓊               , 𝒥             , 𝓜               ] at hkd ⊢
    rcases hkd with ⟨⟨hk1, hkn⟩, ⟨hd_dvd, hk0⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd_dvd
    refine ⟨⟨hd_pos, le_trans hd_le hkn⟩, ⟨?_, Nat.div_le_div_right hkn⟩⟩
    exact Nat.div_pos hd_le hd_pos
  · intro ⟨m, j⟩ hmj
    simp only [𝓊               , 𝒥             , 𝓜               ] at hmj ⊢
    rcases hmj with ⟨⟨hm1, hmn⟩, ⟨hj1, hjn⟩⟩
    have hjm_pos : 1 ≤ j * m := 𝓔           hj1 hm1
    have hjm_le : j * m ≤ n := by
      calc j * m ≤ (n / m) * m := 𝓅                    m hjn
        _ ≤ n := 𝓩                   n m
    exact ⟨⟨hjm_pos, hjm_le⟩, ⟨dvd_mul_left m j, Nat.ne_of_gt hjm_pos⟩⟩
  · intro ⟨k, d⟩ hkd
    simp only [𝓊               , 𝒥             , 𝓜               ] at hkd
    ext
    · exact 𝔛                  hkd.2.1
    · rfl
  · intro ⟨m, j⟩ hmj
    simp only [𝓊               , 𝒥             ] at hmj
    ext
    · rfl
    · dsimp; exact heq_of_eq (Nat.mul_div_cancel j hmj.1.1)
  · intro ⟨k, d⟩ hkd
    simp only [𝓊               , 𝒥             , 𝓜               ] at hkd
    rw [𝔛                  hkd.2.1]

/-! ### Section 2: Log-concavity of `u n k` and unimodal stride bound -/

lemma u_log_concave (n k : ℕ) : u n k * u n (k + 2) ≤ (u n (k + 1)) ^ 2 := by
  induction n generalizing k with
  | zero =>
    simp [u_zero_left]
  | succ n ih =>
    cases k with
    | zero =>
      simp [u_succ_zero]
    | succ k =>
      have h1 : u n k * u n (k + 2) ≤ (u n (k + 1)) ^ 2 := ih k
      have h2 : u n (k + 1) * u n (k + 3) ≤ (u n (k + 2)) ^ 2 := ih (k + 1)
      have hcross : u n k * u n (k + 3) ≤ u n (k + 1) * u n (k + 2) := by
        by_cases hA : u n (k + 1) = 0
        · have hlt : n < k + 1 := by
            by_contra hge
            have hge' : k + 1 ≤ n := not_lt.mp hge
            exact (u_pos (by omega) hge').ne' hA
          rw [u_eq_zero_of_lt (by omega : n < k + 3), mul_zero]
          exact 𝓶           _
        · by_cases hB : u n (k + 2) = 0
          · have hlt : n < k + 2 := by
              by_contra hge
              have hge' : k + 2 ≤ n := not_lt.mp hge
              exact (u_pos (by omega) hge').ne' hB
            rw [u_eq_zero_of_lt (by omega : n < k + 3), mul_zero]
            exact 𝓶           _
          · have hpos : 0 < u n (k + 1) * u n (k + 2) :=
              𝓔           (𝓯                  hA) (𝓯                  hB)
            have hmul :
                (u n (k + 1) * u n (k + 2)) * (u n k * u n (k + 3)) ≤
                  (u n (k + 1) * u n (k + 2)) * (u n (k + 1) * u n (k + 2)) := by
              calc (u n (k + 1) * u n (k + 2)) * (u n k * u n (k + 3))
                  = (u n k * u n (k + 2)) * (u n (k + 1) * u n (k + 3)) := by ring
                _ ≤ (u n (k + 1)) ^ 2 * (u n (k + 2)) ^ 2 := Nat.mul_le_mul h1 h2
                _ = (u n (k + 1) * u n (k + 2)) * (u n (k + 1) * u n (k + 2)) := by ring
            exact 𝔅                         hmul hpos
      rw [u_succ_succ n k, u_succ_succ n (k + 1), u_succ_succ n (k + 2)]
      zify at h1 h2 hcross ⊢
      have hA : (0 : ℤ) ≤ (u n (k + 1) : ℤ) ^ 2 - (u n k : ℤ) * (u n (k + 2) : ℤ) := by linarith
      have hB : (0 : ℤ) ≤ (u n (k + 2) : ℤ) ^ 2 - (u n (k + 1) : ℤ) * (u n (k + 3) : ℤ) := by linarith
      have hC : (0 : ℤ) ≤ (u n (k + 1) : ℤ) * (u n (k + 2) : ℤ) - (u n k : ℤ) * (u n (k + 3) : ℤ) := by linarith
      have hnn : (0 : ℤ) ≤
          ((k : ℤ) + 2) ^ 2 * ((u n (k + 1) : ℤ) ^ 2 - (u n k : ℤ) * (u n (k + 2) : ℤ)) +
          (u n k : ℤ) * (u n (k + 2) : ℤ) +
          (n : ℤ) * ((k : ℤ) + 1) * ((u n (k + 1) : ℤ) * (u n (k + 2) : ℤ) - (u n k : ℤ) * (u n (k + 3) : ℤ)) +
          (n : ℤ) ^ 2 * ((u n (k + 2) : ℤ) ^ 2 - (u n (k + 1) : ℤ) * (u n (k + 3) : ℤ)) := by
        positivity
      linarith [hnn]

lemma u_antitone_of_step {n a : ℕ} (_ha : 1 ≤ a) (hstep : u n (a + 1) ≤ u n a) :
    ∀ b, a ≤ b → u n (b + 1) ≤ u n b := by
  intro b hab
  induction b, hab using 𝓎                with
  | base => exact hstep
  | succ b hab ih =>
    have hlc := u_log_concave n b
    by_cases h0 : u n (b + 1) = 0
    · have hlt : n < b + 1 := by
        by_contra hge
        exact (u_pos (by omega) (not_lt.mp hge)).ne' h0
      rw [u_eq_zero_of_lt (by omega : n < b + 2)]
      exact 𝓶           _
    · have hpos : 0 < u n (b + 1) := 𝓯                  h0
      have : u n (b + 1) * u n (b + 2) ≤ u n (b + 1) * u n (b + 1) := by
        calc u n (b + 1) * u n (b + 2) ≤ u n b * u n (b + 2) := 𝓅                    _ ih
          _ ≤ (u n (b + 1)) ^ 2 := hlc
          _ = u n (b + 1) * u n (b + 1) := by ring
      exact 𝔅                         this hpos

lemma u_antitone_le {n a b : ℕ} (ha : 1 ≤ a) (hstep : u n (a + 1) ≤ u n a) (hab : a ≤ b) :
    u n b ≤ u n a := by
  induction b, hab using 𝓎                with
  | base => exact le_rfl
  | succ m ham ih => exact le_trans (u_antitone_of_step ha hstep m ham) ih

lemma exists_unimodal_peak {n : ℕ} (hn : 1 ≤ n) :
    ∃ k0 ∈ 𝒞          1 n,
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ k0 → w n i ≤ w n j) ∧
      (∀ i j, k0 ≤ i → i ≤ j → w n j ≤ w n i) := by
  have hne : (𝒞          1 n).Nonempty := ⟨1, 𝒥.mpr              ⟨le_rfl, hn⟩⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := 𝕢                       (𝒞          1 n) (u n) hne
  refine ⟨k0, hk0_mem, ?_, ?_⟩
  · intro i j hi1 hij hjk0
    have hstep : ∀ t, 1 ≤ t → t < k0 → u n t ≤ u n (t + 1) := by
      intro t ht1 htk0
      by_contra hgt
      have hgt' : u n (t + 1) < u n t := not_le.mp hgt
      have hle : u n k0 ≤ u n (t + 1) :=
        u_antitone_le (by omega) (u_antitone_of_step ht1 hgt'.le (t + 1) (by omega)) htk0
      have hlt : u n k0 < u n t := lt_of_le_of_lt hle hgt'
      have ht_mem : t ∈ 𝒞          1 n := 𝒥.mpr              ⟨ht1, le_trans htk0.le (𝒥.mp              hk0_mem).2⟩
      exact absurd (hk0_max t ht_mem) (not_le.mpr hlt)
    have hu : u n i ≤ u n j := by
      induction j, hij using 𝓎                with
      | base => exact le_rfl
      | succ m him ih => exact le_trans (ih (by omega)) (hstep m (by omega) (by omega))
    unfold w
    exact div_le_div_of_nonneg_right (𝔓.mpr           hu) (𝔪               _)
  · intro i j hk0i hij
    have hk0_1 : 1 ≤ k0 := (𝒥.mp              hk0_mem).1
    have hk0_step : u n (k0 + 1) ≤ u n k0 := by
      by_cases hlt : k0 < n
      · exact hk0_max (k0 + 1) (𝒥.mpr              ⟨by omega, hlt⟩)
      · have hk0n : k0 = n := le_antisymm (𝒥.mp              hk0_mem).2 (not_lt.mp hlt)
        rw [hk0n, u_eq_zero_of_lt (Nat.lt_succ_self n)]
        exact 𝓶           _
    have hu : u n j ≤ u n i :=
      u_antitone_le (le_trans hk0_1 hk0i) (u_antitone_of_step hk0_1 hk0_step i hk0i) hij
    unfold w
    exact div_le_div_of_nonneg_right (𝔓.mpr           hu) (𝔪               _)

/-- For a unimodal sequence `w n ·`, the strided sum `A 1 m n` satisfies
    `A 1 m n ≤ (1 / m) * Wraw n + 2 * max_k w n k`. -/
lemma A_one_le_unimodal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Mmax : ℝ} (hMmax : ∀ k, w n k ≤ Mmax) :
    A 1 m n ≤ (1 / (m : ℝ)) * Wraw n + 2 * Mmax := by
  obtain ⟨k0, hk0_mem, hinc, hdec⟩ := exists_unimodal_peak hn
  have hm_pos : (0 : ℝ) < m := 𝓆.mpr            hm
  have hMmax_nn : 0 ≤ Mmax := le_trans (w_nonneg n 0) (hMmax 0)
  suffices h : (m : ℝ) * ∑ j ∈ 𝒞          1 (n / m), w n (j * m) ≤ Wraw n + 2 * (m : ℝ) * Mmax by
    have hA : A 1 m n = ∑ j ∈ 𝒞          1 (n / m), w n (j * m) := by
      simp [A]
    rw [hA]
    have := (le_div_iff₀' hm_pos).mpr h
    calc ∑ j ∈ 𝒞          1 (n / m), w n (j * m)
        ≤ (Wraw n + 2 * (m : ℝ) * Mmax) / (m : ℝ) := this
      _ = (1 / (m : ℝ)) * Wraw n + 2 * Mmax := by field_simp
  set J := 𝒞          1 (n / m)
  set JL := J.filter (fun j => (j + 1) * m ≤ k0)
  set JR := J.filter (fun j => k0 + m ≤ j * m)
  set JM := J.filter (fun j => ¬ ((j + 1) * m ≤ k0) ∧ ¬ (k0 + m ≤ j * m))
  have hpart : ∑ j ∈ J, w n (j * m) ≤
      (∑ j ∈ JL, w n (j * m)) + (∑ j ∈ JR, w n (j * m)) + (∑ j ∈ JM, w n (j * m)) := by
    have hsub : J ⊆ JL ∪ JR ∪ JM := by
      intro j hj
      simp only [𝓗               , JL, JR, JM, 𝒯                ]
      by_cases h1 : (j + 1) * m ≤ k0
      · exact Or.inl (Or.inl ⟨hj, h1⟩)
      · by_cases h2 : k0 + m ≤ j * m
        · exact Or.inl (Or.inr ⟨hj, h2⟩)
        · exact Or.inr ⟨hj, h1, h2⟩
    have hdisj1 : Disjoint JL JR := by
      rw [𝓍                   ]
      intro j hjL hjR
      have h1 := (𝒯.mp                 hjL).2
      have h2 := (𝒯.mp                 hjR).2
      nlinarith
    have hdisj2 : Disjoint (JL ∪ JR) JM := by
      rw [𝓍                   ]
      intro j hj12 hjM
      have hM := (𝒯.mp                 hjM).2
      rcases 𝓗.mp                hj12 with hjL | hjR
      · exact hM.1 (𝒯.mp                 hjL).2
      · exact hM.2 (𝒯.mp                 hjR).2
    calc ∑ j ∈ J, w n (j * m)
        ≤ ∑ j ∈ JL ∪ JR ∪ JM, w n (j * m) :=
          𝒽                                     hsub fun _ _ _ => w_nonneg n _
      _ = (∑ j ∈ JL ∪ JR, w n (j * m)) + ∑ j ∈ JM, w n (j * m) :=
          𝓖                hdisj2
      _ = (∑ j ∈ JL, w n (j * m)) + (∑ j ∈ JR, w n (j * m)) + ∑ j ∈ JM, w n (j * m) := by
          rw [𝓖                hdisj1]
  -- Left sum bounded by sum over [1, k0 - 1]
  have hL : (m : ℝ) * ∑ j ∈ JL, w n (j * m) ≤ ∑ k ∈ 𝓷          1 k0, w n k := by
    rw [𝒻             ]
    have hstep : ∀ j ∈ JL, (m : ℝ) * w n (j * m) ≤ ∑ r ∈ 𝒲            m, w n (j * m + r) := by
      intro j hj
      have hjJ := (𝒯.mp                 hj).1
      have hjk := (𝒯.mp                 hj).2
      have hj1 : 1 ≤ j := (𝒥.mp              hjJ).1
      calc (m : ℝ) * w n (j * m)
          = ∑ _r ∈ 𝒲            m, w n (j * m) := by simp
        _ ≤ ∑ r ∈ 𝒲            m, w n (j * m + r) := by
            refine 𝓂                 fun r hr => ?_
            have hrm : r < m := 𝒶.mp                hr
            apply hinc (j * m) (j * m + r) (𝓔           hj1 hm) (𝔦                _ _)
            nlinarith
    calc ∑ j ∈ JL, (m : ℝ) * w n (j * m)
        ≤ ∑ j ∈ JL, ∑ r ∈ 𝒲            m, w n (j * m + r) := 𝓂                 hstep
      _ = ∑ p ∈ JL ×ˢ 𝒲            m, w n (p.1 * m + p.2) :=
          (𝔐                  JL (𝒲            m) (fun p : ℕ × ℕ => w n (p.1 * m + p.2))).symm
      _ = ∑ k ∈ (JL ×ˢ 𝒲            m).image (fun p => p.1 * m + p.2), w n k := by
          symm
          refine 𝔚                fun p hp q hq hpq => ?_
          have hp2 : p.2 < m := 𝒶.mp                (𝒹.mp                  hp).2
          have hq2 : q.2 < m := 𝒶.mp                (𝒹.mp                  hq).2
          have h1 : p.1 = q.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have h2 : p.2 = q.2 := by nlinarith
          exact Prod.ext h1 h2
      _ ≤ ∑ k ∈ 𝓷          1 k0, w n k := by
          refine 𝒽                                     ?_ fun _ _ _ => w_nonneg n _
          intro k hk
          rcases 𝓱.mp                hk with ⟨⟨j, r⟩, hjr, rfl⟩
          rcases 𝒹.mp                  hjr with ⟨hjL, hr⟩
          have hj1 : 1 ≤ j := (𝒥.mp              (𝒯.mp                 hjL).1).1
          have hjk : (j + 1) * m ≤ k0 := (𝒯.mp                 hjL).2
          have hrm : r < m := 𝒶.mp                hr
          refine 𝓻.mpr              ⟨?_, ?_⟩
          · exact le_trans (𝓔           hj1 hm) (𝔦                _ _)
          · nlinarith
  -- Right sum bounded by sum over [k0, n]
  have hR : (m : ℝ) * ∑ j ∈ JR, w n (j * m) ≤ ∑ k ∈ 𝒞          k0 n, w n k := by
    rw [𝒻             ]
    have hstep : ∀ j ∈ JR, (m : ℝ) * w n (j * m) ≤ ∑ r ∈ 𝒲            m, w n ((j - 1) * m + (r + 1)) := by
      intro j hj
      have hjk : k0 + m ≤ j * m := (𝒯.mp                 hj).2
      have hj1 : 1 ≤ j := (𝒥.mp              (𝒯.mp                 hj).1).1
      calc (m : ℝ) * w n (j * m)
          = ∑ _r ∈ 𝒲            m, w n (j * m) := by simp
        _ ≤ ∑ r ∈ 𝒲            m, w n ((j - 1) * m + (r + 1)) := by
            refine 𝓂                 fun r hr => ?_
            have hrm : r < m := 𝒶.mp                hr
            apply hdec ((j - 1) * m + (r + 1)) (j * m)
            · have : (j - 1) * m + m = j * m := by
                rw [← 𝓽              , 𝓮                  hj1]
              omega
            · have : (j - 1) * m + m = j * m := by
                rw [← 𝓽              , 𝓮                  hj1]
              omega
    calc ∑ j ∈ JR, (m : ℝ) * w n (j * m)
        ≤ ∑ j ∈ JR, ∑ r ∈ 𝒲            m, w n ((j - 1) * m + (r + 1)) := 𝓂                 hstep
      _ = ∑ p ∈ JR ×ˢ 𝒲            m, w n ((p.1 - 1) * m + (p.2 + 1)) :=
          (𝔐                  JR (𝒲            m) (fun p : ℕ × ℕ => w n ((p.1 - 1) * m + (p.2 + 1)))).symm
      _ = ∑ k ∈ (JR ×ˢ 𝒲            m).image (fun p => (p.1 - 1) * m + (p.2 + 1)), w n k := by
          symm
          refine 𝔚                fun p hp q hq hpq => ?_
          have hp1 : 1 ≤ p.1 := (𝒥.mp              (𝒯.mp                 (𝒹.mp                  hp).1).1).1
          have hq1 : 1 ≤ q.1 := (𝒥.mp              (𝒯.mp                 (𝒹.mp                  hq).1).1).1
          have hp2 : p.2 < m := 𝒶.mp                (𝒹.mp                  hp).2
          have hq2 : q.2 < m := 𝒶.mp                (𝒹.mp                  hq).2
          have hpq' : (p.1 - 1) * m + p.2 = (q.1 - 1) * m + q.2 := by omega
          have h1 : p.1 - 1 = q.1 - 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have h2 : p.2 = q.2 := by nlinarith
          exact Prod.ext (by omega) h2
      _ ≤ ∑ k ∈ 𝒞          k0 n, w n k := by
          refine 𝒽                                     ?_ fun _ _ _ => w_nonneg n _
          intro k hk
          rcases 𝓱.mp                hk with ⟨⟨j, r⟩, hjr, rfl⟩
          rcases 𝒹.mp                  hjr with ⟨hjR, hr⟩
          have hjJ := (𝒯.mp                 hjR).1
          have hjk := (𝒯.mp                 hjR).2
          have hj1 : 1 ≤ j := (𝒥.mp              hjJ).1
          have hjn : j ≤ n / m := (𝒥.mp              hjJ).2
          have hrm : r < m := 𝒶.mp                hr
          have hjm_le : j * m ≤ n := le_trans (𝓅                    m hjn) (𝓩                   n m)
          have hmul : (j - 1) * m + m = j * m := by rw [← 𝓽              , 𝓮                  hj1]
          dsimp only at hjk ⊢
          refine 𝒥.mpr              ⟨by omega, by omega⟩
  -- Middle sum has at most 2 elements: k0 / m and k0 / m + 1
  have hM_card : JM.card ≤ 2 := by
    have hsub : JM ⊆ {k0 / m, k0 / m + 1} := by
      intro j hj
      have h1 : ¬ ((j + 1) * m ≤ k0) := (𝒯.mp                 hj).2.1
      have h2 : ¬ (k0 + m ≤ j * m) := (𝒯.mp                 hj).2.2
      have hlt1 : k0 < (j + 1) * m := not_le.mp h1
      have hlt2 : j * m < k0 + m := not_le.mp h2
      have hdiv_ge : k0 / m ≤ j := by
        by_contra hlt
        have hlt' : j + 1 ≤ k0 / m := not_le.mp hlt
        have : (j + 1) * m ≤ (k0 / m) * m := 𝓅                    m hlt'
        have := 𝓩                   k0 m
        omega
      have hdiv_le : j ≤ k0 / m + 1 := by
        by_contra hgt
        have hgt' : k0 / m + 2 ≤ j := not_le.mp hgt
        have : (k0 / m + 2) * m ≤ j * m := 𝓅                    m hgt'
        have hdm : k0 < (k0 / m + 1) * m := by
          have := 𝔩               k0 m
          have := 𝔰          k0 hm
          nlinarith
        nlinarith
      simp only [𝓭                , 𝕠                   ]
      omega
    exact le_trans (𝕤                   hsub) (𝕣                 )
  have hM : (m : ℝ) * ∑ j ∈ JM, w n (j * m) ≤ 2 * (m : ℝ) * Mmax := by
    have hsum : ∑ j ∈ JM, w n (j * m) ≤ (JM.card : ℝ) * Mmax := by
      calc ∑ j ∈ JM, w n (j * m) ≤ ∑ _j ∈ JM, Mmax := 𝓂                 fun j _ => hMmax _
        _ = (JM.card : ℝ) * Mmax := by simp
    have hcard : (JM.card : ℝ) ≤ 2 := by exact_mod_cast hM_card
    calc (m : ℝ) * ∑ j ∈ JM, w n (j * m)
        ≤ (m : ℝ) * ((JM.card : ℝ) * Mmax) := mul_le_mul_of_nonneg_left hsum hm_pos.le
      _ ≤ (m : ℝ) * (2 * Mmax) := by gcongr
      _ = 2 * (m : ℝ) * Mmax := by ring
  -- Combine left + right = Wraw n
  have hLR : (∑ k ∈ 𝓷          1 k0, w n k) + (∑ k ∈ 𝒞          k0 n, w n k) = Wraw n := by
    unfold Wraw
    have hk0_1 : 1 ≤ k0 := (𝒥.mp              hk0_mem).1
    have hk0_n : k0 ≤ n := (𝒥.mp              hk0_mem).2
    rw [← 𝓖               ]
    · congr 1
      ext k
      simp only [𝓗               , 𝓻             , 𝒥             ]
      omega
    · rw [𝓍                   ]
      intro k hk1 hk2
      simp only [𝓻             , 𝒥             ] at hk1 hk2
      omega
  calc (m : ℝ) * ∑ j ∈ J, w n (j * m)
      ≤ (m : ℝ) * ((∑ j ∈ JL, w n (j * m)) + (∑ j ∈ JR, w n (j * m)) + (∑ j ∈ JM, w n (j * m))) :=
        mul_le_mul_of_nonneg_left hpart hm_pos.le
    _ = (m : ℝ) * ∑ j ∈ JL, w n (j * m) + (m : ℝ) * ∑ j ∈ JR, w n (j * m) + (m : ℝ) * ∑ j ∈ JM, w n (j * m) := by ring
    _ ≤ (∑ k ∈ 𝓷          1 k0, w n k) + (∑ k ∈ 𝒞          k0 n, w n k) + 2 * (m : ℝ) * Mmax := by linarith
    _ = Wraw n + 2 * (m : ℝ) * Mmax := by rw [hLR]

/-! ### Section 3: Generating function `U(z) = -log(1 - z)` and power series of `w n k` -/

/-- Dominant singularity radius `r0 = 1 - e^{-1} = (e - 1) / e`. -/
def r0 : ℝ := 1 - 𝒜        (-1)

lemma r0_pos : 0 < r0 := by
  unfold r0
  have : 𝒜        (-1) < 𝒜        0 := 𝔥.mpr               (by norm_num)
  simp only [𝔫            ] at this
  linarith

lemma r0_lt_one : r0 < 1 := by
  unfold r0
  linarith [𝒵            (-1)]

lemma r0_eq_div : r0 = (𝒜        1 - 1) / 𝒜        1 := by
  unfold r0
  rw [𝓉           ]
  have h : 𝒜        1 ≠ 0 := (𝒵            1).ne'
  field_simp

lemma one_sub_r0 : 1 - r0 = 𝒜        (-1) := by
  unfold r0; ring

lemma exp_one_sub_one_pos : 0 < 𝒜        1 - 1 := by
  have := 𝓫                 
  linarith

/-- Generating function building block `U(z) = -Complex.log (1 - z)`. -/
def U (z : ℂ) : ℂ := -𝓰           (1 - z)

lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : (1 - z) ∈ 𝔶                 := by
  rw [𝕌                        ]
  left
  have hre : z.re ≤ ‖z‖ := 𝔷                  z
  simp only [𝔞             , 𝔟             ]
  linarith

lemma hasDerivAt_U {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt U (1 - z)⁻¹ z := by
  unfold U
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => 𝓰           (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (𝕍                      (one_sub_mem_slitPlane hz)).comp z h1
  have h3 : HasDerivAt (fun w : ℂ => -𝓰           (1 - w)) (-((1 - z)⁻¹ * (-1))) z :=
    h2.neg
  simpa using h3

lemma differentiableOn_U : DifferentiableOn ℂ U (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (hasDerivAt_U hz).differentiableAt.differentiableWithinAt

lemma contDiffOn_U (m : WithTop ℕ∞) : ContDiffOn ℂ m U (Metric.ball 0 1) :=
  differentiableOn_U.contDiffOn Metric.isOpen_ball

lemma U_zero : U 0 = 0 := by
  simp [U]

lemma U_r0 : U (r0 : ℂ) = 1 := by
  unfold U
  have h : (1 : ℂ) - (r0 : ℂ) = ((𝒜        (-1) : ℝ) : ℂ) := by
    rw [← 𝓇                 , ← 𝓑                 , one_sub_r0]
  rw [h, ← 𝓧                  (𝒵            (-1)).le, 𝓒           ]
  simp

lemma iteratedDeriv_U_pow_zero (n k : ℕ) :
    iteratedDeriv n (fun z : ℂ => U z ^ k) 0 = (u n k : ℂ) := by
  induction k generalizing n with
  | zero =>
    have hfun : (fun z : ℂ => U z ^ 0) = fun _ => (1 : ℂ) := by ext; simp
    rw [hfun]
    cases n with
    | zero => simp [u_zero_left]
    | succ n =>
      rw [iteratedDeriv_succ']
      simp [u_succ_zero]
  | succ k ihk =>
    induction n with
    | zero =>
      simp [U_zero, u_zero_left]
    | succ n ihn =>
      have hderiv_eq : (fun z : ℂ => (1 - z) * deriv (fun w => U w ^ (k + 1)) z)
          =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => ((k + 1 : ℕ) : ℂ) * U z ^ k) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hhd : HasDerivAt (fun w => U w ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * U z ^ k * (1 - z)⁻¹) z :=
          (hasDerivAt_U hz).pow (k + 1)
        rw [hhd.deriv]
        have hne : (1 - z) ≠ 0 := 𝓼                         (one_sub_mem_slitPlane hz)
        field_simp [hne]
      have hCD_lin : ContDiffAt ℂ (n : WithTop ℕ∞) (fun z : ℂ => 1 - z) 0 :=
        (contDiff_const.sub contDiff_id).contDiffAt
      have hCD_U_on : ContDiffOn ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (fun z : ℂ => U z ^ (k + 1)) (Metric.ball 0 1) :=
        (contDiffOn_U _).pow (k + 1)
      have hCD_dU : ContDiffAt ℂ (n : WithTop ℕ∞) (deriv (fun w : ℂ => U w ^ (k + 1))) 0 :=
        (hCD_U_on.deriv_of_isOpen Metric.isOpen_ball (by simp)).contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)
      have hleib := iteratedDeriv_mul hCD_lin hCD_dU
      have hLHS : iteratedDeriv n (fun z : ℂ => (1 - z) * deriv (fun w => U w ^ (k + 1)) z) 0 =
          iteratedDeriv (n + 1) (fun w : ℂ => U w ^ (k + 1)) 0 -
            (n : ℂ) * iteratedDeriv n (fun w : ℂ => U w ^ (k + 1)) 0 := by
        change iteratedDeriv n ((fun z : ℂ => 1 - z) * deriv (fun w => U w ^ (k + 1))) 0 = _
        rw [hleib]
        have hd0 : iteratedDeriv 0 (fun z : ℂ => 1 - z) 0 = 1 := by simp
        have hd1 : iteratedDeriv 1 (fun z : ℂ => 1 - z) 0 = -1 := by
          rw [iteratedDeriv_one]
          have : HasDerivAt (fun z : ℂ => 1 - z) (-1) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
          exact this.deriv
        have hd2 : ∀ i, 2 ≤ i → iteratedDeriv i (fun z : ℂ => 1 - z) 0 = 0 := by
          intro i hi
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rw [show j + 2 = j + 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
          have h1 : deriv (fun z : ℂ => 1 - z) = fun _ => (-1 : ℂ) := by
            ext z
            have : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
              simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
            exact this.deriv
          rw [h1]
          simp
        cases n with
        | zero =>
          simp [hd0, iteratedDeriv_succ']
        | succ m =>
          rw [𝓚                     , 𝓚                     ]
          have hrest : ∑ x ∈ 𝒲            m,
              ↑((m + 1).choose (x + 1 + 1)) * iteratedDeriv (x + 1 + 1) (fun z : ℂ => 1 - z) 0 *
                iteratedDeriv (m + 1 - (x + 1 + 1)) (deriv fun w => U w ^ (k + 1)) 0 = 0 :=
            𝕚                  fun x _ => by rw [hd2 (x + 1 + 1) (by omega)]; ring
          rw [hrest, zero_add]
          have hc1 : (m + 1).choose 1 = m + 1 := Nat.choose_one_right (m + 1)
          simp only [hd0, hd1, Nat.choose_zero_right, hc1, Nat.sub_zero,
            show m + 1 - 1 = m by omega, 𝔮           , one_mul, mul_neg, mul_one,
            ← iteratedDeriv_succ']
          ring
      have hRHS : iteratedDeriv n (fun z : ℂ => (1 - z) * deriv (fun w => U w ^ (k + 1)) z) 0 =
          ((k + 1 : ℕ) : ℂ) * (u n k : ℂ) := by
        rw [hderiv_eq.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ihk n]
      rw [hLHS] at hRHS
      rw [u_succ_succ, 𝔯           , 𝓳           , 𝓳           , ihn] at *
      push_cast at hRHS ⊢
      linear_combination hRHS

lemma hasSum_w_U_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (w n k : ℂ) * z ^ n) (U z ^ k) := by
  set R_real : ℝ := (‖z‖ + 1) / 2
  have hR_pos : 0 < R_real := by dsimp only [R_real]; linarith [norm_nonneg z]
  have hR_lt : R_real < 1 := by dsimp only [R_real]; linarith
  have hz_lt_R : ‖z‖ < R_real := by dsimp only [R_real]; linarith
  set R : NNReal := ⟨R_real, hR_pos.le⟩
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => U w ^ k) (Metric.closedBall 0 (R : ℝ)) := by
    refine (differentiableOn_U.pow k).mono ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw hR_lt
  have hfps := hdiff.hasFPowerSeriesOnBall (show (0 : NNReal) < R from hR_pos)
  have hcoeff : ∀ n, (cauchyPowerSeries (fun w : ℂ => U w ^ k) 0 R).coeff n = (w n k : ℂ) := by
    intro n
    have hfac := hfps.factorial_smul (1 : ℂ) n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul] at hfac
    have hit : (iteratedFDeriv ℂ n (fun w : ℂ => U w ^ k) 0) (fun _ => (1 : ℂ)) = (u n k : ℂ) := by
      rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_U_pow_zero]
    rw [hit, nsmul_eq_mul] at hfac
    have hnf : (n.factorial : ℂ) ≠ 0 := 𝓁.mpr                (𝓋                     n)
    unfold w
    push_cast
    exact eq_div_of_mul_eq hnf (by rw [mul_comm]; exact hfac)
  have hz_eball : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact 𝔎.mpr                  hz_lt_R
  have hsum := hfps.hasSum hz_eball
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hcoeff n, smul_eq_mul, mul_comm]

lemma hasSum_w_real (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => w n k * r ^ n) ((-𝒱        (1 - r)) ^ k) := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rw [𝒬                , 𝒪                   hr0]; exact hr1
  have hC := hasSum_w_U_pow k hz
  have hUr : U (r : ℂ) = ((-𝒱        (1 - r) : ℝ) : ℂ) := by
    unfold U
    rw [← 𝓇                 , ← 𝓑                 , ← 𝓧                  (by linarith)]
    simp
  rw [hUr, ← 𝔾                 ] at hC
  have hC' : HasSum (fun n : ℕ => ((w n k * r ^ n : ℝ) : ℂ)) (((-𝒱        (1 - r)) ^ k : ℝ) : ℂ) := by
    refine hC.congr_fun fun n => ?_
    simp
  exact 𝓠.mp                     hC'

/-! ### Section 4: Uniform peak bound `max_k (w n k * r0^n) = O(1 / √n)` -/

/-- Decay constant on the circle `|z| = r0`. -/
def κ : ℝ := r0 ^ 2 / (2 + r0)

def c0 : ℝ := 2 * κ / Real.pi ^ 2

lemma κ_pos : 0 < κ := by
  unfold κ; have := r0_pos; positivity

lemma c0_pos : 0 < c0 := by
  unfold c0; have := κ_pos; positivity

lemma norm_U_circle_le {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I))‖ ≤ 𝒜        (-c0 * θ ^ 2) := by
  set z : ℂ := (r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = r0 := by
    simp [z, 𝒰                            , abs_of_pos r0_pos]
  have hz_lt : ‖z‖ < 1 := by rw [hz_norm]; exact r0_lt_one
  have hr0_lt : ‖(r0 : ℂ)‖ < 1 := by
    rw [𝒬                , 𝒪                   r0_pos.le]; exact r0_lt_one
  have hsum_z := 𝒿                                   hz_lt
  have hsum_r := 𝒿                                   hr0_lt
  change HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (U z) at hsum_z
  change HasSum (fun n : ℕ => (r0 : ℂ) ^ n / (n : ℂ)) (U (r0 : ℂ)) at hsum_r
  have htail_z := (hasSum_nat_add_iff' 3).mpr hsum_z
  have htail_r := (hasSum_nat_add_iff' 3).mpr hsum_r
  have hsum_tail_r_real : HasSum (fun j : ℕ => r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ))
      (1 - (r0 + r0 ^ 2 / 2)) := by
    have h1 : U (r0 : ℂ) - ∑ i ∈ 𝒲            3, (r0 : ℂ) ^ i / (i : ℂ) =
        ((1 - (r0 + r0 ^ 2 / 2) : ℝ) : ℂ) := by
      rw [U_r0, 𝒴                    , 𝒴                    , 𝓌                   ]
      push_cast; simp
    rw [h1] at htail_r
    have htail_r' : HasSum (fun j : ℕ => ((r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ) : ℝ) : ℂ))
        (((1 - (r0 + r0 ^ 2 / 2) : ℝ) : ℂ)) := by
      refine htail_r.congr_fun fun j => ?_
      push_cast; rfl
    exact 𝓠.mp                     htail_r'
  have hUz_eq : U z = (z + z ^ 2 / 2) + ∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ) := by
    have hfin : ∑ i ∈ 𝒲            3, z ^ i / (i : ℂ) = z + z ^ 2 / 2 := by
      rw [𝒴                    , 𝒴                    , 𝓌                   ]
      simp
    rw [htail_z.tsum_eq, hfin]
    ring
  have htail_norm : ‖∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ ≤ 1 - (r0 + r0 ^ 2 / 2) := by
    have hnorm_eq : ∀ j : ℕ, ‖z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ = r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ) := by
      intro j
      rw [norm_div, norm_pow, hz_norm, 𝔉                   ]
    calc ‖∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖
        ≤ ∑' j : ℕ, ‖z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (hsum_tail_r_real.summable.congr fun j => (hnorm_eq j).symm)
      _ = ∑' j : ℕ, r0 ^ (j + 3) / ((j + 3 : ℕ) : ℝ) := by simp_rw [hnorm_eq]
      _ = 1 - (r0 + r0 ^ 2 / 2) := hsum_tail_r_real.tsum_eq
  have hpair_sq : ‖z + z ^ 2 / 2‖ ^ 2 = r0 ^ 2 + r0 ^ 3 * 𝒳        θ + r0 ^ 4 / 4 := by
    have hfac : z + z ^ 2 / 2 =
        𝒢           ((θ : ℂ) * Complex.I) * ((r0 : ℂ) + ((r0 ^ 2 / 2 : ℝ) : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) := by
      simp only [z]; push_cast; ring
    rw [hfac, norm_mul, 𝒰                            , one_mul]
    rw [𝓴              , 𝓢                   ]
    simp only [𝕖             , 𝕗             , 𝕆             , 𝕊             ,
      𝔹                , 𝕁                , 𝕐                          , 𝕒                          ]
    have hcs : 𝒳        θ ^ 2 + 𝓿        θ ^ 2 = 1 := 𝔊                      θ
    linear_combination (r0 ^ 4 / 4) * hcs
  set A_val : ℝ := r0 + r0 ^ 2 / 2
  set B_val : ℝ := ‖z + z ^ 2 / 2‖
  have hA_pos : 0 < A_val := by dsimp only [A_val]; have := r0_pos; positivity
  have hB_nn : 0 ≤ B_val := norm_nonneg _
  have hB_le_A : B_val ≤ A_val := by
    have hsq : B_val ^ 2 ≤ A_val ^ 2 := by
      dsimp only [A_val, B_val]
      rw [hpair_sq]
      have hcos : 𝒳        θ ≤ 1 := 𝓹               θ
      have := r0_pos
      nlinarith [pow_pos r0_pos 3]
    nlinarith
  have hdiff_ge : κ * (1 - 𝒳        θ) ≤ A_val - B_val := by
    have hprod : (A_val - B_val) * (A_val + B_val) = r0 ^ 3 * (1 - 𝒳        θ) := by
      have : A_val ^ 2 - B_val ^ 2 = r0 ^ 3 * (1 - 𝒳        θ) := by
        dsimp only [A_val, B_val]; rw [hpair_sq]; ring
      linarith
    have hAB_pos : 0 < A_val + B_val := by linarith
    have hAB_le : A_val + B_val ≤ 2 * A_val := by linarith
    have hcos_nn : 0 ≤ 1 - 𝒳        θ := by linarith [𝓹               θ]
    have h1 : r0 ^ 3 * (1 - 𝒳        θ) / (2 * A_val) ≤ r0 ^ 3 * (1 - 𝒳        θ) / (A_val + B_val) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg r0_pos.le 3) hcos_nn) hAB_pos hAB_le
    have h2 : r0 ^ 3 * (1 - 𝒳        θ) / (A_val + B_val) = A_val - B_val := by
      rw [← hprod]; field_simp [hAB_pos.ne']
    have h3 : r0 ^ 3 * (1 - 𝒳        θ) / (2 * A_val) = κ * (1 - 𝒳        θ) := by
      unfold κ A_val
      have hr0 : r0 ≠ 0 := r0_pos.ne'
      have h2r0 : 2 + r0 ≠ 0 := by linarith [r0_pos]
      field_simp
    linarith
  have hU_le : ‖U z‖ ≤ 1 - κ * (1 - 𝒳        θ) := by
    calc ‖U z‖ = ‖(z + z ^ 2 / 2) + ∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ := by rw [hUz_eq]
      _ ≤ B_val + ‖∑' j : ℕ, z ^ (j + 3) / ((j + 3 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ ≤ B_val + (1 - A_val) := by linarith [htail_norm]
      _ = 1 - (A_val - B_val) := by ring
      _ ≤ 1 - κ * (1 - 𝒳        θ) := by linarith
  have hcos_quad : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - 𝒳        θ := by
    have := 𝕻                              hθ
    linarith
  have hc0_le : c0 * θ ^ 2 ≤ κ * (1 - 𝒳        θ) := by
    have : c0 * θ ^ 2 = κ * (2 / Real.pi ^ 2 * θ ^ 2) := by unfold c0; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hcos_quad κ_pos.le
  calc ‖U z‖ ≤ 1 - κ * (1 - 𝒳        θ) := hU_le
    _ ≤ 1 - c0 * θ ^ 2 := by linarith
    _ = -c0 * θ ^ 2 + 1 := by ring
    _ ≤ 𝒜        (-c0 * θ ^ 2) := 𝓐                   _

lemma w_mul_r0_pow_le_integral (n k : ℕ) :
    2 * Real.pi * (w n k * r0 ^ n) ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I))‖ ^ k := by
  let F : ℕ → ℝ → ℂ := fun j θ =>
    (w j k : ℂ) * ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) ^ j *
      𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))
  let bound : ℕ → ℝ → ℝ := fun j _ => w j k * r0 ^ j
  have hsum_bound : HasSum (fun j => w j k * r0 ^ j) 1 := by
    have h := hasSum_w_real k r0_pos.le r0_lt_one
    rwa [one_sub_r0, 𝓒           , neg_neg, one_pow] at h
  have hnorm_F : ∀ j θ, ‖F j θ‖ = w j k * r0 ^ j := by
    intro j θ
    simp only [F, norm_mul, norm_pow, 𝒬                , 𝒪                   (w_nonneg j k),
      𝒪                   r0_pos.le, 𝒰                            , mul_one]
    have hexp : ‖𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have : -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, 𝒰                            ]
    rw [hexp, mul_one]
  have hdom : HasSum (fun j => ∫ θ in (-Real.pi)..Real.pi, F j θ)
      (∫ θ in (-Real.pi)..Real.pi,
        U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) ^ k *
          𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    · intro j
      exact 𝒸                           fun θ _ => (hnorm_F j θ).le
    · exact 𝒸                           fun _ _ => hsum_bound.summable
    · simp_rw [bound, hsum_bound.tsum_eq]
      exact intervalIntegrable_const
    · refine 𝒸                           fun θ _ => ?_
      have hz : ‖(r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)‖ < 1 := by
        simp [𝒰                            , abs_of_pos r0_pos, r0_lt_one]
      exact (hasSum_w_U_pow k hz).mul_right _
  have hint_F : ∀ j : ℕ,
      ∫ θ in (-Real.pi)..Real.pi, F j θ =
        if j = n then ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) else 0 := by
    intro j
    have hrew : ∀ θ : ℝ,
        F j θ = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
          𝒢           ((((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      intro θ
      simp only [F]
      rw [mul_pow, ← 𝔍                  ]
      calc (w j k : ℂ) * ((r0 : ℂ) ^ j * 𝒢           ((j : ℂ) * ((θ : ℂ) * Complex.I))) *
              𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))
          = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
              (𝒢           ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
                𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by ring
        _ = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
              𝒢           ((j : ℂ) * ((θ : ℂ) * Complex.I) + -((n : ℂ) * (θ : ℂ) * Complex.I)) := by
              rw [← 𝓙              ]
        _ = ((w j k : ℂ) * (r0 : ℂ) ^ j) *
              𝒢           ((((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
              congr 2; push_cast; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    split_ifs with hjn
    · subst hjn
      simp only [sub_self, 𝔭            , zero_mul, 𝔘               ,
        intervalIntegral.integral_const, 𝔑                , mul_one]
      push_cast; ring
    · set d : ℂ := (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I
      have hd : d ≠ 0 :=
        mul_ne_zero (𝔧.mpr                (by omega)) Complex.I_ne_zero
      rw [integral_exp_mul_complex hd]
      have hper : 𝒢           (d * (Real.pi : ℂ)) = 𝒢           (d * ((-Real.pi : ℝ) : ℂ)) := by
        have hdiff : d * (Real.pi : ℂ) =
            d * ((-Real.pi : ℝ) : ℂ) + (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [d]; push_cast; ring
        rw [hdiff, 𝓙              , 𝓪                                ((j : ℤ) - (n : ℤ)), mul_one]
      rw [hper, sub_self, zero_div, mul_zero]
  have heq : ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) ^ k *
          𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
    have hsingle : HasSum (fun j : ℕ => if j = n then ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) else 0)
        ((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ) := hasSum_ite_eq n _
    have hdom' := hdom.congr_fun fun j => (hint_F j).symm
    exact hsingle.unique hdom'
  have hnn : 0 ≤ 2 * Real.pi * (w n k * r0 ^ n) := by
    have := 𝓈          ; have := r0_pos; have := w_nonneg n k; positivity
  calc 2 * Real.pi * (w n k * r0 ^ n)
      = ‖((2 * Real.pi * (w n k * r0 ^ n) : ℝ) : ℂ)‖ := by
        rw [𝒬                , 𝒪                   hnn]
    _ = ‖∫ θ in (-Real.pi)..Real.pi,
          U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) ^ k *
            𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ := by rw [heq]
    _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          ‖U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) ^ k *
            𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith [𝓈          ])
    _ = ∫ θ in (-Real.pi)..Real.pi,
          ‖U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I))‖ ^ k := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [norm_mul, norm_pow]
        have hexp : ‖𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
          have : -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, 𝒰                            ]
        rw [hexp, mul_one]

lemma integral_exp_neg_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ θ in (-Real.pi)..Real.pi, 𝒜        (-a * θ ^ 2) ≤ Real.pi / 𝒩         a := by
  have hsa : 0 < 𝒩         a := 𝓨.mpr             ha
  have hle : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, 𝒜        (-a * θ ^ 2) ≤ (1 + a * θ ^ 2)⁻¹ := by
    intro θ _
    have h1 : 1 + a * θ ^ 2 ≤ 𝒜        (a * θ ^ 2) := by
      linarith [𝓐                   (a * θ ^ 2)]
    have hpos : 0 < 1 + a * θ ^ 2 := by positivity
    rw [show -a * θ ^ 2 = -(a * θ ^ 2) by ring, 𝓉           ]
    exact inv_anti₀ hpos h1
  have hcont_inv : Continuous (fun θ : ℝ => (1 + a * θ ^ 2)⁻¹) :=
    (by fun_prop : Continuous (fun θ : ℝ => 1 + a * θ ^ 2)).inv₀ fun θ => by positivity
  have hint_le :
      ∫ θ in (-Real.pi)..Real.pi, 𝒜        (-a * θ ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, (1 + a * θ ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith [𝓈          ]) ?_ ?_ fun θ hθ => hle θ (by
      rw [Set.uIcc_of_le (by linarith [𝓈          ])]; exact hθ)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact hcont_inv.intervalIntegrable _ _
  have hFTC :
      ∫ θ in (-Real.pi)..Real.pi, (1 + a * θ ^ 2)⁻¹ =
        (𝒩         a)⁻¹ * 𝓏           (𝒩         a * Real.pi) -
          (𝒩         a)⁻¹ * 𝓏           (𝒩         a * (-Real.pi)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => (𝒩         a)⁻¹ * 𝓏           (𝒩         a * θ)) ?_
      (hcont_inv.intervalIntegrable _ _)
    intro θ _
    have h1 : HasDerivAt (fun x => 𝒩         a * x) (𝒩         a) θ := by
      simpa using (hasDerivAt_id θ).const_mul (𝒩         a)
    have h2 : HasDerivAt (fun x => 𝓏           (𝒩         a * x))
        ((1 + (𝒩         a * θ) ^ 2)⁻¹ * 𝒩         a) θ :=
      ((𝕺                      (𝒩         a * θ)).comp θ h1).congr_deriv (by rw [one_div])
    have h3 : HasDerivAt (fun x => (𝒩         a)⁻¹ * 𝓏           (𝒩         a * x))
        ((𝒩         a)⁻¹ * ((1 + (𝒩         a * θ) ^ 2)⁻¹ * 𝒩         a)) θ :=
      h2.const_mul (𝒩         a)⁻¹
    refine h3.congr_deriv ?_
    have hsq : (𝒩         a * θ) ^ 2 = a * θ ^ 2 := by
      rw [mul_pow, 𝕭            ha.le]
    rw [hsq]
    field_simp [hsa.ne']
  calc ∫ θ in (-Real.pi)..Real.pi, 𝒜        (-a * θ ^ 2)
      ≤ ∫ θ in (-Real.pi)..Real.pi, (1 + a * θ ^ 2)⁻¹ := hint_le
    _ = (𝒩         a)⁻¹ * (𝓏           (𝒩         a * Real.pi) - 𝓏           (𝒩         a * (-Real.pi))) := by
        rw [hFTC]; ring
    _ ≤ (𝒩         a)⁻¹ * (Real.pi / 2 - (-(Real.pi / 2))) := by
        gcongr
        · exact (𝕼                         _).le
        · exact (𝕳                             _).le
    _ = Real.pi / 𝒩         a := by ring

lemma w_mul_r0_pow_le_inv_sqrt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    w n k * r0 ^ n ≤ 1 / (2 * 𝒩         c0 * 𝒩         (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := 𝓆.mpr            hk
  have h1 := w_mul_r0_pow_le_integral n k
  have h2 :
      ∫ θ in (-Real.pi)..Real.pi, ‖U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I))‖ ^ k ≤
        ∫ θ in (-Real.pi)..Real.pi, 𝒜        (-(c0 * k) * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [𝓈          ]) ?_ ?_ fun θ hθ => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have hcont_U : Continuous (fun θ : ℝ => U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I))) := by
        refine differentiableOn_U.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        rw [Metric.mem_ball, dist_zero_right]
        simp [𝒰                            , abs_of_pos r0_pos, r0_lt_one]
      exact (hcont_U.norm).pow k
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have habs : |θ| ≤ Real.pi := abs_le.mpr hθ
      have hU := norm_U_circle_le habs
      calc ‖U ((r0 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I))‖ ^ k
          ≤ (𝒜        (-c0 * θ ^ 2)) ^ k := pow_le_pow_left₀ (norm_nonneg _) hU k
        _ = 𝒜        ((k : ℝ) * (-c0 * θ ^ 2)) := (𝓵                _ k).symm
        _ = 𝒜        (-(c0 * (k : ℝ)) * θ ^ 2) := by ring_nf
  have h3 := integral_exp_neg_sq_le (a := c0 * (k : ℝ)) (mul_pos c0_pos hk_pos)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcomb : 2 * Real.pi * (w n k * r0 ^ n) ≤ Real.pi / 𝒩         (c0 * (k : ℝ)) :=
    le_trans h1 (le_trans h2 h3)
  rw [𝕩             c0_pos.le] at hcomb
  have hdiv := (le_div_iff₀' hpi).mpr hcomb
  calc w n k * r0 ^ n ≤ (Real.pi / (𝒩         c0 * 𝒩         (k : ℝ))) / (2 * Real.pi) := hdiv
    _ = 1 / (2 * 𝒩         c0 * 𝒩         (k : ℝ)) := by
        have hpi0 : Real.pi ≠ 0 := 𝓈.ne'          
        field_simp [hpi0]

/-- Geometric decay base for small `k`: `q0 = (4/5)^(1/5) < 1`. -/
def q0 : ℝ := (4 / 5 : ℝ) ^ (1 / 5 : ℝ)

lemma q0_pos : 0 < q0 := by unfold q0; positivity

lemma q0_lt_one : q0 < 1 := by
  unfold q0
  exact 𝕱                (by norm_num) (by norm_num) (by norm_num)

lemma w_mul_r0_pow_small_k {n k : ℕ} (hkn : 5 * k ≤ n) :
    w n k * r0 ^ n ≤ q0 ^ n := by
  set r1 : ℝ := 1 - 𝒜        (-3 / 2)
  have hr1_pos : 0 < r1 := by
    unfold r1
    have : 𝒜        (-3 / 2 : ℝ) < 𝒜        0 := 𝔥.mpr               (by norm_num)
    simp only [𝔫            ] at this
    linarith
  have hr1_lt : r1 < 1 := by unfold r1; linarith [𝒵            (-3 / 2 : ℝ)]
  have hsum := hasSum_w_real k hr1_pos.le hr1_lt
  have h1r1 : 1 - r1 = 𝒜        (-3 / 2) := by unfold r1; ring
  rw [h1r1, 𝓒           ] at hsum
  have hterm : w n k * r1 ^ n ≤ (3 / 2 : ℝ) ^ k := by
    have hle := hsum.summable.le_tsum n (fun j _ => mul_nonneg (w_nonneg j k) (pow_nonneg hr1_pos.le j))
    rw [hsum.tsum_eq, show (-(-3 / 2 : ℝ)) = 3 / 2 by ring] at hle
    exact hle
  have hbase : w n k * r0 ^ n ≤ (3 / 2 : ℝ) ^ k * (r0 / r1) ^ n := by
    have hmul : w n k * r0 ^ n = (w n k * r1 ^ n) * (r0 / r1) ^ n := by
      rw [div_pow]; field_simp [hr1_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hterm (pow_nonneg (div_nonneg r0_pos.le hr1_pos.le) n)
  have hr0_ub : r0 < 0.64 := by
    unfold r0
    have he := 𝔙                 
    rw [𝓉           ]
    have hinv : (2.72 : ℝ)⁻¹ < (𝒜        1)⁻¹ :=
      inv_strictAnti₀ (𝒵            1) (by linarith)
    linarith
  have hr1_lb : 0.75 < r1 := by
    unfold r1
    have he := 𝓫                 
    have he3 : (16 : ℝ) < 𝒜        3 := by
      have : 𝒜        3 = 𝒜        1 ^ 3 := by rw [← 𝓵               ]; norm_num
      have hpow : (2.7 : ℝ) ^ 3 < 𝒜        1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at hpow
      linarith
    have he32 : (4 : ℝ) < 𝒜        (3 / 2 : ℝ) := by
      have hsq : 𝒜        (3 / 2 : ℝ) ^ 2 = 𝒜        3 := by
        rw [sq, ← 𝓃           ]; norm_num
      nlinarith [𝒵            (3 / 2 : ℝ)]
    have hinv : 𝒜        (-3 / 2 : ℝ) < (4 : ℝ)⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, 𝓉           ]
      exact inv_strictAnti₀ (by norm_num) he32
    linarith
  have hratio : r0 / r1 < 0.86 := by
    rw [div_lt_iff₀ hr1_pos]
    linarith
  have h5_lt : (3 / 2 : ℝ) * (r0 / r1) ^ 5 ≤ 4 / 5 := by
    have hpow : (r0 / r1) ^ 5 ≤ (0.86 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (div_nonneg r0_pos.le hr1_pos.le) hratio.le 5
    norm_num at hpow ⊢
    linarith
  have hpow5 : (w n k * r0 ^ n) ^ 5 ≤ (q0 ^ n) ^ 5 := by
    have hq5 : q0 ^ 5 = 4 / 5 := by
      unfold q0
      rw [← 𝕯                , ← 𝕰             (by norm_num)]
      norm_num
    calc (w n k * r0 ^ n) ^ 5
        ≤ ((3 / 2 : ℝ) ^ k * (r0 / r1) ^ n) ^ 5 :=
          pow_le_pow_left₀ (mul_nonneg (w_nonneg n k) (pow_nonneg r0_pos.le n)) hbase 5
      _ = (3 / 2 : ℝ) ^ (5 * k) * ((r0 / r1) ^ 5) ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm n 5]
      _ ≤ (3 / 2 : ℝ) ^ n * ((r0 / r1) ^ 5) ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkn)
            (pow_nonneg (pow_nonneg (div_nonneg r0_pos.le hr1_pos.le) 5) n)
      _ = ((3 / 2 : ℝ) * (r0 / r1) ^ 5) ^ n := (mul_pow _ _ n).symm
      _ ≤ (4 / 5 : ℝ) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg r0_pos.le hr1_pos.le) 5)) h5_lt n
      _ = (q0 ^ 5) ^ n := by rw [hq5]
      _ = (q0 ^ n) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
  by_contra hgt
  have hgt' : q0 ^ n < w n k * r0 ^ n := not_le.mp hgt
  have : (q0 ^ n) ^ 5 < (w n k * r0 ^ n) ^ 5 :=
    pow_lt_pow_left₀ hgt' (pow_nonneg q0_pos.le n) (by norm_num)
  linarith

/-- Uniform upper bound on `max_k (w n k * r0^n)`. -/
def Mmax (n : ℕ) : ℝ :=
  max (1 / (2 * 𝒩         c0 * 𝒩         ((n : ℝ) / 5))) (q0 ^ n)

lemma w_mul_r0_pow_le_Mmax {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    w n k * r0 ^ n ≤ Mmax n := by
  unfold Mmax
  by_cases hkn : 5 * k ≤ n
  · exact le_trans (w_mul_r0_pow_small_k hkn) (le_max_right _ _)
  · have hgt : n < 5 * k := not_le.mp hkn
    have hk1 : 1 ≤ k := by omega
    have h1 := w_mul_r0_pow_le_inv_sqrt n hk1
    have hsq : 𝒩         ((n : ℝ) / 5) ≤ 𝒩         (k : ℝ) := by
      refine 𝕪                 ?_
      have : (n : ℝ) < 5 * (k : ℝ) := by exact_mod_cast hgt
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) / 5 := by
      have : (0 : ℝ) < n := 𝓆.mpr            hn
      positivity
    refine le_trans h1 (le_trans ?_ (le_max_left _ _))
    have hc0 := c0_pos
    gcongr

lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ) ≤ 1 + 𝒱        (n : ℝ) := by
  induction n, hn using 𝓎                with
  | base => simp
  | succ m hm ih =>
    have hsplit : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
      ext x; simp only [𝒥             , 𝓭                ]; omega
    rw [hsplit, 𝔗                 (by simp)]
    have hm_pos : (0 : ℝ) < m := 𝓆.mpr            hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ 𝒱        ((m : ℝ) + 1) - 𝒱        (m : ℝ) := by
      have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 𝒜        (-(1 / ((m : ℝ) + 1))) := by
        have := 𝓐                   (-(1 / ((m : ℝ) + 1)))
        have hrew : -(1 / ((m : ℝ) + 1)) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
        linarith
      have hlog := 𝕶               (by positivity) h1
      rw [𝕷            hm_pos.ne' hm1_pos.ne', 𝓒           ] at hlog
      linarith
    push_cast
    linarith

lemma tendsto_harmonic_mul_Mmax :
    Tendsto (fun n : ℕ => (∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 + 𝒱        (n : ℝ)) * (1 / (2 * 𝒩         c0 * 𝒩         ((n : ℝ) / 5))))
      atTop (nhds 0) := by
    have hlog : Tendsto (fun x : ℝ => 𝒱        x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      exact h.tendsto_div_nhds_zero
    have hinv : Tendsto (fun x : ℝ => 1 / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have hsum : Tendsto (fun x : ℝ => (1 + 𝒱        x) / x ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      simpa [add_div] using hinv.add hlog
    have hnat : Tendsto (fun n : ℕ => (1 + 𝒱        (n : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      hsum.comp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun n : ℕ => (𝒩         5 / (2 * 𝒩         c0)) *
        ((1 + 𝒱        (n : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa using hnat.const_mul (𝒩         5 / (2 * 𝒩         c0))
    refine hconst.congr' ?_
    filter_upwards [𝒷                          1] with n hn
    have hn_pos : (0 : ℝ) < n := 𝓆.mpr            hn
    rw [𝕬             hn_pos.le, ← 𝕫                ]
    have hs5 : 𝒩         5 ≠ 0 := (𝓨.mpr             (by norm_num)).ne'
    have hsc0 : 𝒩         c0 ≠ 0 := (𝓨.mpr             c0_pos).ne'
    have hsn : 𝒩         (n : ℝ) ≠ 0 := (𝓨.mpr             hn_pos).ne'
    field_simp [hs5, hsc0, hsn]
  have h2 : Tendsto (fun n : ℕ => (1 + 𝒱        (n : ℝ)) * q0 ^ n) atTop (nhds 0) := by
    have hq_pos := q0_pos
    have hq_lt := q0_lt_one
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) * q0 ^ n) atTop (nhds 0) := by
      have := tendsto_pow_const_mul_const_pow_of_lt_one (1 : ℕ) hq_pos.le hq_lt
      simpa using this
    have hq0 : Tendsto (fun n : ℕ => q0 ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt
    have hsum : Tendsto (fun n : ℕ => (1 + (n : ℝ)) * q0 ^ n) atTop (nhds 0) := by
      have := hq0.add hpow
      simpa [add_mul] using this
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [𝒷                          1] with n hn
      have hlog_nn : 0 ≤ 𝒱        (n : ℝ) := 𝓸               (by exact_mod_cast hn)
      positivity
    · filter_upwards [𝒷                          1] with n hn
      have hlog_le : 𝒱        (n : ℝ) ≤ (n : ℝ) := by
        have := 𝕵                          (show (0 : ℝ) < n from 𝓆.mpr            hn)
        linarith
      gcongr
  have hmax : Tendsto (fun n : ℕ => (1 + 𝒱        (n : ℝ)) * Mmax n) atTop (nhds 0) := by
    have hadd : Tendsto (fun n : ℕ =>
        (1 + 𝒱        (n : ℝ)) * (1 / (2 * 𝒩         c0 * 𝒩         ((n : ℝ) / 5))) +
        (1 + 𝒱        (n : ℝ)) * q0 ^ n) atTop (nhds 0) := by
      simpa using h1.add h2
    refine squeeze_zero' ?_ ?_ hadd
    · filter_upwards [𝒷                          1] with n hn
      have hlog_nn : 0 ≤ 𝒱        (n : ℝ) := 𝓸               (by exact_mod_cast hn)
      have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
      positivity
    · filter_upwards [𝒷                          1] with n hn
      have hlog_nn : 0 ≤ 𝒱        (n : ℝ) := 𝓸               (by exact_mod_cast hn)
      have hM_le : Mmax n ≤ 1 / (2 * 𝒩         c0 * 𝒩         ((n : ℝ) / 5)) + q0 ^ n := by
        unfold Mmax
        exact max_le (le_add_of_nonneg_right (pow_nonneg q0_pos.le n))
          (le_add_of_nonneg_left (by positivity))
      calc (1 + 𝒱        (n : ℝ)) * Mmax n
          ≤ (1 + 𝒱        (n : ℝ)) * (1 / (2 * 𝒩         c0 * 𝒩         ((n : ℝ) / 5)) + q0 ^ n) :=
            mul_le_mul_of_nonneg_left hM_le (by linarith)
        _ = _ := by ring
  refine squeeze_zero' ?_ ?_ hmax
  · filter_upwards [𝒷                          1] with n _
    have hsum_nn : 0 ≤ ∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ) :=
      𝓬                 fun m _ => by positivity
    have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
    exact mul_nonneg hsum_nn hM_nn
  · filter_upwards [𝒷                          1] with n hn
    have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log hn) hM_nn

/-! ### Section 5: Unique minimum on unit circle and fixed-`m` asymptotic -/

lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ 𝒜        (-t) := by
  let f : ℝ → ℝ := fun x => 𝒜        (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  let f' : ℝ → ℝ := fun x => -𝒜        (-x) + 1 - x + x ^ 2 / 2
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (𝒜        (-x) - 1 + x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 𝒜        (-y)) (-𝒜        (-x)) x :=
      ((𝔔                   (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => -𝒜        (-y)) (𝒜        (-x)) x :=
      h1.neg.congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ => -𝒜        (-y) + 1 - y) (𝒜        (-x) - 1) x :=
      ((h2.add_const 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h4 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    exact (h3.add h4).congr_deriv (by ring)
  have hf'_mono : MonotoneOn f' (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hf'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf'_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    rw [(hf'_deriv x).deriv]
    linarith [𝓐                   (-x)]
  have hf'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x := by
    intro x hx
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]
    exact hf'_mono 𝓛                hx hx
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 𝒜        (-y)) (-𝒜        (-x)) x :=
      ((𝔔                   (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hc : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      exact ((ha.add hb).sub hc).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp only [f']; ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hf_deriv x).deriv]
    exact hf'_nonneg x (interior_subset hx)
  have hf0 : f 0 = 0 := by simp [f]
  have hft : 0 ≤ f t := by rw [← hf0]; exact hf_mono 𝓛                ht ht
  simp only [f] at hft
  linarith

lemma cos_le_quartic (s : ℝ) : 𝒳        s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → 𝒳        x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 by
    rcases le_total 0 s with hs | hs
    · exact h s hs
    · have h1 := h (-s) (neg_nonneg.mpr hs)
      have h2 : (-s) ^ 2 = s ^ 2 := by ring
      have h4 : (-s) ^ 4 = s ^ 4 := by ring
      rw [𝔬           , h2, h4] at h1
      exact h1
  intro x hx
  let g : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - 𝒳        y
  let g' : ℝ → ℝ := fun y => -y + y ^ 3 / 6 + 𝓿        y
  have hg'_deriv : ∀ y : ℝ, HasDerivAt g' (-1 + y ^ 2 / 2 + 𝒳        y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => -z) (-1) y := hasDerivAt_neg y
    have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y :=
      ((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by ring)
    have h3 : HasDerivAt 𝓿        (𝒳        y) y := 𝕸                   y
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hg'_deriv y).continuousAt.continuousWithinAt)
      (fun y _ => (hg'_deriv y).differentiableAt.differentiableWithinAt) ?_
    intro y _
    rw [(hg'_deriv y).deriv]
    linarith [𝕲                              (x := y)]
  have hg'_nonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ g' y := by
    intro y hy
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono 𝓛                hy hy
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (g' y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-y) y := by
      have ha : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
        ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
      exact (ha.const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (y ^ 3 / 6) y :=
      ((hasDerivAt_pow 4 y).div_const 24).congr_deriv (by ring)
    have h3 : HasDerivAt 𝒳        (-𝓿        y) y := 𝕹                   y
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp only [g']; ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hg_deriv y).continuousAt.continuousWithinAt)
      (fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hg_deriv y).deriv]
    exact hg'_nonneg y (interior_subset hy)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by rw [← hg0]; exact hg_mono 𝓛                hx hx
  simp only [g] at hgx
  linarith

lemma norm_one_sub_exp_neg_gt_r0 {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    r0 < ‖1 - 𝒢           (-z)‖ := by
  set c : ℝ := z.re
  set s : ℝ := z.im
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : 𝕂              z = 1 := by rw [← 𝓴              , hz, one_pow]
    rw [𝓢                   ] at h1
    nlinarith
  have hc_lt : c < 1 := by
    have hc_le : c ≤ 1 := by nlinarith
    refine lt_of_le_of_ne hc_le ?_
    intro hc1
    have hs0 : s = 0 := by nlinarith
    apply hne
    apply 𝕎          
    · simpa [c] using hc1
    · simpa [s] using hs0
  set t : ℝ := 1 - c
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_le : t ≤ 2 := by
    have : -1 ≤ c := by nlinarith
    dsimp only [t]; linarith
  have hs_sq : s ^ 2 = 2 * t - t ^ 2 := by
    have : c = 1 - t := by dsimp only [t]; ring
    rw [this] at hcs
    nlinarith
  have hnorm_sq : ‖1 - 𝒢           (-z)‖ ^ 2 = 1 - 2 * 𝒜        (-c) * 𝒳        s + 𝒜        (-2 * c) := by
    rw [𝓴              , 𝓢                   ]
    simp only [𝔞             , 𝔵             , 𝔟             , 𝔸             ,
      𝕏             , 𝕔             , 𝕃             , 𝕄             , 𝔬           , 𝕮           ]
    have h2 : 𝒜        (-2 * c) = 𝒜        (-c) ^ 2 := by
      rw [sq, ← 𝓃           ]; ring_nf
    have htrig : 𝒳        s ^ 2 + 𝓿        s ^ 2 = 1 := 𝔊                      s
    rw [h2]
    nlinarith
  have hr0_sq : r0 ^ 2 = 1 - 2 * 𝒜        (-1) + 𝒜        (-2) := by
    unfold r0
    have h2 : 𝒜        (-2) = 𝒜        (-1) ^ 2 := by
      rw [sq, ← 𝓃           ]; norm_num
    rw [h2]; ring
  set e1 : ℝ := 𝒜        (-1)
  have he1_lb : 0.367 < e1 := by
    unfold e1
    rw [𝓉           ]
    have he := 𝔙                 
    have hinv : (2.72 : ℝ)⁻¹ < (𝒜        1)⁻¹ :=
      inv_strictAnti₀ (𝒵            1) (by linarith)
    linarith
  have he1_ub : e1 < 0.368 := by
    unfold e1
    rw [𝓉           ]
    have he := 𝓫                 
    have hinv : (𝒜        1)⁻¹ < (2.718 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith)
    linarith
  have hkey : 0 < e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2 * 𝒳        s := by
    by_cases ht15 : t ≤ 3 / 2
    · have hexp_t : 1 + t + t ^ 2 / 2 ≤ 𝒜        t := by
        have h := 𝔁                         ht_pos.le 3
        rw [𝒴                    , 𝒴                    , 𝓌                   ] at h
        norm_num at h
        linarith
      have hexp_nt : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ 𝒜        (-t) := exp_neg_ge_cubic ht_pos.le
      have hcos_s : 𝒳        s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := cos_le_quartic s
      have hlb :
          e1 * (1 + t + t ^ 2 / 2) + (2 - e1) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6) -
            2 * (1 - s ^ 2 / 2 + s ^ 4 / 24)
          ≤ e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2 * 𝒳        s := by
        have he1_pos : 0 < e1 := 𝒵            (-1)
        have h2e1_pos : 0 < 2 - e1 := by linarith
        nlinarith
      have hpoly :
          e1 * (1 + t + t ^ 2 / 2) + (2 - e1) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6) -
            2 * (1 - s ^ 2 / 2 + s ^ 4 / 24)
          = t * (2 * e1 - t / 3 + e1 * t ^ 2 / 6 - t ^ 3 / 12) := by
        have hs4 : s ^ 4 = (2 * t - t ^ 2) ^ 2 := by
          calc s ^ 4 = (s ^ 2) ^ 2 := by ring
            _ = (2 * t - t ^ 2) ^ 2 := by rw [hs_sq]
        rw [hs_sq, hs4]; ring
      have hfac_pos : 0 < 2 * e1 - t / 3 + e1 * t ^ 2 / 6 - t ^ 3 / 12 := by
        by_cases ht1 : t ≤ 1
        · have ht3 : t ^ 3 ≤ 1 := by
            have := pow_le_pow_left₀ ht_pos.le ht1 3
            simpa using this
          have hnn : 0 ≤ e1 * t ^ 2 / 6 := by
            have := 𝒵            (-1); positivity
          linarith only [he1_lb, ht1, ht3, hnn]
        · have ht_ge1 : 1 < t := not_le.mp ht1
          have ht2 : 1 ≤ t ^ 2 := by
            have := pow_le_pow_left₀ zero_le_one ht_ge1.le 2
            simpa using this
          have ht3 : t ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht_pos.le ht15 3
          have he1t2 : 0.367 ≤ e1 * t ^ 2 := by
            calc (0.367 : ℝ) = 0.367 * 1 := (mul_one _).symm
              _ ≤ e1 * t ^ 2 := mul_le_mul he1_lb.le ht2 zero_le_one (𝒵            (-1)).le
          norm_num at ht3
          linarith only [he1_lb, ht15, ht3, he1t2]
      have hprod_pos : 0 < t * (2 * e1 - t / 3 + e1 * t ^ 2 / 6 - t ^ 3 / 12) :=
        mul_pos ht_pos hfac_pos
      linarith only [hlb, hpoly, hprod_pos]
    · have ht_gt : 3 / 2 < t := not_le.mp ht15
      have hexp_t_lb : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 ≤ 𝒜        t := by
        have h := 𝔁                         ht_pos.le 6
        rw [𝒴                    , 𝒴                    , 𝒴                    ,
          𝒴                    , 𝒴                    , 𝓌                   ] at h
        norm_num [Nat.factorial] at h
        linarith only [h]
      have hexp_gt_445 : 4.45 < 𝒜        t := by
        have h1 : (3 / 2 : ℝ) ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht_gt (by norm_num) (by norm_num)
        have h2 : (3 / 2 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ ht_gt (by norm_num) (by norm_num)
        have h3 : (3 / 2 : ℝ) ^ 4 < t ^ 4 := pow_lt_pow_left₀ ht_gt (by norm_num) (by norm_num)
        have h4 : (3 / 2 : ℝ) ^ 5 < t ^ 5 := pow_lt_pow_left₀ ht_gt (by norm_num) (by norm_num)
        norm_num at h1 h2 h3 h4
        linarith only [hexp_t_lb, ht_gt, h1, h2, h3, h4]
      have hfac1 : 0 < 𝒜        t - 1 := by linarith only [hexp_gt_445]
      have hfac2 : 0 < e1 * 𝒜        t - (2 - e1) := by
        have hmul : 0.367 * 4.45 < e1 * 𝒜        t :=
          mul_lt_mul'' he1_lb hexp_gt_445 (by norm_num) (by norm_num)
        linarith only [he1_lb, hmul]
      have hident :
          e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2 =
            𝒜        (-t) * (𝒜        t - 1) * (e1 * 𝒜        t - (2 - e1)) := by
        have hprod : 𝒜        (-t) * 𝒜        t = 1 := by
          rw [← 𝓃           ]; simp
        calc e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2
            = e1 * 𝒜        t * (𝒜        (-t) * 𝒜        t) - 2 * (𝒜        (-t) * 𝒜        t) +
                (2 - e1) * 𝒜        (-t) := by rw [hprod]; ring
          _ = 𝒜        (-t) * (𝒜        t - 1) * (e1 * 𝒜        t - (2 - e1)) := by ring
      have hpos : 0 < e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2 := by
        rw [hident]
        exact mul_pos (mul_pos (𝒵            (-t)) hfac1) hfac2
      linarith [𝓹               s]
  have hdiff_sq :
      𝒜        c * (‖1 - 𝒢           (-z)‖ ^ 2 - r0 ^ 2) =
        e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2 * 𝒳        s := by
    rw [hnorm_sq, hr0_sq]
    have h1 : 𝒜        c * 𝒜        (-c) = 1 := by rw [← 𝓃           ]; simp
    have h2 : 𝒜        c * 𝒜        (-2 * c) = 𝒜        (-c) := by
      rw [← 𝓃           ]; congr 1; ring
    have h3 : 𝒜        (-c) = e1 * 𝒜        t := by
      unfold e1; rw [← 𝓃           ]; congr 1; ring
    have h4 : 𝒜        c * 𝒜        (-1) = 𝒜        (-t) := by
      rw [← 𝓃           ]; congr 1; ring
    have h5 : 𝒜        c * 𝒜        (-2) = e1 * 𝒜        (-t) := by
      unfold e1; rw [← 𝓃           , ← 𝓃           ]; congr 1; ring
    calc 𝒜        c * (1 - 2 * 𝒜        (-c) * 𝒳        s + 𝒜        (-2 * c) -
            (1 - 2 * 𝒜        (-1) + 𝒜        (-2)))
        = -2 * (𝒜        c * 𝒜        (-c)) * 𝒳        s + 𝒜        c * 𝒜        (-2 * c) +
            2 * (𝒜        c * 𝒜        (-1)) - 𝒜        c * 𝒜        (-2) := by ring
      _ = -2 * 1 * 𝒳        s + e1 * 𝒜        t + 2 * 𝒜        (-t) - e1 * 𝒜        (-t) := by
            rw [h1, h2, h3, h4, h5]
      _ = e1 * 𝒜        t + (2 - e1) * 𝒜        (-t) - 2 * 𝒳        s := by ring
  have hsq_lt : r0 ^ 2 < ‖1 - 𝒢           (-z)‖ ^ 2 := by
    have hmul_pos : 0 < 𝒜        c * (‖1 - 𝒢           (-z)‖ ^ 2 - r0 ^ 2) := by
      rw [hdiff_sq]; exact hkey
    have := pos_of_mul_pos_right hmul_pos (𝒵            c).le
    linarith
  nlinarith [r0_pos, norm_nonneg (1 - 𝒢           (-z))]

lemma exists_radius_gt_r0 {s : ℝ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ R : ℝ, r0 < R ∧ R < 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - (s : ℂ) * U z ^ m = 0 → s = 1 ∧ z = (r0 : ℂ) := by
  let P : Polynomial ℂ := 𝔲            ^ m - 𝔳            (s : ℂ)
  have hs_ne : (s : ℂ) ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev : 𝔱               0 P = 0 := by rw [h0]; simp
    simp only [P, 𝔂                  , 𝔃                  , 𝔇                ,
      𝔈                , zero_pow (by omega : m ≠ 0), zero_sub, neg_eq_zero] at hev
    exact hs_ne hev
  let S' : Finset ℂ := P.roots.toFinset.erase 1
  have hS'_gt : ∀ u ∈ S', r0 < ‖1 - 𝒢           (-u)‖ := by
    intro u hu
    have hu_ne : u ≠ 1 := (𝓲.mp                hu).1
    have hu_root : 𝓣                 P u :=
      (𝔀                    hP_ne).mp (𝔄.mp                     (𝓲.mp                hu).2)
    have hum : u ^ m = (s : ℂ) := by
      simp only [𝓣                , P, 𝔂                  , 𝔃                  ,
        𝔇                , 𝔈                , sub_eq_zero] at hu_root
      exact hu_root
    have hnorm_s : ‖(s : ℂ)‖ = 1 := by
      rcases hs with rfl | rfl <;> simp
    have hnorm_u : ‖u‖ = 1 := by
      have hpow : ‖u‖ ^ m = 1 := by rw [← norm_pow, hum, hnorm_s]
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have : ‖u‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg u) (by omega)
        simp at this; linarith
      · have : 1 ^ m < ‖u‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one (by omega)
        simp at this; linarith
    exact norm_one_sub_exp_neg_gt_r0 hnorm_u hu_ne
  have hR_exists : ∃ R : ℝ, r0 < R ∧ R < 1 ∧ ∀ u ∈ S', R ≤ ‖1 - 𝒢           (-u)‖ := by
    by_cases hne : S'.Nonempty
    · let vals := S'.image (fun u => ‖1 - 𝒢           (-u)‖)
      have hvals_ne : vals.Nonempty := hne.image _
      let dmin := vals.min' hvals_ne
      have hdmin_gt : r0 < dmin := by
        have hmem := 𝕞               vals hvals_ne
        rcases 𝓱.mp                hmem with ⟨u, hu, hu_eq⟩
        dsimp only [dmin]
        rw [← hu_eq]
        exact hS'_gt u hu
      refine ⟨min ((r0 + 1) / 2) dmin, lt_min (by linarith [r0_lt_one]) hdmin_gt,
        lt_of_le_of_lt (min_le_left _ _) (by linarith [r0_lt_one]), ?_⟩
      intro u hu
      exact le_trans (min_le_right _ _) (𝕟              vals _ (𝕡                       _ hu))
    · refine ⟨(r0 + 1) / 2, by linarith [r0_lt_one], by linarith [r0_lt_one], ?_⟩
      intro u hu
      exact absurd ⟨u, hu⟩ hne
  obtain ⟨R, hR_gt, hR_lt, hR_le⟩ := hR_exists
  refine ⟨R, hR_gt, hR_lt, ?_⟩
  intro z hz hzero
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_lt1 : ‖z‖ < 1 := lt_trans hz hR_lt
  have h1z_ne : (1 - z) ≠ 0 := 𝓼                         (one_sub_mem_slitPlane hz_lt1)
  have hexp_U : 𝒢           (-U z) = 1 - z := by
    unfold U
    rw [neg_neg, 𝕓               h1z_ne]
  have hz_eq : z = 1 - 𝒢           (-U z) := by rw [hexp_U]; ring
  have hUm : U z ^ m = (s : ℂ) := by
    have hs_sq : (s : ℂ) * (s : ℂ) = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hmul : (s : ℂ) * U z ^ m = 1 := sub_eq_zero.mp hzero |>.symm
    calc U z ^ m = ((s : ℂ) * (s : ℂ)) * U z ^ m := by rw [hs_sq, one_mul]
      _ = (s : ℂ) * ((s : ℂ) * U z ^ m) := by ring
      _ = (s : ℂ) := by rw [hmul, mul_one]
  have hU_root : U z ∈ P.roots.toFinset := by
    rw [𝔄                    , 𝔀                    hP_ne]
    simp [𝓣                , P, hUm]
  have hU_one : U z = 1 := by
    by_contra hne1
    have hmem : U z ∈ S' := 𝓲.mpr                ⟨hne1, hU_root⟩
    have hle := hR_le (U z) hmem
    rw [← hz_eq] at hle
    linarith
  have hs1 : s = 1 := by
    rw [hU_one, one_pow] at hUm
    exact_mod_cast hUm.symm
  have hzr0 : z = (r0 : ℂ) := by
    rw [hz_eq, hU_one]
    unfold r0
    push_cast
    rfl
  exact ⟨hs1, hzr0⟩

lemma norm_U_lt_one_of_lt_r0 {z : ℂ} (hz : ‖z‖ < r0) : ‖U z‖ < 1 := by
  have hz1 : ‖z‖ < 1 := lt_trans hz r0_lt_one
  have hsum_z := 𝒿                                   hz1
  change HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (U z) at hsum_z
  have hsum_r : HasSum (fun n : ℕ => ‖z‖ ^ n / (n : ℝ)) (-𝒱        (1 - ‖z‖)) := by
    have hC := 𝒿                                   (z := (‖z‖ : ℂ)) (by
      rw [𝒬                , 𝒪                   (norm_nonneg z)]; exact hz1)
    have hUr : -𝓰           (1 - (‖z‖ : ℂ)) = ((-𝒱        (1 - ‖z‖) : ℝ) : ℂ) := by
      rw [← 𝓇                 , ← 𝓑                 , ← 𝓧                  (by linarith)]
      simp
    rw [hUr] at hC
    exact 𝓠.mp                     (hC.congr_fun fun n => by push_cast; rfl)
  have hnorm_le : ‖U z‖ ≤ -𝒱        (1 - ‖z‖) := by
    rw [← hsum_z.tsum_eq, ← hsum_r.tsum_eq]
    have hnorm_eq : ∀ n : ℕ, ‖z ^ n / (n : ℂ)‖ = ‖z‖ ^ n / (n : ℝ) := fun n => by
      rw [norm_div, norm_pow, 𝔉                   ]
    calc ‖∑' n : ℕ, z ^ n / (n : ℂ)‖
        ≤ ∑' n : ℕ, ‖z ^ n / (n : ℂ)‖ :=
          norm_tsum_le_tsum_norm (hsum_r.summable.congr fun n => (hnorm_eq n).symm)
      _ = ∑' n : ℕ, ‖z‖ ^ n / (n : ℝ) := by simp_rw [hnorm_eq]
  have hlog_lt : -𝒱        (1 - ‖z‖) < 1 := by
    have h1 : 1 - r0 < 1 - ‖z‖ := by linarith
    have h2 : 𝒱        (1 - r0) < 𝒱        (1 - ‖z‖) :=
      𝔤               (by rw [one_sub_r0]; exact 𝒵            _) h1
    rw [one_sub_r0, 𝓒           ] at h2
    linarith
  exact lt_of_le_of_lt hnorm_le hlog_lt

lemma hasSum_A_gen {s : ℝ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : ‖z‖ < r0) :
    HasSum (fun n : ℕ => (A s m n : ℂ) * z ^ n)
      (((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m)) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz r0_lt_one
  have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  let f : ℕ × ℕ → ℂ := fun p => ((s : ℂ) ^ (p.1 + 1)) * (w p.2 ((p.1 + 1) * m) : ℂ) * z ^ p.2
  have hnorm_f : ∀ p : ℕ × ℕ, ‖f p‖ = w p.2 ((p.1 + 1) * m) * ‖z‖ ^ p.2 := by
    intro ⟨j, n⟩
    simp only [f, norm_mul, norm_pow, hs_norm, one_pow, one_mul,
      𝒬                , 𝒪                   (w_nonneg n _)]
  have hL_lt : -𝒱        (1 - ‖z‖) < 1 := by
    have h1 : 1 - r0 < 1 - ‖z‖ := by linarith
    have h2 : 𝒱        (1 - r0) < 𝒱        (1 - ‖z‖) :=
      𝔤               (by rw [one_sub_r0]; exact 𝒵            _) h1
    rw [one_sub_r0, 𝓒           ] at h2
    linarith
  have hL_nn : 0 ≤ -𝒱        (1 - ‖z‖) := by
    have h1 : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
    have h2 : 𝒱        (1 - ‖z‖) ≤ 0 := 𝕴               (by linarith) h1
    linarith
  have hsumm_norm : Summable (fun p : ℕ × ℕ => ‖f p‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_, ?_⟩
    · intro j
      simp_rw [hnorm_f]
      exact (hasSum_w_real ((j + 1) * m) (norm_nonneg z) hz1).summable
    · have htsum : ∀ j : ℕ, ∑' n : ℕ, ‖f (j, n)‖ = ((-𝒱        (1 - ‖z‖)) ^ m) ^ (j + 1) := by
        intro j
        simp_rw [hnorm_f]
        rw [(hasSum_w_real ((j + 1) * m) (norm_nonneg z) hz1).tsum_eq, ← pow_mul, mul_comm]
      simp_rw [htsum]
      have hbase_lt : (-𝒱        (1 - ‖z‖)) ^ m < 1 := by
        have := pow_lt_pow_left₀ hL_lt hL_nn (by omega : m ≠ 0)
        simpa using this
      have hgeom : Summable (fun j : ℕ => ((-𝒱        (1 - ‖z‖)) ^ m) ^ j) :=
        summable_geometric_of_lt_one (pow_nonneg hL_nn m) hbase_lt
      simpa [pow_succ] using hgeom.mul_right ((-𝒱        (1 - ‖z‖)) ^ m)
  have hsumm : Summable f := hsumm_norm.of_norm
  have hcol : ∀ n : ℕ, ∑' j : ℕ, f (j, n) = (A s m n : ℂ) * z ^ n := by
    intro n
    have hsupp : ∀ j ∉ 𝒲            (n / m), f (j, n) = 0 := by
      intro j hj
      rw [𝒶               , not_lt] at hj
      have hlt : n < (j + 1) * m := by
        have h1 : (n / m + 1) * m ≤ (j + 1) * m := 𝓅                    m (Nat.succ_le_succ hj)
        have h2 : n < (n / m + 1) * m := by
          have := 𝔩               n m
          have := 𝔰          n hm
          nlinarith
        omega
      simp [f, w_eq_zero_of_lt hlt]
    rw [tsum_eq_sum hsupp]
    unfold A
    push_cast
    rw [𝓺             ]
    refine 𝔜               (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [𝒶               ] at hj
      exact 𝒥.mpr              ⟨by omega, by omega⟩
    · intro a _ b _ hab
      dsimp only at hab; omega
    · intro k hk
      rcases 𝒥.mp              hk with ⟨hk1, hkn⟩
      exact ⟨k - 1, 𝒶.mpr                (by omega), by dsimp only; omega⟩
    · intro j _
      simp [f]
  have hrow : ∀ j : ℕ, ∑' n : ℕ, f (j, n) = ((s : ℂ) * U z ^ m) ^ (j + 1) := by
    intro j
    have h1 := (hasSum_w_U_pow ((j + 1) * m) hz1).mul_left ((s : ℂ) ^ (j + 1))
    have h2 : HasSum (fun n : ℕ => f (j, n)) (((s : ℂ) ^ (j + 1)) * U z ^ ((j + 1) * m)) := by
      refine h1.congr_fun fun n => ?_
      simp [f, mul_assoc]
    rw [h2.tsum_eq, mul_pow, ← pow_mul, mul_comm m (j + 1)]
  have hsum_rows : HasSum (fun j : ℕ => ((s : ℂ) * U z ^ m) ^ (j + 1))
      (((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m)) := by
    have hnorm_q : ‖(s : ℂ) * U z ^ m‖ < 1 := by
      rw [norm_mul, hs_norm, one_mul, norm_pow]
      have hU := norm_U_lt_one_of_lt_r0 hz
      have := pow_lt_pow_left₀ hU (norm_nonneg _) (by omega : m ≠ 0)
      simpa using this
    have hg := (hasSum_geometric_of_norm_lt_one hnorm_q).mul_left ((s : ℂ) * U z ^ m)
    have hval : ((s : ℂ) * U z ^ m) * (1 - (s : ℂ) * U z ^ m)⁻¹ =
        ((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m) := by ring
    rw [hval] at hg
    exact hg.congr_fun fun j => pow_succ' _ j
  have hprod_sum : ∑' p : ℕ × ℕ, f p = ((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m) := by
    rw [hsumm.tsum_prod]
    simp_rw [hrow]
    exact hsum_rows.tsum_eq
  have hsumm_row : ∀ j : ℕ, Summable (fun n : ℕ => f (j, n)) := fun j =>
    (hsumm_norm.comp_injective (show 𝓥                  (fun n : ℕ => (j, n)) from
      fun _ _ h => (Prod.mk.inj h).2)).of_norm
  have hsumm_col : ∀ n : ℕ, Summable (fun j : ℕ => f (j, n)) := fun n =>
    (hsumm_norm.comp_injective (show 𝓥                  (fun j : ℕ => (j, n)) from
      fun _ _ h => (Prod.mk.inj h).1)).of_norm
  have hsumm_norm_swap : Summable (fun n : ℕ => ∑' j : ℕ, ‖f (j, n)‖) :=
    ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖f (p.2, p.1)‖) (fun _ => norm_nonneg _)).mp
      (hsumm_norm.comp_injective Prod.swap_injective)).2
  have hsumm_n : Summable (fun n : ℕ => (A s m n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded hsumm_norm_swap fun n => ?_
    rw [← hcol n]
    exact norm_tsum_le_tsum_norm (hsumm_norm.comp_injective (show 𝓥                  (fun j : ℕ => (j, n)) from
      fun _ _ h => (Prod.mk.inj h).1))
  rw [hsumm_n.hasSum_iff]
  calc ∑' n : ℕ, (A s m n : ℂ) * z ^ n
      = ∑' n : ℕ, ∑' j : ℕ, f (j, n) := by simp_rw [hcol]
    _ = ∑' j : ℕ, ∑' n : ℕ, f (j, n) := hsumm.tsum_comm' hsumm_row hsumm_col
    _ = ∑' p : ℕ × ℕ, f p := hsumm.tsum_prod.symm
    _ = ((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m) := hprod_sum

lemma tendsto_r0_pow_mul_A {s : ℝ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => r0 ^ n * A s m n) atTop
      (nhds (if s = 1 then 1 / ((m : ℝ) * (𝒜        1 - 1)) else 0)) := by
  obtain ⟨R_open, hR_gt, hR_lt, hR_poles⟩ := exists_radius_gt_r0 hs hm
  let c_res : ℂ := if s = 1 then 1 / ((m : ℂ) * ((𝒜        1 - 1 : ℝ) : ℂ)) else 0
  let f : ℂ → ℂ := fun z =>
    if z = (r0 : ℂ) then 0
    else ((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m) - c_res / (1 - z / (r0 : ℂ))
  have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0_pos.ne'
  have hdiff_punct : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R_open \ {(r0 : ℂ)}) := by
    intro z hz
    rcases hz with ⟨hz_ball, hz_ne⟩
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz_ball ⊢
      exact lt_trans hz_ball hR_lt
    have hdenom1 : 1 - (s : ℂ) * U z ^ m ≠ 0 := by
      intro h0
      exact hz_ne (hR_poles z hz_ball h0).2
    have hdenom2 : 1 - z / (r0 : ℂ) ≠ 0 := by
      intro h0
      apply hz_ne
      have : z / (r0 : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      exact (div_eq_one_iff_eq hr0_ne).mp this
    have hU_da : DifferentiableAt ℂ U z :=
      differentiableOn_U.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball1)
    have hG_da : DifferentiableAt ℂ
        (fun w => ((s : ℂ) * U w ^ m) / (1 - (s : ℂ) * U w ^ m) - c_res / (1 - w / (r0 : ℂ))) z := by
      refine DifferentiableAt.sub ?_ ?_
      · exact ((hU_da.pow m).const_mul (s : ℂ)).div
          ((differentiableAt_const 1).sub ((hU_da.pow m).const_mul (s : ℂ))) hdenom1
      · exact (differentiableAt_const c_res).div
          ((differentiableAt_const 1).sub (differentiableAt_id.div_const (r0 : ℂ))) hdenom2
    have heq : f =ᶠ[𝓝 z] (fun w => ((s : ℂ) * U w ^ m) / (1 - (s : ℂ) * U w ^ m) - c_res / (1 - w / (r0 : ℂ))) := by
      filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
      simp [f, hw]
    exact (heq.differentiableAt_iff.mpr hG_da).differentiableWithinAt
  have hlittleO : (fun z => f z - f (r0 : ℂ)) =o[𝓝[≠] (r0 : ℂ)] (fun z => (z - (r0 : ℂ))⁻¹) := by
    have hfr0 : f (r0 : ℂ) = 0 := by simp [f]
    simp_rw [hfr0, sub_zero]
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with z hz hinv
      exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hz))]
    have htend : Tendsto (fun z : ℂ => (z - (r0 : ℂ)) * f z) (𝓝[≠] (r0 : ℂ)) (nhds 0) := by
      rcases hs with rfl | rfl
      · -- s = 1: cancel simple pole at z = r0
        have hr0_lt1 : ‖(r0 : ℂ)‖ < 1 := by
          rw [𝒬                , 𝒪                   r0_pos.le]; exact r0_lt_one
        have hU'_r0 : HasDerivAt U ((𝒜        1 : ℝ) : ℂ) (r0 : ℂ) := by
          have h := hasDerivAt_U hr0_lt1
          have hinv : (1 - (r0 : ℂ))⁻¹ = ((𝒜        1 : ℝ) : ℂ) := by
            have h1 : (1 : ℂ) - (r0 : ℂ) = ((𝒜        (-1) : ℝ) : ℂ) := by
              rw [← 𝓇                 , ← 𝓑                 , one_sub_r0]
            rw [h1, ← 𝕀                 , 𝓉           , inv_inv]
          rwa [hinv] at h
        have hUm_deriv : HasDerivAt (fun z : ℂ => U z ^ m) ((m : ℂ) * ((𝒜        1 : ℝ) : ℂ)) (r0 : ℂ) := by
          have h := hU'_r0.pow m
          rw [U_r0, one_pow, mul_one] at h
          exact h
        have hslope : Tendsto (fun z : ℂ => (U z ^ m - 1) / (z - (r0 : ℂ)))
            (𝓝[≠] (r0 : ℂ)) (nhds ((m : ℂ) * ((𝒜        1 : ℝ) : ℂ))) := by
          have h := (hasDerivAt_iff_tendsto_slope.mp hUm_deriv)
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          simp only [slope, vsub_eq_sub, smul_eq_mul, U_r0, one_pow]
          ring
        have hU_cont : Tendsto (fun z : ℂ => U z ^ m) (𝓝[≠] (r0 : ℂ)) (nhds 1) := by
          have h := hUm_deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(r0 : ℂ)}ᶜ))
          simpa [U_r0, one_pow] using h
        have hme_ne : (m : ℂ) * ((𝒜        1 : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero (𝓁.mpr                (by omega)) (Complex.ofReal_ne_zero.mpr (𝒵            1).ne')
        have hterm1 : Tendsto (fun z : ℂ => -U z ^ m / ((U z ^ m - 1) / (z - (r0 : ℂ))))
            (𝓝[≠] (r0 : ℂ)) (nhds (-1 / ((m : ℂ) * ((𝒜        1 : ℝ) : ℂ)))) :=
          (hU_cont.neg).div hslope hme_ne
        have hres_eq : c_res * (r0 : ℂ) = 1 / ((m : ℂ) * ((𝒜        1 : ℝ) : ℂ)) := by
          simp only [c_res, if_true]
          have hre : ((𝒜        1 - 1 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr exp_one_sub_one_pos.ne'
          have hm0 : (m : ℂ) ≠ 0 := 𝓁.mpr                (by omega)
          have he0 : ((𝒜        1 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (𝒵            1).ne'
          have hr0c : (r0 : ℂ) = ((𝒜        1 - 1 : ℝ) : ℂ) / ((𝒜        1 : ℝ) : ℂ) := by
            rw [r0_eq_div]; push_cast; rfl
          rw [hr0c]
          field_simp [hre, hm0, he0]
        have hdiff_lim : Tendsto (fun z : ℂ => -U z ^ m / ((U z ^ m - 1) / (z - (r0 : ℂ))) + c_res * (r0 : ℂ))
            (𝓝[≠] (r0 : ℂ)) (nhds 0) := by
          have h := hterm1.add (tendsto_const_nhds (x := c_res * (r0 : ℂ)))
          have hsum0 : -1 / ((m : ℂ) * ((𝒜        1 : ℝ) : ℂ)) + c_res * (r0 : ℂ) = 0 := by
            rw [hres_eq]; ring
          rwa [hsum0] at h
        refine hdiff_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
            rw [Metric.mem_ball, dist_zero_right, 𝒬                , 𝒪                   r0_pos.le]
            exact hR_gt))] with z hz_ne hz_ball
        have hz_ne' : z ≠ (r0 : ℂ) := hz_ne
        have hz_sub : z - (r0 : ℂ) ≠ 0 := sub_ne_zero.mpr hz_ne'
        have hdenom1 : 1 - U z ^ m ≠ 0 := by
          intro h0; exact hz_ne' (hR_poles z hz_ball (by simpa using h0)).2
        have hdenom1' : U z ^ m - 1 ≠ 0 := by
          intro h0; apply hdenom1; linear_combination -h0
        have hdenom2 : 1 - z / (r0 : ℂ) ≠ 0 := by
          intro h0
          apply hz_ne'
          exact (div_eq_one_iff_eq hr0_ne).mp (sub_eq_zero.mp h0).symm
        simp only [f, hz_ne', if_false, 𝓇                 , one_mul]
        field_simp [hz_sub, hdenom1, hdenom1', hdenom2, hr0_ne]
        ring
      · -- s = -1: holomorphic at r0, so (z - r0) * f z → 0
        have hc0 : c_res = 0 := by dsimp only [c_res]; rw [if_neg (by norm_num)]
        have hr0_ball : (r0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, 𝒬                , 𝒪                   r0_pos.le]
          exact r0_lt_one
        have hU_cont : ContinuousAt U (r0 : ℂ) :=
          (differentiableOn_U.differentiableAt (Metric.isOpen_ball.mem_nhds hr0_ball)).continuousAt
        have hG_cont : Tendsto (fun z : ℂ => ((-1 : ℂ) * U z ^ m) / (1 - (-1 : ℂ) * U z ^ m))
            (𝓝[≠] (r0 : ℂ)) (nhds (((-1 : ℂ) * 1 ^ m) / (1 - (-1 : ℂ) * 1 ^ m))) := by
          have h1 : Tendsto (fun z : ℂ => U z ^ m) (𝓝[≠] (r0 : ℂ)) (nhds (1 ^ m)) := by
            have h := (hU_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(r0 : ℂ)}ᶜ))).pow m
            simpa [U_r0] using h
          refine (h1.const_mul (-1 : ℂ)).div (tendsto_const_nhds.sub (h1.const_mul (-1 : ℂ))) ?_
          norm_num
        have hzr : Tendsto (fun z : ℂ => z - (r0 : ℂ)) (𝓝[≠] (r0 : ℂ)) (nhds 0) := by
          have h := (tendsto_id (x := 𝓝 (r0 : ℂ))).mono_left (nhdsWithin_le_nhds (s := {(r0 : ℂ)}ᶜ))
          simpa using h.sub (tendsto_const_nhds (x := (r0 : ℂ)))
        have hprod := hzr.mul hG_cont
        simp only [zero_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz_ne
        have hz_ne' : z ≠ (r0 : ℂ) := hz_ne
        simp [f, hz_ne', hc0]
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [div_inv_eq_mul, mul_comm]
  -- Apply Riemann's removable singularity theorem on ball 0 R_open
  let H : ℂ → ℂ := 𝔴               f (r0 : ℂ) (limUnder (𝓝[≠] (r0 : ℂ)) f)
  have hr0_mem_open : Metric.ball (0 : ℂ) R_open ∈ 𝓝 (r0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, 𝒬                , 𝒪                   r0_pos.le]
      exact hR_gt)
  have hH_diff_open : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R_open) :=
    𝕕                                                     hr0_mem_open hdiff_punct hlittleO
  -- Restrict to closedBall 0 R_cl with r0 < R_cl < R_open
  set R_cl_real : ℝ := (r0 + R_open) / 2
  have hRcl_gt : r0 < R_cl_real := by dsimp only [R_cl_real]; linarith
  have hRcl_pos : 0 < R_cl_real := lt_trans r0_pos hRcl_gt
  have hRcl_lt : R_cl_real < R_open := by dsimp only [R_cl_real]; linarith
  let R_cl : NNReal := ⟨R_cl_real, hRcl_pos.le⟩
  have hH_diff_cl : DifferentiableOn ℂ H (Metric.closedBall (0 : ℂ) (R_cl : ℝ)) := by
    refine hH_diff_open.mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hRcl_lt
  have hfps_H := hH_diff_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < R_cl from hRcl_pos)
  -- Identify the Taylor coefficients of H on ball 0 r0
  let a_seq : ℕ → ℂ := fun n => (A s m n : ℂ) - c_res * (r0 : ℂ)⁻¹ ^ n
  have ha_hasSum : ∀ z : ℂ, ‖z‖ < r0 → HasSum (fun n : ℕ => a_seq n * z ^ n) (H z) := by
    intro z hz
    have hzne : z ≠ (r0 : ℂ) := by
      intro h0
      rw [h0, 𝒬                , 𝒪                   r0_pos.le] at hz
      exact lt_irrefl _ hz
    have hHz : H z = ((s : ℂ) * U z ^ m) / (1 - (s : ℂ) * U z ^ m) - c_res / (1 - z / (r0 : ℂ)) := by
      simp [H, f, hzne]
    rw [hHz]
    have h1 := hasSum_A_gen hs hm hz
    have h2 : HasSum (fun n : ℕ => c_res * (r0 : ℂ)⁻¹ ^ n * z ^ n) (c_res / (1 - z / (r0 : ℂ))) := by
      have hq : ‖z / (r0 : ℂ)‖ < 1 := by
        rw [norm_div, 𝒬                , 𝒪                   r0_pos.le, div_lt_one r0_pos]
        exact hz
      have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left c_res
      have hval : c_res * (1 - z / (r0 : ℂ))⁻¹ = c_res / (1 - z / (r0 : ℂ)) := by ring
      rw [hval] at hg
      refine hg.congr_fun fun n => ?_
      rw [div_pow, div_eq_mul_inv, inv_pow]; ring
    simpa [a_seq, sub_mul] using h1.sub h2
  -- Identify the Taylor coefficients of H via Fourier orthogonality on |z| = r0 / 2
  let b_seq : ℕ → ℂ := fun n => (cauchyPowerSeries H 0 R_cl).coeff n
  have hb_hasSum : ∀ z : ℂ, ‖z‖ < R_cl_real → HasSum (fun n : ℕ => b_seq n * z ^ n) (H z) := by
    intro z hz
    have hz_eball : z ∈ Metric.eball (0 : ℂ) (R_cl : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact 𝔎.mpr                  hz
    have hs_H := hfps_H.hasSum hz_eball
    simp only [zero_add] at hs_H
    refine hs_H.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hcoeff_eq : ∀ n : ℕ, b_seq n = a_seq n := by
    let r2 : ℝ := r0 / 2
    let r3 : ℝ := 3 * r0 / 4
    have hr2_pos : 0 < r2 := by unfold r2; linarith [r0_pos]
    have hr2_lt_r3 : r2 < r3 := by unfold r2 r3; linarith [r0_pos]
    have hr3_lt_r0 : r3 < r0 := by unfold r3; linarith [r0_pos]
    have hr3_pos : 0 < r3 := lt_trans hr2_pos hr2_lt_r3
    have hr3_lt_Rcl : r3 < R_cl_real := lt_trans hr3_lt_r0 hRcl_gt
    -- Summability of ‖b_seq j - a_seq j‖ * r2^j
    have hsum_d_norm : Summable (fun j : ℕ => ‖b_seq j - a_seq j‖ * r2 ^ j) := by
      have hba_r3 : Summable (fun j : ℕ => (b_seq j - a_seq j) * (r3 : ℂ) ^ j) := by
        have hb3 := (hb_hasSum (r3 : ℂ) (by
          rw [𝒬                , 𝒪                   hr3_pos.le]; exact hr3_lt_Rcl)).summable
        have ha3 := (ha_hasSum (r3 : ℂ) (by
          rw [𝒬                , 𝒪                   hr3_pos.le]; exact hr3_lt_r0)).summable
        simpa [sub_mul] using hb3.sub ha3
      have htend0 : Tendsto (fun j : ℕ => ‖b_seq j - a_seq j‖ * r3 ^ j) atTop (nhds 0) := by
        have h := (hba_r3.tendsto_cofinite_zero.mono_left 𝔏.symm.le                    ).norm
        rw [norm_zero] at h
        refine h.congr fun j => ?_
        rw [norm_mul, norm_pow, 𝒬                , 𝒪                   hr3_pos.le]
      have hev : ∀ᶠ j in atTop, ‖b_seq j - a_seq j‖ * r3 ^ j ≤ 1 := by
        have hball := htend0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        filter_upwards [hball] with j hj
        rw [𝓓           , sub_zero, abs_of_nonneg (by positivity)] at hj
        exact hj.le
      obtain ⟨N, hN⟩ := 𝓘.mp                       hev
      have hgeom : Summable (fun j : ℕ => (r2 / r3) ^ j) :=
        summable_geometric_of_lt_one (by positivity) ((div_lt_one hr3_pos).mpr hr2_lt_r3)
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
        ((summable_nat_add_iff N).mpr hgeom)
      have hj := hN (j + N) (by omega)
      calc ‖b_seq (j + N) - a_seq (j + N)‖ * r2 ^ (j + N)
          = (‖b_seq (j + N) - a_seq (j + N)‖ * r3 ^ (j + N)) * (r2 / r3) ^ (j + N) := by
              rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr3_pos.ne']
        _ ≤ 1 * (r2 / r3) ^ (j + N) := mul_le_mul_of_nonneg_right hj (by positivity)
        _ = (r2 / r3) ^ (j + N) := one_mul _
    intro n
    let F : ℕ → ℝ → ℂ := fun j θ =>
      (b_seq j - a_seq j) * ((r2 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)) ^ j *
        𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))
    have hnorm_F : ∀ j θ, ‖F j θ‖ = ‖b_seq j - a_seq j‖ * r2 ^ j := by
      intro j θ
      simp only [F, norm_mul, norm_pow, 𝒬                , 𝒪                   hr2_pos.le,
        𝒰                            , mul_one]
      have hexp : ‖𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
        have : -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, 𝒰                            ]
      rw [hexp, mul_one]
    have hdom : HasSum (fun j => ∫ θ in (-Real.pi)..Real.pi, F j θ)
        (∫ _θ in (-Real.pi)..Real.pi, (0 : ℂ)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun j _ => ‖b_seq j - a_seq j‖ * r2 ^ j) ?_ ?_ ?_ ?_ ?_
      · intro j
        exact Continuous.aestronglyMeasurable (by unfold F; fun_prop)
      · intro j
        exact 𝒸                           fun θ _ => (hnorm_F j θ).le
      · exact 𝒸                           fun _ _ => hsum_d_norm
      · exact intervalIntegrable_const
      · refine 𝒸                           fun θ _ => ?_
        set z : ℂ := (r2 : ℂ) * 𝒢           ((θ : ℂ) * Complex.I)
        have hz_norm : ‖z‖ = r2 := by
          simp [z, 𝒰                            , abs_of_pos hr2_pos]
        have hb_z := hb_hasSum z (by rw [hz_norm]; exact lt_trans hr2_lt_r3 hr3_lt_Rcl)
        have ha_z := ha_hasSum z (by rw [hz_norm]; exact lt_trans hr2_lt_r3 hr3_lt_r0)
        have hsub := (hb_z.sub ha_z).mul_right (𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I)))
        simp only [sub_self, zero_mul] at hsub
        exact hsub.congr_fun fun j => by simp only [F, z]; ring
    have hint_F : ∀ j : ℕ,
        ∫ θ in (-Real.pi)..Real.pi, F j θ =
          if j = n then ((2 * Real.pi : ℝ) : ℂ) * (b_seq n - a_seq n) * (r2 : ℂ) ^ n else 0 := by
      intro j
      have hrew : ∀ θ : ℝ,
          F j θ = ((b_seq j - a_seq j) * (r2 : ℂ) ^ j) *
            𝒢           ((((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
        intro θ
        simp only [F]
        rw [mul_pow, ← 𝔍                  ]
        calc (b_seq j - a_seq j) * ((r2 : ℂ) ^ j * 𝒢           ((j : ℂ) * ((θ : ℂ) * Complex.I))) *
                𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))
            = ((b_seq j - a_seq j) * (r2 : ℂ) ^ j) *
                (𝒢           ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
                  𝒢           (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by ring
          _ = ((b_seq j - a_seq j) * (r2 : ℂ) ^ j) *
                𝒢           ((j : ℂ) * ((θ : ℂ) * Complex.I) + -((n : ℂ) * (θ : ℂ) * Complex.I)) := by
                rw [← 𝓙              ]
          _ = ((b_seq j - a_seq j) * (r2 : ℂ) ^ j) *
                𝒢           ((((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
                congr 2; push_cast; ring
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      split_ifs with hjn
      · subst hjn
        simp only [sub_self, 𝔭            , zero_mul, 𝔘               ,
          intervalIntegral.integral_const, 𝔑                , mul_one]
        push_cast; ring
      · set d : ℂ := (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I
        have hd : d ≠ 0 :=
          mul_ne_zero (𝔧.mpr                (by omega)) Complex.I_ne_zero
        rw [integral_exp_mul_complex hd]
        have hper : 𝒢           (d * (Real.pi : ℂ)) = 𝒢           (d * ((-Real.pi : ℝ) : ℂ)) := by
          have hdiff : d * (Real.pi : ℂ) =
              d * ((-Real.pi : ℝ) : ℂ) + (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            simp only [d]; push_cast; ring
          rw [hdiff, 𝓙              , 𝓪                                ((j : ℤ) - (n : ℤ)), mul_one]
        rw [hper, sub_self, zero_div, mul_zero]
    have hzero : ((2 * Real.pi : ℝ) : ℂ) * (b_seq n - a_seq n) * (r2 : ℂ) ^ n = 0 := by
      have hsingle : HasSum (fun j : ℕ =>
          if j = n then ((2 * Real.pi : ℝ) : ℂ) * (b_seq n - a_seq n) * (r2 : ℂ) ^ n else 0)
          (((2 * Real.pi : ℝ) : ℂ) * (b_seq n - a_seq n) * (r2 : ℂ) ^ n) := hasSum_ite_eq n _
      have hdom' := hdom.congr_fun fun j => (hint_F j).symm
      have h0 : (∫ _θ in (-Real.pi)..Real.pi, (0 : ℂ)) = 0 := by simp
      rw [h0] at hdom'
      exact hsingle.unique hdom'
    have hfac1 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hfac2 : (r2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr2_pos.ne')
    have hsub0 : b_seq n - a_seq n = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hfac1
      · exact absurd h2 hfac2
    exact sub_eq_zero.mp hsub0
  -- Evaluate the power series of H at ρ = (r0 + R_cl_real) / 2 > r0
  set ρ : ℝ := (r0 + R_cl_real) / 2
  have hρ_gt : r0 < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_trans r0_pos hρ_gt
  have hρ_lt : ρ < R_cl_real := by dsimp only [ρ]; linarith
  have hsum_ρ : Summable (fun n : ℕ => a_seq n * (ρ : ℂ) ^ n) := by
    have hb_ρ := (hb_hasSum (ρ : ℂ) (by
      rw [𝒬                , 𝒪                   hρ_pos.le]; exact hρ_lt)).summable
    exact hb_ρ.congr fun n => by rw [hcoeff_eq n]
  have htend_ρ : Tendsto (fun n : ℕ => ‖a_seq n * (ρ : ℂ) ^ n‖) atTop (nhds 0) := by
    have h := (hsum_ρ.tendsto_cofinite_zero.mono_left 𝔏.symm.le                    ).norm
    rwa [norm_zero] at h
  have htend_r0_norm : Tendsto (fun n : ℕ => ‖a_seq n * (r0 : ℂ) ^ n‖) atTop (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htend_ρ
    rw [norm_mul, norm_mul, norm_pow, norm_pow, 𝒬                , 𝒬                ,
      𝒪                   r0_pos.le, 𝒪                   hρ_pos.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0_pos.le hρ_gt.le n) (norm_nonneg _)
  -- Convert back to real limit
  set L : ℝ := if s = 1 then 1 / ((m : ℝ) * (𝒜        1 - 1)) else 0
  have hc_eq_L : c_res = (L : ℂ) := by
    simp only [c_res, L]
    split_ifs <;> push_cast <;> rfl
  have hnorm_diff : ∀ n : ℕ, ‖a_seq n * (r0 : ℂ) ^ n‖ = |r0 ^ n * A s m n - L| := by
    intro n
    have hmul : a_seq n * (r0 : ℂ) ^ n = ((r0 ^ n * A s m n - L : ℝ) : ℂ) := by
      simp only [a_seq, hc_eq_L]
      rw [sub_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0_ne, one_pow, mul_one]
      push_cast; ring
    rw [hmul, 𝒬                , 𝔡               ]
  simp_rw [hnorm_diff] at htend_r0_norm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [𝔡               ] using htend_r0_norm)

/-! ### Section 6: Final assembly and main asymptotic theorem -/

lemma Wraw_eq_A_one_one (n : ℕ) : Wraw n = A 1 1 n := by
  unfold Wraw A
  simp

lemma tendsto_W : Tendsto (fun n : ℕ => r0 ^ n * Wraw n) atTop (nhds (1 / (𝒜        1 - 1))) := by
  have h := tendsto_r0_pow_mul_A (s := 1) (Or.inl rfl) (m := 1) le_rfl
  simpa [Wraw_eq_A_one_one] using h

lemma tendsto_r0_pow_mul_B {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => r0 ^ n * B m n) atTop
      (nhds (if Even m then 1 / ((m : ℝ) * (𝒜        1 - 1)) else 0)) := by
  have hs : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
    rcases 𝔨               m with he | ho
    · left; exact he.neg_one_pow
    · right; exact ho.neg_one_pow
  have h := tendsto_r0_pow_mul_A hs hm
  have hiff : (-1 : ℝ) ^ m = 1 ↔ Even m := by
    constructor
    · intro h1
      rcases 𝔨               m with he | ho
      · exact he
      · rw [ho.neg_one_pow] at h1; norm_num at h1
    · intro he; exact he.neg_one_pow
  simpa [B, hiff] using h

lemma sum_inv_sq_tail_le {M n : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hle : M + 1 ≤ n
  · have hstep : ∀ m ∈ 𝒞          (M + 1) n,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := by have := (𝒥.mp              hm).1; omega
      have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := 𝓆.mpr            (by omega)
      have hm_pos : (0 : ℝ) < m := 𝓆.mpr            (by omega)
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), 𝔮           ]
      rw [hm_sub]
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
        have h1 : (m : ℝ) - 1 ≠ 0 := by linarith [hm1_pos, hm_sub]
        field_simp [h1, hm_pos.ne']; ring
      rw [hdiff]
      gcongr
      · nlinarith [hm1_pos, hm_sub]
      · nlinarith
    have htele :
        ∑ m ∈ 𝒞          (M + 1) n, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) =
          1 / (M : ℝ) - 1 / (n : ℝ) := by
      clear hstep
      induction n, hle using 𝓎                with
      | base =>
        simp
      | succ k hk ih =>
        have hsplit : 𝒞          (M + 1) (k + 1) = insert (k + 1) (𝒞          (M + 1) k) := by
          ext x; simp only [𝒥             , 𝓭                ]; omega
        have hnotmem : k + 1 ∉ 𝒞          (M + 1) k := by
          simp only [𝒥             ]; omega
        rw [hsplit, 𝔗                 hnotmem, ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ 𝒞          (M + 1) n, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) :=
          𝓂                 hstep
      _ = 1 / (M : ℝ) - 1 / (n : ℝ) := htele
      _ ≤ 1 / (M : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  · have hemp : 𝒞          (M + 1) n = ∅ := 𝕥                   hle
    rw [hemp, 𝕛               ]
    positivity

lemma tendsto_even_inv_sq_prefix :
    Tendsto (fun M : ℕ =>
        ∑ m ∈ 𝒞          1 M, if Even m then (1 : ℝ) / ((m : ℝ) ^ 2 * (𝒜        1 - 1)) else 0)
      atTop (nhds (Real.pi ^ 2 / (24 * (𝒜        1 - 1)))) := by
  have hzeta : Tendsto (fun K : ℕ => ∑ k ∈ 𝒲            K, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have hzeta_half : Tendsto (fun M : ℕ => ∑ k ∈ 𝒲            (M / 2 + 1), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := by
    refine hzeta.comp ?_
    rw [𝕦                         ]
    intro b
    exact ⟨2 * b, fun n hn => by omega⟩
  have hscaled : Tendsto (fun M : ℕ =>
      (1 / (4 * (𝒜        1 - 1))) * ∑ k ∈ 𝒲            (M / 2 + 1), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / (24 * (𝒜        1 - 1)))) := by
    have h := hzeta_half.const_mul (1 / (4 * (𝒜        1 - 1)))
    have hlim : 1 / (4 * (𝒜        1 - 1)) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / (24 * (𝒜        1 - 1)) := by
      have he1 := exp_one_sub_one_pos.ne'
      field_simp; ring
    rwa [hlim] at h
  refine hscaled.congr fun M => ?_
  rw [𝒻             ]
  rw [𝓚                     ]
  simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero, mul_zero, add_zero]
  rw [𝕙             , 𝕜                    , add_zero]
  refine 𝔜               (fun k => 2 * (k + 1)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [𝒶               ] at hk
    refine 𝒯.mpr                 ⟨𝒥.mpr              ⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro m hm
    rcases 𝒯.mp                 hm with ⟨hm_icc, ⟨r, rfl⟩⟩
    rcases 𝒥.mp              hm_icc with ⟨hm1, hmM⟩
    exact ⟨r - 1, 𝒶.mpr                (by omega), by dsimp only; omega⟩
  · intro k _
    have he1 := exp_one_sub_one_pos.ne'
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma tendsto_S :
    Tendsto (fun n : ℕ => r0 ^ n * ((-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ)))
      atTop (nhds (Real.pi ^ 2 / (24 * (𝒜        1 - 1)))) := by
  set L : ℝ := Real.pi ^ 2 / (24 * (𝒜        1 - 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he1_pos : 0 < 𝒜        1 - 1 := exp_one_sub_one_pos
  -- Step 1: pick M ≥ 1 large enough for prefix closeness and tail bound
  have hpref := Metric.tendsto_atTop.mp tendsto_even_inv_sq_prefix (ε / 3) (by linarith)
  obtain ⟨M1, hM1⟩ := hpref
  obtain ⟨M2, hM2⟩ := exists_nat_gt (6 / (ε * (𝒜        1 - 1)))
  let M : ℕ := max (max M1 M2) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_ge_M1 : M1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_ge_M2 : M2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hpref_M :
      |∑ m ∈ 𝒞          1 M, (if Even m then (1 : ℝ) / ((m : ℝ) ^ 2 * (𝒜        1 - 1)) else 0) - L| < ε / 3 := by
    have := hM1 M hM_ge_M1
    rwa [𝓓           ] at this
  have htail_M : (1 / (M : ℝ)) * (2 / (𝒜        1 - 1)) < ε / 3 := by
    have hM_pos : (0 : ℝ) < M := 𝓆.mpr            hM_ge1
    have hM_gt : 6 / (ε * (𝒜        1 - 1)) < (M : ℝ) :=
      lt_of_lt_of_le hM2 (𝔓.mpr           hM_ge_M2)
    have hmul : 6 < (M : ℝ) * (ε * (𝒜        1 - 1)) := (div_lt_iff₀ (by positivity)).mp hM_gt
    rw [div_mul_div_comm, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    linarith
  -- Step 2: finite prefix convergence for m ∈ Icc 1 M
  have hfin_lim :
      Tendsto (fun n : ℕ => ∑ m ∈ 𝒞          1 M, (1 / (m : ℝ)) * (r0 ^ n * B m n))
        atTop (nhds (∑ m ∈ 𝒞          1 M,
          if Even m then (1 : ℝ) / ((m : ℝ) ^ 2 * (𝒜        1 - 1)) else 0)) := by
    have h := tendsto_finsetSum (𝒞          1 M) fun m hm =>
      (tendsto_r0_pow_mul_B (𝒥.mp              hm).1).const_mul (1 / (m : ℝ))
    have hlim_eq :
        (∑ m ∈ 𝒞          1 M,
          1 / (m : ℝ) * if Even m then 1 / ((m : ℝ) * (𝒜        1 - 1)) else 0) =
        ∑ m ∈ 𝒞          1 M,
          if Even m then (1 : ℝ) / ((m : ℝ) ^ 2 * (𝒜        1 - 1)) else 0 := by
      refine 𝓀                rfl fun m hm => ?_
      have hm0 : (m : ℝ) ≠ 0 := 𝓁.mpr                (by have := (𝒥.mp              hm).1; omega)
      have he1 := exp_one_sub_one_pos.ne'
      split_ifs
      · field_simp
      · ring
    rwa [hlim_eq] at h
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by linarith)
  -- Step 3: eventual upper bound r0^n * Wraw n ≤ 2 / (exp 1 - 1)
  have hW_ev : ∀ᶠ n : ℕ in atTop, r0 ^ n * Wraw n ≤ 2 / (𝒜        1 - 1) := by
    have h := Metric.tendsto_atTop.mp tendsto_W (1 / (𝒜        1 - 1)) (by positivity)
    obtain ⟨N, hN⟩ := h
    rw [𝓘                      ]
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [𝓓           , abs_lt] at h1
    have h2 : 1 / (𝒜        1 - 1) + 1 / (𝒜        1 - 1) = 2 / (𝒜        1 - 1) := by ring
    linarith
  obtain ⟨N2, hN2⟩ := 𝓘.mp                       hW_ev
  -- Step 4: eventual bound on 2 * harmonic * Mmax < ε / 3 - (1 / M) * (2 / (exp 1 - 1))
  set δ : ℝ := ε / 3 - (1 / (M : ℝ)) * (2 / (𝒜        1 - 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp
    (tendsto_harmonic_mul_Mmax.const_mul 2) δ hδ_pos
  -- Combine all N bounds
  refine ⟨max (max (max N1 N2) N3) M, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn3 : N3 ≤ n := by omega
  have hnM : M ≤ n := by omega
  have hn_ge1 : 1 ≤ n := le_trans hM_ge1 hnM
  rw [a_eq_sum_B hn_ge1, 𝒻             ]
  have hsplit_sum :
      ∑ m ∈ 𝒞          1 n, r0 ^ n * ((1 / (m : ℝ)) * B m n) =
        (∑ m ∈ 𝒞          1 M, (1 / (m : ℝ)) * (r0 ^ n * B m n)) +
        (∑ m ∈ 𝒞          (M + 1) n, (1 / (m : ℝ)) * (r0 ^ n * B m n)) := by
    have hrew : ∀ m : ℕ, r0 ^ n * ((1 / (m : ℝ)) * B m n) = (1 / (m : ℝ)) * (r0 ^ n * B m n) :=
      fun m => by ring
    simp_rw [hrew]
    rw [← 𝓖               ]
    · congr 1
      ext m
      simp only [𝒥             , 𝓗               ]
      omega
    · rw [𝓍                   ]
      intro m hm1 hm2
      simp only [𝒥             ] at hm1 hm2
      omega
  rw [hsplit_sum, 𝓓           ]
  set P_n := ∑ m ∈ 𝒞          1 M, (1 / (m : ℝ)) * (r0 ^ n * B m n)
  set P_lim := ∑ m ∈ 𝒞          1 M, if Even m then (1 : ℝ) / ((m : ℝ) ^ 2 * (𝒜        1 - 1)) else 0
  set Tail_n := ∑ m ∈ 𝒞          (M + 1) n, (1 / (m : ℝ)) * (r0 ^ n * B m n)
  have hP_close : |P_n - P_lim| < ε / 3 := by
    have := hN1 n hn1
    rwa [𝓓           ] at this
  -- Bound |Tail_n| < ε / 3
  have hTail_bound : |Tail_n| < ε / 3 := by
    have hB_abs : ∀ m ∈ 𝒞          (M + 1) n,
        |r0 ^ n * B m n| ≤ (1 / (m : ℝ)) * (r0 ^ n * Wraw n) + 2 * Mmax n := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (𝒥.mp              hm).1; omega
      have hBA : |B m n| ≤ A 1 m n := by
        unfold B A
        calc |∑ j ∈ 𝒞          1 (n / m), ((-1 : ℝ) ^ m) ^ j * w n (j * m)|
            ≤ ∑ j ∈ 𝒞          1 (n / m), |((-1 : ℝ) ^ m) ^ j * w n (j * m)| :=
              𝓾                         _ _
          _ = ∑ j ∈ 𝒞          1 (n / m), 1 ^ j * w n (j * m) := by
              refine 𝓀                rfl fun j _ => ?_
              rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
                abs_of_nonneg (w_nonneg n _)]
      have hA_uni : A 1 m n ≤ (1 / (m : ℝ)) * Wraw n + 2 * (Mmax n / r0 ^ n) := by
        refine A_one_le_unimodal hn_ge1 hm1 fun k => ?_
        rw [le_div_iff₀ (pow_pos r0_pos n)]
        exact w_mul_r0_pow_le_Mmax hn_ge1 k
      calc |r0 ^ n * B m n|
          = r0 ^ n * |B m n| := by rw [abs_mul, abs_of_pos (pow_pos r0_pos n)]
        _ ≤ r0 ^ n * A 1 m n := mul_le_mul_of_nonneg_left hBA (pow_nonneg r0_pos.le n)
        _ ≤ r0 ^ n * ((1 / (m : ℝ)) * Wraw n + 2 * (Mmax n / r0 ^ n)) :=
            mul_le_mul_of_nonneg_left hA_uni (pow_nonneg r0_pos.le n)
        _ = (1 / (m : ℝ)) * (r0 ^ n * Wraw n) + 2 * Mmax n := by
            have hrn : r0 ^ n ≠ 0 := (pow_pos r0_pos n).ne'
            field_simp [hrn]
    have hTail_le : |Tail_n| ≤
        (∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) * (r0 ^ n * Wraw n) +
        2 * ((∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
      calc |Tail_n|
          ≤ ∑ m ∈ 𝒞          (M + 1) n, |(1 / (m : ℝ)) * (r0 ^ n * B m n)| :=
            𝓾                         _ _
        _ = ∑ m ∈ 𝒞          (M + 1) n, (1 / (m : ℝ)) * |r0 ^ n * B m n| := by
            refine 𝓀                rfl fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ∑ m ∈ 𝒞          (M + 1) n, (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (r0 ^ n * Wraw n) + 2 * Mmax n) := by
            refine 𝓂                 fun m hm =>
              mul_le_mul_of_nonneg_left (hB_abs m hm) (by positivity)
        _ = (∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) * (r0 ^ n * Wraw n) +
            2 * ((∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
            have h1 : ∀ m : ℕ,
                (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (r0 ^ n * Wraw n) + 2 * Mmax n) =
                  ((1 : ℝ) / (m : ℝ) ^ 2) * (r0 ^ n * Wraw n) + ((1 : ℝ) / (m : ℝ)) * (2 * Mmax n) := by
              intro m
              rw [mul_add, ← mul_assoc, div_mul_div_comm, one_mul, sq]
            simp_rw [h1]
            rw [𝕝                     , ← 𝓺             , ← 𝓺             ]
            ring
        _ ≤ (∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) * (r0 ^ n * Wraw n) +
            2 * ((∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
            have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
            have hsub : ∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ≤
                ∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ) := by
              refine 𝒽                                     ?_ (fun _ _ _ => by positivity)
              intro m hm
              simp only [𝒥             ] at hm ⊢
              omega
            gcongr
    have hterm1 : (∑ m ∈ 𝒞          (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) * (r0 ^ n * Wraw n) ≤
        (1 / (M : ℝ)) * (2 / (𝒜        1 - 1)) := by
      have hW_nn : 0 ≤ r0 ^ n * Wraw n := by
        unfold Wraw
        exact mul_nonneg (pow_nonneg r0_pos.le n) (𝓬                 fun k _ => w_nonneg n k)
      exact mul_le_mul (sum_inv_sq_tail_le hM_ge1) (hN2 n hn2) hW_nn (by positivity)
    have hterm2 : 2 * ((∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) < δ := by
      have h := hN3 n hn3
      simp only [mul_zero, 𝓓           , sub_zero] at h
      have hnn : 0 ≤ 2 * ((∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ)) * Mmax n) := by
        have hM_nn : 0 ≤ Mmax n := le_trans (pow_nonneg q0_pos.le n) (le_max_right _ _)
        have hs_nn : 0 ≤ ∑ m ∈ 𝒞          1 n, (1 : ℝ) / (m : ℝ) :=
          𝓬                 fun m _ => by positivity
        positivity
      rwa [abs_of_nonneg hnn] at h
    dsimp only [δ] at hterm2
    linarith
  have htri : |P_n + Tail_n - L| ≤ |P_n - P_lim| + |P_lim - L| + |Tail_n| := by
    have h1 : P_n + Tail_n - L = (P_n - P_lim) + (P_lim - L) + Tail_n := by ring
    rw [h1]
    linarith [abs_add_le ((P_n - P_lim) + (P_lim - L)) Tail_n, abs_add_le (P_n - P_lim) (P_lim - L)]
  linarith

end OEISA330354Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a330354.main := by
  open OEISA330354Proof in
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hL_pos : 0 < Real.pi ^ 2 / (24 * (𝒜        1 - 1)) := by
      have := exp_one_sub_one_pos
      positivity
    have hdiv : 𝕨             
        (fun n : ℕ =>
          (r0 ^ n * ((-1 : ℝ) ^ n * (OMA.S_oeis_a330354.a n : ℝ) / (n.factorial : ℝ))) /
            (Real.pi ^ 2 / (24 * (𝒜        1 - 1))))
        𝕧            (nhds 1) := by
      have h := tendsto_S.div_const (Real.pi ^ 2 / (24 * (𝒜        1 - 1)))
      rwa [div_self hL_pos.ne'] at h
    refine hdiv.congr fun n => ?_
    have hnf : (n.factorial : ℝ) ≠ 0 := 𝓁.mpr                (𝓋                     n)
    have hneg1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hneg1_sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 𝓈.ne'          
    have he1 : 𝒜        1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    have hexp_n : 𝒜        (n : ℝ) = 𝒜        1 ^ n := by
      rw [← 𝓵               , mul_one]
    have hr0_pow : r0 ^ n = (𝒜        1 - 1) ^ n / 𝒜        (n : ℝ) := by
      rw [r0_eq_div, div_pow, hexp_n]
    have hexp_ne : 𝒜        (n : ℝ) ≠ 0 := (𝒵            _).ne'
    have hpow_ne : (𝒜        1 - 1) ^ n ≠ 0 := pow_ne_zero n he1
    simp only [Pi.div_apply]
    rw [hr0_pow, pow_succ]
    have hinv : (-1 : ℝ) ^ n = ((-1 : ℝ) ^ n)⁻¹ := by
      rw [← one_div, eq_div_iff hneg1]; exact hneg1_sq
    conv_lhs => rw [hinv]
    field_simp [hnf, hneg1, hpi, he1, hexp_ne, hpow_ne]
    rw [pow_succ]
    ring
  · filter_upwards with n
    have hnf : (n.factorial : ℝ) ≠ 0 := 𝓁.mpr                (𝓋                     n)
    have hneg1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 𝓈.ne'          
    have he1 : 𝒜        1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    have hexp_ne : 𝒜        (n : ℝ) ≠ 0 := (𝒵            _).ne'
    have hden : 24 * (𝒜        1 - 1) ^ (n + 1) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero (n + 1) he1)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hnf hneg1) hpi) hexp_ne) hden


