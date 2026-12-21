import FormalConjectures.GreensOpenProblems.«17»
import Mathlib
open Complex renaming normSq → 𝒞,exp → 𝒱,normSq_nonneg → 𝓁,norm_real → 𝓊,normSq_mul → 𝓎,normSq_ofReal → 𝓫,mul_re → 𝓯,sq_norm → 𝓵,ofReal_re → 𝓺,mul_conj → 𝓽,normSq_apply → 𝓾,norm_exp → 𝔄,exp_add → 𝔉,re → 𝔑,norm_ofNat → 𝔓,normSq_add → 𝔔,normSq_eq_conj_mul_self → 𝔛,star_def → 𝔜,re_sum → 𝔩,abs_re_le_norm → 𝔮,abs_im_le_norm → 𝔯,ofReal_exp → 𝕄,normSq_sub → 𝕆,normSq_div → 𝕊,mul_im → 𝕜,sub_re → 𝕩,sub_im → 𝕪,ofReal_sum → 𝕫,ofReal_sub → 𝕬,ofReal_prod → 𝕭,ofReal_cpow → 𝕮,norm_natCast → 𝕯,normSq_zero → 𝕰,normSq_one → 𝕱,normSq_ofNat → 𝕲,normSq_conj → 𝕳,exp_sum → 𝕴,conj_re → 𝕵,conj_im → 𝕶,add_re → 𝕷,add_im → 𝕸,I_sq → 𝕹
open Finset renaming mem_filter → 𝒢,univ → 𝒦,sum_congr → 𝒩,mem_univ → 𝒪,sum_le_sum → 𝒬,mul_sum → 𝒯,mul_expect → 𝒳,expect_le_expect → 𝒶,expect_congr → 𝒷,card_univ → 𝒹,expect_add_distrib → 𝒻,sum_comm → 𝒾,sum_sub_distrib → 𝓂,sum_const → 𝓃,sum_add_distrib → 𝓆,card_le_univ → 𝓇,sum_mul → 𝓉,mem_erase → 𝓌,mem_compl → 𝓒,card_erase_of_mem → 𝓘,prod_mul_distrib → 𝓛,sum_filter_add_sum_filter_not → 𝓜,sum_le_univ_sum_of_nonneg → 𝓣,mem_image → 𝓥,prod_nonneg → 𝓨,prod_le_one → 𝓩,card_insert_of_notMem → 𝓪,prod_congr → 𝓭,card_compl → 𝓮,sum_div → 𝓰,expect_nonneg → 𝓱,mem_insert_of_mem → 𝓶,mem_product → 𝓷,mem_image_of_mem → 𝔈,card_pos → 𝔊,erase_subset → 𝔐,expect_comm → 𝔖,prod_const → 𝔚,sum_fiberwise_of_maps_to → 𝔞,prod_ite → 𝔥,card_bij → 𝔦,mem_insert_self → 𝔴,expect_sum_comm → 𝔵,sum_range_succ → 𝔶,mem_singleton → 𝔷,disjoint_left → 𝔸,prod_product → 𝔾,prod_eq_zero → 𝕀,card_product → 𝕁,card_le_card → 𝕂,card_biUnion → 𝕃,union_compl → 𝕌,prod_insert → 𝕍,prod_union → 𝕔,prod_image → 𝕕,mem_insert → 𝕖,expect_mul → 𝕗,univ_inter → 𝕾,sum_nonneg → 𝕿,sum_mul_sq_le_sq_mul_sq → 𝖀,sum_lt_sum_of_nonempty → 𝖁,sum_ite_mem → 𝖂,sum_ite_eq → 𝖃,sum_eq_zero_iff_of_nonneg → 𝖄,sum_eq_zero → 𝖅,sum_eq_single → 𝖆,sum_empty → 𝖇,sum_boole → 𝖈,single_le_sum → 𝖉,prod_pow → 𝖊,prod_le_prod → 𝖋,prod_eq_zero_iff → 𝖌,prod_empty → 𝖍,prod_div_distrib → 𝖎,prod_coe_sort → 𝖏,not_nonempty_iff_eq_empty → 𝖐,mem_biUnion → 𝖑,induction_on → 𝖒,expect_div → 𝖓,card_singleton → 𝖔,card_image_of_injective → 𝖕,card_image_le → 𝖖,card_eq_sum_card_fiberwise → 𝖗,card_empty → 𝖘
open Fintype renaming expect_eq_sum_div_card → 𝒥,sum_prod_type → 𝒲,card → 𝒽,card_fin → 𝒿,expect_const → 𝓀,sum_equiv → 𝓈,equivFinOfCardEq → 𝓗,expect_equiv → 𝓙,card_fun → 𝓲,card_coe → 𝓳,expect_mul_expect → 𝔀,prod_sum → 𝔃,card_bool → 𝔙,prod_ite_zero → 𝔳,card_pos → 𝕓,sum_bool → 𝕤,prod_equiv → 𝕥,card_sum → 𝕦,card_prod → 𝕧,card_pi → 𝕨
open Function renaming Injective → 𝓠
open Matrix renaming unitaryGroup → 𝓴,mul_apply → 𝔇,mul_assoc → 𝔢,star_eq_conjTranspose → 𝔧,conjTranspose_apply → 𝔫,conjTranspose_mul → 𝔬,diagonal → 𝕛,one_mul → 𝕻,one_apply → 𝕼,isHermitian_mul_conjTranspose_self → 𝕽
open Nat renaming ceil → 𝒸,cast_ofNat → 𝓍,cast_pow → 𝓐,ceil_lt_add_one → 𝓧,cast_nonneg → 𝓬,le_ceil → 𝓻,cast_pos → 𝓿,sub_add_cancel → 𝔁,cast_le → 𝔅,cast_one → 𝔎,floor_le → 𝔣,cast_add → 𝔤,floor → 𝔨,cast_sum → 𝔹,le_succ → 𝕎,lt_floor_add_one → 𝕒,factorial → 𝕡
open Real renaming exp → 𝒜,sqrt → 𝒰,log → 𝒵,exp_nonneg → 𝓅,exp_pos → 𝓋,exp_add → 𝓏,exp_le_exp → 𝓑,exp_nat_mul → 𝓓,rpow_le_rpow_of_exponent_ge → 𝓔,add_one_le_exp → 𝓖,rpow_pos_of_pos → 𝓚,norm_eq_abs → 𝓢,norm_of_nonneg → 𝓦,mul_self_sqrt → 𝓸,exp_log → 𝓼,rpow_natCast → 𝔂,lt_log_iff_exp_lt → 𝔍,one_le_exp → 𝔏,rpow_mul → 𝔗,exp_zero → 𝔘,exp_neg → 𝔟,rpow_neg_one → 𝔡,log_le_log → 𝔪,sum_le_exp_of_nonneg → 𝔭,sqrt_pos → 𝔰,rpow_neg → 𝔱,mul_rpow → 𝔲,exp_le_one_iff → 𝕐,sqrt_le_sqrt → 𝕙,rpow_le_rpow → 𝕚,pi_gt_three → 𝕝,inv_rpow → 𝕞,log_pow → 𝕟,log_exp → 𝕠,tendsto_exp_atBot → 𝖚,sqrt_sq → 𝖛,sqrt_one → 𝖜,sqrt_eq_rpow → 𝖝,rpow_one → 𝖞,rpow_le_rpow_of_nonpos → 𝖟,rpow_le_one → Ā,one_le_rpow_of_pos_of_le_one_of_nonpos → ā,log_two_gt_d9 → Ă,log_prod → ă,exp_mul → Ą,continuous_exp → ą
open Set renaming ncard_coe_finset → 𝔒,PairwiseDisjoint → 𝕏
open ZMod renaming card → 𝓹


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction Green17.green_17.variants.bklm.R2 of Bhangale, Khot, Liu and Minzer.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Second reduction of `Green17.green_17.variants.bklm` (BKLM24, arXiv:2411.15133, Theorem 3).

The first reduction R1 (PR #25889, by treybeathard-jpg) deduced the target from a local inverse
theorem (its H1) and an L^2-to-1-bounded upgrade (its H2, proved in PR #31143 by nijv). Both
are reproduced below (namespaces `Green17BklmR1` and `Green17H2`, with the two R1
hypotheses written out inline), so that only the local inverse theorem
is left. Here it is split along the swap norm of BKLM24 (Definitions 1.4 and 1.5), following
the split proposed in the desk notes by MechaNuggan:

* `H1` is BKLM24 Theorem 7 for the restricted 3-AP law on F_3: correlation forces a large
  expected swap norm of a random restriction of f.
* `H2` is the swap-norm inverse theorem (BKLM24 Theorem 5, composed with a random
  restriction): a large expected swap norm of random restrictions gives correlation of a
  further random restriction with an L^2-bounded product function.

`main` only does the bookkeeping of constants between `H1`, `H2` and the local inverse theorem of R1.
-/

namespace Green17BklmR1

/- Local inverse theorem for 3-wise correlations over the uniform restricted 3-AP distribution
on F_3^3 (BKLM24 Theorems 2, 5, and 7): any 1-bounded f, g, h with 3-wise correlation >= eps
exhibit, with probability >= delta over delta-random free sets J and uniform restrictions z,
correlation >= delta with an L^2-bounded product function over J, where delta >= exp(-C1 * eps^(-C1)). -/

/- Upgrading L^2-bounded product correlation to 1-bounded product correlation (BKLM24 Theorem 10):
if a 1-bounded real function f on F_3^m correlates >= delta with an L^2-bounded product function,
then it correlates >= delta^C2 with a 1-bounded product function. -/

/- ============================================================================
   Part 1: Shifted Combinatorial Subspaces, Composition, and AP Lifting
   ============================================================================ -/

/- A shifted combinatorial subspace phi(y)_i = z_i + y_j (on block j) or z_i (outside)
is injective whenever every block j in Fin m is nonempty. -/
lemma combSubspace_injective {m n : ℕ} (blk : Fin n → Option (Fin m))
    (hblk : ∀ j : Fin m, ∃ i : Fin n, blk i = some j) (z : 𝔽₃ n) :
    𝓠                  (fun (y : 𝔽₃ m) (i : Fin n) =>
      match blk i with | some j => z i + y j | none => z i) := by
  intro y₁ y₂ heq
  funext j
  obtain ⟨i, hi⟩ := hblk j
  have h1 := congrFun heq i
  simp only [hi] at h1
  exact add_left_cancel h1

/- Composition of two shifted combinatorial subspaces is a shifted combinatorial subspace. -/
lemma combSubspace_comp {k m n : ℕ}
    (blk₁ : Fin m → Option (Fin k)) (hblk₁ : ∀ l : Fin k, ∃ j : Fin m, blk₁ j = some l) (z₁ : 𝔽₃ m)
    (blk₂ : Fin n → Option (Fin m)) (hblk₂ : ∀ j : Fin m, ∃ i : Fin n, blk₂ i = some j) (z₂ : 𝔽₃ n) :
    ∃ (blk : Fin n → Option (Fin k)) (z : 𝔽₃ n),
      (∀ l : Fin k, ∃ i : Fin n, blk i = some l) ∧
      (∀ (y : 𝔽₃ k) (i : Fin n),
        (match blk i with | some l => z i + y l | none => z i) =
        (match blk₂ i with
          | some j => z₂ i + (match blk₁ j with | some l => z₁ j + y l | none => z₁ j)
          | none => z₂ i)) := by
  let blk : Fin n → Option (Fin k) := fun i => (blk₂ i).bind blk₁
  let z : 𝔽₃ n := fun i => match blk₂ i with | some j => z₂ i + z₁ j | none => z₂ i
  refine ⟨blk, z, ?_, ?_⟩
  · intro l
    obtain ⟨j, hj⟩ := hblk₁ l
    obtain ⟨i, hi⟩ := hblk₂ j
    refine ⟨i, ?_⟩
    simp only [blk, hi, Option.bind_some, hj]
  · intro y i
    dsimp only [blk, z]
    cases h2 : blk₂ i with
    | none => simp
    | some j =>
      simp only [Option.bind_some]
      cases h1 : blk₁ j with
      | none => rfl
      | some l => exact add_assoc (z₂ i) (z₁ j) (y l)

/- Restricted arithmetic progressions lift through any shifted combinatorial subspace. -/
lemma hasRestrictedAP_of_combSubspace {m n : ℕ} (blk : Fin n → Option (Fin m))
    (hblk : ∀ j : Fin m, ∃ i : Fin n, blk i = some j) (z : 𝔽₃ n) (A : Finset (𝔽₃ n))
    (B : Finset (𝔽₃ m))
    (hB : ∀ y ∈ B, (fun i : Fin n => match blk i with | some j => z i + y j | none => z i) ∈ A)
    (hAP : Green17.HasRestrictedAP B) :
    Green17.HasRestrictedAP A := by
  let φ : 𝔽₃ m → 𝔽₃ n := fun y i => match blk i with | some j => z i + y j | none => z i
  obtain ⟨x, d, hd0, hd01, hx, hxd, hx2d⟩ := hAP
  have hxA : φ x ∈ A := hB x hx
  have hxdA : φ (x + d) ∈ A := hB (x + d) hxd
  have hx2dA : φ (x + 2 • d) ∈ A := hB (x + 2 • d) hx2d
  let d' : 𝔽₃ n := fun i => match blk i with | some j => d j | none => 0
  refine ⟨φ x, d', ?_, ?_, hxA, ?_, ?_⟩
  · intro hd'0
    apply hd0
    funext j
    obtain ⟨i, hi⟩ := hblk j
    have h1 := congrFun hd'0 i
    simpa only [d', hi, Pi.zero_apply] using h1
  · intro i
    dsimp only [d']
    cases h : blk i with
    | none => left; rfl
    | some j => exact hd01 j
  · have hstep : φ x + d' = φ (x + d) := by
      funext i
      simp only [Pi.add_apply, φ, d']
      cases blk i with
      | none => exact add_zero (z i)
      | some j => exact (add_assoc (z i) (x j) (d j))
    rw [hstep]
    exact hxdA
  · have hstep2 : φ x + 2 • d' = φ (x + 2 • d) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, φ, d']
      cases blk i with
      | none => simp
      | some j => exact add_assoc (z i) (x j) (2 • d j)
    rw [hstep2]
    exact hx2dA

/- ============================================================================
   Part 2: Exact 3-AP Telescoping Deviation Lemma
   ============================================================================ -/

/- Cardinality of F_3^n is 3^n. -/
lemma card_F3 (n : ℕ) : 𝒽            (𝔽₃ n) = 3 ^ n := by
  rw [𝓲               , 𝓹        , 𝒿               ]

/- If A subset F_3^n has density alpha > 0, no restricted 3-AP, and 2 / alpha^2 <= 2^n,
then 1_A - alpha has 3-wise correlation at least alpha^3 / 4 with 1-bounded real g, h. -/
lemma three_ap_correlation_of_not_hasRestrictedAP {n : ℕ} (A : Finset (𝔽₃ n))
    (hno : ¬ Green17.HasRestrictedAP A)
    (hpos : 0 < (A.card : ℝ) / (3 : ℝ) ^ n)
    (hn : 2 / ((A.card : ℝ) / (3 : ℝ) ^ n) ^ 2 ≤ (2 : ℝ) ^ n) :
    ∃ g h : 𝔽₃ n → ℝ, (∀ x, |g x| ≤ 1) ∧ (∀ x, |h x| ≤ 1) ∧
      ((A.card : ℝ) / (3 : ℝ) ^ n) ^ 3 / 4 ≤
        |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
            ((if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (3 : ℝ) ^ n) *
              g (x + fun i => if b i then 1 else 0) *
              h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| := by
  let α : ℝ := (A.card : ℝ) / (3 : ℝ) ^ n
  let ind : 𝔽₃ n → ℝ := fun x => if x ∈ A then 1 else 0
  let dvec : (Fin n → Bool) → 𝔽₃ n := fun b i => if b i then 1 else 0
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ n := by positivity
  have h6eq : (6 : ℝ) ^ n = (3 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have hα_le_one : α ≤ 1 := by
    have hcard : A.card ≤ 3 ^ n := by
      calc A.card ≤ 𝒽            (𝔽₃ n) := 𝓇                   A
      _ = 3 ^ n := card_F3 n
    have hR : (A.card : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast hcard
    exact (div_le_one h3pos).mpr hR
  have hsum_ind : (∑ x : 𝔽₃ n, ind x) = α * (3 : ℝ) ^ n := by
    have h1 : (∑ x : 𝔽₃ n, ind x) = (A.card : ℝ) := by
      simp [ind]
    rw [h1]
    dsimp only [α]
    field_simp
  have htriple_sum :
      (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind x * ind (x + dvec b) * ind (x + 2 • dvec b)) =
        α * (3 : ℝ) ^ n := by
    rw [𝒾              ]
    rw [𝖆                    (fun _ : Fin n => false)]
    · have h0 : dvec (fun _ : Fin n => false) = 0 := by funext i; simp [dvec]
      simp only [h0, smul_zero, add_zero]
      have hterm : ∀ x : 𝔽₃ n, ind x * ind x * ind x = ind x := by
        intro x; dsimp only [ind]; split_ifs <;> ring
      simp only [hterm]
      exact hsum_ind
    · intro b _ hb
      apply 𝖅                 
      intro x _
      by_cases hx : x ∈ A
      · by_cases hxd : x + dvec b ∈ A
        · by_cases hx2d : x + 2 • dvec b ∈ A
          · exfalso
            apply hno
            refine ⟨x, dvec b, ?_, ?_, hx, hxd, hx2d⟩
            · intro hd0
              apply hb
              funext i
              have hi := congrFun hd0 i
              dsimp only [dvec] at hi
              cases hbi : b i with
              | false => rfl
              | true =>
                rw [hbi] at hi
                simp at hi
            · intro i
              dsimp only [dvec]
              cases b i <;> simp
          · simp only [ind, hx2d, ↓reduceIte, mul_zero]
        · simp only [ind, hxd, ↓reduceIte, mul_zero, zero_mul]
      · simp only [ind, hx, ↓reduceIte, zero_mul]
    · intro h; exact absurd (𝒪               _) h
  have hpair_shift :
      (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind (x + dvec b) * ind (x + 2 • dvec b)) =
        ∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind x * ind (x + dvec b) := by
    rw [𝒾              ]
    conv_rhs => rw [𝒾              ]
    apply 𝒩                rfl
    intro b _
    refine 𝓈                 (Equiv.addRight (dvec b)) _ _ ?_
    intro x
    have h2 : x + 2 • dvec b = (x + dvec b) + dvec b := by
      rw [two_nsmul, add_assoc]
    rw [h2]
    rfl
  have hsingle_shift :
      (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind (x + dvec b)) = α * (6 : ℝ) ^ n := by
    rw [𝒾              ]
    have hinner : ∀ b : Fin n → Bool, (∑ x : 𝔽₃ n, ind (x + dvec b)) = α * (3 : ℝ) ^ n := by
      intro b
      have h1 : (∑ x : 𝔽₃ n, ind (x + dvec b)) = ∑ x : 𝔽₃ n, ind x :=
        𝓈                 (Equiv.addRight (dvec b)) _ _ (fun _ => rfl)
      rw [h1, hsum_ind]
    simp only [hinner, 𝓃               , 𝒹               , 𝓲               , 𝔙                ,
      𝒿               , nsmul_eq_mul, 𝓐           , 𝓍             ]
    rw [h6eq]
    ring
  let T₁ : ℝ :=
    (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, (ind x - α) * ind (x + dvec b) * ind (x + 2 • dvec b)) /
      (6 : ℝ) ^ n
  let T₂ : ℝ :=
    (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, (ind x - α) * ind (x + dvec b) * 1) / (6 : ℝ) ^ n
  have htelesc : T₁ + α * T₂ = α / (2 : ℝ) ^ n - α ^ 3 := by
    have hT1 : T₁ = α / (2 : ℝ) ^ n -
        α * ((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind x * ind (x + dvec b)) / (6 : ℝ) ^ n) := by
      have hexp :
          (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
              (ind x - α) * ind (x + dvec b) * ind (x + 2 • dvec b)) =
          (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind x * ind (x + dvec b) * ind (x + 2 • dvec b)) -
          α * (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind (x + dvec b) * ind (x + 2 • dvec b)) := by
        simp only [sub_mul, 𝓂                     , mul_assoc, 𝒯             ]
      dsimp only [T₁]
      rw [hexp, htriple_sum, hpair_shift, sub_div, h6eq]
      have h3ne : (3 : ℝ) ^ n ≠ 0 := ne_of_gt h3pos
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    have hT2 : T₂ =
        (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind x * ind (x + dvec b)) / (6 : ℝ) ^ n - α ^ 2 := by
      have hexp :
          (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, (ind x - α) * ind (x + dvec b) * 1) =
          (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind x * ind (x + dvec b)) -
          α * (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool, ind (x + dvec b)) := by
        simp only [mul_one, sub_mul, 𝓂                     , 𝒯             ]
      dsimp only [T₂]
      rw [hexp, hsingle_shift, sub_div]
      have h6ne : (6 : ℝ) ^ n ≠ 0 := ne_of_gt h6pos
      field_simp
    rw [hT1, hT2]
    ring
  have hsmall : α / (2 : ℝ) ^ n ≤ α ^ 3 / 2 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hα2 : 0 < α ^ 2 := by positivity
    have h1 : 2 ≤ α ^ 2 * (2 : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_left hn (le_of_lt hα2)
      have hαne : α ≠ 0 := ne_of_gt hpos
      have hcancel : α ^ 2 * (2 / α ^ 2) = 2 := by field_simp
      linarith
    rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hdev : α ^ 3 / 2 ≤ |T₁ + α * T₂| := by
    have hα3 : 0 < α ^ 3 := pow_pos hpos 3
    rw [htelesc, abs_of_nonpos (by linarith)]
    linarith
  have htri : |T₁ + α * T₂| ≤ |T₁| + α * |T₂| := by
    calc |T₁ + α * T₂| ≤ |T₁| + |α * T₂| := abs_add_le _ _
    _ = |T₁| + α * |T₂| := by rw [abs_mul, abs_of_pos hpos]
  have hind_bdd : ∀ x, |ind x| ≤ 1 := by
    intro x; dsimp only [ind]; split_ifs <;> norm_num
  by_cases h1 : α ^ 3 / 4 ≤ |T₁|
  · exact ⟨ind, ind, hind_bdd, hind_bdd, h1⟩
  · refine ⟨ind, fun _ => 1, hind_bdd, fun _ => by norm_num, ?_⟩
    have hαT2 : α ^ 3 / 4 ≤ α * |T₂| := by linarith
    have hT2_ge : α ^ 2 / 4 ≤ |T₂| := by
      nlinarith
    have hα3_le : α ^ 3 / 4 ≤ α ^ 2 / 4 := by
      have : α ^ 3 ≤ α ^ 2 := by nlinarith
      linarith
    exact le_trans hα3_le hT2_ge

/- ============================================================================
   Part 3: Bernoulli Subset Moments, Patch Averaging, and Subcube Dichotomy
   ============================================================================ -/

/- Exact 0th, 1st, and centered 2nd moments of the p-biased subset distribution on Fin n. -/
lemma bernoulli_subset_moments (n : ℕ) (p : ℝ) :
    (∑ J : Finset (Fin n), p ^ J.card * (1 - p) ^ (n - J.card)) = 1 ∧
    (∑ J : Finset (Fin n), p ^ J.card * (1 - p) ^ (n - J.card) * (J.card : ℝ)) = n * p ∧
    (∑ J : Finset (Fin n),
        p ^ J.card * (1 - p) ^ (n - J.card) * ((J.card : ℝ) - n * p) ^ 2) =
      n * p * (1 - p) := by
  induction n with
  | zero =>
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    refine ⟨?_, ?_, ?_⟩ <;> simp [hdef]
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    let emb : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    let e : Finset (Fin n) × Bool ≃ Finset (Fin (n + 1)) :=
      { toFun := fun Jb =>
          if Jb.2 then insert (Fin.last n) (Jb.1.map emb) else Jb.1.map emb
        invFun := fun J =>
          (𝒦.filter           fun i : Fin n => i.castSucc ∈ J, decide (Fin.last n ∈ J))
        left_inv := by
          rintro ⟨J₀, b⟩
          apply Prod.ext
          · ext i
            cases b <;> simp [emb, Fin.castSucc_ne_last]
          · cases b <;> simp [emb, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
        right_inv := by
          intro J
          by_cases hlast : Fin.last n ∈ J
          · simp only [hlast, decide_true, ↓reduceIte]
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [hlast]
            · intro j
              simp [emb, Fin.castSucc_ne_last]
          · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [hlast, emb, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
            · intro j
              simp [emb] }
    have hcard_f : ∀ J₀ : Finset (Fin n), (e (J₀, false)).card = J₀.card := by
      intro J₀; simp [e]
    have hcard_t : ∀ J₀ : Finset (Fin n), (e (J₀, true)).card = J₀.card + 1 := by
      intro J₀
      have hnot : Fin.last n ∉ J₀.map emb := by
        simp [emb, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      simp [e, 𝓪                            hnot]
    have hsub_f : ∀ J₀ : Finset (Fin n), n + 1 - (e (J₀, false)).card = (n - J₀.card) + 1 := by
      intro J₀
      rw [hcard_f]
      have hle : J₀.card ≤ n := by simpa using 𝓇                   J₀
      omega
    have hsub_t : ∀ J₀ : Finset (Fin n), n + 1 - (e (J₀, true)).card = n - J₀.card := by
      intro J₀
      rw [hcard_t]
      omega
    have hsplit : ∀ F : Finset (Fin (n + 1)) → ℝ,
        (∑ J : Finset (Fin (n + 1)), F J) =
        (∑ J₀ : Finset (Fin n), F (e (J₀, false))) +
        (∑ J₀ : Finset (Fin n), F (e (J₀, true))) := by
      intro F
      rw [← 𝓈                 e _ _ (fun _ => rfl), 𝒲                    , 𝒾              ]
      rw [𝕤               , add_comm]
    have hwt_f : ∀ J₀ : Finset (Fin n),
        p ^ (e (J₀, false)).card * (1 - p) ^ (n + 1 - (e (J₀, false)).card) =
          (1 - p) * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) := by
      intro J₀
      rw [hsub_f, hcard_f, pow_succ]
      ring
    have hwt_t : ∀ J₀ : Finset (Fin n),
        p ^ (e (J₀, true)).card * (1 - p) ^ (n + 1 - (e (J₀, true)).card) =
          p * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) := by
      intro J₀
      rw [hsub_t, hcard_t, pow_succ]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit]
      simp only [hwt_f, hwt_t, ← 𝒯             , ih0]
      ring
    · rw [hsplit]
      simp only [hwt_f, hwt_t]
      simp only [hcard_f, hcard_t, 𝔤           , 𝔎           ]
      have hA : (∑ J₀ : Finset (Fin n),
          (1 - p) * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) * (J₀.card : ℝ)) =
          (1 - p) * (n * p) := by
        rw [← ih1, 𝒯             ]
        apply 𝒩                rfl
        intro J₀ _; ring
      have hB : (∑ J₀ : Finset (Fin n),
          p * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) * ((J₀.card : ℝ) + 1)) =
          p * (n * p + 1) := by
        have hstep : (∑ J₀ : Finset (Fin n),
            p * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) * ((J₀.card : ℝ) + 1)) =
          p * ((∑ J₀ : Finset (Fin n), p ^ J₀.card * (1 - p) ^ (n - J₀.card) * (J₀.card : ℝ)) +
            (∑ J₀ : Finset (Fin n), p ^ J₀.card * (1 - p) ^ (n - J₀.card))) := by
          rw [← 𝓆                     , 𝒯             ]
          apply 𝒩                rfl
          intro J₀ _
          ring
        rw [hstep, ih1, ih0]
      rw [hA, hB]
      ring
    · rw [hsplit]
      simp only [hwt_f, hwt_t]
      simp only [hcard_f, hcard_t, 𝔤           , 𝔎           ]
      have hcomb :
          (∑ J₀ : Finset (Fin n),
              (1 - p) * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) *
                ((J₀.card : ℝ) - ((n : ℝ) + 1) * p) ^ 2) +
          (∑ J₀ : Finset (Fin n),
              p * (p ^ J₀.card * (1 - p) ^ (n - J₀.card)) *
                (((J₀.card : ℝ) + 1) - ((n : ℝ) + 1) * p) ^ 2) =
          (∑ J₀ : Finset (Fin n),
              p ^ J₀.card * (1 - p) ^ (n - J₀.card) * ((J₀.card : ℝ) - n * p) ^ 2) +
          p * (1 - p) * (∑ J₀ : Finset (Fin n), p ^ J₀.card * (1 - p) ^ (n - J₀.card)) := by
        rw [← 𝓆                     , 𝒯             , ← 𝓆                     ]
        apply 𝒩                rfl
        intro J₀ _
        ring
      rw [hcomb, ih2, ih0]
      ring

/- Chebyshev lower-tail bound for the p-biased subset size: Pr(|J| < p*n/2) <= 4 / (p*n). -/
lemma bernoulli_subset_tail_bound {n : ℕ} {p : ℝ} (hn : 0 < n) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < p * n / 2),
      p ^ J.card * (1 - p) ^ (n - J.card)) ≤ 4 / (p * n) := by
  have hvar := (bernoulli_subset_moments n p).2.2
  have hnR : (0 : ℝ) < (n : ℝ) := 𝓿.mpr            hn
  have hpn : 0 < p * (n : ℝ) := mul_pos hp0 hnR
  have hquad :
      (p * n / 2) ^ 2 *
        (∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < p * n / 2),
          p ^ J.card * (1 - p) ^ (n - J.card)) ≤
      (n : ℝ) * p * (1 - p) := by
    rw [𝒯             , ← hvar]
    calc
      (∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < p * n / 2),
          (p * n / 2) ^ 2 * (p ^ J.card * (1 - p) ^ (n - J.card)))
        ≤ ∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < p * n / 2),
            p ^ J.card * (1 - p) ^ (n - J.card) * ((J.card : ℝ) - n * p) ^ 2 := by
          apply 𝒬                
          intro J hJ
          simp only [𝒢                , 𝒪              , true_and] at hJ
          have hw_nn : 0 ≤ p ^ J.card * (1 - p) ^ (n - J.card) := by
            apply mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg (by linarith) _)
          have hsq : (p * n / 2) ^ 2 ≤ ((J.card : ℝ) - n * p) ^ 2 := by nlinarith
          nlinarith
      _ ≤ ∑ J : Finset (Fin n),
            p ^ J.card * (1 - p) ^ (n - J.card) * ((J.card : ℝ) - n * p) ^ 2 := by
          apply 𝓣                               
          intro J
          apply mul_nonneg
          · exact mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg (by linarith) _)
          · exact sq_nonneg _
  have h1mp : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) * p := by nlinarith
  have h2 : (p * n / 2) ^ 2 *
      (∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < p * n / 2),
        p ^ J.card * (1 - p) ^ (n - J.card)) ≤ p * n := by linarith
  have hsq_pos : 0 < (p * n / 2) ^ 2 := by positivity
  rw [le_div_iff₀ hpn]
  nlinarith

/- Exact double-sum invariance for coordinate-subcube patching via the swap involution. -/
lemma sum_patch_eq {n : ℕ} (J : Finset (Fin n)) (G : 𝔽₃ n → ℝ) :
    (∑ z : 𝔽₃ n, ∑ w : 𝔽₃ n, G (fun i => if i ∈ J then w i else z i)) =
      (3 : ℝ) ^ n * ∑ x : 𝔽₃ n, G x := by
  let sw : 𝔽₃ n × 𝔽₃ n ≃ 𝔽₃ n × 𝔽₃ n :=
    { toFun := fun zw =>
        (fun i => if i ∈ J then zw.2 i else zw.1 i,
         fun i => if i ∈ J then zw.1 i else zw.2 i)
      invFun := fun zw =>
        (fun i => if i ∈ J then zw.2 i else zw.1 i,
         fun i => if i ∈ J then zw.1 i else zw.2 i)
      left_inv := by
        rintro ⟨z, w⟩
        apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [hi]
      right_inv := by
        rintro ⟨z, w⟩
        apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [hi] }
  have h0 : (∑ z : 𝔽₃ n, ∑ w : 𝔽₃ n, G (fun i => if i ∈ J then w i else z i)) =
      ∑ zw : 𝔽₃ n × 𝔽₃ n, G (fun i => if i ∈ J then zw.2 i else zw.1 i) :=
    (𝒲                     (fun zw : 𝔽₃ n × 𝔽₃ n =>
      G (fun i => if i ∈ J then zw.2 i else zw.1 i))).symm
  have h1 : (∑ zw : 𝔽₃ n × 𝔽₃ n, G (fun i => if i ∈ J then zw.2 i else zw.1 i)) =
      ∑ xy : 𝔽₃ n × 𝔽₃ n, G xy.1 :=
    𝓈                 sw _ _ (fun _ => rfl)
  rw [h0, h1, 𝒲                    , 𝒾              ]
  simp [𝓃               ]

/- Transporting a coordinate subcube (J, z) along an order equivalence e : Fin J.card ≃ J
gives a shifted combinatorial subspace (with zero shift on J) and preserves pullback density. -/
lemma subcube_to_combSubspace {n : ℕ} (J : Finset (Fin n)) (z : 𝔽₃ n) (A : Finset (𝔽₃ n)) :
    ∃ (blk : Fin n → Option (Fin J.card)) (z₀ : 𝔽₃ n) (e : Fin J.card ≃ J),
      (∀ j : Fin J.card, ∃ i : Fin n, blk i = some j) ∧
      (∀ (y : 𝔽₃ J.card) (i : Fin n),
        (match blk i with | some j => z₀ i + y j | none => z₀ i) =
        (if hi : i ∈ J then y (e.symm ⟨i, hi⟩) else z i)) ∧
      ((∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) /
          (3 : ℝ) ^ n =
        ((𝒦.filter           fun y : 𝔽₃ J.card =>
            (fun i => match blk i with | some j => z₀ i + y j | none => z₀ i) ∈ A).card : ℝ) /
          (3 : ℝ) ^ J.card) := by
  classical
  let e : Fin J.card ≃ J := (𝓗                        (𝓳                J)).symm
  let blk : Fin n → Option (Fin J.card) := fun i =>
    if hi : i ∈ J then some (e.symm ⟨i, hi⟩) else none
  let z₀ : 𝔽₃ n := fun i => if i ∈ J then 0 else z i
  refine ⟨blk, z₀, e, ?_, ?_, ?_⟩
  · intro j
    refine ⟨(e j).1, ?_⟩
    have hj : (e j).1 ∈ J := (e j).2
    simp only [blk, hj, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro y i
    by_cases hi : i ∈ J
    · simp only [blk, z₀, hi, dite_true, ↓reduceIte, zero_add]
    · simp only [blk, z₀, hi, dite_false, ↓reduceIte]
  · let A' : Finset (𝔽₃ J.card) := 𝒦.filter           fun y : 𝔽₃ J.card =>
      (fun i => match blk i with | some j => z₀ i + y j | none => z₀ i) ∈ A
    let proj : 𝔽₃ n → 𝔽₃ J.card := fun w j => w (e j).1
    have hmatch : ∀ w : 𝔽₃ n,
        (fun i => if i ∈ J then w i else z i) =
        (fun i => match blk i with | some j => z₀ i + proj w j | none => z₀ i) := by
      intro w
      funext i
      by_cases hi : i ∈ J
      · simp only [blk, z₀, proj, hi, dite_true, ↓reduceIte, zero_add, Equiv.apply_symm_apply]
      · simp only [blk, z₀, hi, dite_false, ↓reduceIte]
    have hsum_eq :
        (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) =
        (3 : ℝ) ^ (n - J.card) * (A'.card : ℝ) := by
      have hcard_eq :
          (𝒦.filter           fun w : 𝔽₃ n => (fun i => if i ∈ J then w i else z i) ∈ A).card =
          3 ^ (n - J.card) * A'.card := by
        let Jc : Finset (Fin n) := Jᶜ
        have hJc_card : Jc.card = n - J.card := by
          rw [𝓮                , 𝒿               ]
        let ec : Fin (n - J.card) ≃ Jc :=
          (𝓗                        (by rw [𝓳               , hJc_card])).symm
        let bij : 𝔽₃ n ≃ 𝔽₃ J.card × 𝔽₃ (n - J.card) :=
          { toFun := fun w => (fun j => w (e j).1, fun j => w (ec j).1)
            invFun := fun yv i =>
              if hi : i ∈ J then yv.1 (e.symm ⟨i, hi⟩)
              else yv.2 (ec.symm ⟨i, 𝓒.mpr                hi⟩)
            left_inv := by
              intro w
              funext i
              by_cases hi : i ∈ J
              · simp [hi]
              · simp [hi]
            right_inv := by
              rintro ⟨y, v⟩
              apply Prod.ext
              · funext j
                have hj : (e j).1 ∈ J := (e j).2
                simp [hj]
              · funext j
                have hj : (ec j).1 ∉ J := 𝓒.mp                (ec j).2
                simp [hj] }
        have hfbij :
            (𝒦.filter           fun w : 𝔽₃ n => (fun i => if i ∈ J then w i else z i) ∈ A).card =
            (A' ×ˢ (𝒦           : Finset (𝔽₃ (n - J.card)))).card := by
          refine 𝔦               (fun w _ => bij w) ?_ ?_ ?_
          · intro w hw
            simp only [𝒢                , 𝒪              , true_and] at hw
            simp only [𝓷                 , 𝒪              , and_true, A',
              𝒢                , true_and]
            rw [hmatch w] at hw
            exact hw
          · intro w₁ _ w₂ _ h
            exact bij.injective h
          · intro yv hyv
            simp only [𝓷                 , 𝒪              , and_true, A',
              𝒢                , true_and] at hyv
            refine ⟨bij.symm yv, ?_, bij.apply_symm_apply yv⟩
            simp only [𝒢                , 𝒪              , true_and]
            rw [hmatch (bij.symm yv)]
            have hproj : proj (bij.symm yv) = yv.1 := by
              funext j
              have h1 := congrArg Prod.fst (bij.apply_symm_apply yv)
              exact congrFun h1 j
            rw [hproj]
            exact hyv
        rw [hfbij, 𝕁                  , 𝒹               , card_F3, mul_comm]
      have hsum_card :
          (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) =
          ((𝒦.filter           fun w : 𝔽₃ n =>
              (fun i => if i ∈ J then w i else z i) ∈ A).card : ℝ) := by
        simp
      rw [hsum_card, hcard_eq]
      push_cast
      rfl
    rw [hsum_eq]
    have hle : J.card ≤ n := by simpa using 𝓇                   J
    have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - J.card) * (3 : ℝ) ^ J.card := by
      rw [← pow_add, 𝔁                  hle]
    rw [hpow]
    have h3a : (3 : ℝ) ^ (n - J.card) ≠ 0 := by positivity
    exact mul_div_mul_left _ _ h3a

/- Transporting a product correlation over J on F_3^n to F_3^(J.card) along e : Fin J.card ≃ J. -/
lemma sum_patch_prod_eq {n : ℕ} (J : Finset (Fin n)) (z : 𝔽₃ n) (e : Fin J.card ≃ J)
    (f : 𝔽₃ n → ℝ) (P : Fin n → ZMod 3 → ℂ) :
    (∑ w : 𝔽₃ n, (f (fun i => if i ∈ J then w i else z i) : ℂ) * ∏ i ∈ J, P i (w i)) /
      (3 : ℂ) ^ n =
    (∑ y : 𝔽₃ J.card,
      (f (fun i => if hi : i ∈ J then y (e.symm ⟨i, hi⟩) else z i) : ℂ) *
        ∏ j : Fin J.card, P (e j).1 (y j)) / (3 : ℂ) ^ J.card := by
  classical
  let Jc : Finset (Fin n) := Jᶜ
  have hJc_card : Jc.card = n - J.card := by
    rw [𝓮                , 𝒿               ]
  let ec : Fin (n - J.card) ≃ Jc :=
    (𝓗                        (by rw [𝓳               , hJc_card])).symm
  let bij : 𝔽₃ n ≃ 𝔽₃ J.card × 𝔽₃ (n - J.card) :=
    { toFun := fun w => (fun j => w (e j).1, fun j => w (ec j).1)
      invFun := fun yv i =>
        if hi : i ∈ J then yv.1 (e.symm ⟨i, hi⟩)
        else yv.2 (ec.symm ⟨i, 𝓒.mpr                hi⟩)
      left_inv := by
        intro w; funext i; by_cases hi : i ∈ J <;> simp [hi]
      right_inv := by
        rintro ⟨y, v⟩
        apply Prod.ext
        · funext j; have hj : (e j).1 ∈ J := (e j).2; simp [hj]
        · funext j; have hj : (ec j).1 ∉ J := 𝓒.mp                (ec j).2; simp [hj] }
  have hsum :
      (∑ w : 𝔽₃ n, (f (fun i => if i ∈ J then w i else z i) : ℂ) * ∏ i ∈ J, P i (w i)) =
      (3 : ℂ) ^ (n - J.card) *
        (∑ y : 𝔽₃ J.card,
          (f (fun i => if hi : i ∈ J then y (e.symm ⟨i, hi⟩) else z i) : ℂ) *
            ∏ j : Fin J.card, P (e j).1 (y j)) := by
    rw [𝓈                 bij _ (fun yv =>
      (f (fun i => if hi : i ∈ J then yv.1 (e.symm ⟨i, hi⟩) else z i) : ℂ) *
        ∏ j : Fin J.card, P (e j).1 (yv.1 j))]
    · rw [𝒲                    , 𝒾              ]
      simp only [𝓃               , 𝒹               , card_F3, nsmul_eq_mul,
        𝓐           , 𝓍             ]
    · intro w
      congr 1
      · congr 1
        congr 1
        funext i
        by_cases hi : i ∈ J
        · simp [bij, hi]
        · simp [hi]
      · rw [← 𝖏                    J]
        refine 𝕥                  e.symm _ _ ?_
        intro x
        simp [bij]
  rw [hsum]
  have hle : J.card ≤ n := by simpa using 𝓇                   J
  have hpow : (3 : ℂ) ^ n = (3 : ℂ) ^ (n - J.card) * (3 : ℂ) ^ J.card := by
    rw [← pow_add, 𝔁                  hle]
  rw [hpow]
  have h3a : (3 : ℂ) ^ (n - J.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_div_mul_left _ _ h3a

/- ============================================================================
   Part 4: Product-Function Correlation to Shifted Combinatorial Subspace Increment
   ============================================================================ -/

/- Elementary complex norm bound: ||z|| <= |z.re| + |z.im|. -/
lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hnn : 0 ≤ |z.re| + |z.im| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [𝓵              , 𝓾                   ]
    have hre : z.re * z.re = |z.re| ^ 2 := by rw [sq_abs, sq]
    have him : z.im * z.im = |z.im| ^ 2 := by rw [sq_abs, sq]
    have hprod : 0 ≤ |z.re| * |z.im| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  nlinarith [norm_nonneg z]

/- Telescoping product error bound in C: if ||u_i|| <= 1, ||v_i|| <= 1, and ||u_i - v_i|| <= eta
on a finite set S, then ||prod u - prod v|| <= S.card * eta. -/
lemma norm_prod_sub_prod_le {ι : Type*} (S : Finset ι) (u v : ι → ℂ) {η : ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) (hv : ∀ i ∈ S, ‖v i‖ ≤ 1)
    (hdiff : ∀ i ∈ S, ‖u i - v i‖ ≤ η) :
    ‖(∏ i ∈ S, u i) - (∏ i ∈ S, v i)‖ ≤ (S.card : ℝ) * η := by
  classical
  induction S using 𝖒                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝕍                  ha, 𝕍                  ha, 𝓪                            ha,
      𝔤           , 𝔎           ]
    have hsplit : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        (u a - v a) * (∏ i ∈ s, u i) + v a * ((∏ i ∈ s, u i) - (∏ i ∈ s, v i)) := by ring
    rw [hsplit]
    have hprod_u : ‖∏ i ∈ s, u i‖ ≤ 1 := by
      rw [norm_prod]
      exact 𝓩                  (fun i _ => norm_nonneg _)
        (fun i hi => hu i (𝓶                        hi))
    have hva : ‖v a‖ ≤ 1 := hv a (𝔴                      a s)
    have hda : ‖u a - v a‖ ≤ η := hdiff a (𝔴                      a s)
    have hih := ih (fun i hi => hu i (𝓶                        hi))
      (fun i hi => hv i (𝓶                        hi))
      (fun i hi => hdiff i (𝓶                        hi))
    calc
      ‖(u a - v a) * (∏ i ∈ s, u i) + v a * ((∏ i ∈ s, u i) - (∏ i ∈ s, v i))‖
        ≤ ‖(u a - v a) * (∏ i ∈ s, u i)‖ + ‖v a * ((∏ i ∈ s, u i) - (∏ i ∈ s, v i))‖ :=
          norm_add_le _ _
      _ = ‖u a - v a‖ * ‖∏ i ∈ s, u i‖ + ‖v a‖ * ‖(∏ i ∈ s, u i) - (∏ i ∈ s, v i)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ η * 1 + 1 * ((s.card : ℝ) * η) := by
          apply add_le_add
          · exact mul_le_mul hda hprod_u (norm_nonneg _) (le_trans (norm_nonneg _) hda)
          · exact mul_le_mul hva hih (norm_nonneg _) (by norm_num)
      _ = ((s.card : ℝ) + 1) * η := by ring

/- Interval discretization of [-1, 1] into B bins of width <= 2/B. -/
lemma exists_unit_interval_bucketing (B : ℕ) (hB : 1 ≤ B) :
    ∃ slot : ℝ → Fin B, ∀ u v : ℝ,
      |u| ≤ 1 → |v| ≤ 1 → slot u = slot v → |u - v| ≤ 2 / (B : ℝ) := by
  let slot : ℝ → Fin B := fun u =>
    ⟨min (B - 1) (𝔨         (((u + 1) / 2) * (B : ℝ))), by omega⟩
  refine ⟨slot, ?_⟩
  intro u v hu hv heq
  have hval : min (B - 1) (𝔨         (((u + 1) / 2) * (B : ℝ))) =
      min (B - 1) (𝔨         (((v + 1) / 2) * (B : ℝ))) := congrArg Fin.val heq
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hu0 : 0 ≤ ((u + 1) / 2) * (B : ℝ) := by
    have h1 : -1 ≤ u := neg_le_of_abs_le hu
    nlinarith
  have hv0 : 0 ≤ ((v + 1) / 2) * (B : ℝ) := by
    have h1 : -1 ≤ v := neg_le_of_abs_le hv
    nlinarith
  have huB : ((u + 1) / 2) * (B : ℝ) ≤ (B : ℝ) := by
    have h1 : u ≤ 1 := le_of_abs_le hu
    nlinarith
  have hvB : ((v + 1) / 2) * (B : ℝ) ≤ (B : ℝ) := by
    have h1 : v ≤ 1 := le_of_abs_le hv
    nlinarith
  set fu := 𝔨         (((u + 1) / 2) * (B : ℝ))
  set fv := 𝔨         (((v + 1) / 2) * (B : ℝ))
  have hdiff1 : |((u + 1) / 2) * (B : ℝ) - ((v + 1) / 2) * (B : ℝ)| ≤ 1 := by
    by_cases hlt : fu < B - 1
    · have hminu : min (B - 1) fu = fu := Nat.min_eq_right (by omega)
      rw [hminu] at hval
      have hltv : fv < B - 1 := by omega
      have hfeq : fu = fv := by omega
      have hu_lo : (fu : ℝ) ≤ ((u + 1) / 2) * (B : ℝ) := 𝔣            hu0
      have hu_hi : ((u + 1) / 2) * (B : ℝ) < (fu : ℝ) + 1 := 𝕒                    _
      have hv_lo : (fu : ℝ) ≤ ((v + 1) / 2) * (B : ℝ) := by rw [hfeq]; exact 𝔣            hv0
      have hv_hi : ((v + 1) / 2) * (B : ℝ) < (fu : ℝ) + 1 := by
        rw [hfeq]; exact 𝕒                    _
      rw [abs_le]
      constructor <;> linarith
    · have hminu : min (B - 1) fu = B - 1 := Nat.min_eq_left (by omega)
      rw [hminu] at hval
      have hgev : B - 1 ≤ fv := by omega
      have hu_lo : ((B - 1 : ℕ) : ℝ) ≤ ((u + 1) / 2) * (B : ℝ) :=
        le_trans (𝔅.mpr           (by omega : B - 1 ≤ fu)) (𝔣            hu0)
      have hv_lo : ((B - 1 : ℕ) : ℝ) ≤ ((v + 1) / 2) * (B : ℝ) :=
        le_trans (𝔅.mpr           hgev) (𝔣            hv0)
      have hBm1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub hB, 𝔎           ]
      rw [hBm1] at hu_lo hv_lo
      rw [abs_le]
      constructor <;> linarith
  have hscaled : |u - v| * ((B : ℝ) / 2) ≤ 1 := by
    have heq_sub : ((u + 1) / 2) * (B : ℝ) - ((v + 1) / 2) * (B : ℝ) = (u - v) * ((B : ℝ) / 2) := by
      ring
    rw [heq_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) / 2)] at hdiff1
    exact hdiff1
  rw [le_div_iff₀ hBpos]
  linarith

/- Pigeonhole extraction of r pairwise-disjoint same-fiber triples from any finset of size
>= 2 * |beta| + 3 * r. -/
lemma exists_disjoint_same_fiber_triples {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (key : α → β) :
    ∀ (r : ℕ) (s : Finset α), 2 * 𝒽            β + 3 * r ≤ s.card →
      ∃ T : Fin r → Fin 3 → α,
        (∀ j a, T j a ∈ s) ∧
        𝓠                  (fun ja : Fin r × Fin 3 => T ja.1 ja.2) ∧
        (∀ j a, key (T j a) = key (T j 0)) := by
  intro r
  induction r with
  | zero =>
    intro s _
    exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun ⟨j, _⟩ => Fin.elim0 j,
      fun j => Fin.elim0 j⟩
  | succ r ih =>
    intro s hs
    have hgt : 𝒽            β * 2 < s.card := by omega
    have hex_b : ∃ b : β, 3 ≤ (s.filter fun x => key x = b).card := by
      by_contra hall
      push Not at hall
      have hsum : s.card ≤ 𝒽            β * 2 := by
        rw [𝖗                                 (f := key) (t := 𝒦          ) (fun _ _ => 𝒪               _)]
        calc
          (∑ b : β, (s.filter fun x => key x = b).card) ≤ ∑ _b : β, 2 :=
            𝒬                 (fun b _ => Nat.le_of_lt_succ (hall b))
          _ = 𝒽            β * 2 := by simp
      omega
    obtain ⟨b, hb3⟩ := hex_b
    let fib := s.filter fun x => key x = b
    have hfib3 : 3 ≤ fib.card := hb3
    have h1 : fib.Nonempty := 𝔊.mp               (by omega)
    obtain ⟨x₀, hx₀⟩ := h1
    have h2 : (fib.erase x₀).Nonempty := by
      rw [← 𝔊              , 𝓘                        hx₀]
      omega
    obtain ⟨x₁, hx₁⟩ := h2
    have h3 : ((fib.erase x₀).erase x₁).Nonempty := by
      rw [← 𝔊              , 𝓘                        hx₁, 𝓘                        hx₀]
      omega
    obtain ⟨x₂, hx₂⟩ := h3
    have hx₁_ne_x₀ : x₁ ≠ x₀ := (𝓌.mp                hx₁).1
    have hx₂_ne_x₁ : x₂ ≠ x₁ := (𝓌.mp                hx₂).1
    have hx₂_ne_x₀ : x₂ ≠ x₀ := (𝓌.mp                (𝓌.mp                hx₂).2).1
    have hx₀_fib : x₀ ∈ fib := hx₀
    have hx₁_fib : x₁ ∈ fib := (𝓌.mp                hx₁).2
    have hx₂_fib : x₂ ∈ fib := (𝓌.mp                (𝓌.mp                hx₂).2).2
    have hx₀_s : x₀ ∈ s := (𝒢.mp                 hx₀_fib).1
    have hx₁_s : x₁ ∈ s := (𝒢.mp                 hx₁_fib).1
    have hx₂_s : x₂ ∈ s := (𝒢.mp                 hx₂_fib).1
    have hk₀ : key x₀ = b := (𝒢.mp                 hx₀_fib).2
    have hk₁ : key x₁ = b := (𝒢.mp                 hx₁_fib).2
    have hk₂ : key x₂ = b := (𝒢.mp                 hx₂_fib).2
    let s' := ((s.erase x₀).erase x₁).erase x₂
    have hs'_card : 2 * 𝒽            β + 3 * r ≤ s'.card := by
      have hx₁_in : x₁ ∈ s.erase x₀ := 𝓌.mpr                ⟨hx₁_ne_x₀, hx₁_s⟩
      have hx₂_in : x₂ ∈ (s.erase x₀).erase x₁ :=
        𝓌.mpr                ⟨hx₂_ne_x₁, 𝓌.mpr                ⟨hx₂_ne_x₀, hx₂_s⟩⟩
      have hc : s'.card = s.card - 3 := by
        dsimp only [s']
        rw [𝓘                        hx₂_in, 𝓘                        hx₁_in,
          𝓘                        hx₀_s]
        omega
      omega
    obtain ⟨T₀, hT₀_mem, hT₀_inj, hT₀_key⟩ := ih s' hs'_card
    let trip : Fin 3 → α := fun a => match a.val with | 0 => x₀ | 1 => x₁ | _ => x₂
    let T : Fin (r + 1) → Fin 3 → α := Fin.cons trip T₀
    have hnot_mem : ∀ j a, T₀ j a ≠ x₀ ∧ T₀ j a ≠ x₁ ∧ T₀ j a ≠ x₂ := by
      intro j a
      have hm := hT₀_mem j a
      dsimp only [s'] at hm
      have h2' := 𝓌.mp                hm
      have h1' := 𝓌.mp                h2'.2
      have h0' := 𝓌.mp                h1'.2
      exact ⟨h0'.1, h1'.1, h2'.1⟩
    refine ⟨T, ?_, ?_, ?_⟩
    · intro j a
      refine Fin.cases ?_ ?_ j
      · simp only [T, Fin.cons_zero, trip]
        fin_cases a
        · exact hx₀_s
        · exact hx₁_s
        · exact hx₂_s
      · intro j'
        simp only [T, Fin.cons_succ]
        have hm := hT₀_mem j' a
        exact 𝔐                   _ _ (𝔐                   _ _ (𝔐                   _ _ hm))
    · rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ heq
      refine Fin.cases (motive := fun j₁ => ∀ j₂ a₁ a₂, T j₁ a₁ = T j₂ a₂ → (j₁, a₁) = (j₂, a₂))
        ?_ ?_ j₁ j₂ a₁ a₂ heq
      · intro j₂ a₁ a₂ h
        refine Fin.cases (motive := fun j₂ => T 0 a₁ = T j₂ a₂ → ((0 : Fin (r + 1)), a₁) = (j₂, a₂))
          ?_ ?_ j₂ h
        · intro h'
          simp only [T, Fin.cons_zero, trip] at h'
          have ha : a₁ = a₂ := by
            fin_cases a₁ <;> fin_cases a₂ <;> simp_all
          rw [ha]
        · intro j₂' h'
          simp only [T, Fin.cons_zero, Fin.cons_succ, trip] at h'
          exfalso
          have hnm := hnot_mem j₂' a₂
          fin_cases a₁
          · exact hnm.1 h'.symm
          · exact hnm.2.1 h'.symm
          · exact hnm.2.2 h'.symm
      · intro j₁' j₂ a₁ a₂ h
        refine Fin.cases (motive := fun j₂ => T j₁'.succ a₁ = T j₂ a₂ → (j₁'.succ, a₁) = (j₂, a₂))
          ?_ ?_ j₂ h
        · intro h'
          simp only [T, Fin.cons_zero, Fin.cons_succ, trip] at h'
          exfalso
          have hnm := hnot_mem j₁' a₁
          fin_cases a₂
          · exact hnm.1 h'
          · exact hnm.2.1 h'
          · exact hnm.2.2 h'
        · intro j₂' h'
          simp only [T, Fin.cons_succ] at h'
          have hpair := hT₀_inj (a₁ := (j₁', a₁)) (a₂ := (j₂', a₂)) h'
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          rfl
    · intro j a
      refine Fin.cases ?_ ?_ j
      · simp only [T, Fin.cons_zero, trip]
        fin_cases a <;> simp [hk₀, hk₁, hk₂]
      · intro j'
        simp only [T, Fin.cons_succ]
        exact hT₀_key j' a

/- Balanced triple invariance in ZMod 3: if (a, b, c) are pairwise distinct in ZMod 3, then
for every y in ZMod 3, q(a + y) * q(b + y) * q(c + y) = q(0) * q(1) * q(2). -/
lemma prod_balanced_triple_zmod3 (q : ZMod 3 → ℂ) {a b c : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y : ZMod 3) :
    q (a + y) * q (b + y) * q (c + y) = q 0 * q 1 * q 2 := by
  have h3 : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by
    intro u
    fin_cases u
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  rcases h3 a with rfl | rfl | rfl <;>
    rcases h3 b with rfl | rfl | rfl <;>
    rcases h3 c with rfl | rfl | rfl
  all_goals first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | skip
  all_goals (rcases h3 y with rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, h11, h12, h21, h22] <;> ring)

/- Chebyshev bound on the number of balanced triples among r pairwise-disjoint triples
in F_3^m: the fraction of w with fewer than r/9 balanced triples is at most 14/r. -/
lemma balanced_triple_chebyshev {m r : ℕ} (hr : 1 ≤ r) (T : Fin r → Fin 3 → Fin m)
    (hT : 𝓠                  (fun ja : Fin r × Fin 3 => T ja.1 ja.2)) :
    ((𝒦.filter           fun w : 𝔽₃ m =>
        (𝒦.filter           fun j : Fin r =>
          w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2)).card < r / 9).card : ℝ) ≤
      (14 : ℝ) / (r : ℝ) * (3 : ℝ) ^ m := by
  have hnat6 :
      (∑ a : ZMod 3, ∑ b : ZMod 3, ∑ c : ZMod 3,
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then (1 : ℕ) else 0) = 6 := by decide
  classical
  have hcount6 :
      (∑ u : Fin 3 → ZMod 3,
        if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) = 6 := by
    let e3 : (Fin 3 → ZMod 3) ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
      { toFun := fun u => (u 0, u 1, u 2)
        invFun := fun abc a => match a.val with | 0 => abc.1 | 1 => abc.2.1 | _ => abc.2.2
        left_inv := by intro u; funext a; fin_cases a <;> rfl
        right_inv := by rintro ⟨a, b, c⟩; rfl }
    have heq3 :
        (∑ u : Fin 3 → ZMod 3,
          if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) =
        ∑ abc : ZMod 3 × ZMod 3 × ZMod 3,
          if abc.1 ≠ abc.2.1 ∧ abc.1 ≠ abc.2.2 ∧ abc.2.1 ≠ abc.2.2 then (1 : ℝ) else 0 :=
      𝓈                 e3
        (fun u => if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0)
        (fun abc => if abc.1 ≠ abc.2.1 ∧ abc.1 ≠ abc.2.2 ∧ abc.2.1 ≠ abc.2.2 then (1 : ℝ) else 0)
        (fun _ => rfl)
    have hsplit3 :
        (∑ abc : ZMod 3 × ZMod 3 × ZMod 3,
          if abc.1 ≠ abc.2.1 ∧ abc.1 ≠ abc.2.2 ∧ abc.2.1 ≠ abc.2.2 then (1 : ℝ) else 0) =
        ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ c : ZMod 3,
          if a ≠ b ∧ a ≠ c ∧ b ≠ c then (1 : ℝ) else 0 := by
      rw [𝒲                    ]
      apply 𝒩                rfl; intro a _
      exact 𝒲                     _
    rw [heq3, hsplit3]
    have hnatR : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [← hnatR, ← hnat6]
    rw [𝔹           ]; apply 𝒩                rfl; intro a _
    rw [𝔹           ]; apply 𝒩                rfl; intro b _
    rw [𝔹           ]; apply 𝒩                rfl; intro c _
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c <;> simp [h]
  let X : Fin r → 𝔽₃ m → ℝ := fun j w =>
    if w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2) then 1 else 0
  have hsingle : ∀ j : Fin r, (∑ w : 𝔽₃ m, X j w) = (2 / 9 : ℝ) * (3 : ℝ) ^ m := by
    intro j
    let S : Finset (Fin m) := {T j 0, T j 1, T j 2}
    have h01 : T j 0 ≠ T j 1 := fun h => by
      have := hT (a₁ := (j, 0)) (a₂ := (j, 1)) h; simp at this
    have h02 : T j 0 ≠ T j 2 := fun h => by
      have := hT (a₁ := (j, 0)) (a₂ := (j, 2)) h; simp at this
    have h12 : T j 1 ≠ T j 2 := fun h => by
      have := hT (a₁ := (j, 1)) (a₂ := (j, 2)) h; simp at this
    have hScard : S.card = 3 := by
      dsimp only [S]
      rw [𝓪                           , 𝓪                           , 𝖔                    ]
      · simp [h12]
      · simp [h01, h02]
    let eS : Fin 3 ≃ S :=
      { toFun := fun a => ⟨T j a, by fin_cases a <;> simp [S]⟩
        invFun := fun i =>
          if i.1 = T j 0 then 0 else if i.1 = T j 1 then 1 else 2
        left_inv := by
          intro a; fin_cases a <;> simp [h01.symm, h02.symm, h12.symm]
        right_inv := by
          rintro ⟨i, hi⟩
          simp only [S, 𝕖                , 𝔷                   ] at hi
          rcases hi with rfl | rfl | rfl <;> simp [h01.symm, h02.symm, h12.symm] }
    let Sc : Finset (Fin m) := Sᶜ
    have hScc : Sc.card = m - 3 := by rw [𝓮                , 𝒿               , hScard]
    let eSc : Fin (m - 3) ≃ Sc :=
      (𝓗                        (by rw [𝓳               , hScc])).symm
    let bij : 𝔽₃ m ≃ (Fin 3 → ZMod 3) × 𝔽₃ (m - 3) :=
      { toFun := fun w => (fun a => w (T j a), fun l => w (eSc l).1)
        invFun := fun uv i =>
          if hi : i ∈ S then uv.1 (eS.symm ⟨i, hi⟩)
          else uv.2 (eSc.symm ⟨i, 𝓒.mpr                hi⟩)
        left_inv := by
          intro w; funext i
          by_cases hi : i ∈ S
          · simp only [hi, dite_true]
            have h1 : T j (eS.symm ⟨i, hi⟩) = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
            rw [h1]
          · simp [hi]
        right_inv := by
          rintro ⟨u, v⟩
          apply Prod.ext
          · funext a
            have ha : T j a ∈ S := (eS a).2
            simp only [ha, dite_true]
            have h1 : eS.symm ⟨T j a, ha⟩ = a := eS.symm_apply_apply a
            rw [h1]
          · funext l
            have hl : (eSc l).1 ∉ S := 𝓒.mp                (eSc l).2
            simp [hl] }
    have hsum_eq : (∑ w : 𝔽₃ m, X j w) =
        ∑ uv : (Fin 3 → ZMod 3) × 𝔽₃ (m - 3),
          if uv.1 0 ≠ uv.1 1 ∧ uv.1 0 ≠ uv.1 2 ∧ uv.1 1 ≠ uv.1 2 then (1 : ℝ) else 0 :=
      𝓈                 bij (fun w => X j w)
        (fun uv => if uv.1 0 ≠ uv.1 1 ∧ uv.1 0 ≠ uv.1 2 ∧ uv.1 1 ≠ uv.1 2 then (1 : ℝ) else 0)
        (fun _ => rfl)
    have hsplit1 :
        (∑ uv : (Fin 3 → ZMod 3) × 𝔽₃ (m - 3),
          if uv.1 0 ≠ uv.1 1 ∧ uv.1 0 ≠ uv.1 2 ∧ uv.1 1 ≠ uv.1 2 then (1 : ℝ) else 0) =
        ∑ u : Fin 3 → ZMod 3, ∑ _v : 𝔽₃ (m - 3),
          if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0 :=
      𝒲                     _
    rw [hsum_eq, hsplit1, 𝒾              ]
    simp only [𝓃               , 𝒹               , card_F3, nsmul_eq_mul,
      𝓐           , 𝓍             ]
    have hm3 : 3 ≤ m := by
      calc 3 = S.card := hScard.symm
      _ ≤ 𝒽            (Fin m) := 𝓇                   S
      _ = m := 𝒿                m
    rw [hcount6]
    have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 3) * 27 := by
      have : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 3) * (3 : ℝ) ^ 3 := by
        rw [← pow_add, 𝔁                  hm3]
      rw [this]; norm_num
    rw [hpow]
    ring
  have hpair : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      (∑ w : 𝔽₃ m, X j₁ w * X j₂ w) = (4 / 81 : ℝ) * (3 : ℝ) ^ m := by
    intro j₁ j₂ hjne
    let S : Finset (Fin m) := {T j₁ 0, T j₁ 1, T j₁ 2, T j₂ 0, T j₂ 1, T j₂ 2}
    let idx6 : Fin 3 ⊕ Fin 3 → Fin r × Fin 3 := fun k =>
      match k with | Sum.inl a => (j₁, a) | Sum.inr a => (j₂, a)
    have hidx_inj : 𝓠                  (fun k : Fin 3 ⊕ Fin 3 => T (idx6 k).1 (idx6 k).2) := by
      intro k₁ k₂ h
      have hpair_eq := hT h
      rcases k₁ with a₁ | a₁ <;> rcases k₂ with a₂ | a₂ <;> simp_all [idx6, hjne.symm]
    have hS_eq : S = 𝒦.image           (fun k : Fin 3 ⊕ Fin 3 => T (idx6 k).1 (idx6 k).2) := by
      ext i
      simp only [S, 𝕖                , 𝔷                   , 𝓥               ,
        𝒪              , true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨Sum.inl 0, rfl⟩
        · exact ⟨Sum.inl 1, rfl⟩
        · exact ⟨Sum.inl 2, rfl⟩
        · exact ⟨Sum.inr 0, rfl⟩
        · exact ⟨Sum.inr 1, rfl⟩
        · exact ⟨Sum.inr 2, rfl⟩
      · rintro ⟨k, rfl⟩
        rcases k with a | a <;> fin_cases a <;> simp [idx6]
    have hScard : S.card = 6 := by
      rw [hS_eq, 𝖕                              _ hidx_inj, 𝒹               , 𝕦               ,
        𝒿               ]
    let eS : Fin 3 ⊕ Fin 3 ≃ S :=
      Equiv.ofBijective (fun k => ⟨T (idx6 k).1 (idx6 k).2, by
        rw [hS_eq]; exact 𝔈                       _ (𝒪               k)⟩)
        ⟨fun k₁ k₂ h => hidx_inj (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
          rw [hS_eq, 𝓥               ] at hi
          rcases hi with ⟨k, _, rfl⟩
          exact ⟨k, rfl⟩⟩
    let Sc : Finset (Fin m) := Sᶜ
    have hScc : Sc.card = m - 6 := by rw [𝓮                , 𝒿               , hScard]
    let eSc : Fin (m - 6) ≃ Sc :=
      (𝓗                        (by rw [𝓳               , hScc])).symm
    let bij : 𝔽₃ m ≃ (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × 𝔽₃ (m - 6) :=
      { toFun := fun w => (fun a => w (T j₁ a), fun a => w (T j₂ a), fun l => w (eSc l).1)
        invFun := fun uvw i =>
          if hi : i ∈ S then
            match eS.symm ⟨i, hi⟩ with
            | Sum.inl a => uvw.1 a
            | Sum.inr a => uvw.2.1 a
          else uvw.2.2 (eSc.symm ⟨i, 𝓒.mpr                hi⟩)
        left_inv := by
          intro w; funext i
          by_cases hi : i ∈ S
          · simp only [hi, dite_true]
            have hk : T (idx6 (eS.symm ⟨i, hi⟩)).1 (idx6 (eS.symm ⟨i, hi⟩)).2 = i :=
              congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
            cases hcase : eS.symm ⟨i, hi⟩ with
            | inl a => simp only [hcase, idx6] at hk; exact congrArg w hk
            | inr a => simp only [hcase, idx6] at hk; exact congrArg w hk
          · simp [hi]
        right_inv := by
          rintro ⟨u, v, rest⟩
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · funext a
            have hm : T j₁ a ∈ S := (eS (Sum.inl a)).2
            simp only [hm, dite_true]
            have h0 : eS.symm ⟨T j₁ a, hm⟩ = Sum.inl a := eS.symm_apply_apply (Sum.inl a)
            rw [h0]
          · funext a
            have hm : T j₂ a ∈ S := (eS (Sum.inr a)).2
            simp only [hm, dite_true]
            have h0 : eS.symm ⟨T j₂ a, hm⟩ = Sum.inr a := eS.symm_apply_apply (Sum.inr a)
            rw [h0]
          · funext l
            have hl : (eSc l).1 ∉ S := 𝓒.mp                (eSc l).2
            simp [hl] }
    have hsum_eq : (∑ w : 𝔽₃ m, X j₁ w * X j₂ w) =
        ∑ uvw : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × 𝔽₃ (m - 6),
          (if uvw.1 0 ≠ uvw.1 1 ∧ uvw.1 0 ≠ uvw.1 2 ∧ uvw.1 1 ≠ uvw.1 2 then (1 : ℝ) else 0) *
          (if uvw.2.1 0 ≠ uvw.2.1 1 ∧ uvw.2.1 0 ≠ uvw.2.1 2 ∧ uvw.2.1 1 ≠ uvw.2.1 2 then (1 : ℝ) else 0) :=
      𝓈                 bij (fun w => X j₁ w * X j₂ w)
        (fun uvw =>
          (if uvw.1 0 ≠ uvw.1 1 ∧ uvw.1 0 ≠ uvw.1 2 ∧ uvw.1 1 ≠ uvw.1 2 then (1 : ℝ) else 0) *
          (if uvw.2.1 0 ≠ uvw.2.1 1 ∧ uvw.2.1 0 ≠ uvw.2.1 2 ∧ uvw.2.1 1 ≠ uvw.2.1 2 then (1 : ℝ) else 0))
        (fun _ => rfl)
    have hsplit2 :
        (∑ uvw : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × 𝔽₃ (m - 6),
          (if uvw.1 0 ≠ uvw.1 1 ∧ uvw.1 0 ≠ uvw.1 2 ∧ uvw.1 1 ≠ uvw.1 2 then (1 : ℝ) else 0) *
          (if uvw.2.1 0 ≠ uvw.2.1 1 ∧ uvw.2.1 0 ≠ uvw.2.1 2 ∧ uvw.2.1 1 ≠ uvw.2.1 2 then (1 : ℝ) else 0)) =
        ∑ u : Fin 3 → ZMod 3, ∑ v : Fin 3 → ZMod 3, ∑ _rest : 𝔽₃ (m - 6),
          (if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) *
          (if v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 then (1 : ℝ) else 0) := by
      rw [𝒲                    ]
      apply 𝒩                rfl; intro u _
      exact 𝒲                     _
    rw [hsum_eq, hsplit2]
    have hinner : ∀ u : Fin 3 → ZMod 3,
        (∑ v : Fin 3 → ZMod 3, ∑ _rest : 𝔽₃ (m - 6),
          (if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) *
          (if v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 then (1 : ℝ) else 0)) =
        (if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) * (6 * (3 : ℝ) ^ (m - 6)) := by
      intro u
      simp only [𝓃               , 𝒹               , card_F3, nsmul_eq_mul,
        𝓐           , 𝓍             ]
      have hpull :
          (∑ v : Fin 3 → ZMod 3, (3 : ℝ) ^ (m - 6) *
            ((if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) *
             (if v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 then (1 : ℝ) else 0))) =
          (if u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2 then (1 : ℝ) else 0) * (3 : ℝ) ^ (m - 6) *
            (∑ v : Fin 3 → ZMod 3,
              if v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 then (1 : ℝ) else 0) := by
        rw [𝒯             ]
        apply 𝒩                rfl
        intro v _
        ring
      rw [hpull, hcount6]
      ring
    simp only [hinner]
    rw [← 𝓉             , hcount6]
    have hm6 : 6 ≤ m := by
      calc 6 = S.card := hScard.symm
      _ ≤ 𝒽            (Fin m) := 𝓇                   S
      _ = m := 𝒿                m
    have hpow : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 6) * 729 := by
      have : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 6) * (3 : ℝ) ^ 6 := by
        rw [← pow_add, 𝔁                  hm6]
      rw [this]; norm_num
    rw [hpow]
    ring
  have hvar :
      (∑ w : 𝔽₃ m, ((∑ j : Fin r, X j w) - (2 / 9 : ℝ) * (r : ℝ)) ^ 2) =
        (14 / 81 : ℝ) * (r : ℝ) * (3 : ℝ) ^ m := by
    have hcenter : ∀ w : 𝔽₃ m,
        ((∑ j : Fin r, X j w) - (2 / 9 : ℝ) * (r : ℝ)) ^ 2 =
        ∑ j₁ : Fin r, ∑ j₂ : Fin r, (X j₁ w - 2 / 9) * (X j₂ w - 2 / 9) := by
      intro w
      have h1 : (∑ j : Fin r, X j w) - (2 / 9 : ℝ) * (r : ℝ) =
          ∑ j : Fin r, (X j w - 2 / 9) := by
        rw [𝓂                     , 𝓃               , 𝒹               , 𝒿               ,
          nsmul_eq_mul]
        ring
      rw [h1, sq, 𝓉             ]
      apply 𝒩                rfl
      intro j₁ _
      rw [𝒯             ]
    simp only [hcenter]
    rw [𝒾              ]
    have hswap : ∀ j₁ : Fin r,
        (∑ w : 𝔽₃ m, ∑ j₂ : Fin r, (X j₁ w - 2 / 9) * (X j₂ w - 2 / 9)) =
        ∑ j₂ : Fin r, ∑ w : 𝔽₃ m, (X j₁ w - 2 / 9) * (X j₂ w - 2 / 9) := fun _ => 𝒾              
    simp only [hswap]
    have hcov : ∀ j₁ j₂ : Fin r,
        (∑ w : 𝔽₃ m, (X j₁ w - 2 / 9) * (X j₂ w - 2 / 9)) =
        if j₁ = j₂ then (14 / 81 : ℝ) * (3 : ℝ) ^ m else 0 := by
      intro j₁ j₂
      have hexp :
          (∑ w : 𝔽₃ m, (X j₁ w - 2 / 9) * (X j₂ w - 2 / 9)) =
          (∑ w : 𝔽₃ m, X j₁ w * X j₂ w) - (2 / 9 : ℝ) * (∑ w : 𝔽₃ m, X j₁ w) -
            (2 / 9 : ℝ) * (∑ w : 𝔽₃ m, X j₂ w) + (4 / 81 : ℝ) * (3 : ℝ) ^ m := by
        have h1 : ∀ w : 𝔽₃ m,
            (X j₁ w - 2 / 9) * (X j₂ w - 2 / 9) =
            X j₁ w * X j₂ w - (2 / 9 : ℝ) * X j₁ w - (2 / 9 : ℝ) * X j₂ w + (4 / 81 : ℝ) := by
          intro w; ring
        simp only [h1, 𝓆                     , 𝓂                     , ← 𝒯             ,
          𝓃               , 𝒹               , card_F3, nsmul_eq_mul, 𝓐           , 𝓍             ]
        ring
      rw [hexp, hsingle j₁, hsingle j₂]
      by_cases hjeq : j₁ = j₂
      · subst hjeq
        have hsqX : ∀ w : 𝔽₃ m, X j₁ w * X j₁ w = X j₁ w := by
          intro w; dsimp only [X]; split_ifs <;> ring
        simp only [hsqX, hsingle j₁, ↓reduceIte]
        ring
      · rw [hpair j₁ j₂ hjeq]
        simp only [hjeq, ↓reduceIte]
        ring
    simp only [hcov, 𝖃                , 𝒪              , ↓reduceIte,
      𝓃               , 𝒹               , 𝒿               , nsmul_eq_mul]
    ring
  let Bad := 𝒦.filter           fun w : 𝔽₃ m =>
    (𝒦.filter           fun j : Fin r =>
      w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2)).card < r / 9
  have hcheb : ((r : ℝ) / 9) ^ 2 * (Bad.card : ℝ) ≤ (14 / 81 : ℝ) * (r : ℝ) * (3 : ℝ) ^ m := by
    rw [← hvar]
    calc
      ((r : ℝ) / 9) ^ 2 * (Bad.card : ℝ) = ∑ _w ∈ Bad, ((r : ℝ) / 9) ^ 2 := by
        rw [𝓃               , nsmul_eq_mul]; ring
      _ ≤ ∑ w ∈ Bad, ((∑ j : Fin r, X j w) - (2 / 9 : ℝ) * (r : ℝ)) ^ 2 := by
        apply 𝒬                
        intro w hw
        simp only [Bad, 𝒢                , 𝒪              , true_and] at hw
        have hsumX : (∑ j : Fin r, X j w) =
            ((𝒦.filter           fun j : Fin r =>
              w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2)).card : ℝ) := by
          simp [X]
        rw [hsumX]
        have hdiv : ((r / 9 : ℕ) : ℝ) ≤ (r : ℝ) / 9 := by
          have : (r / 9) * 9 ≤ r := Nat.div_mul_le_self r 9
          have hR : ((r / 9 : ℕ) : ℝ) * 9 ≤ (r : ℝ) := by exact_mod_cast this
          linarith
        have hlt : ((𝒦.filter           fun j : Fin r =>
            w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2)).card : ℝ) <
            (r : ℝ) / 9 :=
          lt_of_lt_of_le (Nat.cast_lt.mpr hw) hdiv
        nlinarith
      _ ≤ ∑ w : 𝔽₃ m, ((∑ j : Fin r, X j w) - (2 / 9 : ℝ) * (r : ℝ)) ^ 2 :=
        𝓣                                (fun _ => sq_nonneg _)
  have hrpos : (0 : ℝ) < (r : ℝ) := 𝓿.mpr            (by omega)
  have hmul : (r : ℝ) * (Bad.card : ℝ) ≤ 14 * (3 : ℝ) ^ m := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hrpos]
  linarith

/- Replacing coordinate functions inside balanced triples by their triple representative
preserves product correlation up to gamma / 8 and yields total L1 fiber deviation >= 3*gamma/4. -/
lemma balanced_triple_approx_corr {m t r : ℕ} (A' : Finset (𝔽₃ m))
    (Q : Fin m → ZMod 3 → ℂ) {γ η : ℝ} (hηpos : 0 < η)
    (hr_eq : r = 9 * t) (h27η : 27 * (t : ℝ) * η = γ / 8)
    (hQ : ∀ i a, ‖Q i a‖ ≤ 1)
    (hcorr : 7 * γ / 8 ≤ ‖(∑ w : 𝔽₃ m,
      (((if w ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m : ℝ) : ℂ) *
        ∏ i : Fin m, Q i (w i)) / (3 : ℂ) ^ m‖)
    (T : Fin r → Fin 3 → Fin m)
    (hT_inj : 𝓠                  (fun ja : Fin r × Fin 3 => T ja.1 ja.2))
    (hT_close : ∀ (j : Fin r) (a : Fin 3) (c : ZMod 3), ‖Q (T j a) c - Q (T j 0) c‖ ≤ η)
    (tripOf : Fin m → Option (Fin r))
    (htripOf_T : ∀ j a, tripOf (T j a) = some j)
    (htripOf_some : ∀ {i : Fin m} {j : Fin r}, tripOf i = some j → ∃ a : Fin 3, T j a = i) :
    let bal : 𝔽₃ m → Finset (Fin r) := fun w =>
      𝒦.filter           fun j : Fin r =>
        w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2)
    let canon : 𝔽₃ m → 𝔽₃ m := fun w i =>
      match tripOf i with
      | some j => if j ∈ bal w then w i - w (T j 0) else w i
      | none => w i
    3 * γ / 4 * (3 : ℝ) ^ m ≤
      ∑ u ∈ 𝒦.image           canon,
        |∑ w ∈ 𝒦.filter           (fun w => canon w = u),
          ((if w ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m)| := by
  classical
  intro bal canon
  have hbal_canon : ∀ w : 𝔽₃ m, bal (canon w) = bal w := by
    intro w
    ext j
    simp only [bal, 𝒢                , 𝒪              , true_and]
    by_cases hj : j ∈ bal w
    · have hj' : w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2) :=
        (𝒢.mp                 hj).2
      simp only [canon, htripOf_T, hj, ↓reduceIte]
      refine ⟨fun _ => hj', fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro h; exact hj'.1 (sub_left_inj.mp h)
      · intro h; exact hj'.2.1 (sub_left_inj.mp h)
      · intro h; exact hj'.2.2 (sub_left_inj.mp h)
    · simp only [canon, htripOf_T, hj, ↓reduceIte]
  let Qfac : 𝔽₃ m → Fin m → ℂ := fun w i =>
    match tripOf i with
    | some j => if j ∈ bal w then Q (T j 0) (w i) else Q i (w i)
    | none => Q i (w i)
  let Qapprox : 𝔽₃ m → ℂ := fun w => ∏ i : Fin m, Qfac w i
  have hQapprox_const : ∀ w : 𝔽₃ m, Qapprox w = Qapprox (canon w) := by
    intro w
    let covBal : Finset (Fin m) := (bal w ×ˢ (𝒦           : Finset (Fin 3))).image (fun ja => T ja.1 ja.2)
    have hsplit_prod : ∀ (G : Fin m → ℂ),
        (∏ i : Fin m, G i) =
        (∏ i ∈ covBal, G i) * (∏ i ∈ covBalᶜ, G i) := by
      intro G
      rw [← 𝕔                 disjoint_compl_right, 𝕌                 ]
    dsimp only [Qapprox]
    rw [hsplit_prod (Qfac w), hsplit_prod (Qfac (canon w))]
    congr 1
    · have hcov_inj : Set.InjOn (fun ja : Fin r × Fin 3 => T ja.1 ja.2)
          ((bal w ×ˢ (𝒦           : Finset (Fin 3)) : Finset (Fin r × Fin 3)) : Set (Fin r × Fin 3)) :=
        fun _ _ _ _ h => hT_inj h
      rw [𝕕                 hcov_inj, 𝕕                 hcov_inj,
        𝔾                  , 𝔾                  ]
      apply 𝓭                 rfl
      intro j hj
      have hj' : w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2) :=
        (𝒢.mp                 hj).2
      have hcj : j ∈ bal (canon w) := by rw [hbal_canon]; exact hj
      simp only [Qfac, htripOf_T, hj, hcj, ↓reduceIte, Fin.prod_univ_three]
      have hL := prod_balanced_triple_zmod3 (Q (T j 0)) hj'.1 hj'.2.1 hj'.2.2 0
      simp only [add_zero] at hL
      have hR := prod_balanced_triple_zmod3 (Q (T j 0)) hj'.1 hj'.2.1 hj'.2.2 (-w (T j 0))
      have hcanon_j : ∀ a : Fin 3, canon w (T j a) = w (T j a) + -w (T j 0) := by
        intro a; simp [canon, htripOf_T, hj, sub_eq_add_neg]
      simp only [hcanon_j]
      rw [hL, hR]
    · apply 𝓭                 rfl
      intro i hi
      rw [𝓒               ] at hi
      have hnot_bal : ∀ j, tripOf i = some j → j ∉ bal w := by
        intro j hj hjb
        apply hi
        obtain ⟨a, ha⟩ := htripOf_some hj
        rw [𝓥               ]
        exact ⟨(j, a), 𝓷.mpr                  ⟨hjb, 𝒪               a⟩, ha⟩
      cases ht : tripOf i with
      | none => simp [Qfac, canon, ht]
      | some j =>
        have hjb : j ∉ bal w := hnot_bal j ht
        have hjbc : j ∉ bal (canon w) := by rw [hbal_canon]; exact hjb
        simp [Qfac, canon, ht, hjb, hjbc]
  have hQapprox_norm : ∀ w : 𝔽₃ m, ‖Qapprox w‖ ≤ 1 := by
    intro w
    dsimp only [Qapprox]
    rw [norm_prod]
    apply 𝓩                  (fun _ _ => norm_nonneg _)
    intro i _
    dsimp only [Qfac]
    cases tripOf i with
    | none => exact hQ i (w i)
    | some j => dsimp only; split_ifs <;> exact hQ _ _
  have hQ_diff : ∀ w : 𝔽₃ m, ‖(∏ i : Fin m, Q i (w i)) - Qapprox w‖ ≤ γ / 8 := by
    intro w
    let covBal : Finset (Fin m) := (bal w ×ˢ (𝒦           : Finset (Fin 3))).image (fun ja => T ja.1 ja.2)
    have hsplit : ∀ (G : Fin m → ℂ),
        (∏ i : Fin m, G i) = (∏ i ∈ covBal, G i) * (∏ i ∈ covBalᶜ, G i) := by
      intro G; rw [← 𝕔                 disjoint_compl_right, 𝕌                 ]
    have hrest_eq : (∏ i ∈ covBalᶜ, Q i (w i)) = ∏ i ∈ covBalᶜ, Qfac w i := by
      apply 𝓭                 rfl
      intro i hi
      rw [𝓒               ] at hi
      dsimp only [Qfac]
      cases ht : tripOf i with
      | none => rfl
      | some j =>
        have hjb : j ∉ bal w := by
          intro hjb
          apply hi
          obtain ⟨a, ha⟩ := htripOf_some ht
          rw [𝓥               ]
          exact ⟨(j, a), 𝓷.mpr                  ⟨hjb, 𝒪               a⟩, ha⟩
        simp [hjb]
    dsimp only [Qapprox]
    rw [hsplit (fun i => Q i (w i)), hsplit (Qfac w), ← hrest_eq, ← sub_mul, norm_mul]
    have hrest_norm : ‖∏ i ∈ covBalᶜ, Q i (w i)‖ ≤ 1 := by
      rw [norm_prod]
      exact 𝓩                  (fun _ _ => norm_nonneg _) (fun i _ => hQ i (w i))
    have hcov_diff :
        ‖(∏ i ∈ covBal, Q i (w i)) - (∏ i ∈ covBal, Qfac w i)‖ ≤ (covBal.card : ℝ) * η := by
      apply norm_prod_sub_prod_le covBal _ _
      · intro i _; exact hQ i (w i)
      · intro i _; dsimp only [Qfac]; cases tripOf i with | none => exact hQ i (w i) | some j => dsimp only; split_ifs <;> exact hQ _ _
      · intro i hi
        rw [𝓥               ] at hi
        rcases hi with ⟨⟨j, a⟩, hja, rfl⟩
        have hjb : j ∈ bal w := (𝓷.mp                  hja).1
        simp only [Qfac, htripOf_T, hjb, ↓reduceIte]
        exact hT_close j a (w (T j a))
    have hcov_card : covBal.card ≤ 3 * r := by
      calc covBal.card ≤ (bal w ×ˢ (𝒦           : Finset (Fin 3))).card := 𝖖                   
      _ = (bal w).card * 3 := by rw [𝕁                  , 𝒹               , 𝒿               ]
      _ ≤ r * 3 := Nat.mul_le_mul_right 3 (by simpa using 𝓇                   (bal w))
      _ = 3 * r := mul_comm _ _
    have hcard_η : (covBal.card : ℝ) * η ≤ γ / 8 := by
      have h1 : (covBal.card : ℝ) ≤ 27 * (t : ℝ) := by
        have : covBal.card ≤ 27 * t := by omega
        exact_mod_cast this
      nlinarith
    calc
      ‖(∏ i ∈ covBal, Q i (w i)) - (∏ i ∈ covBal, Qfac w i)‖ * ‖∏ i ∈ covBalᶜ, Q i (w i)‖
        ≤ ((covBal.card : ℝ) * η) * 1 :=
          mul_le_mul hcov_diff hrest_norm (norm_nonneg _) (mul_nonneg (𝓬               _) (le_of_lt hηpos))
      _ ≤ γ / 8 := by linarith
  let α' : ℝ := (A'.card : ℝ) / (3 : ℝ) ^ m
  let f' : 𝔽₃ m → ℝ := fun w => (if w ∈ A' then (1 : ℝ) else 0) - α'
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hf'_bdd : ∀ w : 𝔽₃ m, |f' w| ≤ 1 := by
    intro w
    have hα0 : 0 ≤ α' := by positivity
    have hα1 : α' ≤ 1 := by
      have hc : A'.card ≤ 3 ^ m := by
        calc A'.card ≤ 𝒽            (𝔽₃ m) := 𝓇                   A'
        _ = 3 ^ m := card_F3 m
      have hR : (A'.card : ℝ) ≤ (3 : ℝ) ^ m := by exact_mod_cast hc
      exact (div_le_one h3m_pos).mpr hR
    dsimp only [f']
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hQapprox_corr :
      3 * γ / 4 * (3 : ℝ) ^ m ≤ ‖∑ w : 𝔽₃ m, (f' w : ℂ) * Qapprox w‖ := by
    have hnorm3 : ‖(3 : ℂ) ^ m‖ = (3 : ℝ) ^ m := by
      rw [norm_pow, 𝔓                 ]
    have hcorr_sum : 7 * γ / 8 * (3 : ℝ) ^ m ≤ ‖∑ w : 𝔽₃ m, (f' w : ℂ) * ∏ i : Fin m, Q i (w i)‖ := by
      rw [norm_div, hnorm3, le_div_iff₀ h3m_pos] at hcorr
      exact hcorr
    have hdiff_sum :
        ‖(∑ w : 𝔽₃ m, (f' w : ℂ) * ∏ i : Fin m, Q i (w i)) -
          (∑ w : 𝔽₃ m, (f' w : ℂ) * Qapprox w)‖ ≤ γ / 8 * (3 : ℝ) ^ m := by
      rw [← 𝓂                     ]
      calc
        ‖∑ w : 𝔽₃ m, ((f' w : ℂ) * ∏ i : Fin m, Q i (w i) - (f' w : ℂ) * Qapprox w)‖
          ≤ ∑ w : 𝔽₃ m, ‖(f' w : ℂ) * ∏ i : Fin m, Q i (w i) - (f' w : ℂ) * Qapprox w‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _w : 𝔽₃ m, (γ / 8) := by
            apply 𝒬                
            intro w _
            rw [← mul_sub, norm_mul, 𝓊                , 𝓢               ]
            calc |f' w| * ‖(∏ i : Fin m, Q i (w i)) - Qapprox w‖ ≤ 1 * (γ / 8) :=
              mul_le_mul (hf'_bdd w) (hQ_diff w) (norm_nonneg _) (by norm_num)
            _ = γ / 8 := one_mul _
        _ = γ / 8 * (3 : ℝ) ^ m := by
            rw [𝓃               , 𝒹               , card_F3, nsmul_eq_mul,
              𝓐           , 𝓍             , mul_comm]
    have htri := norm_sub_norm_le (∑ w : 𝔽₃ m, (f' w : ℂ) * ∏ i : Fin m, Q i (w i))
      (∑ w : 𝔽₃ m, (f' w : ℂ) * Qapprox w)
    linarith only [hcorr_sum, hdiff_sum, htri]
  let Im : Finset (𝔽₃ m) := 𝒦.image           canon
  let fib : 𝔽₃ m → Finset (𝔽₃ m) := fun u => 𝒦.filter           fun w => canon w = u
  let s : 𝔽₃ m → ℝ := fun u => ∑ w ∈ fib u, f' w
  have hgroup :
      (∑ w : 𝔽₃ m, (f' w : ℂ) * Qapprox w) =
      ∑ u ∈ Im, (s u : ℂ) * Qapprox u := by
    rw [← 𝔞                               (g := canon) (t := Im)
      (fun w _ => 𝔈                       canon (𝒪               w))]
    apply 𝒩                rfl
    intro u _
    have hterm : ∀ w ∈ fib u, (f' w : ℂ) * Qapprox w = (f' w : ℂ) * Qapprox u := by
      intro w hw
      have hcw : canon w = u := (𝒢.mp                 hw).2
      rw [hQapprox_const w, hcw]
    calc
      (∑ w ∈ fib u, (f' w : ℂ) * Qapprox w) = ∑ w ∈ fib u, (f' w : ℂ) * Qapprox u :=
        𝒩                rfl hterm
      _ = (∑ w ∈ fib u, (f' w : ℂ)) * Qapprox u := (𝓉              _ _ _).symm
      _ = (s u : ℂ) * Qapprox u := by simp [s]
  calc
    3 * γ / 4 * (3 : ℝ) ^ m ≤ ‖∑ u ∈ Im, (s u : ℂ) * Qapprox u‖ := by
      rw [← hgroup]; exact hQapprox_corr
    _ ≤ ∑ u ∈ Im, ‖(s u : ℂ) * Qapprox u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ Im, |s u| := by
      apply 𝒬                
      intro u _
      rw [norm_mul, 𝓊                , 𝓢               ]
      calc |s u| * ‖Qapprox u‖ ≤ |s u| * 1 :=
        mul_le_mul_of_nonneg_left (hQapprox_norm u) (abs_nonneg _)
      _ = |s u| := mul_one _

/- Extracting a shifted combinatorial subspace of dimension >= t and density >= alpha' + gamma / 4
from r = 9*t pairwise-disjoint eta-close triples. -/
lemma balanced_triple_density_boost {m t r : ℕ} (A' : Finset (𝔽₃ m))
    (Q : Fin m → ZMod 3 → ℂ) {γ η : ℝ} (hγ0 : 0 < γ) (hηpos : 0 < η)
    (ht1 : 1 ≤ t) (hr_eq : r = 9 * t) (ht_lo : 16 / γ ≤ (t : ℝ))
    (h27η : 27 * (t : ℝ) * η = γ / 8)
    (hQ : ∀ i a, ‖Q i a‖ ≤ 1)
    (hcorr : 7 * γ / 8 ≤ ‖(∑ w : 𝔽₃ m,
      (((if w ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m : ℝ) : ℂ) *
        ∏ i : Fin m, Q i (w i)) / (3 : ℂ) ^ m‖)
    (T : Fin r → Fin 3 → Fin m)
    (hT_inj : 𝓠                  (fun ja : Fin r × Fin 3 => T ja.1 ja.2))
    (hT_close : ∀ (j : Fin r) (a : Fin 3) (c : ZMod 3), ‖Q (T j a) c - Q (T j 0) c‖ ≤ η) :
    ∃ (d : ℕ) (blk : Fin m → Option (Fin d)) (z : 𝔽₃ m),
      t ≤ d ∧
      (∀ l : Fin d, ∃ i : Fin m, blk i = some l) ∧
      (A'.card : ℝ) / (3 : ℝ) ^ m + γ / 4 ≤
        ((𝒦.filter           fun y : 𝔽₃ d =>
          (fun i : Fin m => match blk i with | some l => z i + y l | none => z i) ∈ A').card : ℝ) /
        (3 : ℝ) ^ d := by
  classical
  have hr1 : 1 ≤ r := by omega
  let bal : 𝔽₃ m → Finset (Fin r) := fun w =>
    𝒦.filter           fun j : Fin r =>
      w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2)
  let tripOf : Fin m → Option (Fin r) := fun i =>
    if h : ∃ ja : Fin r × Fin 3, T ja.1 ja.2 = i then some (Classical.choose h).1 else none
  have htripOf_T : ∀ j a, tripOf (T j a) = some j := by
    intro j a
    have hex : ∃ ja : Fin r × Fin 3, T ja.1 ja.2 = T j a := ⟨(j, a), rfl⟩
    simp only [tripOf, hex, dite_true]
    have hspec := Classical.choose_spec hex
    have hpair : Classical.choose hex = (j, a) := hT_inj hspec
    rw [congrArg Prod.fst hpair]
  have htripOf_some : ∀ {i : Fin m} {j : Fin r}, tripOf i = some j → ∃ a : Fin 3, T j a = i := by
    intro i j hij
    have hex : ∃ ja : Fin r × Fin 3, T ja.1 ja.2 = i := by
      by_contra hne
      simp only [tripOf, hne, dite_false] at hij
      simp at hij
    have hspec := Classical.choose_spec hex
    have hj_eq : (Classical.choose hex).1 = j := by
      simp only [tripOf, hex, dite_true, Option.some.injEq] at hij
      exact hij
    refine ⟨(Classical.choose hex).2, ?_⟩
    rw [← hj_eq]
    exact hspec
  let canon : 𝔽₃ m → 𝔽₃ m := fun w i =>
    match tripOf i with
    | some j => if j ∈ bal w then w i - w (T j 0) else w i
    | none => w i
  have hbal_canon : ∀ w : 𝔽₃ m, bal (canon w) = bal w := by
    intro w
    ext j
    simp only [bal, 𝒢                , 𝒪              , true_and]
    by_cases hj : j ∈ bal w
    · have hj' : w (T j 0) ≠ w (T j 1) ∧ w (T j 0) ≠ w (T j 2) ∧ w (T j 1) ≠ w (T j 2) :=
        (𝒢.mp                 hj).2
      simp only [canon, htripOf_T, hj, ↓reduceIte]
      refine ⟨fun _ => hj', fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro h; exact hj'.1 (sub_left_inj.mp h)
      · intro h; exact hj'.2.1 (sub_left_inj.mp h)
      · intro h; exact hj'.2.2 (sub_left_inj.mp h)
    · simp only [canon, htripOf_T, hj, ↓reduceIte]
  have hcanon_zero : ∀ w j, j ∈ bal w → canon w (T j 0) = 0 := by
    intro w j hj
    simp [canon, htripOf_T, hj]
  let α' : ℝ := (A'.card : ℝ) / (3 : ℝ) ^ m
  let f' : 𝔽₃ m → ℝ := fun w => (if w ∈ A' then (1 : ℝ) else 0) - α'
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hf'_bdd : ∀ w : 𝔽₃ m, |f' w| ≤ 1 := by
    intro w
    have hα0 : 0 ≤ α' := by positivity
    have hα1 : α' ≤ 1 := by
      have hc : A'.card ≤ 3 ^ m := by
        calc A'.card ≤ 𝒽            (𝔽₃ m) := 𝓇                   A'
        _ = 3 ^ m := card_F3 m
      have hR : (A'.card : ℝ) ≤ (3 : ℝ) ^ m := by exact_mod_cast hc
      exact (div_le_one h3m_pos).mpr hR
    dsimp only [f']
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  let Im : Finset (𝔽₃ m) := 𝒦.image           canon
  let fib : 𝔽₃ m → Finset (𝔽₃ m) := fun u => 𝒦.filter           fun w => canon w = u
  let s : 𝔽₃ m → ℝ := fun u => ∑ w ∈ fib u, f' w
  have habs_sum : 3 * γ / 4 * (3 : ℝ) ^ m ≤ ∑ u ∈ Im, |s u| :=
    balanced_triple_approx_corr A' Q hηpos hr_eq h27η hQ hcorr T hT_inj hT_close
      tripOf htripOf_T htripOf_some
  have hsum_s_zero : (∑ u ∈ Im, s u) = 0 := by
    dsimp only [s]
    rw [𝔞                               (g := canon) (t := Im)
      (fun w _ => 𝔈                       canon (𝒪               w))]
    dsimp only [f', α']
    rw [𝓂                     ]
    simp only [𝖂                 , 𝕾                , 𝓃               , mul_one,
      𝒹               , card_F3, nsmul_eq_mul, 𝓐           , 𝓍             ]
    have h3ne : (3 : ℝ) ^ m ≠ 0 := ne_of_gt h3m_pos
    field_simp
    ring
  have hpos_sum : 3 * γ / 8 * (3 : ℝ) ^ m ≤ ∑ u ∈ Im, max (s u) 0 := by
    have hid : (∑ u ∈ Im, |s u|) = 2 * (∑ u ∈ Im, max (s u) 0) - ∑ u ∈ Im, s u := by
      rw [𝒯             , ← 𝓂                     ]
      apply 𝒩                rfl
      intro u _
      rcases le_total (s u) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]; ring
      · rw [abs_of_nonneg h, max_eq_left h]; ring
    rw [hid, hsum_s_zero, sub_zero] at habs_sum
    linarith
  let ImGood : Finset (𝔽₃ m) := Im.filter fun u => t ≤ (bal u).card
  let ImBad : Finset (𝔽₃ m) := Im.filter fun u => ¬ t ≤ (bal u).card
  have hbad_sum : (∑ u ∈ ImBad, max (s u) 0) ≤ γ / 8 * (3 : ℝ) ^ m := by
    have hcheb := balanced_triple_chebyshev hr1 T hT_inj
    have hrt : r / 9 = t := by omega
    rw [hrt] at hcheb
    have hbad_fib :
        (∑ u ∈ ImBad, (fib u).card) ≤
        (𝒦.filter           fun w : 𝔽₃ m => (bal w).card < t).card := by
      have hdisj : 𝕏                    (ImBad : Set (𝔽₃ m)) fib := by
        intro u₁ _ u₂ _ hne
        change Disjoint (fib u₁) (fib u₂)
        rw [𝔸                   ]
        intro w hw₁ hw₂
        have h1 : canon w = u₁ := (𝒢.mp                 hw₁).2
        have h2 : canon w = u₂ := (𝒢.mp                 hw₂).2
        exact hne (h1.symm.trans h2)
      rw [← 𝕃                   hdisj]
      apply 𝕂                  
      intro w hw
      rw [𝖑                 ] at hw
      rcases hw with ⟨u, hu, hwu⟩
      have hcw : canon w = u := (𝒢.mp                 hwu).2
      have hlt : (bal u).card < t := by
        have := (𝒢.mp                 hu).2
        omega
      simp only [𝒢                , 𝒪              , true_and]
      rw [← hbal_canon w, hcw]
      exact hlt
    have h1 : (∑ u ∈ ImBad, max (s u) 0) ≤ ∑ u ∈ ImBad, ((fib u).card : ℝ) := by
      apply 𝒬                
      intro u _
      apply max_le _ (𝓬               _)
      dsimp only [s]
      calc
        (∑ w ∈ fib u, f' w) ≤ ∑ _w ∈ fib u, (1 : ℝ) := by
          apply 𝒬                
          intro w _
          exact le_of_abs_le (hf'_bdd w)
        _ = ((fib u).card : ℝ) := by simp
    have h2 : (∑ u ∈ ImBad, ((fib u).card : ℝ)) ≤
        ((𝒦.filter           fun w : 𝔽₃ m => (bal w).card < t).card : ℝ) := by
      exact_mod_cast hbad_fib
    have h14 : (14 : ℝ) / (r : ℝ) ≤ γ / 8 := by
      have hr_eqR : (r : ℝ) = 9 * (t : ℝ) := by exact_mod_cast hr_eq
      have hrpos : (0 : ℝ) < (r : ℝ) := 𝓿.mpr            (by omega)
      rw [div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 8)]
      have h16 : 16 ≤ (t : ℝ) * γ := (div_le_iff₀ hγ0).mp ht_lo
      rw [hr_eqR]
      linarith only [h16]
    calc
      (∑ u ∈ ImBad, max (s u) 0) ≤ (14 : ℝ) / (r : ℝ) * (3 : ℝ) ^ m :=
        le_trans (le_trans h1 h2) hcheb
      _ ≤ γ / 8 * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_right h14 (le_of_lt h3m_pos)
  have hgood_sum : γ / 4 * (3 : ℝ) ^ m ≤ ∑ u ∈ ImGood, max (s u) 0 := by
    have hpart : (∑ u ∈ Im, max (s u) 0) =
        (∑ u ∈ ImGood, max (s u) 0) + (∑ u ∈ ImBad, max (s u) 0) :=
      (𝓜                                    Im (fun u => t ≤ (bal u).card) _).symm
    linarith
  have hgood_fib_sum : (∑ u ∈ ImGood, ((fib u).card : ℝ)) ≤ (3 : ℝ) ^ m := by
    have hdisj : 𝕏                    (ImGood : Set (𝔽₃ m)) fib := by
      intro u₁ _ u₂ _ hne
      change Disjoint (fib u₁) (fib u₂)
      rw [𝔸                   ]
      intro w hw₁ hw₂
      exact hne ((𝒢.mp                 hw₁).2.symm.trans (𝒢.mp                 hw₂).2)
    have hnat : (∑ u ∈ ImGood, (fib u).card) ≤ 3 ^ m := by
      rw [← 𝕃                   hdisj]
      calc ((ImGood.biUnion fib).card) ≤ 𝒽            (𝔽₃ m) := 𝓇                   _
      _ = 3 ^ m := card_F3 m
    exact_mod_cast hnat
  have hex_good : ∃ u ∈ ImGood, γ / 4 * ((fib u).card : ℝ) ≤ s u := by
    by_contra hno
    push Not at hno
    have hlt : (∑ u ∈ ImGood, max (s u) 0) < γ / 4 * (3 : ℝ) ^ m := by
      by_cases hne : ImGood.Nonempty
      · calc
          (∑ u ∈ ImGood, max (s u) 0) < ∑ u ∈ ImGood, γ / 4 * ((fib u).card : ℝ) := by
            apply 𝖁                             hne
            intro u hu
            apply max_lt (hno u hu)
            have huIm : u ∈ Im := (𝒢.mp                 hu).1
            rcases 𝓥.mp                huIm with ⟨w₀, _, rfl⟩
            have hpos_fib : 0 < (fib (canon w₀)).card :=
              𝔊.mpr               ⟨w₀, 𝒢.mpr                 ⟨𝒪               _, rfl⟩⟩
            have hposR : (0 : ℝ) < ((fib (canon w₀)).card : ℝ) := 𝓿.mpr            hpos_fib
            positivity
          _ = γ / 4 * (∑ u ∈ ImGood, ((fib u).card : ℝ)) := (𝒯              _ _ _).symm
          _ ≤ γ / 4 * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_left hgood_fib_sum (by linarith)
      · rw [𝖐                               ] at hne
        rw [hne, 𝖇               ]
        positivity
    linarith
  obtain ⟨u, huGood, hus⟩ := hex_good
  have huIm : u ∈ Im := (𝒢.mp                 huGood).1
  have huBal_ge : t ≤ (bal u).card := (𝒢.mp                 huGood).2
  rcases 𝓥.mp                huIm with ⟨w₀, _, rfl⟩
  set u₀ := canon w₀
  let d : ℕ := (bal u₀).card
  let eb : Fin d ≃ bal u₀ := (𝓗                        (𝓳                (bal u₀))).symm
  let blk : Fin m → Option (Fin d) := fun i =>
    match tripOf i with
    | some j => if hj : j ∈ bal u₀ then some (eb.symm ⟨j, hj⟩) else none
    | none => none
  let φ : 𝔽₃ d → 𝔽₃ m := fun y i => match blk i with | some l => u₀ i + y l | none => u₀ i
  have hblk_surj : ∀ l : Fin d, ∃ i : Fin m, blk i = some l := by
    intro l
    refine ⟨T (eb l).1 0, ?_⟩
    have hj : (eb l).1 ∈ bal u₀ := (eb l).2
    simp only [blk, htripOf_T, hj, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hφ_inj : 𝓠                  φ := combSubspace_injective blk hblk_surj u₀
  have hφ_canon : ∀ y : 𝔽₃ d, canon (φ y) = u₀ := by
    intro y
    have hbal_φ : bal (φ y) = bal u₀ := by
      ext j
      simp only [bal, 𝒢                , 𝒪              , true_and]
      by_cases hj : j ∈ bal u₀
      · have hj' : u₀ (T j 0) ≠ u₀ (T j 1) ∧ u₀ (T j 0) ≠ u₀ (T j 2) ∧ u₀ (T j 1) ≠ u₀ (T j 2) :=
          (𝒢.mp                 hj).2
        simp only [φ, blk, htripOf_T, hj, dite_true]
        refine ⟨fun _ => hj', fun _ => ⟨?_, ?_, ?_⟩⟩
        · intro h; exact hj'.1 (add_right_cancel h)
        · intro h; exact hj'.2.1 (add_right_cancel h)
        · intro h; exact hj'.2.2 (add_right_cancel h)
      · simp only [φ, blk, htripOf_T, hj, dite_false]
    funext i
    dsimp only [canon]
    rw [hbal_φ]
    cases ht : tripOf i with
    | none => simp [φ, blk, ht]
    | some j =>
      by_cases hj : j ∈ bal u₀
      · have hjw : j ∈ bal w₀ := by rw [← hbal_canon w₀]; exact hj
        have hu0 : u₀ (T j 0) = 0 := hcanon_zero w₀ j hjw
        simp only [hj, ↓reduceIte, φ, blk, ht, htripOf_T, dite_true, hu0, zero_add, add_sub_cancel_right]
      · simp [φ, blk, ht, hj]
  have hφ_surj_fib : ∀ w ∈ fib u₀, ∃ y : 𝔽₃ d, φ y = w := by
    intro w hw
    have hcw : canon w = u₀ := (𝒢.mp                 hw).2
    have hbw : bal w = bal u₀ := by rw [← hbal_canon w, hcw]
    refine ⟨fun l => w (T (eb l).1 0), ?_⟩
    funext i
    dsimp only [φ, blk]
    cases ht : tripOf i with
    | none =>
      have hi := congrFun hcw i
      simp only [canon, ht] at hi
      exact hi.symm
    | some j =>
      by_cases hj : j ∈ bal u₀
      · have hjbw : j ∈ bal w := by rw [hbw]; exact hj
        have hi := congrFun hcw i
        simp only [canon, ht, hjbw, ↓reduceIte] at hi
        simp only [hj, dite_true, Equiv.apply_symm_apply]
        rw [← hi, sub_add_cancel]
      · have hjbw : j ∉ bal w := by rw [hbw]; exact hj
        have hi := congrFun hcw i
        simp only [canon, ht, hjbw, ↓reduceIte] at hi
        simp only [hj, dite_false]
        exact hi.symm
  have hfib_card : (fib u₀).card = 3 ^ d := by
    have hbij : (fib u₀).card = (𝒦           : Finset (𝔽₃ d)).card := by
      refine (𝔦               (fun y _ => φ y) ?_ ?_ ?_).symm
      · intro y _; exact 𝒢.mpr                 ⟨𝒪               _, hφ_canon y⟩
      · intro y₁ _ y₂ _ h; exact hφ_inj h
      · intro w hw
        obtain ⟨y, hy⟩ := hφ_surj_fib w hw
        exact ⟨y, 𝒪               y, hy⟩
    rw [hbij, 𝒹               , card_F3]
  have hpull_card :
      (𝒦.filter           fun y : 𝔽₃ d => φ y ∈ A').card =
      ((fib u₀).filter fun w => w ∈ A').card := by
    refine 𝔦               (fun y _ => φ y) ?_ ?_ ?_
    · intro y hy
      simp only [𝒢                , 𝒪              , true_and] at hy
      exact 𝒢.mpr                 ⟨𝒢.mpr                 ⟨𝒪               _, hφ_canon y⟩, hy⟩
    · intro y₁ _ y₂ _ h; exact hφ_inj h
    · intro w hw
      rcases 𝒢.mp                 hw with ⟨hwf, hwA⟩
      obtain ⟨y, hy⟩ := hφ_surj_fib w hwf
      exact ⟨y, 𝒢.mpr                 ⟨𝒪               _, by rw [hy]; exact hwA⟩, hy⟩
  have hs_eval : s u₀ = (((fib u₀).filter fun w => w ∈ A').card : ℝ) - α' * (3 : ℝ) ^ d := by
    dsimp only [s, f']
    rw [𝓂                     , 𝓃               , hfib_card, nsmul_eq_mul,
      𝓐           , 𝓍             ]
    have h1 : (∑ w ∈ fib u₀, if w ∈ A' then (1 : ℝ) else 0) =
        (((fib u₀).filter fun w => w ∈ A').card : ℝ) := by
      rw [𝖈               ]
    rw [h1]
    ring
  refine ⟨d, blk, u₀, huBal_ge, hblk_surj, ?_⟩
  rw [hpull_card]
  have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  rw [hfib_card, hs_eval] at hus
  have hcast : ((3 ^ d : ℕ) : ℝ) = (3 : ℝ) ^ d := by push_cast; rfl
  rw [hcast] at hus
  rw [le_div_iff₀ h3d_pos]
  linarith

/- Core density increment from 1-bounded product-function correlation to a shifted combinatorial
subspace of dimension d >= t and density >= alpha' + gamma / 4, via complex-disk bucketing
and balanced-triple canonical representatives. -/
lemma product_corr_to_combSubspace_increment {m t : ℕ} (A' : Finset (𝔽₃ m))
    (Q : Fin m → ZMod 3 → ℂ) {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ ≤ 1 / 2)
    (hQ : ∀ i a, ‖Q i a‖ ≤ 1)
    (hcorr : 7 * γ / 8 ≤ ‖(∑ w : 𝔽₃ m,
      (((if w ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m : ℝ) : ℂ) *
        ∏ i : Fin m, Q i (w i)) / (3 : ℂ) ^ m‖)
    (ht_lo : 16 / γ ≤ (t : ℝ))
    (hm_lo : (3000 * (t : ℝ) / γ) ^ 6 ≤ (m : ℝ)) :
    ∃ (d : ℕ) (blk : Fin m → Option (Fin d)) (z : 𝔽₃ m),
      t ≤ d ∧
      (∀ l : Fin d, ∃ i : Fin m, blk i = some l) ∧
      (A'.card : ℝ) / (3 : ℝ) ^ m + γ / 4 ≤
        ((𝒦.filter           fun y : 𝔽₃ d =>
          (fun i : Fin m => match blk i with | some l => z i + y l | none => z i) ∈ A').card : ℝ) /
        (3 : ℝ) ^ d := by
  classical
  have ht1R : (1 : ℝ) ≤ (t : ℝ) := by
    have : (32 : ℝ) ≤ 16 / γ := by
      rw [le_div_iff₀ hγ0]; linarith
    linarith
  have ht1 : 1 ≤ t := by exact_mod_cast ht1R
  let r : ℕ := 9 * t
  let η : ℝ := γ / (216 * (t : ℝ))
  have hηpos : 0 < η := by positivity
  have h27η : 27 * (t : ℝ) * η = γ / 8 := by
    dsimp only [η]
    have htne : (t : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  let B : ℕ := 𝒸        (4 / η) + 1
  have hB1 : 1 ≤ B := by omega
  have hB_ge : 4 / η ≤ (B : ℝ) := by
    have h1 := 𝓻           (4 / η)
    have h2 : (𝒸        (4 / η) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (𝕎           _)
    linarith
  have hB_le : (B : ℝ) ≤ 2000 * (t : ℝ) / γ := by
    have h1 : (𝒸        (4 / η) : ℝ) < 4 / η + 1 := 𝓧                   (by positivity)
    have h4η : 4 / η = 864 * ((t : ℝ) / γ) := by dsimp only [η]; field_simp; ring
    have hBcast : (B : ℝ) = (𝒸        (4 / η) : ℝ) + 1 := by simp [B]
    have ht_over_γ : (1 : ℝ) ≤ (t : ℝ) / γ := by
      rw [le_div_iff₀ hγ0]; linarith only [ht1R, hγhalf]
    have h2000 : 2000 * (t : ℝ) / γ = 2000 * ((t : ℝ) / γ) := mul_div_assoc 2000 (t : ℝ) γ
    linarith only [h1, h4η, hBcast, ht_over_γ, h2000]
  have hm_triples : 2 * 𝒽            (ZMod 3 → Fin B × Fin B) + 3 * r ≤ (𝒦           : Finset (Fin m)).card := by
    have hcard_key : 𝒽            (ZMod 3 → Fin B × Fin B) = B ^ 6 := by
      rw [𝓲               , 𝕧                , 𝒿               , 𝓹        ]
      ring
    rw [hcard_key, 𝒹               , 𝒿               ]
    have hR : (2 * (B : ℝ) ^ 6 + 3 * (r : ℝ)) ≤ (m : ℝ) := by
      have hB6 : (B : ℝ) ^ 6 ≤ (2000 * (t : ℝ) / γ) ^ 6 :=
        pow_le_pow_left₀ (𝓬               B) hB_le 6
      have ht_over_γ : (1 : ℝ) ≤ (t : ℝ) / γ := by
        rw [le_div_iff₀ hγ0]; linarith only [ht1R, hγhalf]
      have h2000 : 2000 * (t : ℝ) / γ = 2000 * ((t : ℝ) / γ) := mul_div_assoc 2000 (t : ℝ) γ
      have hr_le : 3 * (r : ℝ) ≤ (2000 * (t : ℝ) / γ) ^ 6 := by
        have h1 : 3 * (r : ℝ) = 27 * (t : ℝ) := by
          have : (r : ℝ) = 9 * (t : ℝ) := by exact_mod_cast (rfl : r = 9 * t)
          linarith only [this]
        have h2 : 27 * (t : ℝ) ≤ 2000 * (t : ℝ) / γ := by
          have ht_le : (t : ℝ) ≤ (t : ℝ) / γ := by
            rw [le_div_iff₀ hγ0]; nlinarith only [ht1R, hγhalf]
          linarith only [ht_le, h2000, ht1R]
        have h3 : 2000 * (t : ℝ) / γ ≤ (2000 * (t : ℝ) / γ) ^ 6 := by
          have hge1 : (1 : ℝ) ≤ 2000 * (t : ℝ) / γ := by linarith only [ht_over_γ, h2000]
          calc 2000 * (t : ℝ) / γ = (2000 * (t : ℝ) / γ) ^ 1 := (pow_one _).symm
          _ ≤ (2000 * (t : ℝ) / γ) ^ 6 := pow_le_pow_right₀ hge1 (by norm_num)
        linarith only [h1, h2, h3]
      have h3000 : 3 * (2000 * (t : ℝ) / γ) ^ 6 ≤ (3000 * (t : ℝ) / γ) ^ 6 := by
        have hnonneg : 0 ≤ ((t : ℝ) / γ) ^ 6 := by positivity
        have hfact : (3000 * (t : ℝ) / γ) ^ 6 - 3 * (2000 * (t : ℝ) / γ) ^ 6 =
            (3000 ^ 6 - 3 * 2000 ^ 6) * ((t : ℝ) / γ) ^ 6 := by ring
        nlinarith
      linarith
    exact_mod_cast hR
  obtain ⟨slot, hslot⟩ := exists_unit_interval_bucketing B hB1
  let key : Fin m → (ZMod 3 → Fin B × Fin B) := fun i a =>
    (slot (Q i a).re, slot (Q i a).im)
  obtain ⟨T, _, hT_inj, hT_key⟩ :=
    exists_disjoint_same_fiber_triples key r 𝒦           hm_triples
  have hT_close : ∀ (j : Fin r) (a : Fin 3) (c : ZMod 3), ‖Q (T j a) c - Q (T j 0) c‖ ≤ η := by
    intro j a c
    have hk := congrFun (hT_key j a) c
    have hre_eq : slot (Q (T j a) c).re = slot (Q (T j 0) c).re := congrArg Prod.fst hk
    have him_eq : slot (Q (T j a) c).im = slot (Q (T j 0) c).im := congrArg Prod.snd hk
    have hre1 : |(Q (T j a) c).re| ≤ 1 := le_trans (𝔮                      _) (hQ _ _)
    have hre0 : |(Q (T j 0) c).re| ≤ 1 := le_trans (𝔮                      _) (hQ _ _)
    have him1 : |(Q (T j a) c).im| ≤ 1 := le_trans (𝔯                      _) (hQ _ _)
    have him0 : |(Q (T j 0) c).im| ≤ 1 := le_trans (𝔯                      _) (hQ _ _)
    have hdre : |(Q (T j a) c).re - (Q (T j 0) c).re| ≤ 2 / (B : ℝ) := hslot _ _ hre1 hre0 hre_eq
    have hdim : |(Q (T j a) c).im - (Q (T j 0) c).im| ≤ 2 / (B : ℝ) := hslot _ _ him1 him0 him_eq
    have hnorm : ‖Q (T j a) c - Q (T j 0) c‖ ≤ 4 / (B : ℝ) := by
      have h1 := complex_norm_le_abs_re_add_abs_im (Q (T j a) c - Q (T j 0) c)
      simp only [𝕩             , 𝕪             ] at h1
      have h4 : 2 / (B : ℝ) + 2 / (B : ℝ) = 4 / (B : ℝ) := by ring
      linarith
    have h4B : 4 / (B : ℝ) ≤ η := by
      have hBpos : (0 : ℝ) < (B : ℝ) := 𝓿.mpr            (by omega)
      rw [div_le_iff₀ hBpos]
      have := (div_le_iff₀ hηpos).mp hB_ge
      linarith
    exact le_trans hnorm h4B
  exact balanced_triple_density_boost A' Q hγ0 hηpos ht1 rfl ht_lo h27η hQ hcorr T hT_inj hT_close

/- ============================================================================
   Part 5: Single-Step Density Increment from the two hypotheses
   ============================================================================ -/

/- Subcube averaging dichotomy (BKLM24 Lemma 8.2): under a delta-random restriction with small-set
tail <= gamma^2 / 64 and L^2-product correlation mass >= delta, either some large subcube already
achieves a gamma^2 / 64 density bump, or some large subcube has density within [alpha - gamma / 16,
alpha + gamma^2 / 64) and exhibits L^2-bounded product correlation >= delta. -/
lemma bernoulli_subcube_dichotomy {n : ℕ} (A : Finset (𝔽₃ n)) {δ γ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ_le_δ : γ ≤ δ)
    (h1_bound : δ ≤ ∑ J : Finset (Fin n),
      δ ^ J.card * (1 - δ) ^ (n - J.card) *
        (({z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ,
            (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
            δ ≤ ‖(∑ w : 𝔽₃ n,
              ((((if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (3 : ℝ) ^ n : ℝ) : ℂ) *
                ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖}.ncard : ℝ) / (3 : ℝ) ^ n))
    (hsmall_wt :
      (∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < δ * (n : ℝ) / 2),
        δ ^ J.card * (1 - δ) ^ (n - J.card)) ≤ γ ^ 2 / 64) :
    (∃ J : Finset (Fin n), δ * (n : ℝ) / 2 ≤ (J.card : ℝ) ∧
      ∃ z : 𝔽₃ n, (A.card : ℝ) / (3 : ℝ) ^ n + γ ^ 2 / 64 ≤
        (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) / (3 : ℝ) ^ n) ∨
    (∃ J : Finset (Fin n), δ * (n : ℝ) / 2 ≤ (J.card : ℝ) ∧
      ∃ z : 𝔽₃ n,
        (A.card : ℝ) / (3 : ℝ) ^ n - γ / 16 ≤
          (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) / (3 : ℝ) ^ n ∧
        (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) / (3 : ℝ) ^ n <
          (A.card : ℝ) / (3 : ℝ) ^ n + γ ^ 2 / 64 ∧
        ∃ P : Fin n → ZMod 3 → ℂ,
          (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
          δ ≤ ‖(∑ w : 𝔽₃ n,
            ((((if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) -
                (A.card : ℝ) / (3 : ℝ) ^ n : ℝ) : ℂ) *
              ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖) := by
  classical
  let α : ℝ := (A.card : ℝ) / (3 : ℝ) ^ n
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hα_nn : 0 ≤ α := by positivity
  let wt : Finset (Fin n) → ℝ := fun J => δ ^ J.card * (1 - δ) ^ (n - J.card)
  have hwt_nn : ∀ J, 0 ≤ wt J := fun J =>
    mul_nonneg (pow_nonneg (le_of_lt hδ0) _) (pow_nonneg (by linarith) _)
  have hwt_sum : (∑ J : Finset (Fin n), wt J) = 1 := (bernoulli_subset_moments n δ).1
  let BigJ : Finset (Finset (Fin n)) :=
    𝒦.filter           fun J : Finset (Fin n) => δ * (n : ℝ) / 2 ≤ (J.card : ℝ)
  let SmallJ : Finset (Finset (Fin n)) :=
    𝒦.filter           fun J : Finset (Fin n) => (J.card : ℝ) < δ * (n : ℝ) / 2
  let densJZ : Finset (Fin n) → 𝔽₃ n → ℝ := fun J z =>
    (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) / (3 : ℝ) ^ n
  have hdens_avg :
      (∑ J : Finset (Fin n), wt J * ((∑ z : 𝔽₃ n, densJZ J z) / (3 : ℝ) ^ n)) = α := by
    have hinner : ∀ J : Finset (Fin n), (∑ z : 𝔽₃ n, densJZ J z) / (3 : ℝ) ^ n = α := by
      intro J
      dsimp only [densJZ, α]
      rw [← 𝓰             , sum_patch_eq J (fun x => if x ∈ A then (1 : ℝ) else 0)]
      have hsumA : (∑ x : 𝔽₃ n, if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by simp
      rw [hsumA]
      have h3ne : (3 : ℝ) ^ n ≠ 0 := ne_of_gt h3n_pos
      field_simp
    simp only [hinner, ← 𝓉             , hwt_sum, one_mul]
  by_cases hcase1 : ∃ J ∈ BigJ, ∃ z : 𝔽₃ n, α + γ ^ 2 / 64 ≤ densJZ J z
  · obtain ⟨J, hJ, z, hJz⟩ := hcase1
    exact Or.inl ⟨J, (𝒢.mp                 hJ).2, z, hJz⟩
  · right
    push Not at hcase1
    let f : 𝔽₃ n → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
    let GoodZ : Finset (Fin n) → Finset (𝔽₃ n) := fun J =>
      𝒦.filter           fun z : 𝔽₃ n =>
        ∃ P : Fin n → ZMod 3 → ℂ,
          (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
          δ ≤ ‖(∑ w : 𝔽₃ n, ((f (fun i => if i ∈ J then w i else z i) : ℂ) *
            ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖
    let BadZ : Finset (Fin n) → Finset (𝔽₃ n) := fun J =>
      𝒦.filter           fun z : 𝔽₃ n => densJZ J z < α - γ / 16
    have hcomp : SmallJ = 𝒦.filter           (fun J : Finset (Fin n) => ¬ δ * (n : ℝ) / 2 ≤ (J.card : ℝ)) := by
      ext J; simp [SmallJ, not_le]
    have hGood_big : 3 * δ / 4 ≤
        ∑ J ∈ BigJ, wt J * ((GoodZ J).card : ℝ) / (3 : ℝ) ^ n := by
      have h1_rew : δ ≤ ∑ J : Finset (Fin n), wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n) := by
        refine le_trans h1_bound (le_of_eq ?_)
        apply 𝒩                rfl
        intro J _
        dsimp only [wt]
        congr 2
        rw [← 𝔒                    (GoodZ J)]
        congr 2
        ext z
        simp [GoodZ, f, α]
      have hpart :
          (∑ J : Finset (Fin n), wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n)) =
          (∑ J ∈ BigJ, wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n)) +
          (∑ J ∈ SmallJ, wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n)) := by
        rw [hcomp]
        exact (𝓜                                    𝒦           _ _).symm
      have hsmall_good :
          (∑ J ∈ SmallJ, wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n)) ≤ δ / 4 := by
        calc
          (∑ J ∈ SmallJ, wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n))
            ≤ ∑ J ∈ SmallJ, wt J * 1 := by
              apply 𝒬                
              intro J _
              apply mul_le_mul_of_nonneg_left _ (hwt_nn J)
              have hc : (GoodZ J).card ≤ 3 ^ n := by
                calc (GoodZ J).card ≤ 𝒽            (𝔽₃ n) := 𝓇                   _
                _ = 3 ^ n := card_F3 n
              exact (div_le_one h3n_pos).mpr (by exact_mod_cast hc)
          _ = ∑ J ∈ SmallJ, wt J := by simp
          _ ≤ γ ^ 2 / 64 := hsmall_wt
          _ ≤ δ / 4 := by
              have : γ ^ 2 ≤ δ := by nlinarith only [hγ0, hγ_le_δ, hδ_half]
              linarith only [this, hδ0]
      have hrew : (∑ J ∈ BigJ, wt J * (((GoodZ J).card : ℝ) / (3 : ℝ) ^ n)) =
          ∑ J ∈ BigJ, wt J * ((GoodZ J).card : ℝ) / (3 : ℝ) ^ n := by
        apply 𝒩                rfl; intro J _; ring
      linarith only [h1_rew, hpart, hsmall_good, hrew]
    have hBad_big :
        (∑ J ∈ BigJ, wt J * ((BadZ J).card : ℝ) / (3 : ℝ) ^ n) ≤ γ / 2 := by
      have hzero :
          (∑ J : Finset (Fin n), wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n)) = 0 := by
        have hstep : ∀ J : Finset (Fin n),
            (∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n =
            (∑ z : 𝔽₃ n, densJZ J z) / (3 : ℝ) ^ n - α := by
          intro J
          rw [𝓂                     , sub_div, 𝓃               , 𝒹               , card_F3,
            nsmul_eq_mul, 𝓐           , 𝓍             ]
          have h3ne : (3 : ℝ) ^ n ≠ 0 := ne_of_gt h3n_pos
          field_simp
        rw [𝒩                rfl (fun J _ => congrArg (wt J * ·) (hstep J))]
        simp only [mul_sub, 𝓂                     , hdens_avg, ← 𝓉             , hwt_sum,
          one_mul, sub_self]
      have hpart :
          (∑ J : Finset (Fin n), wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n)) =
          (∑ J ∈ BigJ, wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n)) +
          (∑ J ∈ SmallJ, wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n)) := by
        rw [hcomp]
        exact (𝓜                                    𝒦           _ _).symm
      have hsmall_up :
          (∑ J ∈ SmallJ, wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n)) ≤ γ ^ 2 / 64 := by
        calc
          (∑ J ∈ SmallJ, wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n))
            ≤ ∑ J ∈ SmallJ, wt J * 1 := by
              apply 𝒬                
              intro J _
              apply mul_le_mul_of_nonneg_left _ (hwt_nn J)
              rw [div_le_one h3n_pos]
              calc
                (∑ z : 𝔽₃ n, (densJZ J z - α)) ≤ ∑ _z : 𝔽₃ n, (1 : ℝ) := by
                  apply 𝒬                
                  intro z _
                  have hd1 : densJZ J z ≤ 1 := by
                    dsimp only [densJZ]
                    rw [div_le_one h3n_pos]
                    calc
                      (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0)
                        ≤ ∑ _w : 𝔽₃ n, (1 : ℝ) := 𝒬                 (fun w _ => by split_ifs <;> norm_num)
                      _ = (3 : ℝ) ^ n := by simp
                  linarith only [hd1, hα_nn]
                _ = (3 : ℝ) ^ n := by simp
          _ = ∑ J ∈ SmallJ, wt J := by simp
          _ ≤ γ ^ 2 / 64 := hsmall_wt
      have hbig_up :
          (∑ J ∈ BigJ, wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n)) ≤
          γ ^ 2 / 64 - (γ / 16) * (∑ J ∈ BigJ, wt J * ((BadZ J).card : ℝ) / (3 : ℝ) ^ n) := by
        have hJ_bound : ∀ J ∈ BigJ,
            (∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n ≤
            γ ^ 2 / 64 - (γ / 16) * (((BadZ J).card : ℝ) / (3 : ℝ) ^ n) := by
          intro J hJ
          have hpartz :
              (∑ z : 𝔽₃ n, (densJZ J z - α)) =
              (∑ z ∈ BadZ J, (densJZ J z - α)) +
              (∑ z ∈ 𝒦.filter           (fun z : 𝔽₃ n => ¬ densJZ J z < α - γ / 16), (densJZ J z - α)) :=
            (𝓜                                    𝒦           _ _).symm
          have hbadz : (∑ z ∈ BadZ J, (densJZ J z - α)) ≤ -(γ / 16) * ((BadZ J).card : ℝ) := by
            calc
              (∑ z ∈ BadZ J, (densJZ J z - α)) ≤ ∑ _z ∈ BadZ J, -(γ / 16) := by
                apply 𝒬                
                intro z hz
                have hlt := (𝒢.mp                 hz).2
                linarith only [hlt]
              _ = -(γ / 16) * ((BadZ J).card : ℝ) := by
                rw [𝓃               , nsmul_eq_mul]; ring
          have hgoodz :
              (∑ z ∈ 𝒦.filter           (fun z : 𝔽₃ n => ¬ densJZ J z < α - γ / 16),
                (densJZ J z - α)) ≤ (γ ^ 2 / 64) * (3 : ℝ) ^ n := by
            calc
              (∑ z ∈ 𝒦.filter           (fun z : 𝔽₃ n => ¬ densJZ J z < α - γ / 16),
                (densJZ J z - α))
                ≤ ∑ _z ∈ 𝒦.filter           (fun z : 𝔽₃ n => ¬ densJZ J z < α - γ / 16),
                    (γ ^ 2 / 64) := by
                  apply 𝒬                
                  intro z _
                  have hlt := hcase1 J hJ z
                  linarith only [hlt]
              _ ≤ ∑ _z : 𝔽₃ n, (γ ^ 2 / 64) :=
                  𝓣                                (fun _ => by positivity)
              _ = (γ ^ 2 / 64) * (3 : ℝ) ^ n := by
                  rw [𝓃               , 𝒹               , card_F3, nsmul_eq_mul,
                    𝓐           , 𝓍             , mul_comm]
          rw [hpartz, add_div]
          have h1' : (∑ z ∈ BadZ J, (densJZ J z - α)) / (3 : ℝ) ^ n ≤
              -(γ / 16) * (((BadZ J).card : ℝ) / (3 : ℝ) ^ n) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hbadz (le_of_lt h3n_pos)
          have h2' : (∑ z ∈ 𝒦.filter           (fun z : 𝔽₃ n => ¬ densJZ J z < α - γ / 16),
              (densJZ J z - α)) / (3 : ℝ) ^ n ≤ γ ^ 2 / 64 := by
            rw [div_le_iff₀ h3n_pos]
            exact hgoodz
          linarith only [h1', h2']
        calc
          (∑ J ∈ BigJ, wt J * ((∑ z : 𝔽₃ n, (densJZ J z - α)) / (3 : ℝ) ^ n))
            ≤ ∑ J ∈ BigJ, wt J * (γ ^ 2 / 64 - (γ / 16) * (((BadZ J).card : ℝ) / (3 : ℝ) ^ n)) :=
              𝒬                 (fun J hJ => mul_le_mul_of_nonneg_left (hJ_bound J hJ) (hwt_nn J))
          _ = (γ ^ 2 / 64) * (∑ J ∈ BigJ, wt J) -
              (γ / 16) * (∑ J ∈ BigJ, wt J * ((BadZ J).card : ℝ) / (3 : ℝ) ^ n) := by
              rw [𝒯             , 𝒯             , ← 𝓂                     ]
              apply 𝒩                rfl
              intro J _; ring
          _ ≤ γ ^ 2 / 64 - (γ / 16) * (∑ J ∈ BigJ, wt J * ((BadZ J).card : ℝ) / (3 : ℝ) ^ n) := by
              have hBig_le1 : (∑ J ∈ BigJ, wt J) ≤ 1 := by
                rw [← hwt_sum]
                exact 𝓣                                hwt_nn
              have hpos64 : 0 ≤ γ ^ 2 / 64 := by positivity
              nlinarith only [hBig_le1, hpos64]
      nlinarith only [hzero, hpart, hsmall_up, hbig_up, hγ0]
    have hex_good_not_bad : ∃ J ∈ BigJ, ∃ z : 𝔽₃ n, z ∈ GoodZ J ∧ z ∉ BadZ J := by
      by_contra hno_ex
      push Not at hno_ex
      have hle :
          (∑ J ∈ BigJ, wt J * ((GoodZ J).card : ℝ) / (3 : ℝ) ^ n) ≤
          (∑ J ∈ BigJ, wt J * ((BadZ J).card : ℝ) / (3 : ℝ) ^ n) := by
        apply 𝒬                
        intro J hJ
        have hsub : GoodZ J ⊆ BadZ J := fun z hz => hno_ex J hJ z hz
        have hc : ((GoodZ J).card : ℝ) ≤ ((BadZ J).card : ℝ) :=
          𝔅.mpr           (𝕂                   hsub)
        apply div_le_div_of_nonneg_right _ (le_of_lt h3n_pos)
        exact mul_le_mul_of_nonneg_left hc (hwt_nn J)
      linarith only [hGood_big, hBad_big, hle, hγ_le_δ, hδ0]
    obtain ⟨J, hJ, z, hzGood, hzNotBad⟩ := hex_good_not_bad
    have hdens_lo : α - γ / 16 ≤ densJZ J z := by
      simp only [BadZ, 𝒢                , 𝒪              , true_and, not_lt] at hzNotBad
      exact hzNotBad
    have hdens_hi : densJZ J z < α + γ ^ 2 / 64 := hcase1 J hJ z
    obtain ⟨P, hP_l2, hP_corr⟩ := (𝒢.mp                 hzGood).2
    exact ⟨J, (𝒢.mp                 hJ).2, z, hdens_lo, hdens_hi, P, hP_l2, hP_corr⟩

/- Combining the two hypotheses, 3-AP deviation, Bernoulli Chebyshev, subcube dichotomy, and balanced-triple
combinatorial subspace increment into a single clean density-increment step. -/
lemma single_step_density_increment (hH1 : (
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ δ : ℝ, 𝒜        (-(C₁ * ε ^ (-C₁))) ≤ δ ∧ δ ≤ 1 / 2 ∧
      ∀ (n : ℕ) (f g h : 𝔽₃ n → ℝ),
        (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
        ε ≤ |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
            f x * g (x + fun i => if b i then 1 else 0) *
              h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| →
        δ ≤ ∑ J : Finset (Fin n),
          δ ^ J.card * (1 - δ) ^ (n - J.card) *
            (({z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ,
                (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
                δ ≤ ‖(∑ w : 𝔽₃ n,
                  ((f (fun i => if i ∈ J then w i else z i) : ℂ) *
                    ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖}.ncard : ℝ) / (3 : ℝ) ^ n)))
    (hH2 : (
  ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ (m : ℕ) (f : 𝔽₃ m → ℝ) (P : Fin m → ZMod 3 → ℂ) (δ : ℝ),
    0 < δ → δ ≤ 1 / 2 →
    (∀ x, |f x| ≤ 1) →
    (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) →
    δ ≤ ‖(∑ x : 𝔽₃ m, (f x : ℂ) * ∏ i : Fin m, P i (x i)) / (3 : ℂ) ^ m‖ →
    ∃ Q : Fin m → ZMod 3 → ℂ,
      (∀ i a, ‖Q i a‖ ≤ 1) ∧
      δ ^ C₂ ≤ ‖(∑ x : 𝔽₃ m, (f x : ℂ) * ∏ i : Fin m, Q i (x i)) / (3 : ℂ) ^ m‖)) :
    ∃ K : ℝ, 4 ≤ K ∧ ∀ (α₀ : ℝ), 0 < α₀ → α₀ ≤ 1 →
      let γ₀ : ℝ := 𝒜        (-(K * α₀ ^ (-K)))
      let η₀ : ℝ := γ₀ ^ 2 / 64
      let D₀ : ℝ := (3000 / γ₀) ^ 6 * (2 / γ₀)
      ∀ (t n : ℕ) (A : Finset (𝔽₃ n)),
        (16 / γ₀ ≤ (t : ℝ)) →
        (2 / α₀ ^ 2 ≤ (2 : ℝ) ^ n) →
        (D₀ * (t : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2 ≤ (n : ℝ)) →
        α₀ ≤ (A.card : ℝ) / (3 : ℝ) ^ n →
        ¬ Green17.HasRestrictedAP A →
        ∃ (d : ℕ) (B : Finset (𝔽₃ d)),
          t ≤ d ∧ ¬ Green17.HasRestrictedAP B ∧
          (A.card : ℝ) / (3 : ℝ) ^ n + η₀ ≤ (B.card : ℝ) / (3 : ℝ) ^ d := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := hH1
  obtain ⟨C₂, hC₂, h2⟩ := hH2
  let K : ℝ := max 4 (C₁ * C₂ * (4 : ℝ) ^ C₁ + 3 * C₁ + 1)
  have hK4 : 4 ≤ K := le_max_left _ _
  refine ⟨K, hK4, ?_⟩
  intro α₀ hα₀ hα₀1 γ₀ η₀ D₀ t n A ht_lo h2n hn_lo hdens hno
  let α : ℝ := (A.card : ℝ) / (3 : ℝ) ^ n
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀ hdens
  have hα_le1 : α ≤ 1 := by
    have hc : A.card ≤ 3 ^ n := by
      calc A.card ≤ 𝒽            (𝔽₃ n) := 𝓇                   A
      _ = 3 ^ n := card_F3 n
    exact (div_le_one h3n_pos).mpr (by exact_mod_cast hc)
  have h2n_α : 2 / α ^ 2 ≤ (2 : ℝ) ^ n := by
    have hsq : α₀ ^ 2 ≤ α ^ 2 := by nlinarith
    have hdiv : 2 / α ^ 2 ≤ 2 / α₀ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    exact le_trans hdiv h2n
  obtain ⟨g, h, hg, hh, hcorr⟩ := three_ap_correlation_of_not_hasRestrictedAP A hno hα_pos h2n_α
  let ε : ℝ := α ^ 3 / 4
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : α ^ 3 ≤ 1 := by nlinarith
    dsimp only [ε]; linarith
  obtain ⟨δ, hδ_exp, hδ_half, h1_apply⟩ := h1 ε hε0 hε1
  have hδ0 : 0 < δ := lt_of_lt_of_le (𝓋            _) hδ_exp
  let f : 𝔽₃ n → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
  have hf_bdd : ∀ x : 𝔽₃ n, |f x| ≤ 1 := by
    intro x; dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have h1_bound := h1_apply n f g h hf_bdd hg hh hcorr
  let γ : ℝ := δ ^ C₂
  have hγ0 : 0 < γ := 𝓚                    hδ0 C₂
  have hγ_le_δ : γ ≤ δ := by
    have h1' : δ ^ C₂ ≤ δ ^ (1 : ℝ) := 𝓔                                hδ0 (by linarith) hC₂
    simpa only [𝖞            ] using h1'
  have hγ_half : γ ≤ 1 / 2 := le_trans hγ_le_δ hδ_half
  have hγ₀_le_γ : γ₀ ≤ γ := by
    have hpow : δ ^ C₂ ≥ (𝒜        (-(C₁ * ε ^ (-C₁)))) ^ C₂ :=
      𝕚                 (le_of_lt (𝓋            _)) hδ_exp (by linarith)
    rw [← Ą           ] at hpow
    refine le_trans ?_ hpow
    rw [𝓑              ]
    have hε_ge : α₀ ^ 3 / 4 ≤ ε := by
      have : α₀ ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ (le_of_lt hα₀) hdens 3
      dsimp only [ε]; linarith
    have hε_rpow : ε ^ (-C₁) ≤ (α₀ ^ 3 / 4) ^ (-C₁) :=
      𝖟                           (by positivity) hε_ge (by linarith)
    have h4eq : (α₀ ^ 3 / 4) ^ (-C₁) = (4 : ℝ) ^ C₁ * α₀ ^ (-(3 * C₁)) := by
      rw [div_eq_mul_inv, 𝔲             (by positivity) (by positivity),
        ← 𝔂                 α₀ 3, ← 𝔗             (le_of_lt hα₀),
        𝕞             (by norm_num : (0 : ℝ) ≤ 4), 𝔱             (by norm_num : (0 : ℝ) ≤ 4),
        inv_inv]
      ring_nf
    have hα_rpow : α₀ ^ (-(3 * C₁)) ≤ α₀ ^ (-K) := by
      apply 𝓔                                hα₀ hα₀1
      have hK_ge : 3 * C₁ ≤ K := by
        have h1' : C₁ * C₂ * (4 : ℝ) ^ C₁ + 3 * C₁ + 1 ≤ K := le_max_right _ _
        have hpos1 : 0 ≤ C₁ * C₂ * (4 : ℝ) ^ C₁ := by positivity
        linarith
      linarith
    have hcoef_le : C₁ * (4 : ℝ) ^ C₁ * C₂ ≤ K := by
      have h1' : C₁ * C₂ * (4 : ℝ) ^ C₁ + 3 * C₁ + 1 ≤ K := le_max_right _ _
      linarith
    have hcomb : C₁ * ε ^ (-C₁) * C₂ ≤ K * α₀ ^ (-K) := by
      calc
        C₁ * ε ^ (-C₁) * C₂ ≤ C₁ * ((4 : ℝ) ^ C₁ * α₀ ^ (-(3 * C₁))) * C₂ := by
          have : ε ^ (-C₁) ≤ (4 : ℝ) ^ C₁ * α₀ ^ (-(3 * C₁)) := by rw [← h4eq]; exact hε_rpow
          have hC12 : 0 ≤ C₁ * C₂ := by positivity
          nlinarith
        _ = (C₁ * (4 : ℝ) ^ C₁ * C₂) * α₀ ^ (-(3 * C₁)) := by ring
        _ ≤ K * α₀ ^ (-K) :=
          mul_le_mul hcoef_le hα_rpow (by positivity) (by linarith)
    linarith
  have hγ₀_pos : 0 < γ₀ := 𝓋            _
  have hη₀_le : η₀ ≤ γ ^ 2 / 64 := by
    dsimp only [η₀]
    have hsq : γ₀ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_of_lt hγ₀_pos) hγ₀_le_γ 2
    linarith only [hsq]
  have hn_pos : 0 < n := by
    have hD0_nn : 0 ≤ D₀ * (t : ℝ) ^ 6 := by positivity
    have h256_nn : 0 ≤ 256 / γ₀ ^ 3 := by positivity
    have h1 : (0 : ℝ) < (n : ℝ) := by linarith only [hn_lo, hD0_nn, h256_nn]
    exact_mod_cast h1
  have hsmall_wt :
      (∑ J ∈ 𝒦.filter           (fun J : Finset (Fin n) => (J.card : ℝ) < δ * (n : ℝ) / 2),
        δ ^ J.card * (1 - δ) ^ (n - J.card)) ≤ γ ^ 2 / 64 := by
    have hcheb := bernoulli_subset_tail_bound hn_pos hδ0 (by linarith only [hδ_half])
    have h4 : 4 / (δ * (n : ℝ)) ≤ γ ^ 2 / 64 := by
      have hδn_pos : 0 < δ * (n : ℝ) := mul_pos hδ0 (𝓿.mpr            hn_pos)
      rw [div_le_div_iff₀ hδn_pos (by norm_num : (0 : ℝ) < 64)]
      have h256 : 256 / γ₀ ^ 3 ≤ (n : ℝ) := by
        have hD0_nn : 0 ≤ D₀ * (t : ℝ) ^ 6 := by positivity
        linarith only [hn_lo, hD0_nn]
      have hγ3 : γ₀ ^ 3 ≤ δ * γ ^ 2 := by
        have h1' : γ₀ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_of_lt hγ₀_pos) hγ₀_le_γ 2
        have h2' : γ₀ ≤ δ := le_trans hγ₀_le_γ hγ_le_δ
        calc γ₀ ^ 3 = γ₀ * γ₀ ^ 2 := by ring
        _ ≤ δ * γ ^ 2 := mul_le_mul h2' h1' (sq_nonneg γ₀) (le_of_lt hδ0)
      have hstep : 256 ≤ (n : ℝ) * γ₀ ^ 3 := (div_le_iff₀ (by positivity)).mp h256
      have hstep2 : (n : ℝ) * γ₀ ^ 3 ≤ (n : ℝ) * (δ * γ ^ 2) :=
        mul_le_mul_of_nonneg_left hγ3 (𝓬               n)
      linarith only [hstep, hstep2]
    exact le_trans hcheb h4
  rcases bernoulli_subcube_dichotomy A hδ0 hδ_half hγ0 hγ_le_δ h1_bound hsmall_wt with
      ⟨J, hJge, z, hJz⟩ | ⟨J, hJge, z, hdens_lo, hdens_hi, P, hP_l2, hP_corr⟩
  · obtain ⟨blk, z₀, _, hblk_surj, _, hdens_eq⟩ := subcube_to_combSubspace J z A
    let B : Finset (𝔽₃ J.card) := 𝒦.filter           fun y : 𝔽₃ J.card =>
      (fun i : Fin n => match blk i with | some l => z₀ i + y l | none => z₀ i) ∈ A
    have hB_no : ¬ Green17.HasRestrictedAP B := by
      intro hAP
      apply hno
      refine hasRestrictedAP_of_combSubspace blk hblk_surj z₀ A B ?_ hAP
      intro y hy
      simp only [B, 𝒢                , 𝒪              , true_and] at hy
      refine Eq.mpr (congrArg (· ∈ A) ?_) hy
      funext i
      cases blk i <;> rfl
    have hJ_ge_t : t ≤ J.card := by
      have hD0_ge : (2 / γ₀) * (t : ℝ) ≤ (n : ℝ) := by
        have hγ₀_half : γ₀ ≤ 1 / 2 := le_trans hγ₀_le_γ hγ_half
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
          have : (32 : ℝ) ≤ 16 / γ₀ := by
            rw [le_div_iff₀ hγ₀_pos]; linarith only [hγ₀_half]
          linarith only [this, ht_lo]
        have h3000 : (1 : ℝ) ≤ (3000 / γ₀) ^ 6 := by
          have : (1 : ℝ) ≤ 3000 / γ₀ := by
            rw [le_div_iff₀ hγ₀_pos]; linarith only [hγ₀_half]
          exact one_le_pow₀ this
        have ht6 : (t : ℝ) ≤ (t : ℝ) ^ 6 := by
          calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (t : ℝ) ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
        have hstep : (2 / γ₀) * (t : ℝ) ≤ D₀ * (t : ℝ) ^ 6 := by
          dsimp only [D₀]
          have h2g : 0 ≤ 2 / γ₀ := by positivity
          have h1' : 2 / γ₀ ≤ (3000 / γ₀) ^ 6 * (2 / γ₀) := by nlinarith only [h3000, h2g]
          exact mul_le_mul h1' ht6 (by positivity) (by positivity)
        have h256_nn : 0 ≤ 256 / γ₀ ^ 3 := by positivity
        linarith only [hstep, h256_nn, hn_lo]
      have hR : (t : ℝ) ≤ (J.card : ℝ) := by
        have h1' : (t : ℝ) ≤ γ₀ * (n : ℝ) / 2 := by
          have hmul := mul_le_mul_of_nonneg_left hD0_ge (le_of_lt hγ₀_pos)
          have hc : γ₀ * (2 / γ₀ * (t : ℝ)) = 2 * (t : ℝ) := by field_simp
          linarith only [hmul, hc]
        have h2' : γ₀ * (n : ℝ) / 2 ≤ δ * (n : ℝ) / 2 := by
          have hγδ : γ₀ ≤ δ := le_trans hγ₀_le_γ hγ_le_δ
          have hmul := mul_le_mul_of_nonneg_right hγδ (𝓬               n)
          linarith only [hmul]
        linarith only [h1', h2', hJge]
      exact_mod_cast hR
    refine ⟨J.card, B, hJ_ge_t, hB_no, ?_⟩
    rw [← hdens_eq]
    have hJz' : α + γ ^ 2 / 64 ≤
        (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) / (3 : ℝ) ^ n := hJz
    linarith only [hη₀_le, hJz']
  · obtain ⟨blk₁, z₁, e, hblk₁_surj, hφ₁_eq, hdens_eq⟩ := subcube_to_combSubspace J z A
    let m : ℕ := J.card
    let A' : Finset (𝔽₃ m) := 𝒦.filter           fun y : 𝔽₃ m =>
      (fun i : Fin n => match blk₁ i with | some l => z₁ i + y l | none => z₁ i) ∈ A
    have hα'_eq : (A'.card : ℝ) / (3 : ℝ) ^ m =
        (∑ w : 𝔽₃ n, if (fun i => if i ∈ J then w i else z i) ∈ A then (1 : ℝ) else 0) / (3 : ℝ) ^ n :=
      hdens_eq.symm
    let fJ : 𝔽₃ m → ℝ := fun y => (if y ∈ A' then (1 : ℝ) else 0) - α
    have hfJ_eq : ∀ y : 𝔽₃ m,
        f (fun i => if hi : i ∈ J then y (e.symm ⟨i, hi⟩) else z i) = fJ y := by
      intro y
      dsimp only [f, fJ, A']
      simp only [𝒢                , 𝒪              , true_and]
      have hvec : (fun i : Fin n => if hi : i ∈ J then y (e.symm ⟨i, hi⟩) else z i) =
          (fun i : Fin n => match blk₁ i with | some l => z₁ i + y l | none => z₁ i) :=
        funext (fun i => (hφ₁_eq y i).symm)
      rw [hvec]
    have hPJ_corr : δ ≤ ‖(∑ y : 𝔽₃ m, (fJ y : ℂ) * ∏ j : Fin m, P (e j).1 (y j)) / (3 : ℂ) ^ m‖ := by
      have htrans := sum_patch_prod_eq J z e f P
      simp only [hfJ_eq] at htrans
      rw [← htrans]
      exact hP_corr
    have hfJ_bdd : ∀ y : 𝔽₃ m, |fJ y| ≤ 1 := by
      intro y; rw [← hfJ_eq y]; exact hf_bdd _
    obtain ⟨Q, hQ_bdd, hQ_corr⟩ :=
      h2 m fJ (fun j => P (e j).1) δ hδ0 hδ_half hfJ_bdd (fun j => hP_l2 (e j).1) hPJ_corr
    have hQ_recentered :
        7 * γ / 8 ≤ ‖(∑ y : 𝔽₃ m,
          (((if y ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m : ℝ) : ℂ) *
            ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m‖ := by
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      have hnorm3m : ‖(3 : ℂ) ^ m‖ = (3 : ℝ) ^ m := by
        rw [norm_pow, 𝔓                 ]
      have hdiff_α : |(A'.card : ℝ) / (3 : ℝ) ^ m - α| ≤ γ / 16 := by
        rw [hα'_eq, abs_le]
        have hsq : γ ^ 2 / 64 ≤ γ / 16 := by nlinarith only [hγ0, hγ_half]
        constructor <;> linarith only [hdens_lo, hdens_hi, hsq]
      have hsplit_sum :
          (∑ y : 𝔽₃ m, (fJ y : ℂ) * ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m -
          (∑ y : 𝔽₃ m,
            (((if y ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m : ℝ) : ℂ) *
              ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m =
          (((A'.card : ℝ) / (3 : ℝ) ^ m - α : ℝ) : ℂ) *
            ((∑ y : 𝔽₃ m, ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m) := by
        rw [← sub_div, ← 𝓂                     , ← mul_div_assoc, 𝒯             ]
        congr 1
        apply 𝒩                rfl
        intro y _
        dsimp only [fJ]
        push_cast
        ring
      have hnorm_diff :
          ‖(((A'.card : ℝ) / (3 : ℝ) ^ m - α : ℝ) : ℂ) *
            ((∑ y : 𝔽₃ m, ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m)‖ ≤ γ / 16 := by
        rw [norm_mul, 𝓊                , 𝓢               , norm_div, hnorm3m]
        have havgQ : ‖∑ y : 𝔽₃ m, ∏ j : Fin m, Q j (y j)‖ / (3 : ℝ) ^ m ≤ 1 := by
          rw [div_le_one h3m_pos]
          calc
            ‖∑ y : 𝔽₃ m, ∏ j : Fin m, Q j (y j)‖ ≤ ∑ y : 𝔽₃ m, ‖∏ j : Fin m, Q j (y j)‖ :=
              norm_sum_le _ _
            _ ≤ ∑ _y : 𝔽₃ m, (1 : ℝ) := by
              apply 𝒬                
              intro y _
              rw [norm_prod]
              exact 𝓩                  (fun _ _ => norm_nonneg _) (fun j _ => hQ_bdd j (y j))
            _ = (3 : ℝ) ^ m := by simp
        calc
          |(A'.card : ℝ) / (3 : ℝ) ^ m - α| * (‖∑ y : 𝔽₃ m, ∏ j : Fin m, Q j (y j)‖ / (3 : ℝ) ^ m)
            ≤ (γ / 16) * 1 :=
              mul_le_mul hdiff_α havgQ (div_nonneg (norm_nonneg _) (le_of_lt h3m_pos)) (by linarith only [hγ0])
          _ = γ / 16 := mul_one _
      have htri := norm_sub_norm_le
        ((∑ y : 𝔽₃ m, (fJ y : ℂ) * ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m)
        ((∑ y : 𝔽₃ m,
          (((if y ∈ A' then (1 : ℝ) else 0) - (A'.card : ℝ) / (3 : ℝ) ^ m : ℝ) : ℂ) *
            ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m)
      rw [hsplit_sum] at htri
      have hQ_corr' : γ ≤ ‖(∑ y : 𝔽₃ m, (fJ y : ℂ) * ∏ j : Fin m, Q j (y j)) / (3 : ℂ) ^ m‖ := hQ_corr
      linarith only [hQ_corr', htri, hnorm_diff, hγ0]
    have ht_lo_γ : 16 / γ ≤ (t : ℝ) :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) hγ₀_pos hγ₀_le_γ) ht_lo
    have hm_lo_γ : (3000 * (t : ℝ) / γ) ^ 6 ≤ (m : ℝ) := by
      have h3000_le : (3000 * (t : ℝ) / γ) ^ 6 ≤ (3000 * (t : ℝ) / γ₀) ^ 6 := by
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hγ₀_pos hγ₀_le_γ
      have hD0_le_n : (3000 / γ₀) ^ 6 * (2 / γ₀) * (t : ℝ) ^ 6 ≤ (n : ℝ) := by
        have h256_nn : 0 ≤ 256 / γ₀ ^ 3 := by positivity
        dsimp only [D₀] at hn_lo
        linarith only [h256_nn, hn_lo]
      have hstep : (3000 * (t : ℝ) / γ₀) ^ 6 ≤ γ₀ * (n : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hD0_le_n (le_of_lt hγ₀_pos)
        have hcancel : γ₀ * ((3000 / γ₀) ^ 6 * (2 / γ₀) * (t : ℝ) ^ 6) =
            2 * (3000 * (t : ℝ) / γ₀) ^ 6 := by
          have hne : γ₀ ≠ 0 := ne_of_gt hγ₀_pos
          field_simp
        linarith only [hmul, hcancel]
      have hγδ : γ₀ * (n : ℝ) / 2 ≤ δ * (n : ℝ) / 2 := by
        have hle' : γ₀ ≤ δ := le_trans hγ₀_le_γ hγ_le_δ
        have hmul := mul_le_mul_of_nonneg_right hle' (𝓬               n)
        linarith only [hmul]
      linarith only [h3000_le, hstep, hγδ, hJge]
    obtain ⟨d, blk₂, z₂, hd_ge, hblk₂_surj, hdens_boost⟩ :=
      product_corr_to_combSubspace_increment A' Q hγ0 hγ_half hQ_bdd hQ_recentered ht_lo_γ hm_lo_γ
    obtain ⟨blk, z₀, hblk_surj, hcomp_eq⟩ :=
      combSubspace_comp blk₂ hblk₂_surj z₂ blk₁ hblk₁_surj z₁
    let B : Finset (𝔽₃ d) := 𝒦.filter           fun w : 𝔽₃ d =>
      (fun i : Fin n => match blk i with | some l => z₀ i + w l | none => z₀ i) ∈ A
    have hB_eq : B = 𝒦.filter           fun w : 𝔽₃ d =>
        (fun j : Fin m => match blk₂ j with | some l => z₂ j + w l | none => z₂ j) ∈ A' := by
      ext w
      simp only [B, A', 𝒢                , 𝒪              , true_and]
      have hvec : (fun i : Fin n => match blk i with | some l => z₀ i + w l | none => z₀ i) =
          (fun i : Fin n => match blk₁ i with
            | some j => z₁ i + (match blk₂ j with | some l => z₂ j + w l | none => z₂ j)
            | none => z₁ i) := by
        funext i
        have hc := hcomp_eq w i
        cases h1 : blk i <;> cases h2 : blk₁ i
        · simpa only [h1, h2] using hc
        · rename_i j; cases h3 : blk₂ j <;> simpa only [h1, h2, h3] using hc
        · simpa only [h1, h2] using hc
        · rename_i j; cases h3 : blk₂ j <;> simpa only [h1, h2, h3] using hc
      rw [hvec]
    have hB_no : ¬ Green17.HasRestrictedAP B := by
      intro hAP
      apply hno
      refine hasRestrictedAP_of_combSubspace blk hblk_surj z₀ A B ?_ hAP
      intro y hy
      simp only [B, 𝒢                , 𝒪              , true_and] at hy
      refine Eq.mpr (congrArg (· ∈ A) ?_) hy
      funext i
      cases blk i <;> rfl
    refine ⟨d, B, hd_ge, hB_no, ?_⟩
    rw [hB_eq]
    have hboost2 : α + η₀ ≤ (A'.card : ℝ) / (3 : ℝ) ^ m + γ / 4 := by
      rw [hα'_eq]
      have hsq : γ ^ 2 / 64 ≤ 3 * γ / 16 := by nlinarith only [hγ0, hγ_half]
      linarith only [hdens_lo, hη₀_le, hsq]
    exact le_trans hboost2 hdens_boost

/- ============================================================================
   Part 6: Multi-Step Density Increment & Triple-Logarithmic Asymptotics
   ============================================================================ -/

/- Elementary exponential dominance: 1 + x <= exp x and x <= exp x for all x in R. -/
lemma real_le_exp (x : ℝ) : x ≤ 𝒜        x := by
  have := 𝓖                   x
  linarith

/- Iterated power recurrence: if a 0 <= R and a (s + 1) <= R * (a s)^6 with 1 <= R,
then a s <= R ^ (7 ^ s). -/
lemma iterated_pow6_le {R : ℝ} (hR : 1 ≤ R) (a : ℕ → ℝ) (h0 : a 0 ≤ R)
    (hstep : ∀ s, 0 ≤ a s ∧ a (s + 1) ≤ R * (a s) ^ 6) :
    ∀ s : ℕ, a s ≤ R ^ (7 ^ s) := by
  intro s
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    have hpow6 : (a s) ^ 6 ≤ (R ^ (7 ^ s)) ^ 6 :=
      pow_le_pow_left₀ (hstep s).1 ih 6
    have hexp : 6 * 7 ^ s + 1 ≤ 7 ^ (s + 1) := by
      have : 7 ^ (s + 1) = 7 * 7 ^ s := by rw [pow_succ, mul_comm]
      have hpos : 1 ≤ 7 ^ s := Nat.one_le_pow s 7 (by omega)
      omega
    calc
      a (s + 1) ≤ R * (a s) ^ 6 := (hstep s).2
      _ ≤ R * (R ^ (7 ^ s)) ^ 6 := mul_le_mul_of_nonneg_left hpow6 (by linarith)
      _ = R ^ (6 * 7 ^ s + 1) := by rw [← pow_mul, mul_comm (7 ^ s) 6, pow_succ']
      _ ≤ R ^ (7 ^ (s + 1)) := pow_le_pow_right₀ hR hexp

/- Quantitative triple-logarithmic dimension inversion: iterating the 6th-power dimension
recurrence S = ceil(1/eta0) + 1 times stays below n when alpha0 = (400*K / log log log n)^(1/K). -/
lemma triple_log_dim_bound {K α₀ L n : ℝ} {t₀ S : ℕ} {dimReq : ℕ → ℕ}
    (hK4 : 4 ≤ K) (hα₀_pos : 0 < α₀) (hα₀_le1 : α₀ ≤ 1)
    (hα₀_powK : 4 * (100 * K) * α₀ ^ (-K) = L)
    (hn_big : 𝒜        (𝒜        (𝒜        (4 * (100 * K)))) < n)
    (hlog1 : 𝒜        (𝒜        (4 * (100 * K))) < 𝒵        n)
    (hlog2 : 𝒜        (4 * (100 * K)) < 𝒵        (𝒵        n))
    (hL_eq : L = 𝒵        (𝒵        (𝒵        n)))
    (ht₀_eq : t₀ = 𝒸        (16 / 𝒜        (-(K * α₀ ^ (-K)))) + 𝒸        (2 / α₀ ^ 2) + 10)
    (hS_eq : S = 𝒸        (1 / (𝒜        (-(K * α₀ ^ (-K))) ^ 2 / 64)) + 1)
    (hdim0 : dimReq 0 = t₀)
    (hdim_succ : ∀ s, dimReq (s + 1) =
      𝒸        (((3000 / 𝒜        (-(K * α₀ ^ (-K)))) ^ 6 *
        (2 / 𝒜        (-(K * α₀ ^ (-K))))) * (dimReq s : ℝ) ^ 6 +
        256 / 𝒜        (-(K * α₀ ^ (-K))) ^ 3 + 2) + 1)
    (hdim_mono : ∀ s, t₀ ≤ dimReq s) :
    (dimReq S : ℝ) ≤ n := by
  let A_const : ℝ := 100 * K
  let γ₀ : ℝ := 𝒜        (-(K * α₀ ^ (-K)))
  let η₀ : ℝ := γ₀ ^ 2 / 64
  let D₀ : ℝ := (3000 / γ₀) ^ 6 * (2 / γ₀)
  let E : ℝ := A_const * α₀ ^ (-K)
  let R : ℝ := 𝒜        E
  have hKpos : 0 < K := by linarith only [hK4]
  have hγ₀_pos : 0 < γ₀ := 𝓋            _
  have hη₀_pos : 0 < η₀ := by positivity
  have hαK_ge1 : (1 : ℝ) ≤ α₀ ^ (-K) := by
    rw [𝔱             (le_of_lt hα₀_pos)]
    exact (one_le_inv₀ (𝓚                    hα₀_pos K)).mpr
      (Ā                (le_of_lt hα₀_pos) hα₀_le1 (le_of_lt hKpos))
  have hE_ge : 400 ≤ E := by
    dsimp only [E, A_const]
    nlinarith only [hK4, hαK_ge1]
  have hR1 : 1 ≤ R := 𝔏               (by linarith only [hE_ge])
  have hγ₀_inv : 1 / γ₀ = 𝒜        (K * α₀ ^ (-K)) := by
    dsimp only [γ₀]
    rw [one_div, ← 𝔟           , neg_neg]
  have ht₀_eq' : t₀ = 𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10 := ht₀_eq
  have hS_eq' : S = 𝒸        (1 / η₀) + 1 := hS_eq
  have hdim_succ' : ∀ s, dimReq (s + 1) =
      𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) + 1 := hdim_succ
  have hS_le : (S : ℝ) ≤ 𝒜        E := by
    have h1 : (S : ℝ) ≤ 1 / η₀ + 2 := by
      rw [hS_eq']
      have hc : (𝒸        (1 / η₀) : ℝ) < 1 / η₀ + 1 := 𝓧                   (by positivity)
      have hcast : ((𝒸        (1 / η₀) + 1 : ℕ) : ℝ) = (𝒸        (1 / η₀) : ℝ) + 1 := by
        push_cast; rfl
      linarith only [hc, hcast]
    have h2 : 1 / η₀ = 64 * 𝒜        (2 * (K * α₀ ^ (-K))) := by
      dsimp only [η₀]
      have hsq : γ₀ ^ 2 = 𝒜        (-(2 * (K * α₀ ^ (-K)))) := by
        dsimp only [γ₀]
        rw [sq, ← 𝓏           ]
        congr 1; ring
      rw [hsq, one_div, inv_div, div_eq_mul_inv, ← 𝔟           , neg_neg]
    have h3 : 1 / η₀ + 2 ≤ 66 * 𝒜        (2 * (K * α₀ ^ (-K))) := by
      have hexp1 : (1 : ℝ) ≤ 𝒜        (2 * (K * α₀ ^ (-K))) :=
        𝔏               (by positivity)
      linarith only [h2, hexp1]
    have h66 : (66 : ℝ) ≤ 𝒜        5 := by
      have he1 : (5 / 2 : ℝ) ≤ 𝒜        1 := by
        have := 𝔭                         (by norm_num : (0 : ℝ) ≤ 1) 4
        simp [𝔶                    , 𝕡            ] at this
        linarith only [this]
      calc (66 : ℝ) ≤ (5 / 2 : ℝ) ^ 5 := by norm_num
      _ ≤ (𝒜        1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      _ = 𝒜        5 := by rw [← 𝓓               ]; norm_num
    have hcomb : 66 * 𝒜        (2 * (K * α₀ ^ (-K))) ≤ 𝒜        E := by
      calc
        66 * 𝒜        (2 * (K * α₀ ^ (-K)))
          ≤ 𝒜        5 * 𝒜        (2 * (K * α₀ ^ (-K))) :=
            mul_le_mul_of_nonneg_right h66 (le_of_lt (𝓋            _))
        _ = 𝒜        (5 + 2 * (K * α₀ ^ (-K))) := (𝓏            _ _).symm
        _ ≤ 𝒜        E := by
            rw [𝓑              ]
            dsimp only [E, A_const]
            nlinarith only [hK4, hαK_ge1]
    linarith only [h1, h3, hcomb]
  have ht0_le_R : (t₀ : ℝ) ≤ R := by
    have hα2 : 2 / α₀ ^ 2 ≤ 2 * α₀ ^ (-K) := by
      have h1' : α₀ ^ (-2 : ℝ) ≤ α₀ ^ (-K) :=
        𝓔                                hα₀_pos hα₀_le1 (by linarith only [hK4])
      have h2' : α₀ ^ (-2 : ℝ) = (α₀ ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          𝔱             (le_of_lt hα₀_pos), 𝔂                ]
      rw [div_eq_mul_inv, ← h2']
      linarith only [h1']
    have hα_exp : 2 * α₀ ^ (-K) ≤ 2 * 𝒜        (K * α₀ ^ (-K)) := by
      have hex := real_le_exp (K * α₀ ^ (-K))
      have h1' : α₀ ^ (-K) ≤ K * α₀ ^ (-K) := by nlinarith only [hK4, hαK_ge1]
      linarith only [hex, h1']
    have ht0_est : (t₀ : ℝ) ≤ 18 * 𝒜        (K * α₀ ^ (-K)) + 12 := by
      rw [ht₀_eq']
      have h1' : (𝒸        (16 / γ₀) : ℝ) < 16 / γ₀ + 1 := 𝓧                   (by positivity)
      have h2' : (𝒸        (2 / α₀ ^ 2) : ℝ) < 2 / α₀ ^ 2 + 1 := 𝓧                   (by positivity)
      have h16 : 16 / γ₀ = 16 * 𝒜        (K * α₀ ^ (-K)) := by
        rw [div_eq_mul_inv, ← one_div, hγ₀_inv]
      have hcast : ((𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10 : ℕ) : ℝ) =
          (𝒸        (16 / γ₀) : ℝ) + (𝒸        (2 / α₀ ^ 2) : ℝ) + 10 := by push_cast; rfl
      linarith only [h1', h2', h16, hcast, hα2, hα_exp]
    have h30 : (30 : ℝ) ≤ 𝒜        5 := by
      have he1 : (2 : ℝ) ≤ 𝒜        1 := by
        have := 𝓖                   (1 : ℝ); linarith only [this]
      calc (30 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (𝒜        1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      _ = 𝒜        5 := by rw [← 𝓓               ]; norm_num
    have hexp1 : (1 : ℝ) ≤ 𝒜        (K * α₀ ^ (-K)) := 𝔏               (by positivity)
    calc
      (t₀ : ℝ) ≤ 30 * 𝒜        (K * α₀ ^ (-K)) := by linarith only [ht0_est, hexp1]
      _ ≤ 𝒜        5 * 𝒜        (K * α₀ ^ (-K)) :=
        mul_le_mul_of_nonneg_right h30 (le_of_lt (𝓋            _))
      _ = 𝒜        (5 + K * α₀ ^ (-K)) := (𝓏            _ _).symm
      _ ≤ 𝒜        E := by
        rw [𝓑              ]
        dsimp only [E, A_const]; nlinarith only [hK4, hαK_ge1]
  have hD0_eq : D₀ = 2 * (3000 : ℝ) ^ 6 * 𝒜        (7 * (K * α₀ ^ (-K))) := by
    dsimp only [D₀]
    have h6 : (3000 / γ₀) ^ 6 = (3000 : ℝ) ^ 6 * (1 / γ₀) ^ 6 := by
      rw [div_eq_mul_inv, mul_pow, one_div]
    have h1 : 2 / γ₀ = 2 * (1 / γ₀) := by rw [div_eq_mul_inv, one_div]
    rw [h6, h1, hγ₀_inv, ← 𝓓               ]
    have hmul : 𝒜        (6 * (K * α₀ ^ (-K))) * 𝒜        (K * α₀ ^ (-K)) =
        𝒜        (7 * (K * α₀ ^ (-K))) := by
      rw [← 𝓏           ]; congr 1; ring
    calc
      (3000 : ℝ) ^ 6 * 𝒜        (↑6 * (K * α₀ ^ (-K))) * (2 * 𝒜        (K * α₀ ^ (-K)))
        = 2 * (3000 : ℝ) ^ 6 * (𝒜        (6 * (K * α₀ ^ (-K))) * 𝒜        (K * α₀ ^ (-K))) := by
          ring
      _ = 2 * (3000 : ℝ) ^ 6 * 𝒜        (7 * (K * α₀ ^ (-K))) := by rw [hmul]
  have hcoef_le_R : D₀ + 256 / γ₀ ^ 3 + 4 ≤ R := by
    have h256 : 256 / γ₀ ^ 3 ≤ 256 * 𝒜        (7 * (K * α₀ ^ (-K))) := by
      have h3 : 256 / γ₀ ^ 3 = 256 * 𝒜        (3 * (K * α₀ ^ (-K))) := by
        rw [div_eq_mul_inv, ← inv_pow, ← one_div, hγ₀_inv, ← 𝓓               ]
        push_cast; rfl
      rw [h3]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [𝓑              ]
      have hnn : 0 ≤ K * α₀ ^ (-K) := by positivity
      linarith only [hnn]
    have h4 : (4 : ℝ) ≤ 4 * 𝒜        (7 * (K * α₀ ^ (-K))) := by
      have h1' := 𝔏               (by positivity : 0 ≤ 7 * (K * α₀ ^ (-K)))
      linarith only [h1']
    have hC_num : 2 * (3000 : ℝ) ^ 6 + 260 ≤ 𝒜        80 := by
      have he2 : (2 : ℝ) ≤ 𝒜        1 := by
        have := 𝓖                   (1 : ℝ); linarith only [this]
      calc
        2 * (3000 : ℝ) ^ 6 + 260 ≤ (2 : ℝ) ^ 80 := by norm_num
        _ ≤ (𝒜        1) ^ 80 := pow_le_pow_left₀ (by norm_num) he2 80
        _ = 𝒜        80 := by rw [← 𝓓               ]; norm_num
    calc
      D₀ + 256 / γ₀ ^ 3 + 4
        ≤ (2 * (3000 : ℝ) ^ 6 + 260) * 𝒜        (7 * (K * α₀ ^ (-K))) := by
          rw [hD0_eq]; linarith only [h256, h4]
      _ ≤ 𝒜        80 * 𝒜        (7 * (K * α₀ ^ (-K))) :=
          mul_le_mul_of_nonneg_right hC_num (le_of_lt (𝓋            _))
      _ = 𝒜        (80 + 7 * (K * α₀ ^ (-K))) := (𝓏            _ _).symm
      _ ≤ 𝒜        E := by
          rw [𝓑              ]
          dsimp only [E, A_const]; nlinarith only [hK4, hαK_ge1]
  have hstep_R : ∀ s : ℕ, 0 ≤ (dimReq s : ℝ) ∧ (dimReq (s + 1) : ℝ) ≤ R * (dimReq s : ℝ) ^ 6 := by
    intro s
    refine ⟨𝓬               _, ?_⟩
    have hprev1 : (1 : ℝ) ≤ (dimReq s : ℝ) := by
      have ht1 : 1 ≤ t₀ := by rw [ht₀_eq']; omega
      exact_mod_cast le_trans ht1 (hdim_mono s)
    have hnext_le : (dimReq (s + 1) : ℝ) ≤ D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 4 := by
      rw [hdim_succ' s]
      have hc : (𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) : ℝ) <
          D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2 + 1 :=
        𝓧                   (by positivity)
      have hcast : ((𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) + 1 : ℕ) : ℝ) =
          (𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) : ℝ) + 1 := by
        push_cast; rfl
      linarith only [hc, hcast]
    have hpow6_ge1 : (1 : ℝ) ≤ (dimReq s : ℝ) ^ 6 := one_le_pow₀ hprev1
    have h256_nn : 0 ≤ 256 / γ₀ ^ 3 + 4 := by positivity
    calc
      (dimReq (s + 1) : ℝ) ≤ D₀ * (dimReq s : ℝ) ^ 6 + (256 / γ₀ ^ 3 + 4) * (dimReq s : ℝ) ^ 6 := by
        nlinarith only [hnext_le, hpow6_ge1, h256_nn]
      _ = (D₀ + 256 / γ₀ ^ 3 + 4) * (dimReq s : ℝ) ^ 6 := by ring
      _ ≤ R * (dimReq s : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hcoef_le_R (by positivity)
  have hdimS : (dimReq S : ℝ) ≤ R ^ (7 ^ S) :=
    iterated_pow6_le hR1 (fun s => (dimReq s : ℝ)) (by rw [hdim0]; exact ht0_le_R) hstep_R S
  have hR7S : R ^ (7 ^ S) ≤ 𝒜        (𝒜        (𝒜        (4 * E))) := by
    have h7S : ((7 ^ S : ℕ) : ℝ) ≤ 𝒜        (2 * 𝒜        E) := by
      have h7_le : (7 : ℝ) ≤ 𝒜        2 := by
        have he1 : (8 / 3 : ℝ) ≤ 𝒜        1 := by
          have := 𝔭                         (by norm_num : (0 : ℝ) ≤ 1) 4
          simp [𝔶                    , 𝕡            ] at this
          linarith only [this]
        calc (7 : ℝ) ≤ (8 / 3 : ℝ) ^ 2 := by norm_num
        _ ≤ (𝒜        1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        _ = 𝒜        2 := by rw [← 𝓓               ]; norm_num
      calc
        ((7 ^ S : ℕ) : ℝ) = (7 : ℝ) ^ S := by push_cast; rfl
        _ ≤ (𝒜        2) ^ S := pow_le_pow_left₀ (by norm_num) h7_le S
        _ = 𝒜        ((S : ℝ) * 2) := by rw [← 𝓓               ]
        _ ≤ 𝒜        (2 * 𝒜        E) := by
          rw [𝓑              ]; linarith only [hS_le]
    have hE_mul : E * ((7 ^ S : ℕ) : ℝ) ≤ 𝒜        (𝒜        (4 * E)) := by
      have hE_le : E ≤ 𝒜        E := real_le_exp E
      have hprod : E * ((7 ^ S : ℕ) : ℝ) ≤ 𝒜        (E + 2 * 𝒜        E) := by
        calc
          E * ((7 ^ S : ℕ) : ℝ) ≤ 𝒜        E * 𝒜        (2 * 𝒜        E) :=
            mul_le_mul hE_le h7S (by positivity) (le_of_lt (𝓋            _))
          _ = 𝒜        (E + 2 * 𝒜        E) := (𝓏            _ _).symm
      refine le_trans hprod ?_
      rw [𝓑              ]
      have h3 : E + 2 * 𝒜        E ≤ 3 * 𝒜        E := by linarith only [hE_le]
      have h3_le : (3 : ℝ) ≤ 𝒜        (3 * E) := by
        have h1' := 𝓖                   (3 * E); linarith only [h1', hE_ge]
      calc
        E + 2 * 𝒜        E ≤ 3 * 𝒜        E := h3
        _ ≤ 𝒜        (3 * E) * 𝒜        E :=
          mul_le_mul_of_nonneg_right h3_le (le_of_lt (𝓋            _))
        _ = 𝒜        (4 * E) := by rw [← 𝓏           ]; congr 1; ring
    dsimp only [R]
    rw [← 𝓓               , mul_comm, 𝓑              ]
    exact hE_mul
  have h4E_eq : 4 * E = L := by
    dsimp only [E, A_const]
    have : 4 * (100 * K * α₀ ^ (-K)) = 4 * (100 * K) * α₀ ^ (-K) := by ring
    rw [this, hα₀_powK]
  have hexp3_eq : 𝒜        (𝒜        (𝒜        (4 * E))) = n := by
    rw [h4E_eq, hL_eq]
    rw [𝓼            (lt_trans (𝓋            _) hlog2),
      𝓼            (lt_trans (𝓋            _) hlog1),
      𝓼            (lt_trans (𝓋            _) hn_big)]
  linarith only [hdimS, hR7S, hexp3_eq]

/- Full BKLM Theorem 3 deduction from the two hypotheses via iterated density increment and
triple-logarithmic threshold inversion. -/
theorem main : (
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ δ : ℝ, 𝒜        (-(C₁ * ε ^ (-C₁))) ≤ δ ∧ δ ≤ 1 / 2 ∧
      ∀ (n : ℕ) (f g h : 𝔽₃ n → ℝ),
        (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
        ε ≤ |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
            f x * g (x + fun i => if b i then 1 else 0) *
              h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| →
        δ ≤ ∑ J : Finset (Fin n),
          δ ^ J.card * (1 - δ) ^ (n - J.card) *
            (({z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ,
                (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
                δ ≤ ‖(∑ w : 𝔽₃ n,
                  ((f (fun i => if i ∈ J then w i else z i) : ℂ) *
                    ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖}.ncard : ℝ) / (3 : ℝ) ^ n)) → (
  ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ (m : ℕ) (f : 𝔽₃ m → ℝ) (P : Fin m → ZMod 3 → ℂ) (δ : ℝ),
    0 < δ → δ ≤ 1 / 2 →
    (∀ x, |f x| ≤ 1) →
    (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) →
    δ ≤ ‖(∑ x : 𝔽₃ m, (f x : ℂ) * ∏ i : Fin m, P i (x i)) / (3 : ℂ) ^ m‖ →
    ∃ Q : Fin m → ZMod 3 → ℂ,
      (∀ i a, ‖Q i a‖ ≤ 1) ∧
      δ ^ C₂ ≤ ‖(∑ x : 𝔽₃ m, (f x : ℂ) * ∏ i : Fin m, Q i (x i)) / (3 : ℂ) ^ m‖) → type_of% @Green17.green_17.variants.bklm := by
  intro hH1 hH2
  obtain ⟨K, hK4, hstep_all⟩ := single_step_density_increment hH1 hH2
  let A_const : ℝ := 100 * K
  let c : ℝ := 1 / K
  let C : ℝ := (4 * A_const) ^ c
  have hKpos : 0 < K := by linarith only [hK4]
  have hc0 : 0 < c := by positivity
  have hApos : 0 < A_const := by positivity
  have hC0 : 0 < C := 𝓚                    (by positivity) c
  refine ⟨c, C, hc0, hC0, ?_⟩
  let N₀ : ℕ := 𝒸        (𝒜        (𝒜        (𝒜        (4 * A_const)))) + 100
  rw [Filter.eventually_atTop]
  refine ⟨N₀, ?_⟩
  intro n hn A hA_card
  have hn_big : 𝒜        (𝒜        (𝒜        (4 * A_const))) < (n : ℝ) := by
    have h1 : 𝒜        (𝒜        (𝒜        (4 * A_const))) ≤ (𝒸        (𝒜        (𝒜        (𝒜        (4 * A_const)))) : ℝ) :=
      𝓻           _
    have h2 : (𝒸        (𝒜        (𝒜        (𝒜        (4 * A_const)))) : ℝ) < (n : ℝ) := by
      have : 𝒸        (𝒜        (𝒜        (𝒜        (4 * A_const)))) < n := by omega
      exact_mod_cast this
    linarith only [h1, h2]
  have hlog1 : 𝒜        (𝒜        (4 * A_const)) < 𝒵        (n : ℝ) := by
    rw [𝔍                      (lt_trans (𝓋            _) hn_big)]
    exact hn_big
  have hlog2 : 𝒜        (4 * A_const) < 𝒵        (𝒵        (n : ℝ)) := by
    rw [𝔍                      (lt_trans (𝓋            _) hlog1)]
    exact hlog1
  have hlog3 : 4 * A_const < 𝒵        (𝒵        (𝒵        (n : ℝ))) := by
    rw [𝔍                      (lt_trans (𝓋            _) hlog2)]
    exact hlog2
  let L : ℝ := 𝒵        (𝒵        (𝒵        (n : ℝ)))
  have hL_pos : 0 < L := lt_trans (by positivity) hlog3
  let α₀ : ℝ := C / L ^ c
  have hα₀_pos : 0 < α₀ := by
    have : 0 < L ^ c := 𝓚                    hL_pos c
    positivity
  have hα₀_le1 : α₀ ≤ 1 := by
    dsimp only [α₀, C]
    have h1 : (4 * A_const) ^ c ≤ L ^ c :=
      𝕚                 (by positivity) (le_of_lt hlog3) (le_of_lt hc0)
    exact (div_le_one (𝓚                    hL_pos c)).mpr h1
  have hα₀_powK : 4 * A_const * α₀ ^ (-K) = L := by
    dsimp only [α₀, C]
    rw [div_eq_mul_inv, 𝔲             (by positivity) (by positivity),
      𝕞             (le_of_lt (𝓚                    hL_pos c)),
      ← 𝔗             (by positivity), ← 𝔗             (le_of_lt hL_pos)]
    have hcK : c * (-K) = -1 := by dsimp only [c]; field_simp
    rw [hcK, 𝔡                , 𝔡                , inv_inv]
    have h4ne : 4 * A_const ≠ 0 := by positivity
    field_simp
  let γ₀ : ℝ := 𝒜        (-(K * α₀ ^ (-K)))
  let η₀ : ℝ := γ₀ ^ 2 / 64
  let D₀ : ℝ := (3000 / γ₀) ^ 6 * (2 / γ₀)
  have hγ₀_pos : 0 < γ₀ := 𝓋            _
  have hγ₀_le1 : γ₀ ≤ 1 := by
    dsimp only [γ₀]
    rw [𝕐                  ]
    have hnn : 0 ≤ K * α₀ ^ (-K) := by positivity
    linarith only [hnn]
  have hη₀_pos : 0 < η₀ := by positivity
  let t₀ : ℕ := 𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10
  let nextDim : ℕ → ℕ := fun t => 𝒸        (D₀ * (t : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) + 1
  have hdim_ex : ∃ dimReq : ℕ → ℕ, dimReq 0 = t₀ ∧ ∀ s, dimReq (s + 1) = nextDim (dimReq s) :=
    ⟨Nat.rec t₀ (fun _ prev => nextDim prev), rfl, fun _ => rfl⟩
  obtain ⟨dimReq, hdim0, hdim_succ⟩ := hdim_ex
  have hdim_mono : ∀ s : ℕ, t₀ ≤ dimReq s := by
    intro s
    induction s with
    | zero => rw [hdim0]
    | succ s ih =>
      have hD0_ge1 : (1 : ℝ) ≤ D₀ := by
        dsimp only [D₀]
        have h1 : (1 : ℝ) ≤ 3000 / γ₀ := by rw [le_div_iff₀ hγ₀_pos]; linarith only [hγ₀_le1]
        have h2 : (1 : ℝ) ≤ 2 / γ₀ := by rw [le_div_iff₀ hγ₀_pos]; linarith only [hγ₀_le1]
        have h3 : (1 : ℝ) ≤ (3000 / γ₀) ^ 6 := one_le_pow₀ h1
        nlinarith only [h2, h3]
      have hprev1 : (1 : ℝ) ≤ (dimReq s : ℝ) := by
        have ht1 : 1 ≤ t₀ := by dsimp only [t₀]; omega
        have : 1 ≤ dimReq s := le_trans ht1 ih
        exact_mod_cast this
      have hge : (dimReq s : ℝ) ≤ (nextDim (dimReq s) : ℝ) := by
        have hp6 : (dimReq s : ℝ) ≤ (dimReq s : ℝ) ^ 6 := by
          calc (dimReq s : ℝ) = (dimReq s : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (dimReq s : ℝ) ^ 6 := pow_le_pow_right₀ hprev1 (by norm_num)
        have h1 : (dimReq s : ℝ) ≤ D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2 := by
          have h256 : 0 ≤ 256 / γ₀ ^ 3 := by positivity
          nlinarith only [hD0_ge1, hp6, hprev1, h256]
        have h2 : D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2 ≤ (nextDim (dimReq s) : ℝ) := by
          dsimp only [nextDim]
          have hc := 𝓻           (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2)
          have hcast : (𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) : ℝ) ≤
              ((𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) + 1 : ℕ) : ℝ) := by
            exact_mod_cast 𝕎           _
          linarith only [hc, hcast]
        linarith only [h1, h2]
      have hnat : dimReq s ≤ nextDim (dimReq s) := by exact_mod_cast hge
      rw [hdim_succ s]
      exact le_trans ih hnat
  let S : ℕ := 𝒸        (1 / η₀) + 1
  have hR_bound : (dimReq S : ℝ) ≤ (n : ℝ) :=
    triple_log_dim_bound hK4 hα₀_pos hα₀_le1 hα₀_powK hn_big hlog1 hlog2 rfl rfl rfl
      hdim0 hdim_succ hdim_mono
  have hn_ge_dimS : dimReq S ≤ n := by exact_mod_cast hR_bound
  have hiter : ∀ (s : ℕ) (m : ℕ) (B : Finset (𝔽₃ m)),
      dimReq s ≤ m → α₀ ≤ (B.card : ℝ) / (3 : ℝ) ^ m → ¬ Green17.HasRestrictedAP B →
      ∃ (d : ℕ) (B' : Finset (𝔽₃ d)),
        t₀ ≤ d ∧ ¬ Green17.HasRestrictedAP B' ∧
        (B.card : ℝ) / (3 : ℝ) ^ m + (s : ℝ) * η₀ ≤ (B'.card : ℝ) / (3 : ℝ) ^ d := by
    intro s
    induction s with
    | zero =>
      intro m B hm _ hnoB
      rw [hdim0] at hm
      exact ⟨m, B, hm, hnoB, by simp⟩
    | succ s ih =>
      intro m B hm hdensB hnoB
      have ht_lo : 16 / γ₀ ≤ (dimReq s : ℝ) := by
        have h1' : 16 / γ₀ ≤ (t₀ : ℝ) := by
          dsimp only [t₀]
          have hc := 𝓻           (16 / γ₀)
          have hcast : (𝒸        (16 / γ₀) : ℝ) ≤
              ((𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 𝒸        (16 / γ₀) ≤ 𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10)
          linarith only [hc, hcast]
        have h2' : (t₀ : ℝ) ≤ (dimReq s : ℝ) := 𝔅.mpr           (hdim_mono s)
        linarith only [h1', h2']
      have h2m : 2 / α₀ ^ 2 ≤ (2 : ℝ) ^ m := by
        have hm_t0 : t₀ ≤ m := le_trans (hdim_mono (s + 1)) hm
        have h1' : 2 / α₀ ^ 2 ≤ (t₀ : ℝ) := by
          dsimp only [t₀]
          have hc := 𝓻           (2 / α₀ ^ 2)
          have hcast : (𝒸        (2 / α₀ ^ 2) : ℝ) ≤
              ((𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 𝒸        (2 / α₀ ^ 2) ≤ 𝒸        (16 / γ₀) + 𝒸        (2 / α₀ ^ 2) + 10)
          linarith only [hc, hcast]
        have h2' : (t₀ : ℝ) ≤ (m : ℝ) := 𝔅.mpr           hm_t0
        have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by
          have hnat : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast hnat
        linarith only [h1', h2', hm_le_2m]
      have hm_next : D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2 ≤ (m : ℝ) := by
        have h1' : D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2 ≤ (dimReq (s + 1) : ℝ) := by
          rw [hdim_succ s]
          dsimp only [nextDim]
          have hc := 𝓻           (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2)
          have hcast : (𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) : ℝ) ≤
              ((𝒸        (D₀ * (dimReq s : ℝ) ^ 6 + 256 / γ₀ ^ 3 + 2) + 1 : ℕ) : ℝ) := by
            exact_mod_cast 𝕎           _
          linarith only [hc, hcast]
        have h2' : (dimReq (s + 1) : ℝ) ≤ (m : ℝ) := 𝔅.mpr           hm
        linarith only [h1', h2']
      obtain ⟨d₁, B₁, hd₁, hnoB₁, hdensB₁⟩ :=
        hstep_all α₀ hα₀_pos hα₀_le1 (dimReq s) m B ht_lo h2m hm_next hdensB hnoB
      have hdensB₁' : (B.card : ℝ) / (3 : ℝ) ^ m + η₀ ≤ (B₁.card : ℝ) / (3 : ℝ) ^ d₁ := hdensB₁
      have hdensB₁_α₀ : α₀ ≤ (B₁.card : ℝ) / (3 : ℝ) ^ d₁ := by linarith only [hdensB, hdensB₁', hη₀_pos]
      obtain ⟨d₂, B₂, hd₂, hnoB₂, hdensB₂⟩ := ih d₁ B₁ hd₁ hdensB₁_α₀ hnoB₁
      refine ⟨d₂, B₂, hd₂, hnoB₂, ?_⟩
      rw [𝔤           , 𝔎           ]
      linarith only [hdensB₁', hdensB₂]
  by_contra hnoA
  have hA_dens : α₀ ≤ (A.card : ℝ) / (3 : ℝ) ^ n := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ h3pos]
    exact hA_card
  obtain ⟨d, B, _, _, hB_dens⟩ := hiter S n A hn_ge_dimS hA_dens hnoA
  have hB_le1 : (B.card : ℝ) / (3 : ℝ) ^ d ≤ 1 := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have hc : B.card ≤ 3 ^ d := by
      calc B.card ≤ 𝒽            (𝔽₃ d) := 𝓇                   B
      _ = 3 ^ d := card_F3 d
    exact (div_le_one h3pos).mpr (by exact_mod_cast hc)
  have hS_η : 1 < (S : ℝ) * η₀ := by
    dsimp only [S]
    have hc : 1 / η₀ ≤ (𝒸        (1 / η₀) : ℝ) := 𝓻           (1 / η₀)
    have hcast : ((𝒸        (1 / η₀) + 1 : ℕ) : ℝ) = (𝒸        (1 / η₀) : ℝ) + 1 := by
      push_cast; rfl
    have hmul : 1 = (1 / η₀) * η₀ := by field_simp
    have hgt : 1 / η₀ < ((𝒸        (1 / η₀) + 1 : ℕ) : ℝ) := by linarith only [hc, hcast]
    have hprod := mul_lt_mul_of_pos_right hgt hη₀_pos
    linarith only [hmul, hprod]
  linarith only [hA_dens, hα₀_pos, hB_dens, hB_le1, hS_η]

end Green17BklmR1

namespace Green17H2

open MeasureTheory Filter Finset
open scoped Topology BigOperators

/- ### Part 1: Gaussian integral and tail bounds -/

private lemma integral_gauss_half :
    ∫ t : ℝ, 𝒜        (-(t ^ 2 / 2)) = 𝒰         (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have hfun : (fun x : ℝ => 𝒜        (-(1 / 2 : ℝ) * x ^ 2)) =
      (fun x : ℝ => 𝒜        (-(x ^ 2 / 2))) := by
    ext x; congr 1; ring
  rw [hfun] at h
  rw [h]
  congr 1
  field_simp

private lemma integrable_gauss_half :
    Integrable (fun t : ℝ => 𝒜        (-(t ^ 2 / 2))) := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  convert h using 1
  ext t; congr 1; ring

private lemma gaussian_fourier_half (w : ℝ) :
    ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
        𝒱           ((w : ℂ) * (t : ℂ) * Complex.I) =
      ((𝒰         (2 * Real.pi) * 𝒜        (-(w ^ 2 / 2)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hmain := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-w)
  have hstep : ∀ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
        𝒱           ((w : ℂ) * (t : ℂ) * Complex.I) =
      ((𝒜        (-(w ^ 2 / 2)) : ℝ) : ℂ) *
        𝒱           (-(1 / 2 : ℂ) * ((t : ℂ) + ((-w : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro t
    rw [𝕄                 , 𝕄                 , ← 𝔉              , ← 𝔉              ]
    congr 1
    push_cast
    ring_nf
    simp [𝕹           ]
  simp_rw [hstep]
  rw [integral_const_mul, hmain]
  have hpi : (Real.pi / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ((𝒰         (2 * Real.pi) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, 𝖝                ]
    rw [𝕮                   (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 1
    norm_num
  rw [hpi]
  push_cast
  ring

private lemma gaussian_tail_Ioi {A : ℝ} (hA : 1 ≤ A) :
    ∫ s in Set.Ioi A, 𝒜        (-(s ^ 2 / 2)) ≤ 𝒜        (-(A ^ 2 / 2)) := by
  have hderiv : ∀ x ∈ Set.Ioi A,
      HasDerivAt (fun s : ℝ => -𝒜        (-(s ^ 2 / 2))) (x * 𝒜        (-(x ^ 2 / 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-x) x := by
      have h0 := ((hasDerivAt_pow 2 x).div_const 2).neg
      have hval : -((2 : ℕ) * x ^ (2 - 1) / 2) = -x := by norm_num
      exact hval ▸ h0
    have h2 : HasDerivAt (fun s : ℝ => -𝒜        (-(s ^ 2 / 2)))
        (-(𝒜        (-(x ^ 2 / 2)) * (-x))) x := h1.exp.neg
    have hval2 : -(𝒜        (-(x ^ 2 / 2)) * (-x)) = x * 𝒜        (-(x ^ 2 / 2)) := by ring
    exact hval2 ▸ h2
  have htend : Tendsto (fun s : ℝ => -𝒜        (-(s ^ 2 / 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ => s ^ 2 / 2) atTop atTop := by
      have h1 : Tendsto (fun s : ℝ => s * s) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ tendsto_id
      have h2 : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := by
        simpa [sq] using h1
      exact h2.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hexp : Tendsto (fun s : ℝ => 𝒜        (-(s ^ 2 / 2))) atTop (𝓝 0) :=
      𝖚.comp                      (tendsto_neg_atTop_atBot.comp hsq)
    simpa using hexp.neg
  have hcont : ContinuousOn (fun s : ℝ => -𝒜        (-(s ^ 2 / 2))) (Set.Ici A) := by
    fun_prop
  have hint_x : IntegrableOn (fun s : ℝ => s * 𝒜        (-(s ^ 2 / 2))) (Set.Ioi A) volume := by
    have hdom : Integrable (fun s : ℝ => 𝒜        (-(s ^ 2 / 4))) := by
      have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      convert h using 1; ext s; congr 1; ring
    refine (hdom.integrableOn.const_mul 4).mono' ?_ ?_
    · exact (continuous_id.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := le_trans (by linarith) (le_of_lt hs)
      rw [𝓢               , abs_of_nonneg (mul_nonneg hs0 (𝓅               _))]
      have hsub : -(s ^ 2 / 2) = -(s ^ 2 / 4) + -(s ^ 2 / 4) := by ring
      rw [hsub, 𝓏           ]
      have hle : s * 𝒜        (-(s ^ 2 / 4)) ≤ 4 := by
        have h1 : s ^ 2 / 4 + 1 ≤ 𝒜        (s ^ 2 / 4) := by
          linarith [𝓖                   (s ^ 2 / 4)]
        have h2 : s ≤ s ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (s - 2)]
        have h3 : s ≤ 4 * 𝒜        (s ^ 2 / 4) := by
          have : 0 ≤ 𝒜        (s ^ 2 / 4) := 𝓅               _
          linarith
        calc s * 𝒜        (-(s ^ 2 / 4))
            ≤ (4 * 𝒜        (s ^ 2 / 4)) * 𝒜        (-(s ^ 2 / 4)) := by
              gcongr
          _ = 4 := by rw [mul_assoc, ← 𝓏           ]; simp
      calc s * (𝒜        (-(s ^ 2 / 4)) * 𝒜        (-(s ^ 2 / 4)))
          = (s * 𝒜        (-(s ^ 2 / 4))) * 𝒜        (-(s ^ 2 / 4)) := by ring
        _ ≤ 4 * 𝒜        (-(s ^ 2 / 4)) := by gcongr
  have heval : ∫ s in Set.Ioi A, s * 𝒜        (-(s ^ 2 / 2)) = 𝒜        (-(A ^ 2 / 2)) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (hcont.continuousWithinAt (Set.mem_Ici.mpr le_rfl))
      hderiv hint_x htend
    linarith
  rw [← heval]
  refine setIntegral_mono_on integrable_gauss_half.integrableOn hint_x measurableSet_Ioi ?_
  intro s hs
  have hs1 : 1 ≤ s := le_trans hA (le_of_lt hs)
  calc 𝒜        (-(s ^ 2 / 2)) = 1 * 𝒜        (-(s ^ 2 / 2)) := (one_mul _).symm
    _ ≤ s * 𝒜        (-(s ^ 2 / 2)) := mul_le_mul_of_nonneg_right hs1 (𝓅               _)

private lemma gaussian_tail_Iic {A : ℝ} (hA : 1 ≤ A) :
    ∫ s in Set.Iic (-A), 𝒜        (-(s ^ 2 / 2)) ≤ 𝒜        (-(A ^ 2 / 2)) := by
  have heq : ∫ s in Set.Iic (-A), 𝒜        (-(s ^ 2 / 2)) =
      ∫ s in Set.Ioi A, 𝒜        (-(s ^ 2 / 2)) := by
    have h := integral_comp_neg_Iic (f := fun s : ℝ => 𝒜        (-(s ^ 2 / 2))) (-A)
    simpa using h
  rw [heq]
  exact gaussian_tail_Ioi hA

/- ### Part 2: Smooth approximation `Φ` of `r ↦ r` -/

private noncomputable def phi (D u : ℝ) : ℝ :=
  (𝒜        (-(1 / 2 : ℝ)) / 𝒰         (2 * Real.pi)) *
    ∫ L in (-D)..D, 𝒜        L * 𝒜        (-((u - L) ^ 2 / 2))

private lemma phi_eq_shift (D u : ℝ) :
    phi D u = 𝒜        u *
      ((∫ w in (-D - u - 1)..(D - u - 1), 𝒜        (-(w ^ 2 / 2))) / 𝒰         (2 * Real.pi)) := by
  unfold phi
  have h1 : ∀ L : ℝ, 𝒜        (-(1 / 2 : ℝ)) * (𝒜        L * 𝒜        (-((u - L) ^ 2 / 2))) =
      𝒜        u * 𝒜        (-(((L - u - 1) ^ 2) / 2)) := by
    intro L
    rw [← 𝓏           , ← 𝓏           , ← 𝓏           ]
    congr 1; ring
  have h2 : (𝒜        (-(1 / 2 : ℝ)) / 𝒰         (2 * Real.pi)) *
      ∫ L in (-D)..D, 𝒜        L * 𝒜        (-((u - L) ^ 2 / 2)) =
      (∫ L in (-D)..D, 𝒜        (-(1 / 2 : ℝ)) * (𝒜        L * 𝒜        (-((u - L) ^ 2 / 2)))) /
        𝒰         (2 * Real.pi) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [h2]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  congr 2
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun w : ℝ => 𝒜        (-(w ^ 2 / 2))) (u + 1) (a := -D) (b := D)
  have hfun : (fun L : ℝ => 𝒜        (-((L - (u + 1)) ^ 2 / 2))) =
      (fun L : ℝ => 𝒜        (-((L - u - 1) ^ 2 / 2))) := by
    ext L; congr 3; ring
  rw [hfun] at hsub
  rw [hsub]
  congr 1 <;> ring

private lemma phi_bounds {D : ℝ} (hD : 0 ≤ D) (u : ℝ) :
    0 ≤ phi D u ∧ phi D u ≤ 𝒜        u := by
  rw [phi_eq_shift]
  have hle : -D - u - 1 ≤ D - u - 1 := by linarith
  have hsqrt : 0 < 𝒰         (2 * Real.pi) := 𝔰.mpr             (by positivity)
  have hnonneg : 0 ≤ ∫ w in (-D - u - 1)..(D - u - 1), 𝒜        (-(w ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg hle (fun _ _ => 𝓅               _)
  have hle_full : ∫ w in (-D - u - 1)..(D - u - 1), 𝒜        (-(w ^ 2 / 2)) ≤
      𝒰         (2 * Real.pi) := by
    rw [intervalIntegral.integral_of_le hle, ← integral_gauss_half]
    exact setIntegral_le_integral integrable_gauss_half (ae_of_all _ fun _ => 𝓅               _)
  constructor
  · exact mul_nonneg (𝓅               _) (div_nonneg hnonneg hsqrt.le)
  · calc 𝒜        u * ((∫ w in (-D - u - 1)..(D - u - 1), 𝒜        (-(w ^ 2 / 2))) /
            𝒰         (2 * Real.pi))
        ≤ 𝒜        u * (𝒰         (2 * Real.pi) / 𝒰         (2 * Real.pi)) := by gcongr
      _ = 𝒜        u := by rw [div_self hsqrt.ne', mul_one]

private lemma phi_approx_mid {D u : ℝ} (hD : 9 ≤ D) (hu : |u| ≤ D / 2) :
    𝒜        u - phi D u ≤ 𝒜        (-(D / 2)) * 𝒜        u := by
  rw [phi_eq_shift]
  set a := -D - u - 1
  set b := D - u - 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hA : 1 ≤ D / 2 - 1 := by linarith
  have ha_le : a ≤ -(D / 2 - 1) := by
    have := (abs_le.mp hu).1
    dsimp [a]; linarith
  have hb_ge : D / 2 - 1 ≤ b := by
    have := (abs_le.mp hu).2
    dsimp [b]; linarith
  have hsqrt_pos : 0 < 𝒰         (2 * Real.pi) := 𝔰.mpr             (by positivity)
  have hsqrt_ge2 : 2 ≤ 𝒰         (2 * Real.pi) := by
    have h := 𝕙                 (show (2 : ℝ) ^ 2 ≤ 2 * Real.pi by linarith [𝕝               ])
    rwa [𝖛            (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hsplit : ∫ w : ℝ, 𝒜        (-(w ^ 2 / 2)) =
      (∫ w in Set.Iic a, 𝒜        (-(w ^ 2 / 2))) +
      (∫ w in Set.Ioc a b, 𝒜        (-(w ^ 2 / 2))) +
      (∫ w in Set.Ioi b, 𝒜        (-(w ^ 2 / 2))) := by
    have h1 := MeasureTheory.integral_add_compl (s := Set.Iic a) measurableSet_Iic integrable_gauss_half
    have hIoi : (Set.Iic a)ᶜ = Set.Ioi a := Set.compl_Iic
    rw [hIoi] at h1
    have h2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [h2, setIntegral_union hdisj measurableSet_Ioi
      integrable_gauss_half.integrableOn integrable_gauss_half.integrableOn] at h1
    linarith
  have hdiff : 𝒰         (2 * Real.pi) - ∫ w in a..b, 𝒜        (-(w ^ 2 / 2)) =
      (∫ w in Set.Iic a, 𝒜        (-(w ^ 2 / 2))) +
      (∫ w in Set.Ioi b, 𝒜        (-(w ^ 2 / 2))) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_gauss_half]
    linarith
  have hleft : ∫ w in Set.Iic a, 𝒜        (-(w ^ 2 / 2)) ≤ 𝒜        (-((D / 2 - 1) ^ 2 / 2)) := by
    calc ∫ w in Set.Iic a, 𝒜        (-(w ^ 2 / 2))
        ≤ ∫ w in Set.Iic (-(D / 2 - 1)), 𝒜        (-(w ^ 2 / 2)) :=
          setIntegral_mono_set integrable_gauss_half.integrableOn
            (ae_of_all _ fun _ => 𝓅               _)
            (Eventually.of_forall (Set.Iic_subset_Iic.mpr ha_le))
      _ ≤ 𝒜        (-((D / 2 - 1) ^ 2 / 2)) := gaussian_tail_Iic hA
  have hright : ∫ w in Set.Ioi b, 𝒜        (-(w ^ 2 / 2)) ≤ 𝒜        (-((D / 2 - 1) ^ 2 / 2)) := by
    calc ∫ w in Set.Ioi b, 𝒜        (-(w ^ 2 / 2))
        ≤ ∫ w in Set.Ioi (D / 2 - 1), 𝒜        (-(w ^ 2 / 2)) :=
          setIntegral_mono_set integrable_gauss_half.integrableOn
            (ae_of_all _ fun _ => 𝓅               _)
            (Eventually.of_forall (Set.Ioi_subset_Ioi hb_ge))
      _ ≤ 𝒜        (-((D / 2 - 1) ^ 2 / 2)) := gaussian_tail_Ioi hA
  have hexp_le : 𝒜        (-((D / 2 - 1) ^ 2 / 2)) ≤ 𝒜        (-(D / 2)) := by
    apply 𝓑.mpr              
    nlinarith
  have hfrac : (𝒰         (2 * Real.pi) - ∫ w in a..b, 𝒜        (-(w ^ 2 / 2))) /
      𝒰         (2 * Real.pi) ≤ 𝒜        (-(D / 2)) := by
    rw [hdiff]
    calc ((∫ w in Set.Iic a, 𝒜        (-(w ^ 2 / 2))) +
            (∫ w in Set.Ioi b, 𝒜        (-(w ^ 2 / 2)))) / 𝒰         (2 * Real.pi)
        ≤ (2 * 𝒜        (-(D / 2))) / 𝒰         (2 * Real.pi) := by
          gcongr; linarith
      _ ≤ (2 * 𝒜        (-(D / 2))) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt_ge2
      _ = 𝒜        (-(D / 2)) := by ring
  have hrew : 𝒜        u - 𝒜        u * ((∫ w in a..b, 𝒜        (-(w ^ 2 / 2))) /
      𝒰         (2 * Real.pi)) =
      ((𝒰         (2 * Real.pi) - ∫ w in a..b, 𝒜        (-(w ^ 2 / 2))) /
        𝒰         (2 * Real.pi)) * 𝒜        u := by
    field_simp [hsqrt_pos.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hfrac (𝓅               _)

private lemma phi_approx_all {D r : ℝ} (hD : 9 ≤ D) (hr : 0 < r) :
    |r - phi D (𝒵        r)| ≤ 𝒜        (-(D / 2)) * (1 + r ^ 2) := by
  have hb := phi_bounds (D := D) (by linarith) (𝒵        r)
  rw [𝓼            hr] at hb
  rw [abs_of_nonneg (sub_nonneg.mpr hb.2)]
  by_cases hlow : r ≤ 𝒜        (-(D / 2))
  · calc r - phi D (𝒵        r) ≤ r := by linarith [hb.1]
      _ ≤ 𝒜        (-(D / 2)) := hlow
      _ ≤ 𝒜        (-(D / 2)) * (1 + r ^ 2) := by nlinarith [𝓅               (-(D / 2)), sq_nonneg r]
  · push Not at hlow
    by_cases hhigh : 𝒜        (D / 2) ≤ r
    · have h1 : r ≤ 𝒜        (-(D / 2)) * r ^ 2 := by
        have hmul : 𝒜        (-(D / 2)) * 𝒜        (D / 2) = 1 := by rw [← 𝓏           ]; simp
        calc r = (𝒜        (-(D / 2)) * 𝒜        (D / 2)) * r := by rw [hmul, one_mul]
          _ = 𝒜        (-(D / 2)) * (𝒜        (D / 2) * r) := by ring
          _ ≤ 𝒜        (-(D / 2)) * (r * r) := by gcongr
          _ = 𝒜        (-(D / 2)) * r ^ 2 := by ring
      calc r - phi D (𝒵        r) ≤ r := by linarith [hb.1]
        _ ≤ 𝒜        (-(D / 2)) * r ^ 2 := h1
        _ ≤ 𝒜        (-(D / 2)) * (1 + r ^ 2) := by nlinarith [𝓅               (-(D / 2))]
    · push Not at hhigh
      have hu : |𝒵        r| ≤ D / 2 := by
        rw [abs_le]
        constructor
        · have := 𝔪               (𝓋            _) hlow.le
          rwa [𝕠           ] at this
        · have := 𝔪               hr hhigh.le
          rwa [𝕠           ] at this
      have hmid := phi_approx_mid hD hu
      rw [𝓼            hr] at hmid
      have hrle : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
      calc r - phi D (𝒵        r) ≤ 𝒜        (-(D / 2)) * r := hmid
        _ ≤ 𝒜        (-(D / 2)) * (1 + r ^ 2) :=
          mul_le_mul_of_nonneg_left hrle (𝓅               _)

/- ### Part 3: Fourier expansion of `phi` -/

private lemma phi_fourier_eq (D u : ℝ) :
    ((phi D u : ℝ) : ℂ) =
      ((𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ L in (-D)..D, ((𝒜        L : ℝ) : ℂ) *
          ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
            𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
            𝒱           ((u : ℂ) * (t : ℂ) * Complex.I) := by
  have hinner : ∀ L : ℝ,
      ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
        𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
        𝒱           ((u : ℂ) * (t : ℂ) * Complex.I) =
      ((𝒰         (2 * Real.pi) * 𝒜        (-((u - L) ^ 2 / 2)) : ℝ) : ℂ) := by
    intro L
    have hfun : (fun t : ℝ => ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
          𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
          𝒱           ((u : ℂ) * (t : ℂ) * Complex.I)) =
        (fun t : ℝ => ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
          𝒱           (((u - L : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
      ext t
      rw [mul_assoc, ← 𝔉              ]
      congr 2; push_cast; ring
    rw [hfun]
    exact gaussian_fourier_half (u - L)
  simp_rw [hinner]
  have hcast : ∀ L : ℝ, ((𝒜        L : ℝ) : ℂ) *
      ((𝒰         (2 * Real.pi) * 𝒜        (-((u - L) ^ 2 / 2)) : ℝ) : ℂ) =
      ((𝒰         (2 * Real.pi) : ℝ) : ℂ) *
        ((𝒜        L * 𝒜        (-((u - L) ^ 2 / 2)) : ℝ) : ℂ) := by
    intro L; push_cast; ring
  simp_rw [hcast]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  unfold phi
  push_cast
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq : 𝒰         (2 * Real.pi) * 𝒰         (2 * Real.pi) = 2 * Real.pi :=
    𝓸                  hpi.le
  have hsqC : ((𝒰         (2 * Real.pi) : ℝ) : ℂ) * ((𝒰         (2 * Real.pi) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by exact_mod_cast hsq
  have hne : ((𝒰         (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (𝔰.mpr             hpi).ne'
  rw [← hsqC]
  field_simp [hne]

/- ### Part 4: Main proof of `H2` -/

private lemma prod_norm_sq_avg {m : ℕ} (P : Fin m → ZMod 3 → ℂ)
    (hP : ∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) :
    (∑ x : Fin m → ZMod 3, (∏ i : Fin m, ‖P i (x i)‖) ^ 2) / (3 : ℝ) ^ m ≤ 1 := by
  have hsum : (∑ x : Fin m → ZMod 3, (∏ i : Fin m, ‖P i (x i)‖) ^ 2) =
      ∏ i : Fin m, ∑ a : ZMod 3, ‖P i a‖ ^ 2 := by
    simp_rw [← 𝖊              ]
    exact (𝔃                (fun i a => ‖P i a‖ ^ 2)).symm
  rw [hsum, div_le_one (by positivity)]
  calc ∏ i : Fin m, ∑ a : ZMod 3, ‖P i a‖ ^ 2
      ≤ ∏ _i : Fin m, (3 : ℝ) :=
        𝖋                   (fun i _ => 𝕿                 fun _ _ => sq_nonneg _) (fun i _ => hP i)
    _ = (3 : ℝ) ^ m := by simp

theorem h2_proof : (
  ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ (m : ℕ) (f : 𝔽₃ m → ℝ) (P : Fin m → ZMod 3 → ℂ) (δ : ℝ),
    0 < δ → δ ≤ 1 / 2 →
    (∀ x, |f x| ≤ 1) →
    (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) →
    δ ≤ ‖(∑ x : 𝔽₃ m, (f x : ℂ) * ∏ i : Fin m, P i (x i)) / (3 : ℂ) ^ m‖ →
    ∃ Q : Fin m → ZMod 3 → ℂ,
      (∀ i a, ‖Q i a‖ ≤ 1) ∧
      δ ^ C₂ ≤ ‖(∑ x : 𝔽₃ m, (f x : ℂ) * ∏ i : Fin m, Q i (x i)) / (3 : ℂ) ^ m‖) := by
  refine ⟨17, by norm_num, ?_⟩
  intro m f P δ hδ0 hδhalf hf hP hcorr
  -- Polar decomposition on each coordinate
  let Ucoord : Fin m → ZMod 3 → ℂ := fun i a =>
    if P i a = 0 then 0 else P i a / ((‖P i a‖ : ℝ) : ℂ)
  let Qt : ℝ → Fin m → ZMod 3 → ℂ := fun t i a =>
    if P i a = 0 then 0
    else (P i a / ((‖P i a‖ : ℝ) : ℂ)) * 𝒱           ((𝒵        ‖P i a‖ : ℂ) * (t : ℂ) * Complex.I)
  have hQt_bdd : ∀ t i a, ‖Qt t i a‖ ≤ 1 := by
    intro t i a
    dsimp only [Qt]
    split_ifs with h0
    · simp
    · have hnpos : 0 < ‖P i a‖ := norm_pos_iff.mpr h0
      rw [norm_mul, norm_div, 𝓊                , 𝓦                   hnpos.le, div_self hnpos.ne',
        one_mul]
      have hre : ((𝒵        ‖P i a‖ : ℂ) * (t : ℂ) * Complex.I).re = 0 := by
        simp [𝓯             ]
      rw [𝔄               , hre, 𝔘            ]
  by_contra hno
  push Not at hno
  have hsmall : ∀ t : ℝ,
      ‖(∑ x : Fin m → ZMod 3, (f x : ℂ) * ∏ i : Fin m, Qt t i (x i)) / (3 : ℂ) ^ m‖ <
        δ ^ (17 : ℝ) := fun t => hno (Qt t) (hQt_bdd t)
  let R : (Fin m → ZMod 3) → ℝ := fun x => ∏ i : Fin m, ‖P i (x i)‖
  let U : (Fin m → ZMod 3) → ℂ := fun x => ∏ i : Fin m, Ucoord i (x i)
  have hR_nn : ∀ x, 0 ≤ R x := fun x => 𝓨                  fun i _ => norm_nonneg _
  have hU_bdd : ∀ x, ‖U x‖ ≤ 1 := by
    intro x
    dsimp only [U]
    rw [norm_prod]
    refine 𝓩                  (fun i _ => norm_nonneg _) (fun i _ => ?_)
    dsimp only [Ucoord]
    split_ifs with h0
    · simp
    · have hnpos : 0 < ‖P i (x i)‖ := norm_pos_iff.mpr h0
      rw [norm_div, 𝓊                , 𝓦                   hnpos.le, div_self hnpos.ne']
  have hP_polar : ∀ x, (∏ i : Fin m, P i (x i)) = U x * ((R x : ℝ) : ℂ) := by
    intro x
    dsimp only [U, R, Ucoord]
    rw [𝕭                  , ← 𝓛                      ]
    refine 𝓭                 rfl fun i _ => ?_
    split_ifs with h0
    · simp [h0]
    · have hne : ((‖P i (x i)‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.mpr h0).ne'
      exact (div_mul_cancel₀ _ hne).symm
  have hQt_prod : ∀ t x, (∏ i : Fin m, Qt t i (x i)) =
      if R x = 0 then 0 else U x * 𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I) := by
    intro t x
    by_cases hR0 : R x = 0
    · rw [if_pos hR0]
      obtain ⟨i, _, hi⟩ := 𝖌.mp                       hR0
      have hPi0 : P i (x i) = 0 := norm_eq_zero.mp hi
      refine 𝕀                   (𝒪               i) ?_
      simp [Qt, hPi0]
    · rw [if_neg hR0]
      have hne_all : ∀ i : Fin m, P i (x i) ≠ 0 := by
        intro i hi
        apply hR0
        exact 𝕀                   (𝒪               i) (by simp [hi])
      have hnorm_ne : ∀ i : Fin m, ‖P i (x i)‖ ≠ 0 := fun i => norm_ne_zero_iff.mpr (hne_all i)
      have hprod_eq : (∏ i : Fin m, Qt t i (x i)) =
          (∏ i : Fin m, Ucoord i (x i)) *
            ∏ i : Fin m, 𝒱           ((𝒵        ‖P i (x i)‖ : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← 𝓛                      ]
        refine 𝓭                 rfl fun i _ => ?_
        simp [Qt, Ucoord, hne_all i]
      rw [hprod_eq, ← 𝕴              ]
      congr 2
      have hlog : 𝒵        (R x) = ∑ i : Fin m, 𝒵        ‖P i (x i)‖ := by
        dsimp only [R]
        exact ă             fun i _ => hnorm_ne i
      rw [hlog, 𝕫                 , 𝓉             , 𝓉             ]
  let D : ℝ := 2 * 𝒵        (64 / δ)
  have hD_ge9 : 9 ≤ D := by
    have h64 : (128 : ℝ) ≤ 64 / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    have hlog128 : 𝒵        (128 : ℝ) ≤ 𝒵        (64 / δ) :=
      𝔪               (by norm_num) h64
    have h128 : 𝒵        (128 : ℝ) = 7 * 𝒵        2 := by
      have : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      rw [this, 𝕟           ]; norm_num
    have hlog2 := Ă                 
    dsimp only [D]
    linarith
  have hexp_neg : 𝒜        (-(D / 2)) = δ / 64 := by
    have h1 : -(D / 2) = -𝒵        (64 / δ) := by dsimp [D]; ring
    rw [h1, 𝔟           , 𝓼            (by positivity : 0 < 64 / δ)]
    field_simp
  have hexp_pos : 𝒜        D = 4096 / δ ^ 2 := by
    have h1 : D = 𝒵        ((64 / δ) ^ 2) := by
      dsimp [D]; rw [𝕟           ]; push_cast; ring
    rw [h1, 𝓼            (by positivity)]
    ring
  let orig : ℂ := (∑ x : Fin m → ZMod 3, (f x : ℂ) * ∏ i : Fin m, P i (x i)) / (3 : ℂ) ^ m
  let lhs : ℂ :=
    (∑ x : Fin m → ZMod 3,
      (f x : ℂ) * (if R x = 0 then 0 else U x * ((phi D (𝒵        (R x)) : ℝ) : ℂ))) / (3 : ℂ) ^ m
  let g : ℝ → ℂ := fun t =>
    (∑ x : Fin m → ZMod 3, (f x : ℂ) * ∏ i : Fin m, Qt t i (x i)) / (3 : ℂ) ^ m
  -- Step A: `‖orig - lhs‖ ≤ δ / 32`, hence `31 / 32 * δ ≤ ‖lhs‖`
  have hdiff_le : ‖orig - lhs‖ ≤ δ / 32 := by
    have hsub : orig - lhs =
        (∑ x : Fin m → ZMod 3,
          (f x : ℂ) * (if R x = 0 then 0 else U x * (((R x - phi D (𝒵        (R x)) : ℝ) : ℂ)))) /
          (3 : ℂ) ^ m := by
      dsimp only [orig, lhs]
      rw [← sub_div, ← 𝓂                     ]
      congr 1
      refine 𝒩                rfl fun x _ => ?_
      rw [hP_polar x]
      by_cases hR0 : R x = 0
      · simp [hR0]
      · simp only [if_neg hR0, 𝕬                 ]
        ring
    rw [hsub, norm_div, norm_pow, 𝔓                 ]
    calc ‖∑ x : Fin m → ZMod 3,
            (f x : ℂ) * (if R x = 0 then 0 else U x * (((R x - phi D (𝒵        (R x)) : ℝ) : ℂ)))‖ /
            (3 : ℝ) ^ m
        ≤ (∑ x : Fin m → ZMod 3,
            ‖(f x : ℂ) * (if R x = 0 then 0 else U x * (((R x - phi D (𝒵        (R x)) : ℝ) : ℂ)))‖) /
            (3 : ℝ) ^ m := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (∑ x : Fin m → ZMod 3, (δ / 64) * (1 + (R x) ^ 2)) / (3 : ℝ) ^ m := by
          gcongr with x _
          rw [norm_mul, 𝓊                , 𝓢               ]
          by_cases hR0 : R x = 0
          · simp only [if_pos hR0, norm_zero, mul_zero]; positivity
          · simp only [if_neg hR0, norm_mul, 𝓊                , 𝓢               ]
            have hRpos : 0 < R x := lt_of_le_of_ne (hR_nn x) (Ne.symm hR0)
            have happrox := phi_approx_all hD_ge9 hRpos
            rw [hexp_neg] at happrox
            calc |f x| * (‖U x‖ * |R x - phi D (𝒵        (R x))|)
                ≤ 1 * (1 * ((δ / 64) * (1 + (R x) ^ 2))) := by
                  gcongr
                  · exact hf x
                  · exact hU_bdd x
              _ = (δ / 64) * (1 + (R x) ^ 2) := by ring
      _ = (δ / 64) * (1 + (∑ x : Fin m → ZMod 3, (R x) ^ 2) / (3 : ℝ) ^ m) := by
          rw [← 𝒯             , 𝓆                     , 𝓃               , 𝒹               ,
            𝕨              , 𝔚                , 𝒹               , 𝓹        , 𝒿               ]
          simp only [nsmul_eq_mul, mul_one, 𝓐           , 𝓍             ]
          field_simp
      _ ≤ (δ / 64) * (1 + 1) := by
          gcongr
          exact prod_norm_sq_avg P hP
      _ = δ / 32 := by ring
  have hlhs_ge : 31 / 32 * δ ≤ ‖lhs‖ := by
    have htri := norm_sub_le orig lhs
    have h1 : δ ≤ ‖orig‖ := hcorr
    have h2 : ‖orig‖ ≤ ‖lhs‖ + ‖orig - lhs‖ := by
      have := norm_add_le lhs (orig - lhs)
      simpa using this
    linarith
  -- Step B: Express `lhs` as the double integral of `g(t)`
  have hlhs_eq : lhs =
      ((𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ L in (-D)..D, ((𝒜        L : ℝ) : ℂ) *
          ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
            𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t := by
    have hg_eq : ∀ t : ℝ, g t =
        (∑ x : Fin m → ZMod 3,
          (f x : ℂ) * (if R x = 0 then 0 else
            U x * 𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I))) / (3 : ℂ) ^ m := by
      intro t; dsimp only [g]; simp_rw [hQt_prod t]
    have hterm_int : ∀ (L : ℝ) (x : Fin m → ZMod 3),
        Integrable (fun t : ℝ =>
          ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
            𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
            ((f x : ℂ) * (if R x = 0 then 0 else
              U x * 𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I)))) := by
      intro L x
      refine integrable_gauss_half.mono' ?_ ?_
      · by_cases hR0 : R x = 0
        · simp only [if_pos hR0, mul_zero]; exact aestronglyMeasurable_const
        · simp only [if_neg hR0]; fun_prop
      · refine ae_of_all _ fun t => ?_
        rw [norm_mul, norm_mul, 𝓊                , 𝓦                   (𝓅               _)]
        have hre1 : (-((L : ℂ) * (t : ℂ) * Complex.I)).re = 0 := by simp [𝓯             ]
        rw [𝔄               , hre1, 𝔘            , mul_one]
        by_cases hR0 : R x = 0
        · simp only [if_pos hR0, mul_zero, norm_zero, mul_zero]; exact 𝓅               _
        · simp only [if_neg hR0, norm_mul, 𝓊                , 𝓢               ]
          have hre2 : ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I).re = 0 := by
            simp [𝓯             ]
          rw [𝔄               , hre2, 𝔘            , mul_one]
          calc 𝒜        (-(t ^ 2 / 2)) * (|f x| * ‖U x‖)
              ≤ 𝒜        (-(t ^ 2 / 2)) * (1 * 1) := by
                gcongr
                · exact hf x
                · exact hU_bdd x
            _ = 𝒜        (-(t ^ 2 / 2)) := by ring
    have hinner_swap : ∀ L : ℝ,
        ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
          𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t =
        (∑ x : Fin m → ZMod 3,
          (f x : ℂ) * (if R x = 0 then 0 else
            U x * ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
              𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
              𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I))) / (3 : ℂ) ^ m := by
      intro L
      simp_rw [hg_eq, mul_div_assoc', 𝒯             ]
      rw [integral_div, integral_finsetSum _ fun x _ => hterm_int L x]
      congr 1
      refine 𝒩                rfl fun x _ => ?_
      by_cases hR0 : R x = 0
      · simp [hR0]
      · simp only [if_neg hR0]
        have hrew : (fun t : ℝ => ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
              𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
              ((f x : ℂ) * (U x * 𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I)))) =
            (fun t : ℝ => ((f x : ℂ) * U x) *
              (((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
                𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
                𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I))) := by
          ext t; ring
        rw [hrew, integral_const_mul, mul_assoc]
    simp_rw [hinner_swap]
    have houter_int : ∀ x : Fin m → ZMod 3,
        IntervalIntegrable (fun L : ℝ => ((𝒜        L : ℝ) : ℂ) *
          ((f x : ℂ) * (if R x = 0 then 0 else
            U x * ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
              𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
              𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I)))) volume (-D) D := by
      intro x
      by_cases hR0 : R x = 0
      · simp [hR0]
      · simp only [if_neg hR0]
        have hcont_fn : (fun L : ℝ => ((𝒜        L : ℝ) : ℂ) *
              ((f x : ℂ) * (U x * ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
                𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
                𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I)))) =
            (fun L : ℝ => ((𝒜        L : ℝ) : ℂ) *
              ((f x : ℂ) * (U x *
                ((𝒰         (2 * Real.pi) * 𝒜        (-((𝒵        (R x) - L) ^ 2 / 2)) : ℝ) : ℂ)))) := by
          ext L
          congr 3
          have hfun : (fun t : ℝ => ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
                𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
                𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I)) =
              (fun t : ℝ => ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
                𝒱           (((𝒵        (R x) - L : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
            ext t; rw [mul_assoc, ← 𝔉              ]; congr 2; push_cast; ring
          rw [hfun]
          exact gaussian_fourier_half (𝒵        (R x) - L)
        rw [hcont_fn]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    simp_rw [mul_div_assoc', 𝒯             ]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun x _ => houter_int x]
    rw [mul_div_assoc', 𝒯             ]
    dsimp only [lhs]
    congr 1
    refine 𝒩                rfl fun x _ => ?_
    by_cases hR0 : R x = 0
    · simp [hR0]
    · simp only [if_neg hR0]
      rw [phi_fourier_eq D (𝒵        (R x))]
      have hrew : (fun L : ℝ => ((𝒜        L : ℝ) : ℂ) *
            ((f x : ℂ) * (U x * ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
              𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
              𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I)))) =
          (fun L : ℝ => ((f x : ℂ) * U x) *
            (((𝒜        L : ℝ) : ℂ) * ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
              𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) *
              𝒱           ((𝒵        (R x) : ℂ) * (t : ℂ) * Complex.I))) := by
        ext L; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      ring
  -- Step C: Upper bound `‖lhs‖ ≤ δ / 4` using `‖g t‖ < δ^17`
  have hinner_le : ∀ L : ℝ,
      ‖∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
          𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t‖ ≤
        𝒰         (2 * Real.pi) * δ ^ (17 : ℝ) := by
    intro L
    calc ‖∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
            𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t‖
        ≤ ∫ t : ℝ, ‖((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
            𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, 𝒜        (-(t ^ 2 / 2)) * δ ^ (17 : ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_gauss_half.mul_const _) (ae_of_all _ fun t => ?_)
          dsimp only
          rw [norm_mul, norm_mul, 𝓊                , 𝓦                   (𝓅               _)]
          have hre1 : (-((L : ℂ) * (t : ℂ) * Complex.I)).re = 0 := by simp [𝓯             ]
          rw [𝔄               , hre1, 𝔘            , mul_one]
          exact mul_le_mul_of_nonneg_left (hsmall t).le (𝓅               _)
      _ = 𝒰         (2 * Real.pi) * δ ^ (17 : ℝ) := by
          rw [integral_mul_const, integral_gauss_half]
  have houter_le :
      ‖∫ L in (-D)..D, ((𝒜        L : ℝ) : ℂ) *
          ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
            𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t‖ ≤
        𝒜        D * (𝒰         (2 * Real.pi) * δ ^ (17 : ℝ)) := by
    have hDle : -D ≤ D := by linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (a := -D) (b := D) hDle
      (f := fun L : ℝ => ((𝒜        L : ℝ) : ℂ) *
        ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
          𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t)
      (g := fun L : ℝ => 𝒜        L * (𝒰         (2 * Real.pi) * δ ^ (17 : ℝ)))
      (ae_of_all _ fun L _ => by
        rw [norm_mul, 𝓊                , 𝓦                   (𝓅               _)]
        exact mul_le_mul_of_nonneg_left (hinner_le L) (𝓅               _))
      ((ą.mul                   continuous_const).intervalIntegrable (μ := volume) (-D) D)
    calc _ ≤ ∫ L in (-D)..D, 𝒜        L * (𝒰         (2 * Real.pi) * δ ^ (17 : ℝ)) := h1
      _ = (𝒜        D - 𝒜        (-D)) * (𝒰         (2 * Real.pi) * δ ^ (17 : ℝ)) := by
          rw [intervalIntegral.integral_mul_const, integral_exp]
      _ ≤ 𝒜        D * (𝒰         (2 * Real.pi) * δ ^ (17 : ℝ)) := by
          have hnn : 0 ≤ 𝒰         (2 * Real.pi) * δ ^ (17 : ℝ) := by positivity
          nlinarith [𝓅               (-D)]
  have hlhs_le : ‖lhs‖ ≤ δ / 4 := by
    rw [hlhs_eq, norm_mul, 𝓊                ,
      𝓦                   (by positivity : 0 ≤ 𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi))]
    have hcoeff : 𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) * 𝒰         (2 * Real.pi) ≤ 1 := by
      have hsq : 𝒰         (2 * Real.pi) * 𝒰         (2 * Real.pi) = 2 * Real.pi :=
        𝓸                  (by positivity)
      have hge1 : 1 ≤ 𝒰         (2 * Real.pi) := by
        rw [← 𝖜            ]; exact 𝕙                 (by linarith [𝕝               ])
      have hexp1 : 𝒜        (-(1 / 2 : ℝ)) ≤ 1 := 𝕐.mpr                   (by norm_num)
      have hpos : 0 < 𝒰         (2 * Real.pi) := by linarith
      have hrew : 𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) * 𝒰         (2 * Real.pi) =
          𝒜        (-(1 / 2 : ℝ)) / 𝒰         (2 * Real.pi) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hpos.ne']
        calc 𝒜        (-(1 / 2 : ℝ)) * 𝒰         (2 * Real.pi) * 𝒰         (2 * Real.pi)
            = 𝒜        (-(1 / 2 : ℝ)) * (𝒰         (2 * Real.pi) * 𝒰         (2 * Real.pi)) := by ring
          _ = 𝒜        (-(1 / 2 : ℝ)) * (2 * Real.pi) := by rw [hsq]
      rw [hrew, div_le_one hpos]
      exact hexp1.trans hge1
    have hpow : 4096 / δ ^ 2 * δ ^ (17 : ℝ) ≤ δ / 4 := by
      have hnat : δ ^ (17 : ℝ) = δ ^ (17 : ℕ) := by exact_mod_cast 𝔂                 δ 17
      rw [hnat]
      have h1 : 4096 / δ ^ 2 * δ ^ (17 : ℕ) = 4096 * δ ^ (14 : ℕ) * δ := by
        field_simp [hδ0.ne']
      rw [h1]
      have h14 : δ ^ (14 : ℕ) ≤ (1 / 2 : ℝ) ^ (14 : ℕ) :=
        pow_le_pow_left₀ hδ0.le hδhalf 14
      have hnum : 4096 * (1 / 2 : ℝ) ^ (14 : ℕ) = 1 / 4 := by norm_num
      nlinarith
    calc 𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) *
            ‖∫ L in (-D)..D, ((𝒜        L : ℝ) : ℂ) *
              ∫ t : ℝ, ((𝒜        (-(t ^ 2 / 2)) : ℝ) : ℂ) *
                𝒱           (-((L : ℂ) * (t : ℂ) * Complex.I)) * g t‖
        ≤ 𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) *
            (𝒜        D * (𝒰         (2 * Real.pi) * δ ^ (17 : ℝ))) :=
          mul_le_mul_of_nonneg_left houter_le (by positivity)
      _ = (𝒜        (-(1 / 2 : ℝ)) / (2 * Real.pi) * 𝒰         (2 * Real.pi)) *
            (𝒜        D * δ ^ (17 : ℝ)) := by ring
      _ ≤ 1 * (𝒜        D * δ ^ (17 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 4096 / δ ^ 2 * δ ^ (17 : ℝ) := by rw [one_mul, hexp_pos]
      _ ≤ δ / 4 := hpow
  linarith

end Green17H2

namespace OMA.R_Green17_green_17_variants_bklm_R2

/- BKLM24 Theorem 7 for the restricted 3-AP law on F_3 (whose first marginal is uniform):
there are a free-coordinate probability alpha, a constant c and an exponent D such that for
1-bounded f, g, h, c times the D-th power of the 3-wise correlation is at most the expected
swap norm of f restricted to an alpha-random free set J with the other coordinates fixed
uniformly at random. The swap norm of F is the average of F x * F y * F x' * F y' where x', y'
are obtained from x, y by swapping each coordinate independently with probability 1/2. -/
def H1 : Prop :=
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 0 < D ∧
    ∀ (n : ℕ) (f g h : 𝔽₃ n → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      c * |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
          f x * g (x + fun i => if b i then 1 else 0) *
            h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D ≤
        ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
          ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
            f (fun i => if i ∈ J then x i else z i) *
            f (fun i => if i ∈ J then y i else z i) *
            f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
            f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n)

/- Swap-norm inverse theorem (BKLM24 Theorem 5 after a random restriction): for every
free-coordinate probability alpha, if the expected swap norm of the alpha-random restrictions
of a 1-bounded f is at least eta, then with probability at least delta over delta-random free
sets J and uniform restrictions z, the restriction of f correlates at least delta with an
L^2-bounded product function over J, where delta >= exp(-C * eta^(-C)). -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ δ : ℝ, 𝒜        (-(C * η ^ (-C))) ≤ δ ∧ δ ≤ 1 / 2 ∧
        ∀ (n : ℕ) (f : 𝔽₃ n → ℝ), (∀ x, |f x| ≤ 1) →
          η ≤ ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
            ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
              f (fun i => if i ∈ J then x i else z i) *
              f (fun i => if i ∈ J then y i else z i) *
              f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
              f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n) →
          δ ≤ ∑ J : Finset (Fin n),
            δ ^ J.card * (1 - δ) ^ (n - J.card) *
              (({z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ,
                  (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
                  δ ≤ ‖(∑ w : 𝔽₃ n,
                    ((f (fun i => if i ∈ J then w i else z i) : ℂ) *
                      ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖}.ncard : ℝ) / (3 : ℝ) ^ n)

theorem main : H1 → H2 → type_of% @Green17.green_17.variants.bklm := by
  intro h1 h2
  refine Green17BklmR1.main ?_ Green17H2.h2_proof
  obtain ⟨α, hα0, hα1, c, hc, D, hD, h7⟩ := h1
  obtain ⟨C, hC, h5⟩ := h2 α hα0 hα1
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < min c 1 := lt_min hc one_pos
  have hm1 : min c 1 ≤ 1 := min_le_right _ _
  have hK1 : 1 ≤ (min c 1) ^ (-C) :=
    ā                                           hm0 hm1 (by linarith)
  have hDC : 0 ≤ (D : ℝ) * C := by positivity
  refine ⟨C * (min c 1) ^ (-C) + D * C, ?_, ?_⟩
  · nlinarith
  intro ε hε0 hε1
  have hεD0 : 0 < ε ^ D := pow_pos hε0 D
  have hεD1 : ε ^ D ≤ 1 := pow_le_one₀ hε0.le hε1
  have hη0 : 0 < min c 1 * ε ^ D := mul_pos hm0 hεD0
  have hη1 : min c 1 * ε ^ D ≤ 1 := by nlinarith
  obtain ⟨δ, hδ, hδ2, h⟩ := h5 (min c 1 * ε ^ D) hη0 hη1
  refine ⟨δ, le_trans ?_ hδ, hδ2, ?_⟩
  · apply 𝓑.mpr              
    apply neg_le_neg
    have e1 : (min c 1 * ε ^ D) ^ (-C) = (min c 1) ^ (-C) * ε ^ (-((D : ℝ) * C)) := by
      rw [𝔲             hm0.le hεD0.le, ← 𝔂                 ε D, ← 𝔗             hε0.le]
      congr 2
      ring
    have e2 : ε ^ (-((D : ℝ) * C)) ≤ ε ^ (-(C * (min c 1) ^ (-C) + D * C)) :=
      𝓔                                hε0 hε1 (by nlinarith)
    have e3 : 0 < ε ^ (-((D : ℝ) * C)) := 𝓚                    hε0 _
    rw [e1]
    calc C * ((min c 1) ^ (-C) * ε ^ (-((D : ℝ) * C)))
        = (C * (min c 1) ^ (-C)) * ε ^ (-((D : ℝ) * C)) := by ring
      _ ≤ (C * (min c 1) ^ (-C) + D * C) * ε ^ (-((D : ℝ) * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) e3.le
      _ ≤ (C * (min c 1) ^ (-C) + D * C) * ε ^ (-(C * (min c 1) ^ (-C) + D * C)) :=
          mul_le_mul_of_nonneg_left e2 (by nlinarith)
  · intro n f g hh hf hg hhb hcorr
    apply h n f hf
    refine le_trans ?_ (h7 n f g hh hf hg hhb)
    have hp : ε ^ D ≤ |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
          f x * g (x + fun i => if b i then 1 else 0) *
            hh (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D :=
      pow_le_pow_left₀ hε0.le hcorr D
    calc min c 1 * ε ^ D ≤ c * ε ^ D :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hεD0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le

end OMA.R_Green17_green_17_variants_bklm_R2


namespace OMACombCase1


/-!
The target is the merged reduction reductions/Green17.green_17.variants.bklm.R2.lean,
credited to @survexman. SPDX-License-Identifier: Apache-2.0

Fix independently in each coordinate either the second or the third point of the progression.
Conditional on the fixed symbols, the two other functions depend on disjoint sets of random
bits. Box Cauchy-Schwarz eliminates both. The resulting four corners have exactly the swap
distribution with free-coordinate probability three quarters, as checked on one coordinate.
The product law then gives the result in every dimension.
-/

namespace RestrictedBox
open scoped BigOperators

private abbrev V (n : ℕ) (A : Type) := Fin n → A

private noncomputable def mass {n : ℕ} {A : Type} [Fintype A]
    (p : A → ℚ) (F : V n A → ℝ) : ℝ :=
  ∑ x, (∏ i, (p (x i) : ℝ)) * F x

private def uniform (A : Type) [Fintype A] (_ : A) : ℚ := (𝒽            A : ℚ)⁻¹

private lemma mass_uniform {n : ℕ} {A : Type} [Fintype A] (F : V n A → ℝ) :
    mass (uniform A) F = 𝔼 x, F x := by
  simp [mass, uniform, 𝒥                             ,
    div_eq_inv_mul, ← 𝒯             ]

private lemma mass_pair {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℚ) (q : B → ℚ) (F : V n A → V n B → ℝ) :
    (mass p fun x ↦ mass q (F x)) =
    mass (fun t : A × B ↦ p t.1 * q t.2) (fun t ↦ F (fun i ↦ (t i).1) (fun i ↦ (t i).2)) := by
  classical
  unfold mass
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ B)
  symm
  calc
    _ = ∑ t : V n A × V n B, (∏ i, (p (t.1 i) : ℝ)) *
          ((∏ i, (q (t.2 i) : ℝ)) * F t.1 t.2) := by
      apply 𝓈                 e
      intro t
      simp [e, 𝓛                      , mul_assoc]
    _ = _ := by simp [𝒲                    , 𝒯             ]

private def pushed {A B : Type} [Fintype A] [DecidableEq B]
    (p : A → ℚ) (u : A → B) (b : B) := ∑ a, if u a = b then p a else 0

private lemma mass_map {n : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℚ) (u : A → B) (F : V n B → ℝ) :
    mass p (fun a ↦ F (fun i ↦ u (a i))) = mass (pushed p u) F := by
  classical
  unfold mass pushed
  push_cast
  simp_rw [𝔃               , 𝓉             ]
  rw [𝒾              ]
  apply 𝒩                rfl
  intro x _
  simp only [apply_ite (fun r : ℚ ↦ (r : ℝ)), Rat.cast_zero]
  let y : V n B := fun i ↦ u (x i)
  change _ = ∑ b : V n B, (∏ i, if y i = b i then (p (x i) : ℝ) else 0) * F b
  simp_rw [𝔳                    , ← funext_iff, ite_mul, zero_mul]
  simp [y]

private lemma mass_compare {n : ℕ} {A B T : Type} [Fintype A] [Fintype B]
    [Fintype T] [DecidableEq T] (p : A → ℚ) (q : B → ℚ) (u : A → T) (v : B → T)
    (hu : pushed p u = pushed q v) (F : V n T → ℝ) :
    mass p (fun a ↦ F (fun i ↦ u (a i))) = mass q (fun b ↦ F (fun i ↦ v (b i))) := by
  rw [mass_map, mass_map, hu]

private noncomputable abbrev avg {A : Type} [Fintype A] (F : A → ℝ) := 𝔼 x, F x

private lemma avg_sq {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg f ^ 2 ≤ avg (fun x ↦ f x ^ 2) := by
  have hc : 0 < (𝒽            A : ℝ) := by exact_mod_cast 𝕓               
  have hs : (∑ x, f x) ^ 2 ≤ (𝒽            A : ℝ) * ∑ x, f x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := 𝒦          ) (f := f))
  simp only [avg, 𝒥                             , div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hc) hc).2
  nlinarith [mul_le_mul_of_nonneg_right hs hc.le]

private lemma avg_four {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg f ^ 4 ≤ avg (fun x ↦ f x ^ 4) := by
  calc
    avg f ^ 4 = (avg f ^ 2) ^ 2 := by ring
    _ ≤ (avg fun x ↦ f x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (avg_sq _) _
    _ ≤ _ := by
      have hh (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
      exact (avg_sq (fun x ↦ f x ^ 2)).trans_eq (congrArg avg (funext (fun x ↦ hh (f x))))

private lemma bounded_sq {A : Type} [Fintype A] [Nonempty A]
    (g f : A → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (avg fun x ↦ g x * f x) ^ 2 ≤ avg (fun x ↦ f x ^ 2) := by
  apply (avg_sq _).trans
  apply 𝒶                      
  intro x _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using (pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2)

private lemma avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun a ↦ avg fun b ↦ f (a,b)) := by
  simp [avg, 𝒥                             , 𝒲                    ,
    ← 𝓰             , div_div, mul_comm]

private lemma avg_square_expand {A : Type} [Fintype A] (f : A → ℝ) :
    avg f ^ 2 = avg (fun t : A × A ↦ f t.1 * f t.2) := by
  rw [avg_prod (fun t : A × A ↦ f t.1 * f t.2), sq]
  exact 𝔀                         _ _

private lemma box {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (F : A → B → ℝ) (G : A → ℝ) (H : B → ℝ)
    (hG : ∀ a, |G a| ≤ 1) (hH : ∀ b, |H b| ≤ 1) :
    (avg fun a ↦ avg fun b ↦ G a * (H b * F a b)) ^ 4 ≤
      avg (fun v : B × B ↦ avg fun u : A × A ↦
        (F u.1 v.1 * F u.1 v.2) * (F u.2 v.1 * F u.2 v.2)) := by
  let K (v : B × B) := H v.1 * H v.2
  let L (v : B × B) := avg (fun a ↦ F a v.1 * F a v.2)
  have hc : (avg fun a ↦ avg fun b ↦ G a * (H b * F a b)) ^ 2 ≤
      avg (fun v ↦ K v * L v) := by
    simp_rw [avg, ← 𝒳                ]
    apply (bounded_sq G _ hG).trans_eq
    change (avg fun a ↦ (avg fun b ↦ H b * F a b) ^ 2) = _
    simp_rw [avg_square_expand]
    unfold avg
    rw [𝔖                 ]
    apply 𝒷                   rfl
    intro v _
    simp only [K, L, avg, 𝒳                ]
    apply 𝒷                   rfl
    intro a _
    ring
  have hK (v : B × B) : |K v| ≤ 1 := by
    simpa [K, abs_mul] using mul_le_mul (hH v.1) (hH v.2) (abs_nonneg _) zero_le_one
  calc
    _ = ((avg fun a ↦ avg fun b ↦ G a * (H b * F a b)) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hc 2
    _ ≤ avg (fun v ↦ L v ^ 2) := bounded_sq K L hK
    _ = _ := by simp only [L, avg_square_expand]

private abbrev Z := ZMod 3
private def bit (b : Bool) : Z := if b then 1 else 0
private def xx (s : Bool) (t : Z) (u v : Bool) : Z :=
  if s then t + bit u else t - bit v
private def yy (s : Bool) (t : Z) (u : Bool) : Z := if s then t - bit u else t
private def zz (s : Bool) (t : Z) (v : Bool) : Z := if s then t else t + bit v

private def free (j : Bool) : ℚ := if j then 3/4 else 1/4
private def patch (j : Bool) (x z : Z) : Z := if j then x else z

private abbrev Triple := Z × Z × Z
private abbrev Quad := Z × Z × Z × Z

private def apOut : Z × Bool → Triple
  | (x,b) => (x, x + bit b, x + 2 • bit b)

private def anchoredOut : Bool × Z × Bool × Bool → Triple
  | (s,t,u,v) => (xx s t u v, yy s t u, zz s t v)

private def corners : Bool × Z × Bool × Bool × Bool × Bool → Quad
  | (s,t,v,w,u,r) => (xx s t u v, xx s t u w, xx s t r v, xx s t r w)

private def restricted : Bool × Z × Z × Z × Bool → Quad
  | (j,z,x,y,s) =>
    (patch j x z, patch j (if s then x else y) z, patch j (if s then y else x) z, patch j y z)

private def weights {A B : Type} (p : A → ℚ) (q : B → ℚ) (t : A × B) := p t.1 * q t.2

private lemma apLaw : pushed (weights (uniform Z) (uniform Bool)) apOut =
    pushed (weights (uniform Bool) (weights (uniform Z)
      (weights (uniform Bool) (uniform Bool)))) anchoredOut := by
  funext v
  exact (by decide +kernel : ∀ t, pushed (weights (uniform Z) (uniform Bool)) apOut t =
    pushed (weights (uniform Bool) (weights (uniform Z)
      (weights (uniform Bool) (uniform Bool)))) anchoredOut t) v

private def cornerPair : Bool × Z × Bool × Bool × Bool × Bool → Bool × Z × Z
  | (s,t,v,w,u,r) => (s,xx s t u v,xx s t r w)

private def restrictPair : Bool × Z × Z × Z × Bool → Bool × Z × Z
  | (j,z,x,y,s) => (s,patch j x z,patch j y z)

private def completeQuad : Bool × Z × Z → Quad
  | (s,x,y) => (x,if s then x else y,if s then y else x,y)

private lemma corners_comp (a) : corners a = completeQuad (cornerPair a) := by
  obtain ⟨s,t,v,w,u,r⟩ := a
  cases s <;> rfl

private lemma restricted_comp (a) : restricted a = completeQuad (restrictPair a) := by
  obtain ⟨j,z,x,y,s⟩ := a
  cases j <;> cases s <;> rfl

private lemma pairLaw : pushed (weights (uniform Bool) (weights (uniform Z)
    (weights (uniform Bool) (weights (uniform Bool) (weights (uniform Bool) (uniform Bool)))))) cornerPair =
    pushed (weights free (weights (uniform Z) (weights (uniform Z)
      (weights (uniform Z) (uniform Bool))))) restrictPair := by
  funext v
  exact (by decide +kernel : ∀ t, pushed (weights (uniform Bool) (weights (uniform Z)
    (weights (uniform Bool) (weights (uniform Bool) (weights (uniform Bool) (uniform Bool)))))) cornerPair t =
    pushed (weights free (weights (uniform Z) (weights (uniform Z)
      (weights (uniform Z) (uniform Bool))))) restrictPair t) v

private noncomputable def tripleEval {n : ℕ} (f g h : 𝔽₃ n → ℝ) (x : V n Triple) :=
  g (fun i ↦ (x i).2.1) * (h (fun i ↦ (x i).2.2) * f (fun i ↦ (x i).1))

private noncomputable def quadEval {n : ℕ} (f : 𝔽₃ n → ℝ) (x : V n Quad) :=
  (f (fun i ↦ (x i).1) * f (fun i ↦ (x i).2.1)) *
    (f (fun i ↦ (x i).2.2.1) * f (fun i ↦ (x i).2.2.2))

private noncomputable def input {n : ℕ} (f g h : 𝔽₃ n → ℝ) :=
  avg fun x : V n Z ↦ avg fun b : V n Bool ↦ tripleEval f g h (fun i ↦ apOut (x i,b i))

private noncomputable def anchored {n : ℕ} (f g h : 𝔽₃ n → ℝ) (s : V n Bool) (t : V n Z) :=
  avg fun u : V n Bool ↦ avg fun v : V n Bool ↦
    tripleEval f g h (fun i ↦ anchoredOut (s i,t i,u i,v i))

private noncomputable def rectangle {n : ℕ} (f : 𝔽₃ n → ℝ) (s : V n Bool) (t : V n Z) :=
  avg fun v : V n Bool ↦ avg fun w : V n Bool ↦ avg fun u : V n Bool ↦ avg fun r : V n Bool ↦
    quadEval f (fun i ↦ corners (s i,t i,v i,w i,u i,r i))

private noncomputable def output {n : ℕ} (f : 𝔽₃ n → ℝ) :=
  mass free fun j : V n Bool ↦ avg fun z : V n Z ↦ avg fun x : V n Z ↦ avg fun y : V n Z ↦
    avg fun s : V n Bool ↦ quadEval f (fun i ↦ restricted (j i,z i,x i,y i,s i))

private lemma avg_mass {n : ℕ} {A : Type} [Fintype A] (F : V n A → ℝ) :
    avg F = mass (uniform A) F := (mass_uniform F).symm

private lemma input_eq {n : ℕ} (f g h : 𝔽₃ n → ℝ) :
    input f g h = avg (fun s ↦ avg (anchored f g h s)) := by
  unfold input anchored
  simp_rw [avg_mass]
  simp only [mass_pair]
  exact mass_compare _ _ _ _ apLaw (tripleEval f g h)

private lemma output_eq {n : ℕ} (f : 𝔽₃ n → ℝ) :
    avg (fun s ↦ avg (rectangle f s)) = output f := by
  unfold output rectangle
  simp_rw [avg_mass]
  simp only [mass_pair]
  simp only [corners_comp, restricted_comp]
  exact mass_compare _ _ _ _ pairLaw (fun x ↦ quadEval f (fun i ↦ completeQuad (x i)))

private lemma box_ap {n : ℕ} (f g h : 𝔽₃ n → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hh : ∀ x, |h x| ≤ 1) (s : V n Bool) (t : 𝔽₃ n) :
    anchored f g h s t ^ 4 ≤ rectangle f s t := by
  let F (u v : V n Bool) := f (fun i ↦ xx (s i) (t i) (u i) (v i))
  let G (u : V n Bool) := g (fun i ↦ yy (s i) (t i) (u i))
  let H (v : V n Bool) := h (fun i ↦ zz (s i) (t i) (v i))
  have hb := box F G H (fun _ ↦ hg _) (fun _ ↦ hh _)
  simp only [avg_prod] at hb
  exact hb

private lemma tensor_bound {n : ℕ} (f g h : 𝔽₃ n → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hh : ∀ x, |h x| ≤ 1) : input f g h ^ 4 ≤ output f := by
  rw [input_eq, ← output_eq]
  apply (avg_four _).trans
  apply 𝒶                      
  intro s _
  apply (avg_four _).trans
  apply 𝒶                      
  intro t _
  exact box_ap f g h hg hh s t

private def encode {n : ℕ} : Finset (Fin n) ≃ V n Bool where
  toFun J i := decide (i ∈ J)
  invFun j := 𝒦.filter           (fun i ↦ j i = true)
  left_inv J := by ext i; simp
  right_inv j := by funext i; simp

private lemma subset_mass {n : ℕ} (F : V n Bool → ℝ) :
    mass free F = ∑ J : Finset (Fin n),
      (3/4 : ℝ)^J.card * (1 - 3/4 : ℝ)^(n-J.card) * F (encode J) := by
  classical
  symm
  apply 𝓈                 encode
  intro J
  congr 1
  have hfilter : 𝒦.filter           (fun i : Fin n ↦ i ∉ J) = Jᶜ := by ext; simp
  change _ = ∏ i : Fin n, ((if decide (i ∈ J) then 3/4 else 1/4 : ℚ) : ℝ)
  simp only [decide_eq_true_eq, apply_ite (fun r : ℚ ↦ (r : ℝ)), 𝔥              ]
  simp [hfilter, 𝓮                ]
  norm_num [div_pow]

private lemma normalize2 {n : ℕ} (F : V n Z → V n Bool → ℝ) :
    (avg fun x ↦ avg (F x)) = (∑ x, ∑ b, F x b) / (6 : ℝ)^n := by
  simp [avg, 𝒥                             , ← 𝓰             , div_div, ← mul_pow, 𝓹        , Z]
  norm_num

private lemma normalize4 {n : ℕ} (F : V n Z → V n Z → V n Z → V n Bool → ℝ) :
    (avg fun z ↦ avg fun x ↦ avg fun y ↦ avg (F z x y)) =
      (∑ z, ∑ x, ∑ y, ∑ s, F z x y s) / (54 : ℝ)^n := by
  simp [avg, 𝒥                             , ← 𝓰             , div_div, ← mul_pow, 𝓹        , Z]
  norm_num

end RestrictedBox

open RestrictedBox in
theorem Green17_green_17_variants_bklm_case1Proof : OMA.R_Green17_green_17_variants_bklm_R2.H1 := by
  refine ⟨3/4, by norm_num, by norm_num, 1, by norm_num, 4, by decide, ?_⟩
  intro n f g h hf hg hh
  have hb := tensor_bound f g h hg hh
  unfold input output at hb
  rw [normalize2, subset_mass] at hb
  simp_rw [normalize4] at hb
  simp only [one_mul, Even.pow_abs (by decide : Even 4)]
  convert hb using 1
  · congr 2
    apply 𝒩                rfl
    intro x _
    apply 𝒩                rfl
    intro b _
    change _ = g (x + fun i ↦ bit (b i)) * (h (x + 2 • fun i ↦ bit (b i)) * f x)
    unfold bit
    ring
  · apply 𝒩                rfl
    intro J _
    congr 2
    apply 𝒩                rfl
    intro z _
    apply 𝒩                rfl
    intro x _
    apply 𝒩                rfl
    intro y _
    apply 𝒩                rfl
    intro s _
    simp only [quadEval, restricted, patch, encode, Equiv.coe_fn_mk, decide_eq_true_eq]
    ring

end OMACombCase1


namespace OMACombCase2


/-!
Quantitative inverse theorem for the swap average over the ternary cube.
The target, Bernoulli moments and patch-sum identity come from the merged reduction
reductions/Green17.green_17.variants.bklm.R2.lean, credited to @survexman.
SPDX-License-Identifier: Apache-2.0

For the bounded prefix, the event that the free set is empty suffices. For the
unbounded tail, the product test gives an initial estimate with error one half.
A random cut produces two slices. Combining equally normalized slices with a
uniform fourth root of unity improves the error coefficient by a factor of four
fifths. The cost multiplying the expected squared product correlation is at most
eight per cut. Iteration and composition of the Bernoulli restrictions give the
stated threshold uniformly in the dimension.
-/

namespace InverseRestriction

private abbrev wt {n : ℕ} (α : ℝ) (J : Finset (Fin n)) :=
  α ^ J.card * (1 - α) ^ (n - J.card)

private def sub {n : ℕ} (J : Finset (Fin n)) (x z : 𝔽₃ n) : 𝔽₃ n :=
  fun i ↦ if i ∈ J then x i else z i

private noncomputable def swap {n : ℕ} (α : ℝ) (f : 𝔽₃ n → ℝ) :=
  ∑ J : Finset (Fin n), wt α J *
    ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
      f (sub J x z) * f (sub J y z) *
      f (sub J (fun i ↦ if s i then y i else x i) z) *
      f (sub J (fun i ↦ if s i then x i else y i) z)) / (54 : ℝ)^n)

private noncomputable def good {n : ℕ} (δ : ℝ) (f : 𝔽₃ n → ℝ) (J : Finset (Fin n)) :=
  {z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ, (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
      δ ≤ ‖(∑ w : 𝔽₃ n, (f (sub J w z) : ℂ) * ∏ i ∈ J, P i (w i)) / (3 : ℂ)^n‖}

private noncomputable def hit {n : ℕ} (δ : ℝ) (f : 𝔽₃ n → ℝ) :=
  ∑ J : Finset (Fin n), wt δ J * ((good δ f J).ncard / (3 : ℝ)^n)

private lemma four_le {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    a*b*c*d ≤ |a| := by
  apply (le_abs_self _).trans
  simp only [abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hd).trans <|
    (mul_le_of_le_one_right (by positivity) hc).trans (mul_le_of_le_one_right (abs_nonneg _) hb)

private lemma swap_mean {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : 𝔽₃ n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    swap α f ≤ (∑ x, |f x|) / (3 : ℝ)^n := by
  have hw : ∀ J : Finset (Fin n), 0 ≤ wt α J :=
    fun J ↦ mul_nonneg (pow_nonneg hα _) (pow_nonneg (sub_nonneg.mpr hα1) _)
  have hh : ∀ J : Finset (Fin n),
    (∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ _y : 𝔽₃ n, ∑ _s : Fin n → Bool, |f (sub J x z)|) /
      (54:ℝ)^n = (∑ x, |f x|) / (3:ℝ)^n := by
    intro J
    have hp : (∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, |f (sub J x z)|) = 3^n * ∑ x, |f x| :=
      Green17BklmR1.sum_patch_eq J (fun x ↦ |f x|)
    simp only [𝓃               , 𝒹               , nsmul_eq_mul,
      𝓲               , 𝔙                , 𝒿               , 𝓐           , 𝓍             ,
      ← 𝒯             , hp]
    field_simp
    have hn : (54:ℝ)^n = 3^n * 2^n * 3^n * 3^n := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    rw [hn]
    simp only [𝓹        , 𝓍             ]
    ring
  unfold swap
  calc
    _ ≤ ∑ J : Finset (Fin n), wt α J * ((∑ x, |f x|) / (3:ℝ)^n) := by
      apply 𝒬                
      intro J _
      apply mul_le_mul_of_nonneg_left _ (hw J)
      rw [← hh J]
      apply div_le_div_of_nonneg_right _ (by positivity)
      repeat' apply 𝒬                ; intro _ _
      exact four_le (hf _) (hf _) (hf _)
    _ = _ := by rw [← 𝓉             , (Green17BklmR1.bernoulli_subset_moments n α).1, one_mul]

private lemma empty_good {n : ℕ} (δ : ℝ) (f : 𝔽₃ n → ℝ) :
    good δ f ∅ = {z | δ ≤ |f z|} := by
  ext z
  have hz (w : 𝔽₃ n) : sub ∅ w z = z := by funext i; simp [sub]
  simp only [good, hz, 𝖍                , mul_one,
    𝓃               , 𝒹               , Green17BklmR1.card_F3, nsmul_eq_mul, 𝓐           ,
    𝓍             , Set.mem_ofPred_eq]
  have hh : (3 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_cancel_left₀ _ hh, 𝓊                , 𝓢               ]
  exact ⟨fun ⟨_,_,h⟩ ↦ h, fun h ↦ ⟨fun _ _ ↦ 0, by simp, h⟩⟩

private lemma mass_large {n : ℕ} {η δ : ℝ} (f : 𝔽₃ n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hδ : 0 ≤ δ) (he : η ≤ (∑ x, |f x|) / (3:ℝ)^n) :
    η - δ ≤ (good δ f ∅).ncard / (3:ℝ)^n := by
  classical
  let A := 𝒦.filter           (fun x : 𝔽₃ n ↦ δ ≤ |f x|)
  have hA : (good δ f ∅).ncard = A.card := by
    rw [empty_good, ← 𝔒                   ]
    congr 1
    ext
    simp [A]
  rw [hA, le_div_iff₀ (by positivity)]
  have hsum : (∑ x, |f x|) ≤ ∑ x : 𝔽₃ n, (δ + if x ∈ A then 1 else 0) := by
    apply 𝒬                
    intro x _
    by_cases hx : x ∈ A
    · simp only [if_pos hx]; linarith [hf x]
    · have : ¬ δ ≤ |f x| := by simpa [A] using hx
      simp [hx]; linarith
  simp [𝓆                     ] at hsum
  have := (le_div_iff₀ (by positivity : (0:ℝ) < 3^n)).mp he
  linarith

private lemma finite_prefix {n : ℕ} {δ η α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hδη : 4 * δ ≤ η) (hn : (n:ℝ)*δ ≤ 1/2)
    (f : 𝔽₃ n → ℝ) (hf : ∀ x, |f x| ≤ 1) (he : η ≤ swap α f) : δ ≤ hit δ f := by
  have hp := mass_large f hf hδ.le (he.trans (swap_mean hα hα1 f hf))
  have hw : 1/2 ≤ (1-δ)^n := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) n
    simpa only [← sub_eq_add_neg] using (show (1:ℝ)/2 ≤ (1 + -δ)^n by linarith)
  have hg : 0 ≤ ((good δ f ∅).ncard : ℝ) / 3^n := by positivity
  calc
    δ ≤ wt δ (∅ : Finset (Fin n)) * ((good δ f ∅).ncard / (3:ℝ)^n) := by
      simp only [wt, 𝖘                , pow_zero, one_mul, Nat.sub_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) hg]
    _ ≤ _ := by
      apply 𝖉                    (f := fun J : Finset (Fin n) ↦
        wt δ J * ((good δ f J).ncard / (3:ℝ)^n)) _ (𝒪               _)
      intro J _
      have : 0 ≤ 1-δ := by linarith
      unfold wt
      positivity

end InverseRestriction
namespace ProductTest
open scoped ComplexConjugate BigOperators
private abbrev Cube (n : ℕ) := Fin n → ZMod 3
private abbrev Mask (n : ℕ) := Fin n → Bool
private noncomputable abbrev mean {A K : Type} [Fintype A] [AddCommMonoid K] [Module ℚ≥0 K]
    (f : A → K) := 𝔼 x, f x

private def choose {n : ℕ} (s : Mask n) (x y : Cube n) : Cube n :=
  fun i ↦ if s i then x i else y i

private def exchange {n : ℕ} (s : Mask n) : Cube n × Cube n ≃ Cube n × Cube n where
  toFun p := (choose s p.1 p.2, choose s p.2 p.1)
  invFun p := (choose s p.1 p.2, choose s p.2 p.1)
  left_inv p := by ext i <;> cases hs : s i <;> simp [choose, hs]
  right_inv p := by ext i <;> cases hs : s i <;> simp [choose, hs]

private def flip {n : ℕ} : Mask n ≃ Mask n where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

private noncomputable def mix {n : ℕ} (u v : Cube n → ℂ) (x y : Cube n) : ℂ :=
  mean fun s : Mask n ↦ u (choose s x y) * v (choose s y x)

private lemma mix_comm {n : ℕ} (u v : Cube n → ℂ) (x y : Cube n) :
    mix u v x y = mix v u x y := by
  apply 𝓙                    flip
  intro s
  have h (x y : Cube n) : choose (flip s) x y = choose s y x := by
    funext i
    cases hs : s i <;> simp [choose, flip, hs]
  simp [h, mul_comm]

private noncomputable def energy {A : Type} [Fintype A] (u : A → ℂ) := ∑ x, 𝒞              (u x)
private noncomputable def pair {n : ℕ} (u v : Cube n → ℂ) :=
  ∑ p : Cube n × Cube n, 𝒞              (mix u v p.1 p.2)

private lemma real_mean_sq {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean f ^ 2 ≤ mean (fun x ↦ f x ^ 2) := by
  have hc : 0 < (𝒽            A : ℝ) := by exact_mod_cast 𝕓               
  have hs : (∑ x, f x) ^ 2 ≤ (𝒽            A : ℝ) * ∑ x, f x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := 𝒦          ) (f := f))
  simp only [mean, 𝒥                             , div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hc) hc).2
  nlinarith [mul_le_mul_of_nonneg_right hs hc.le]

private lemma normSq_mean {A : Type} [Fintype A] [Nonempty A] (f : A → ℂ) :
    𝒞              (mean f) ≤ mean (fun x ↦ 𝒞              (f x)) := by
  have hr := real_mean_sq (fun x ↦ (f x).re)
  have hi := real_mean_sq (fun x ↦ (f x).im)
  have hR : (mean f).re = mean (fun x ↦ (f x).re) := by
    simp [mean, 𝒥                             , div_eq_mul_inv]
  have hI : (mean f).im = mean (fun x ↦ (f x).im) := by
    simp [mean, 𝒥                             , div_eq_mul_inv]
  simp only [𝓾                   , ← sq, mean, 𝒻                        , hR, hI] at *
  linarith

private lemma orbit_sum {n : ℕ} (s : Mask n) (F : Cube n → Cube n → ℝ) :
    (∑ p : Cube n × Cube n, F (choose s p.1 p.2) (choose s p.2 p.1)) =
    ∑ p : Cube n × Cube n, F p.1 p.2 := 𝓈                 (exchange s) _ _ (fun _ ↦ rfl)

private lemma mix_sym {n : ℕ} (u v : Cube n → ℂ) (x y : Cube n) :
    mix u v x y = mean (fun s : Mask n ↦
      (u (choose s x y) * v (choose s y x) + v (choose s x y) * u (choose s y x)) / 2) := by
  simp only [mean, ← 𝖓                , 𝒻                        ]
  change mix u v x y = (mix u v x y + mix v u x y) / 2
  rw [mix_comm v u]
  ring

private lemma pair_bound {n : ℕ} (u v : Cube n → ℂ) :
    2 * pair u v ≤ energy u * energy v + 𝒞              (∑ x, u x * conj (v x)) := by
  let F (x y : Cube n) := (u x * v y + v x * u y) / 2
  have hb : pair u v ≤ ∑ p : Cube n × Cube n, 𝒞              (F p.1 p.2) := by
    calc
      _ ≤ ∑ p : Cube n × Cube n, mean (fun s : Mask n ↦
            𝒞              (F (choose s p.1 p.2) (choose s p.2 p.1))) := by
        unfold pair
        apply 𝒬                
        intro p _
        rw [mix_sym]
        exact normSq_mean _
      _ = _ := by
        unfold mean
        rw [← 𝔵                     ]
        simp only [orbit_sum _ (fun a b ↦ 𝒞              (F a b)), 𝓀                   ]
  have he : 2 * (∑ p : Cube n × Cube n, 𝒞              (F p.1 p.2)) =
      energy u * energy v + 𝒞              (∑ x, u x * conj (v x)) := by

    let t (x : Cube n) := u x * conj (v x)
    have hpoint (x y : Cube n) :
        4 * 𝒞              (F x y) = 𝒞              (u x) * 𝒞              (v y) +
          𝒞              (v x) * 𝒞              (u y) + 2 * (t x * conj (t y)).re := by
      have hc : u x * v y * conj (v x * u y) = t x * conj (t y) := by
        simp [t, mul_comm, mul_left_comm, mul_assoc]
      unfold F
      rw [𝕊                 , 𝔔                 , hc, 𝓎                 , 𝓎                 ]
      norm_num [𝕲                   ]
      ring
    have hcross : ∑ x, ∑ y, (t x * conj (t y)).re = 𝒞              (∑ x, t x) := by
      have hh := congrArg 𝔑          (𝓽                (∑ x, t x))
      rw [𝒾              ]
      simpa [map_sum, 𝓉             , 𝒯             , 𝔩             ] using hh
    have hh : 4 * (∑ p : Cube n × Cube n, 𝒞              (F p.1 p.2)) =
        energy u * energy v + energy v * energy u + 2 * 𝒞              (∑ x, t x) := by
      rw [𝒲                    ]
      simp only [𝒯             , hpoint, 𝓆                     ]
      simp only [← 𝒯             , ← 𝓉             , hcross, energy]
    dsimp [t] at hh
    linarith
  linarith

private lemma unit_energy {I : Type} [Fintype I] [DecidableEq I] (U : 𝓴                   I ℂ)
    (v : I → ℂ) : energy ((U : Matrix I I ℂ).mulVec v) = energy v := by
  let M : Matrix I Unit ℂ := fun i _ ↦ v i
  have he (m : Matrix I Unit ℂ) : ((m.conjTranspose * m) () ()).re =
      energy (fun i ↦ m i ()) := by
    simp only [𝔇               , 𝔫                         , 𝔜               ,
      ← 𝔛                              , 𝔩             , 𝓺                , energy]
  have hmat : ((U.val * M).conjTranspose * (U.val * M)) = M.conjTranspose * M := by
    rw [𝔬                       , 𝔢               , ← 𝔢                U.val.conjTranspose U.val M,
      ← 𝔧                           , Unitary.coe_star_mul_self, 𝕻             ]
  have h := congrArg (fun m : Matrix Unit Unit ℂ ↦ (m () ()).re) hmat
  change (((U.val * M).conjTranspose * (U.val * M)) () ()).re = ((M.conjTranspose * M) () ()).re at h
  rw [he, he] at h
  exact h

private lemma row_energy {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (U : 𝓴                   I ℂ) (v : Matrix I A ℂ) :
    ∑ i, energy ((U.val * v) i) = ∑ i, energy (v i) := by
  unfold energy
  rw [𝒾              , 𝒾               (s := (𝒦           : Finset I))
    (t := (𝒦           : Finset A))]
  apply 𝒩                rfl
  intro x _
  exact unit_energy U (fun i ↦ v i x)

private lemma rows_orthogonal {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (v : Matrix I A ℂ) : ∃ U : 𝓴                   I ℂ,
      ∀ i j, i ≠ j → ∑ x, (U.val * v) i x * conj ((U.val * v) j x) = 0 := by
  let H := 𝕽                                         v
  refine ⟨star H.eigenvectorUnitary, ?_⟩
  let U := star H.eigenvectorUnitary
  have h := H.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  have h' : (U.val * v) * (U.val * v).conjTranspose =
      𝕛               (RCLike.ofReal ∘ H.eigenvalues) := by
    rw [𝔬                       ]
    convert h using 1
    simp [U, 𝔢               , ← 𝔧                           ]
  intro i j hij
  have he := congrFun (congrFun h' i) j
  simpa [𝔇               , 𝕛              , hij, U, 𝔜               , mul_comm] using he

private lemma mean_sum {I A : Type} [Fintype I] [Fintype A] (h : I → A → ℂ) :
    (mean fun a ↦ ∑ i, h i a) = ∑ i, mean (h i) := 𝔵                      ..

private lemma mix_linear {n : ℕ} {I : Type} [Fintype I]
    (u : I → Cube n → ℂ) (w : I → ℂ) (v : Cube n → ℂ) (x y : Cube n) :
    mix (fun a ↦ ∑ i, w i * u i a) v x y = ∑ i, w i * mix (u i) v x y := by
  unfold mix
  simp only [𝓉             , mul_assoc, mean_sum, mean, 𝒳                ]

private lemma pair_rotate {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (U : 𝓴                   I ℂ) (v : Matrix I (Cube n) ℂ) :
    (∑ i, ∑ j, pair ((U.val * v) i) ((U.val * v) j)) = ∑ i, ∑ j, pair (v i) (v j) := by
  have oneSide (h : Cube n → ℂ) : (∑ i, pair ((U.val * v) i) h) = ∑ i, pair (v i) h := by
    unfold pair
    rw [𝒾              , 𝒾               (s := (𝒦           : Finset I))
      (t := (𝒦           : Finset (Cube n × Cube n)))]
    apply 𝒩                rfl
    intro xy _
    change (∑ i, 𝒞              (mix (fun x ↦ ∑ j, U.val i j * v j x) h xy.1 xy.2)) = _
    apply Eq.trans _ (unit_energy U (fun i ↦ mix (v i) h xy.1 xy.2))
    apply 𝒩                rfl
    intro i _
    exact congrArg 𝒞              (mix_linear v (U.val i) h xy.1 xy.2)
  have ps (f g : Cube n → ℂ) : pair f g = pair g f := by simp only [pair, mix_comm f g]
  rw [𝒾              ]
  simp_rw [oneSide]
  rw [𝒾              ]
  apply 𝒩                rfl
  intro i _
  simpa only [ps (v i)] using oneSide (v i)

private lemma sum_cons {A R : Type} [Fintype A] [AddCommMonoid R] {n : ℕ}
    (F : (Fin (n+1) → A) → R) :
    ∑ x, F x = ∑ a : A, ∑ y : Fin n → A, F (Fin.cons a y) := by
  rw [← 𝒲                     (fun v : A × (Fin n → A) ↦ F (Fin.cons v.1 v.2))]
  exact 𝓈                 (Fin.consEquiv (fun _ ↦ A)).symm _ _ (fun x ↦ by simp)

private lemma mean_cons {n : ℕ} (F : Mask (n+1) → ℂ) :
    mean F = mean (fun a : Bool ↦ mean (fun s : Mask n ↦ F (Fin.cons a s))) := by
  simp only [mean, 𝒥                             , ← 𝓰             , div_div]
  rw [sum_cons F]
  congr 1
  simp [Mask, pow_succ]

private lemma choose_cons {n : ℕ} (s : Mask n) (a b : ZMod 3) (t : Bool) (x y : Cube n) :
    choose (Fin.cons t s) (Fin.cons a x) (Fin.cons b y) =
      Fin.cons (if t then a else b) (choose s x y) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [choose, Fin.cons_zero, Fin.cons_succ]

private def slices {n : ℕ} (f : Cube (n+1) → ℂ) : Matrix (ZMod 3) (Cube n) ℂ :=
  fun a x ↦ f (Fin.cons a x)

private lemma mix_cons {n : ℕ} (f : Cube (n+1) → ℂ) (a b : ZMod 3) (x y : Cube n) :
    mix f f (Fin.cons a x) (Fin.cons b y) = mix (slices f a) (slices f b) x y := by
  unfold mix
  rw [mean_cons]
  simp only [choose_cons]
  trans mean (fun _t : Bool ↦ mix (slices f a) (slices f b) x y)
  · apply 𝒷                   rfl
    intro t _
    cases t
    · exact mix_comm (slices f b) (slices f a) x y
    · rfl
  · exact 𝓀                    _

private lemma pair_cons {n : ℕ} (f : Cube (n+1) → ℂ) :
    pair f f = ∑ a, ∑ b, pair (slices f a) (slices f b) := by
  unfold pair
  simp only [𝒲                    ]
  rw [sum_cons]
  apply 𝒩                rfl
  intro a _
  simp_rw [sum_cons (fun y : Cube (n+1) ↦ _)]
  rw [𝒾              ]
  simp only [mix_cons]

private noncomputable def testing {n : ℕ} (f : Cube n → ℂ) (M : ℝ) : Prop :=
  ∀ P : Fin n → ZMod 3 → ℂ, (∀ i, energy (P i) ≤ 1) →
    𝒞              (∑ x, f x * ∏ i, P i (x i)) ≤ M

private lemma row_test {n : ℕ} {f : Cube (n+1) → ℂ} {M : ℝ} (h : testing f M)
    (U : 𝓴                   (ZMod 3) ℂ) (a : ZMod 3) :
    testing ((U.val * slices f) a) M := by
  intro P hP
  let Q : Fin (n+1) → ZMod 3 → ℂ := Fin.cons (α := fun _ ↦ ZMod 3 → ℂ) (U.val a) P
  have hu : energy (U.val a) = 1 := by
    have hh := congrFun (congrFun (Unitary.coe_mul_star_self U) a) a
    have hr := congrArg 𝔑          hh
    simpa [𝔇               , 𝔫                         , 𝔜               ,
      𝓽               , 𝔩             , energy, 𝕼               ] using hr
  have hQ : ∀ i, energy (Q i) ≤ 1 := by
    intro i
    exact Fin.cases (by simpa [Q] using hu.le) (fun j ↦ by simpa [Q] using hP j) i
  have ht := h Q hQ
  apply le_trans (le_of_eq ?_) ht
  congr 1
  rw [sum_cons]
  simp only [Fin.prod_univ_succ, Q, Fin.cons_zero, Fin.cons_succ, 𝔇               ,
    𝓉             , slices]
  rw [𝒾              ]
  apply 𝒩                rfl
  intro i _
  apply 𝒩                rfl
  intro x _
  ring

/- Diagonalize the Gram matrix of the first-coordinate slices. The mixed estimate
controls the off-diagonal terms and induction handles the diagonal terms. -/
private lemma strong_product_test {n : ℕ} (f : Cube n → ℂ) (M : ℝ) (h : testing f M) :
    2 * pair f f ≤ energy f ^ 2 + M * energy f := by
  induction n with
  | zero =>
    have hh := h (fun _ _ ↦ 0) (by simp [energy])
    have hc (a : Cube 0) : a = default := Subsingleton.elim _ _
    simp [pair, energy, mix, mean, hc (choose _ _ _)] at hh ⊢
    let x0 : Cube 0 := fun _ ↦ 0
    have hfc (x : Cube 0) : f x = f x0 := congrArg f (Subsingleton.elim _ _)
    simp only [hfc] at hh ⊢
    calc
      _ = 𝒞              (f x0) ^ 2 + 𝒞              (f x0) * 𝒞              (f x0) := by ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hh (𝓁                     _))
  | succ n ih =>
    obtain ⟨U, ho⟩ := rows_orthogonal (slices f)
    let v := U.val * slices f
    have he : energy f = ∑ i, energy (v i) := by
      dsimp only [v]
      rw [row_energy]
      exact sum_cons _
    have hp : pair f f = ∑ i, ∑ j, pair (v i) (v j) := by
      rw [pair_cons, ← pair_rotate U]
    rw [he, hp]
    have hij (i j : ZMod 3) : 2 * pair (v i) (v j) ≤ energy (v i) * energy (v j) +
        if i = j then M * energy (v i) else 0 := by
      by_cases h' : i = j
      · subst j
        simpa [sq] using ih (v i) (row_test h U i)
      · simpa [h', ho i j h', v] using pair_bound (v i) (v j)
    calc
      _ = ∑ i, ∑ j, 2 * pair (v i) (v j) := by simp [𝒯             ]
      _ ≤ _ := 𝒬                 (fun i _ ↦ 𝒬                 (fun j _ ↦ hij i j))
      _ = _ := by simp [𝓆                     , sq, ← 𝒯             , ← 𝓉             ]

private noncomputable def twonorm {n : ℕ} (f : Cube n → ℂ) : ℝ := mean (fun x ↦ 𝒞              (f x))
private noncomputable def stat {n : ℕ} (f g : Cube n → ℂ) : ℝ :=
  mean (fun p : Cube n × Cube n ↦ 𝒞              (mix f g p.1 p.2))

private def act {n : ℕ} (s : Mask n) (p : Cube n × Cube n) := exchange s p
private def toggle {n : ℕ} (s : Mask n) : Mask n ≃ Mask n where
  toFun t i := (s i == t i)
  invFun t i := (s i == t i)
  left_inv t := by funext i; change ((s i == (s i == t i)) = t i); cases s i <;> cases t i <;> rfl
  right_inv t := by funext i; change ((s i == (s i == t i)) = t i); cases s i <;> cases t i <;> rfl

private lemma act_comp {n : ℕ} (s t : Mask n) (p : Cube n × Cube n) :
    act t (act s p) = act (toggle s t) p := by
  ext i <;> cases hs : s i <;> cases ht : t i <;> simp [act, exchange, toggle, choose, hs, ht]

private noncomputable def pr {n : ℕ} (F : Cube n × Cube n → ℂ) (p : Cube n × Cube n) :=
  mean fun s : Mask n ↦ F (act s p)

private lemma pr_invar {n : ℕ} (F : Cube n × Cube n → ℂ) (s : Mask n) (p : Cube n × Cube n) :
    pr F (act s p) = pr F p := by
  unfold pr
  exact 𝓙                    (toggle s) _ _ (fun t ↦ congrArg F (act_comp s t p))

private lemma conj_mean {A : Type} [Fintype A] (f : A → ℂ) : conj (mean f) = mean (fun a ↦ conj (f a)) := by
  simp [mean, 𝒥                             ]

private lemma re_mean {A : Type} [Fintype A] [Nonempty A] (f : A → ℂ) : (mean f).re = mean (fun a ↦ (f a).re) := by
  simp [mean, 𝒥                             , div_eq_mul_inv]

private lemma mean_comm {A B K : Type} [Fintype A] [Fintype B] [AddCommMonoid K] [Module ℚ≥0 K]
    (f : A → B → K) : (mean fun a ↦ mean (f a)) = mean (fun b ↦ mean (fun a ↦ f a b)) :=
  𝔖                  ..

private lemma pr_energy {n : ℕ} (F : Cube n × Cube n → ℂ) :
    mean (fun p ↦ 𝒞              (pr F p)) = (mean fun p ↦ conj (F p) * pr F p).re := by
  rw [re_mean]
  have hcross : (mean fun p ↦ conj (pr F p) * pr F p) = mean (fun p ↦ conj (F p) * pr F p) := by
    calc
      _ = mean (fun p ↦ mean (fun s ↦ conj (F (act s p)) * pr F p)) := by
        congr 1
        funext p
        calc
          _ = (mean fun s ↦ conj (F (act s p))) * pr F p := by rw [← conj_mean]; rfl
          _ = _ := 𝕗                 ..
      _ = mean (fun s ↦ mean (fun p ↦ conj (F (act s p)) * pr F p)) := mean_comm _
      _ = _ := by
        rw [← 𝓀                    (ι := Mask n) (mean fun p ↦ conj (F p) * pr F p)]
        apply 𝒷                   rfl
        intro s _
        apply 𝓙                    (exchange s)
        intro p
        change _ = conj (F (act s p)) * pr F (act s p)
        rw [pr_invar]
  have hh := congrArg 𝔑          hcross
  simpa only [re_mean, ← 𝔛                              , 𝓺                ] using hh

private lemma mixed_pr {n : ℕ} (u v : Cube n → ℂ) :
    stat u v = (mean fun p : Cube n × Cube n ↦
      conj (u p.1 * v p.2) * mix u v p.1 p.2).re := pr_energy (fun p ↦ u p.1 * v p.2)

private lemma normalized_test {n : ℕ} (f : Cube n → ℂ) (M : ℝ)
    (h : ∀ P : Fin n → ZMod 3 → ℂ, (∀ i, energy (P i) ≤ 3) →
       𝒞              (mean fun x ↦ f x * ∏ i, P i (x i)) ≤ M) :
    2 * stat f f ≤ twonorm f ^ 2 + M * twonorm f := by
  let d := (3:ℝ)^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : (𝒽            (Cube n) : ℝ) = d := by simp [Cube,d]
  have ht : testing f (M*d) := by
    intro P hP
    let k : ℂ := 𝒰         3
    have hk : 𝒞              k = 3 := by simp [k, 𝓫                    , 𝓸                 ]
    let Q (i : Fin n) (a : ZMod 3) := k * P i a
    have hQ (i : Fin n) : energy (Q i) ≤ 3 := by
      simp only [Q, energy, 𝓎                 , hk, ← 𝒯             ]
      linarith [show (∑ x, 𝒞              (P i x)) ≤ 1 from hP i]
    have hh := h Q hQ
    simp only [mean, 𝒥                             , Q, 𝓛                      ,
      𝔚                , 𝒹               , 𝒿               ] at hh
    have he : (∑ x : Cube n, f x * (k ^ n * ∏ i, P i (x i))) =
        k ^ n * (∑ x, f x * ∏ i, P i (x i)) := by
      rw [𝒯             ]
      apply 𝒩                rfl
      intro x _
      ring
    rw [he, 𝕊                 , 𝓎                 , map_pow, hk] at hh
    have hnorm : 𝒞              (𝒽            (Cube n) : ℂ) = d*d := by
      change 𝒞              ((𝒽            (Cube n) : ℝ) : ℂ) = _
      rw [𝓫                    , hc]
    rw [hnorm] at hh
    apply le_of_mul_le_mul_left (a := d) _ hd
    have := (div_le_iff₀ (mul_pos hd hd)).mp hh
    dsimp [d] at *
    linarith
  have hh := strong_product_test f (M*d) ht
  have hstat : stat f f = pair f f / (d*d) := by
    simp [stat, pair, mean, 𝒥                             , d]
  have htwo : twonorm f = energy f/d := by simp [twonorm, energy, mean, 𝒥                             , d]
  rw [hstat, htwo]
  field_simp
  nlinarith

private lemma mean_prod {A B K : Type} [Fintype A] [Fintype B] [Field K] [CharZero K]
    (F : A × B → K) : mean F = mean (fun a ↦ mean (fun b ↦ F (a,b))) := by
  simp [mean, 𝒥                             , 𝒲                    ,
    ← 𝓰             , div_div, mul_comm]

private lemma mean_factors {A K : Type} [Fintype A] [Field K] [CharZero K] {n : ℕ}
    (P : Fin n → A → K) :
    (mean fun x : Fin n → A ↦ ∏ i, P i (x i)) = ∏ i, mean (P i) := by
  classical
  simp only [mean, 𝒥                             , 𝖎                      ,
    𝔚                , 𝒹               , 𝒿               , 𝔃               , 𝓲               , 𝓐           ]

private lemma inner_bound {A : Type} [Fintype A] (f g : A → ℂ) :
    𝒞              (mean fun x ↦ f x * g x) ≤
      (mean fun x ↦ 𝒞              (f x)) * mean (fun x ↦ 𝒞              (g x)) := by
  have ha : ‖mean fun x ↦ f x * g x‖ ≤ mean fun x ↦ ‖f x‖ * ‖g x‖ := by
    simp only [mean, 𝒥                             , norm_div, 𝕯                   ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa [norm_mul] using norm_sum_le (𝒦           : Finset A) (fun x ↦ f x * g x)
  have hb := 𝖀                              𝒦           (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖)
  rw [← 𝓵              ]
  apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
  simp only [mean, 𝒥                             , div_pow, div_mul_div_comm, sq (𝒽            A : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [𝓵              ] using hb

private def probe {n : ℕ} (P : Fin n → ZMod 3 → ℂ) : Prop := ∀ i, energy (P i) ≤ 3
private noncomputable def corr {n : ℕ} (f : Cube n → ℂ) (P : Fin n → ZMod 3 → ℂ) :=
  𝒞              (mean fun x ↦ f x * ∏ i, P i (x i))

private lemma mnorm {P : ZMod 3 → ℂ} (h : energy P ≤ 3) :
    (mean fun x ↦ 𝒞              (P x)) ≤ 1 := by
  simp [mean, 𝒥                             , 𝓹        , div_le_iff₀, energy] at *
  linarith

private lemma probe_norm {n : ℕ} {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    (mean fun x : Cube n ↦ 𝒞              (∏ i, P i (x i))) ≤ 1 := by
  simp only [map_prod]
  rw [mean_factors (fun i a ↦ 𝒞              (P i a))]
  exact 𝓩                  (fun _ _ ↦ 𝓱                    (fun _ _ ↦ 𝓁                     _))
    (fun i _ ↦ mnorm (hp i))

private lemma corr_le {n : ℕ} (f : Cube n → ℂ) {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    corr f P ≤ twonorm f := (inner_bound f _).trans (mul_le_of_le_one_right
      (𝓱                    (fun _ _ ↦ 𝓁                     _)) (probe_norm hp))

private noncomputable def score {n : ℕ} (f : Cube n → ℂ) : ℝ :=
  sSup ((corr f) '' {P | probe P})

private lemma corr_score {n : ℕ} (f : Cube n → ℂ) {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    corr f P ≤ score f := by
  unfold score
  apply le_csSup _ (Set.mem_image_of_mem _ hp)
  exact ⟨twonorm f, fun _ ⟨Q,hQ,h⟩ ↦ h ▸ corr_le f hQ⟩

private lemma score_le {n : ℕ} (f : Cube n → ℂ) {m : ℝ}
    (h : ∀ P, probe P → corr f P ≤ m) : score f ≤ m := by
  unfold score
  apply csSup_le
  · exact ⟨_,fun _ _ ↦ 0, by simp [probe, energy], rfl⟩
  · rintro _ ⟨P,hP,rfl⟩
    exact h P hP

private lemma score_sound {n : ℕ} (f : Cube n → ℂ) :
    2 * stat f f ≤ twonorm f ^ 2 + score f * twonorm f :=
  normalized_test f (score f) (fun _ ↦ corr_score f)

private def rest {n : ℕ} (s : Mask n) (z : Cube n) (f : Cube n → ℂ) :=
  fun x ↦ f (choose s x z)

private lemma split_mean {n : ℕ} (s : Mask n) (f : Cube n → ℂ) (P : Fin n → ZMod 3 → ℂ) :
    (mean fun x ↦ f x * ∏ i, P i (x i)) = mean (fun z : Cube n ↦
       (∏ i, if s i then 1 else P i (z i)) *
       mean (fun x : Cube n ↦ rest s z f x * ∏ i, if s i then P i (x i) else 1)) := by
  let F (p : Cube n × Cube n) := f p.1 * ∏ i, P i (p.1 i)
  have he : mean F = mean (fun p ↦ F (exchange s p)) :=
    (𝓙                    (exchange s) _ _ (fun _ ↦ rfl)).symm
  rw [mean_prod F, mean_prod (fun p ↦ F (exchange s p))] at he
  simp only [F, 𝓀                   ] at he
  rw [he, mean_comm]
  apply 𝒷                   rfl
  intro z _
  rw [𝒳                ]
  apply 𝒷                   rfl
  intro x _
  change f (choose s x z) * (∏ i, P i (choose s x z i)) = _ * (f (choose s x z) * _)
  rw [mul_left_comm]
  congr 1
  rw [← 𝓛                      ]
  apply 𝓭                 rfl
  intro i _
  cases h : s i <;> simp [choose, h]

private lemma masked_probe {n : ℕ} {P : Fin n → ZMod 3 → ℂ} (hp : probe P) (s : Mask n) :
    probe (fun i a ↦ if s i then P i a else 1) := by
  intro i
  cases hs : s i <;> simp [hs, energy]
  exact hp i

private lemma score_restr {n : ℕ} (f : Cube n → ℂ) (s : Mask n) :
    score f ≤ mean (fun z ↦ score (rest s z f)) := by
  apply score_le
  intro P hP
  unfold corr
  rw [split_mean s]
  apply (inner_bound _ _).trans
  have hfrozen : (mean fun z : Cube n ↦ 𝒞              (∏ i, if s i then 1 else P i (z i))) ≤ 1 := by
    let Q (i : Fin n) (a : ZMod 3) : ℂ := if s i then 1 else P i a
    have hq : probe Q := by
      intro i
      by_cases hs : s i = true
      · simp [Q, hs, energy]
      · simpa [Q, hs] using hP i
    exact probe_norm (P := Q) hq
  apply le_trans (mul_le_of_le_one_left (𝓱                    (fun _ _ ↦ 𝓁                     _)) hfrozen)
  apply 𝒶                      
  intro z _
  exact corr_score (rest s z f) (P := fun i a ↦ if s i then P i a else 1) (masked_probe hP s)

private lemma rest_corr {n : ℕ} (f : Cube n → ℂ) (s : Mask n) (z : Cube n)
    {P : Fin n → ZMod 3 → ℂ} (hp : probe P) :
    corr (rest s z f) P ≤ 𝒞              (mean fun x ↦
      rest s z f x * ∏ i, if s i then P i (x i) else 1) := by
  unfold corr
  rw [split_mean s]
  have e (w x : Cube n) : rest s w (rest s z f) x = rest s z f x := by
    unfold rest
    congr 1
    funext i
    cases hs : s i <;> simp [choose, hs]
  simp_rw [e]
  apply (inner_bound _ _).trans
  rw [show ∀ c : ℝ, (mean fun _ : Cube n ↦ c) = c from 𝓀                   ]
  apply mul_le_of_le_one_left (𝓁                     _)
  let Q (i : Fin n) (a : ZMod 3) : ℂ := if s i then 1 else P i a
  have hq : probe Q := by
    intro i
    by_cases hs : s i = true
    · simp [Q, hs, energy]
    · simpa [Q, hs] using hp i
  exact probe_norm (P := Q) hq
private noncomputable def mass {n : ℕ} {A : Type} [Fintype A]
    (p : A → ℝ) (F : (Fin n → A) → ℝ) : ℝ :=
  ∑ x, (∏ i, (p (x i) : ℝ)) * F x

private noncomputable def uniform (A : Type) [Fintype A] (_ : A) : ℝ := (𝒽            A : ℝ)⁻¹

private lemma mass_uniform {n : ℕ} {A : Type} [Fintype A] (F : (Fin n → A) → ℝ) :
    mass (uniform A) F = 𝔼 x, F x := by
  simp [mass, uniform, 𝒥                             ,
    div_eq_inv_mul, ← 𝒯             ]

private lemma mass_pair {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (F : (Fin n → A) → (Fin n → B) → ℝ) :
    (mass p fun x ↦ mass q (F x)) =
    mass (fun t : A × B ↦ p t.1 * q t.2) (fun t ↦ F (fun i ↦ (t i).1) (fun i ↦ (t i).2)) := by
  classical
  unfold mass
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ B)
  symm
  calc
    _ = ∑ t : (Fin n → A) × (Fin n → B), (∏ i, (p (t.1 i) : ℝ)) *
          ((∏ i, (q (t.2 i) : ℝ)) * F t.1 t.2) := by
      apply 𝓈                 e
      intro t
      simp [e, 𝓛                      , mul_assoc]
    _ = _ := by simp [𝒲                    , 𝒯             ]

private noncomputable def pushed {A B : Type} [Fintype A] [DecidableEq B]
    (p : A → ℝ) (u : A → B) (b : B) := ∑ a, if u a = b then p a else 0

private lemma mass_map {n : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (u : A → B) (F : (Fin n → B) → ℝ) :
    mass p (fun a ↦ F (fun i ↦ u (a i))) = mass (pushed p u) F := by
  classical
  unfold mass pushed
  simp_rw [𝔃               , 𝓉             ]
  rw [𝒾              ]
  apply 𝒩                rfl
  intro x _
  let y : (Fin n → B) := fun i ↦ u (x i)
  change _ = ∑ b : (Fin n → B), (∏ i, if y i = b i then (p (x i) : ℝ) else 0) * F b
  simp_rw [𝔳                    , ← funext_iff, ite_mul, zero_mul]
  simp [y]

private noncomputable def coin (p : ℝ) (b : Bool) := if b then p else 1-p
private noncomputable def weight (p : ℝ) {n : ℕ} (J : Finset (Fin n)) :=
  p ^ J.card * (1-p) ^ (n-J.card)

private def encode {n : ℕ} : Finset (Fin n) ≃ Mask n where
  toFun J i := decide (i ∈ J)
  invFun s := 𝒦.filter           (fun i ↦ s i = true)
  left_inv J := by ext i; simp
  right_inv s := by funext i; simp

private lemma coin_subsets {n : ℕ} (p : ℝ) (F : Mask n → ℝ) :
    mass (coin p) F = ∑ J : Finset (Fin n), weight p J * F (encode J) := by
  classical
  symm
  apply 𝓈                 encode
  intro J
  congr 1
  have hf : 𝒦.filter           (fun i : Fin n ↦ i ∉ J) = Jᶜ := by ext; simp
  change _ = ∏ i : Fin n, if decide (i ∈ J) then p else 1-p
  simp [weight, 𝔥              , hf, 𝓮                ]

private noncomputable def rr {n : ℕ} (p : ℝ) (F : (Cube n → ℂ) → ℝ) (f : Cube n → ℂ) :=
  mass (coin p) (fun s ↦ mean (fun z ↦ F (rest s z f)))

private def joint : (Bool × ZMod 3) × (Bool × ZMod 3) → Bool × ZMod 3
  | ((s,a),(t,b)) => (s && t, if s then b else a)

/- Successive independent restrictions retain each coordinate with probability p*q. -/
private lemma rr_comp {n : ℕ} (p q : ℝ) (F : (Cube n → ℂ) → ℝ) (f : Cube n → ℂ) :
    rr p (rr q F) f = rr (p*q) F f := by
  let μ (r : ℝ) (v : Bool × ZMod 3) := coin r v.1 * uniform (ZMod 3) v.2
  have h (x : Bool × ZMod 3) :
      pushed (fun t : (Bool × ZMod 3) × (Bool × ZMod 3) ↦ μ p t.1 * μ q t.2) joint x =
      μ (p*q) x := by
    obtain ⟨s,a⟩ := x
    cases s <;> simp [pushed, 𝒲                    , joint, μ, coin,
      uniform, 𝓹        , Prod.ext_iff, 𝓆                     ]
    all_goals ring
  let F' (x : Fin n → Bool × ZMod 3) := F (rest (fun i ↦ (x i).1) (fun i ↦ (x i).2) f)
  have packed (r : ℝ) (G : (Cube n → ℂ) → ℝ) (g : Cube n → ℂ) :
      rr r G g = mass (μ r) (fun t ↦ G (rest (fun i ↦ (t i).1) (fun i ↦ (t i).2) g)) := by
    unfold rr
    simp_rw [show ∀ H : Cube n → ℝ, mean H = mass (uniform _) H from fun H ↦ (mass_uniform H).symm]
    exact mass_pair ..
  rw [packed p, packed (p*q)]
  simp_rw [packed q]
  rw [mass_pair]
  have he (x : Fin n → (Bool × ZMod 3) × (Bool × ZMod 3)) :
      rest (fun i ↦ (x i).2.1) (fun i ↦ (x i).2.2)
        (rest (fun i ↦ (x i).1.1) (fun i ↦ (x i).1.2) f) = rest
        (fun i ↦ (joint (x i)).1) (fun i ↦ (joint (x i)).2) f := by
    funext y
    unfold rest
    congr 1
    funext i
    have helper (s t : Bool) (a b c : ZMod 3) :
        (if s then (if t then c else b) else a) =
          (if (joint ((s,a),(t,b))).1 then c else (joint ((s,a),(t,b))).2) := by
      cases s <;> cases t <;> rfl
    exact helper _ _ _ _ _
  simp_rw [he]
  exact (mass_map _ joint F').trans (congrArg (fun density ↦ mass density F') (funext h))

private lemma rr_mono {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {F G : (Cube n → ℂ) → ℝ} (h : ∀ g, F g ≤ G g) (f : Cube n → ℂ) :
    rr p F f ≤ rr p G f := by
  apply 𝒬                
  intro s _
  apply mul_le_mul_of_nonneg_left
  · exact 𝒶                       (fun z _ ↦ h _)
  · apply 𝓨                 
    intro i _
    cases hb : s i <;> simp [coin, h0, sub_nonneg.mpr h1]

private lemma rr_const {n : ℕ} (p c : ℝ) (f : Cube n → ℂ) : rr p (fun _ ↦ c) f = c := by
  simp [rr, mean, coin_subsets, ← 𝓉             ,
    show (∑ J : Finset (Fin n), weight p J) = 1 from (Green17BklmR1.bernoulli_subset_moments n p).1]

private lemma score_thin {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (f : Cube n → ℂ) : rr p score f ≤ rr (p*q) score f := by
  rw [← rr_comp]
  apply rr_mono hp hp1
  intro g
  rw [← rr_const q (score g) g]
  unfold rr
  apply 𝒬                
  intro s _
  apply mul_le_mul_of_nonneg_left
  · change (mean fun _ : Cube n ↦ score g) ≤ _
    rw [show (mean fun _ : Cube n ↦ score g) = score g from 𝓀                    _]
    exact score_restr g s
  · apply 𝓨                 
    intro i _
    cases hb : s i <;> simp [coin, hq, sub_nonneg.mpr hq1]

private def realLift {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℂ := f x

private lemma real_stat {n : ℕ} (f : Cube n → ℝ) :
    stat (realLift f) (realLift f) = mean (fun x ↦ mean (fun y ↦ mean (fun s : Mask n ↦
      f x * f y * f (choose s y x) * f (choose s x y)))) := by
  rw [mixed_pr, mean_prod, re_mean]
  apply 𝒷                   rfl
  intro x _
  rw [re_mean]
  apply 𝒷                   rfl
  intro y _
  unfold mix
  rw [show ∀ (c : ℂ) (g : Mask n → ℂ), c * mean g = mean (fun s ↦ c * g s) from
    fun c g ↦ 𝒳                 _ _ _, re_mean]
  apply 𝒷                   rfl
  intro s _
  simp [realLift, mul_assoc, mul_comm, mul_left_comm]

private lemma encode_choose {n : ℕ} (J : Finset (Fin n)) (x z : Cube n) :
    choose (encode J) x z = InverseRestriction.sub J x z := by
  funext i
  simp [choose, encode, InverseRestriction.sub]

private lemma rr_stat {n : ℕ} (α : ℝ) (f : Cube n → ℝ) :
    InverseRestriction.swap α f = rr α (fun g ↦ stat g g) (realLift f) := by
  unfold InverseRestriction.swap rr
  rw [coin_subsets]
  apply 𝒩                rfl
  intro J _
  congr 1
  have e (z) : rest (encode J) z (realLift f) =
      realLift (fun x ↦ f (InverseRestriction.sub J x z)) := by
    funext x
    simp [rest, realLift, encode_choose]
  simp_rw [e, real_stat]
  simp only [mean, 𝒥                             , ← 𝓰             , div_div, 𝓲               ,
    𝒿               , 𝓹        , 𝔙                , 𝓐           , 𝓍             , ← mul_pow]
  norm_num
  rfl

private lemma rr_score_good {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    rr d score (realLift f) ≤ InverseRestriction.hit d f + d^2 := by
  classical
  unfold rr InverseRestriction.hit
  rw [coin_subsets]
  have hc : (∑ J : Finset (Fin n), weight d J) = 1 := (Green17BklmR1.bernoulli_subset_moments n d).1
  have hinner (J : Finset (Fin n)) : (mean fun z ↦ score (rest (encode J) z (realLift f))) ≤
      (InverseRestriction.good d f J).ncard / (3:ℝ)^n + d^2 := by
    let A := 𝒦.filter           (fun x ↦ x ∈ InverseRestriction.good d f J)
    have ha : (InverseRestriction.good d f J).ncard = A.card := by
      rw [← 𝔒                   ]
      congr 1
      ext
      simp [A]
    calc
      _ ≤ mean (fun z : Cube n ↦ (if z ∈ A then 1 else 0) + d^2) := by
        apply 𝒶                      
        intro z _
        by_cases hz : z ∈ A
        · simp only [if_pos hz]
          have hu : twonorm (rest (encode J) z (realLift f)) ≤ 1 := by
            rw [← 𝓀                    (ι := Cube n) (1:ℝ)]
            apply 𝒶                      
            intro x _
            change 𝒞              (f _) ≤ 1
            rw [𝓫                    , ← sq]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hf _) 2
          exact (score_le _ (fun _ ↦ corr_le _)).trans (by linarith [sq_nonneg d])
        · simp only [if_neg hz, zero_add]
          apply score_le
          intro P hP
          apply (rest_corr (realLift f) (encode J) z (P := P) hP).trans
          rw [← 𝓵              ]
          apply pow_le_pow_left₀ (norm_nonneg _)
          apply le_of_not_ge
          intro hp
          apply hz
          apply 𝒢.mpr                
          refine ⟨𝒪               _, P, ?_, ?_⟩
          · intro i
            simpa only [𝓵              , energy, 𝓹        ] using hP i
          · unfold rest at hp
            simp_rw [encode_choose] at hp
            simpa [mean, 𝒥                             , Cube, encode,
              realLift, 𝔥              , InverseRestriction.sub] using hp
      _ = _ := by
        simp [mean, 𝒻                        ,
          𝒥                             , ha, Cube]
  calc
    _ ≤ ∑ J : Finset (Fin n), weight d J * (((InverseRestriction.good d f J).ncard:ℝ)/3^n+d^2) := by
      apply 𝒬                
      intro J _
      exact mul_le_mul_of_nonneg_left (hinner J) (mul_nonneg (pow_nonneg hd _) (pow_nonneg (sub_nonneg.mpr hd1) _))
    _ = _ := by simp only [mul_add, 𝓆                     , ← 𝓉             , hc, one_mul]; rfl

private lemma mean_pair {A K : Type} [Fintype A] [Field K] [CharZero K] (F : A → A → K) :
    (mean fun x ↦ mean (F x)) = mean (fun p : A × A ↦ F p.1 p.2) := (mean_prod (fun p : A × A ↦ F p.1 p.2)).symm

private lemma mean_choose {n : ℕ} {K : Type} [Field K] [CharZero K] (s : Mask n) (F : Cube n → K) :
    (mean fun x : Cube n ↦ mean fun z : Cube n ↦ F (choose s x z)) = mean F := by
  rw [mean_pair]
  have hh := 𝓙                    (exchange s)
    (fun p : Cube n × Cube n ↦ F (choose s p.1 p.2)) (fun p ↦ F p.1) (fun _ ↦ rfl)
  apply hh.trans
  change (mean (fun p : Cube n × Cube n ↦ F p.1)) = mean F
  rw [mean_prod (fun p : Cube n × Cube n ↦ F p.1)]
  simp only [mean, 𝓀                   ]

private noncomputable def gram {n : ℕ} (s : Mask n) (u : Cube n → ℂ) (x y : Cube n) :=
  mean fun z : Cube n ↦ conj (u (choose s z x)) * u (choose s z y)

/- For a fixed cut, the mixed fourth moment is an inner product of two Gram matrices. -/
private lemma stat_gram {n : ℕ} (a b : Cube n → ℂ) : stat a b =
    (mean fun s : Mask n ↦ mean fun x : Cube n ↦ mean fun y : Cube n ↦
      gram s a x y * conj (gram s b x y)).re := by
  rw [mixed_pr]
  apply congrArg 𝔑         
  let V (s : Mask n) (x y : Cube n) :=
    conj (a x * b y) * (a (choose s x y) * b (choose s y x))
  have hs : (mean fun p : Cube n × Cube n ↦ conj (a p.1 * b p.2) * mix a b p.1 p.2) =
      mean (fun s : Mask n ↦ mean fun x : Cube n ↦ mean fun y : Cube n ↦ V s x y) := by
    unfold mix
    simp only [mean, 𝒳                ]
    rw [𝔖                 ]
    apply 𝒷                   rfl
    intro s _
    exact mean_prod _
  rw [hs]
  apply 𝒷                   rfl
  intro s _
  have hV (z w x y : Cube n) : V s (choose s z x) (choose s w y) =
      (conj (a (choose s z x)) * a (choose s z y)) *
        conj (conj (b (choose s w x)) * b (choose s w y)) := by
    have h (u v x y : Cube n) : choose s (choose s u x) (choose s v y) = choose s u y := by
      funext i
      cases hi : s i <;> simp [choose, hi]
    simp [V, h, mul_assoc, mul_comm, mul_left_comm]
  let G (x y z w : Cube n) := V s (choose s z x) (choose s w y)
  have ha (x y : Cube n) : gram s a x y * conj (gram s b x y) =
      mean (fun z ↦ mean (fun w ↦ G x y z w)) := by
    unfold gram
    rw [conj_mean, 𝔀                        ]
    exact congrArg mean (funext (fun z ↦ congrArg mean (funext (fun w ↦ (hV z w x y).symm))))
  simp_rw [ha]
  have hab (x y z : Cube n) : (mean fun w ↦ G x y z w) = mean (fun w ↦ V s (choose s z x) (choose s w y)) := rfl
  simp_rw [hab]
  have htail (a : Cube n) : (mean fun y : Cube n ↦ mean fun w : Cube n ↦ V s a (choose s w y)) =
      mean (V s a) := by rw [mean_comm]; exact mean_choose s (V s a)
  symm
  calc
    _ = mean (fun x : Cube n ↦ mean fun z : Cube n ↦ mean (V s (choose s z x))) := by
      apply 𝒷                   rfl
      intro x _
      rw [mean_comm (fun y z ↦ mean fun w ↦ V s (choose s z x) (choose s w y))]
      simp only [htail]
    _ = _ := by rw [mean_comm]; exact mean_choose s (fun a ↦ mean (V s a))

private lemma stat_mixed_le {n : ℕ} (a b : Cube n → ℂ) :
    2 * stat a b ≤ stat a a + stat b b := by
  simp only [stat_gram, re_mean, mean, 𝒳                , ← 𝒻                        ]
  repeat' apply 𝒶                      ; intro _ _
  rw [𝓽               , 𝓽               , 𝓺                , 𝓺                ]
  rename_i s _ x _ y _
  have hh := 𝓁                     (gram s a x y - gram s b x y)
  rw [𝕆                 ] at hh
  linarith

private noncomputable def innerC {n : ℕ} (a b : Cube n → ℂ) := mean (fun x ↦ conj (a x) * b x)

private lemma cut_inner {n : ℕ} (f : Cube n → ℂ) : (mean fun s : Mask n ↦ mean fun z : Cube n ↦
    mean fun w : Cube n ↦ 𝒞              (innerC (rest s z f) (rest s w f))) = stat f f := by
  rw [stat_gram]
  simp only [re_mean, 𝓽               , 𝓺                ]
  rfl

private lemma cut_norm {n : ℕ} (s : Mask n) (f : Cube n → ℂ) :
    (mean fun z ↦ twonorm (rest s z f)) = twonorm f := by
  unfold twonorm rest
  rw [mean_comm (fun z x ↦ 𝒞              (f (choose s x z)))]
  exact mean_choose s (fun x ↦ 𝒞              (f x))

private def localMask {n : ℕ} (r s : Mask n) : Mask n := fun i ↦ if r i then s i else true

set_option maxHeartbeats 700000 in
private lemma cut_mix {n : ℕ} (f : Cube n → ℂ) (r : Mask n) :
    stat f f ≤ mean (fun z : Cube n ↦ mean fun w : Cube n ↦ stat (rest r z f) (rest r w f)) := by
  let G (p : Cube n × Cube n) := f p.1 * f p.2
  let L (p : Cube n × Cube n) := mean (fun s : Mask n ↦ G (act (localMask r s) p))
  have hinv (p : Cube n × Cube n) : pr L p = pr G p := by
    unfold pr L
    rw [mean_comm]
    trans mean (fun _ : Mask n ↦ mean (fun t : Mask n ↦ G (act t p)))
    · apply 𝒷                   rfl
      intro s _
      exact 𝓙                    (toggle (localMask r s)) _ _ (fun t ↦ by
        rw [act_comp]; congr 2; funext i; simp [toggle, eq_comm])
    · exact 𝓀                    _
  have he : stat f f ≤ mean (fun p ↦ 𝒞              (L p)) := by
    change (mean fun p ↦ 𝒞              (pr G p)) ≤ _
    calc
      _ ≤ mean (fun p ↦ mean (fun s ↦ 𝒞              (L (act s p)))) := by
        apply 𝒶                      
        intro p _
        rw [← hinv]
        exact normSq_mean _
      _ = _ := by
        rw [mean_comm, ← 𝓀                    (ι := Mask n) (mean fun p ↦ 𝒞              (L p))]
        apply 𝒷                   rfl
        intro s _
        exact 𝓙                    (exchange s) _ _ (fun _ ↦ rfl)
  apply he.trans_eq
  have h (z w x y : Cube n) : mix (rest r z f) (rest r w f) x y =
      L (choose r x z,choose r y w) := by
    apply 𝒷                   rfl
    intro s _
    unfold rest G
    congr 2 <;> funext i <;> cases hr : r i <;> cases hs : s i <;> simp [act,exchange,localMask,choose,hr,hs]
  unfold stat
  simp_rw [mean_prod (fun p : Cube n × Cube n ↦ 𝒞              (mix _ _ p.1 p.2)), h]
  rw [mean_prod (fun p ↦ 𝒞              (L p))]
  symm
  calc
    _ = mean (fun z : Cube n ↦ mean fun x : Cube n ↦ mean fun y : Cube n ↦
          𝒞              (L (choose r x z,y))) := by
      apply 𝒷                   rfl
      intro z _
      rw [mean_comm (fun w x ↦ mean fun y ↦ 𝒞              (L (choose r x z, choose r y w)))]
      apply 𝒷                   rfl
      intro x _
      rw [mean_comm]
      exact mean_choose r (fun y ↦ 𝒞              (L (choose r x z,y)))
    _ = _ := by rw [mean_comm]; exact mean_choose r (fun x ↦ mean fun y ↦ 𝒞              (L (x,y)))

private def phase : Bool × Bool → ℂ
  | (false,false) => 1
  | (false,true) => -1
  | (true,false) => Complex.I
  | (true,true) => -Complex.I

private lemma phase_unit (j : Bool × Bool) : 𝒞              (phase j) = 1 := by
  obtain ⟨x,y⟩ := j
  cases x <;> cases y <;> simp [phase]

private lemma phase_quad (x y z : ℂ) :
    (mean fun j ↦ 𝒞              (x + 2 * phase j * y + (phase j)^2 * z)) =
    𝒞              x + 4 * 𝒞              y + 𝒞              z := by
  simp [mean, 𝒥                             , 𝒲                    ,
    phase, 𝓾                   , 𝕷             , 𝕸             , 𝓯             , 𝕜             ]
  ring

private lemma phase_second (x : ℝ) (y : ℂ) : (mean fun j ↦ (x + 2 * ((phase j)*y).re)^2) =
    x^2 + 2 * 𝒞              y := by
  simp [mean, 𝒥                             , 𝒲                    , phase,
    𝓾                   , 𝓯             ]
  ring

private def blend {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) (x : Cube n) := a x + c * b x
private def scale {n : ℕ} (c : ℂ) (a : Cube n → ℂ) (x : Cube n) := c * a x

private lemma mix_blend_left {n : ℕ} (c : ℂ) (a b h : Cube n → ℂ) (x y : Cube n) :
    mix (blend c a b) h x y = mix a h x y + c * mix b h x y := by
  simp only [mix, blend, mean, add_mul, mul_assoc, 𝒻                        , 𝒳                ]

private lemma mix_blend {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) (x y : Cube n) :
    mix (blend c a b) (blend c a b) x y = mix a a x y + 2*c*mix a b x y + c^2 * mix b b x y := by
  rw [mix_blend_left, mix_comm a, mix_comm b, mix_blend_left, mix_blend_left, mix_comm b a]
  ring

private lemma stat_blend {n : ℕ} (a b : Cube n → ℂ) :
    (mean fun j ↦ stat (blend (phase j) a b) (blend (phase j) a b)) =
    stat a a + 4*stat a b + stat b b := by
  unfold stat
  rw [mean_comm]
  simp only [mix_blend, phase_quad, mean, ← 𝒳                , 𝒻                        ]

private lemma norm_blend {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) : twonorm (blend c a b) =
    twonorm a + 𝒞              c * twonorm b + 2 * (c * innerC a b).re := by
  have h (u v : ℂ) : 𝒞              (u + c*v) = 𝒞              u +
      𝒞              c * 𝒞              v + 2*(c*(conj u*v)).re := by
    rw [𝔔                 , 𝓎                 ]
    simp [𝓯             , 𝕜             , 𝕵              , 𝕶              ]
    ring
  have he : (mean fun x ↦ (c * (conj (a x) * b x)).re) = (c * innerC a b).re := by
    rw [← re_mean]
    exact congrArg 𝔑          (𝒳                 _ _ _).symm
  simp only [twonorm, blend, h, mean, 𝒻                        , ← 𝒳                ]
  unfold mean at he
  rw [he]

private lemma norm_blend_second {n : ℕ} (a b : Cube n → ℂ) :
    (mean fun j ↦ twonorm (blend (phase j) a b)^2) =
    (twonorm a + twonorm b)^2 + 2*𝒞              (innerC a b) := by
  simp only [norm_blend, phase_unit, one_mul, phase_second]

private lemma norm_add_le (x y : ℂ) : 𝒞              (x+y) ≤ 2*(𝒞              x + 𝒞              y) := by
  rw [𝔔                 ]
  have h := 𝓁                     (x-y)
  rw [𝕆                 ] at h
  linarith

private lemma blend_bound {n : ℕ} (c : ℂ) (a b : Cube n → ℂ) :
    twonorm (blend c a b) ≤ 2 * (twonorm a + 𝒞              c * twonorm b) := by
  simp only [twonorm, mean, 𝒳                , ← 𝒻                        ]
  apply 𝒶                      
  intro x _
  simpa only [blend, 𝓎                 ] using norm_add_le (a x) (c * b x)

private lemma norm_scale {n : ℕ} (c : ℂ) (a : Cube n → ℂ) :
    twonorm (scale c a) = 𝒞              c * twonorm a := by
  simp only [twonorm, scale, mean, 𝓎                 , 𝒳                ]

private lemma mix_scale {n : ℕ} (c d : ℂ) (a b : Cube n → ℂ) (x y : Cube n) :
    mix (scale c a) (scale d b) x y = (c*d) * mix a b x y := by
  unfold mix scale
  rw [𝒳                ]
  apply 𝒷                   rfl
  intro s _
  ring

private lemma stat_scale {n : ℕ} (c d : ℂ) (a b : Cube n → ℂ) :
    stat (scale c a) (scale d b) = (𝒞              c * 𝒞              d) * stat a b := by
  simp only [stat, mix_scale, 𝓎                 , mean, 𝒳                ]

private lemma inner_scale {n : ℕ} (c d : ℂ) (a b : Cube n → ℂ) :
    innerC (scale c a) (scale d b) = (conj c*d)*innerC a b := by
  unfold innerC scale
  rw [𝒳                ]
  apply 𝒷                   rfl
  intro x _
  simp [mul_comm,mul_assoc,mul_left_comm]

private lemma norm_nn {n : ℕ} (f : Cube n → ℂ) : 0 ≤ twonorm f :=
  𝓱                    (fun _ _ ↦ 𝓁                     _)

private lemma score_nn {n : ℕ} (f : Cube n → ℂ) : 0 ≤ score f :=
  (𝓁                     _).trans (corr_score f (P := fun _ _ ↦ 0) (by simp [probe,energy]))

private lemma rs_nn {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Cube n → ℂ) :
    0 ≤ rr p score f := (rr_const p 0 f) ▸ rr_mono h0 h1 (fun g ↦ score_nn g) f

private lemma score_linear {n : ℕ} (p q : ℂ) (a b : Cube n → ℂ) :
    score (fun x ↦ p*a x + q*b x) ≤
      2*𝒞              p * score a + 2*𝒞              q * score b := by
  apply score_le
  intro P hP
  let v (f : Cube n → ℂ) := mean fun x ↦ f x * ∏ i, P i (x i)
  have ha := corr_score a hP
  have hb := corr_score b hP
  change 𝒞              (v a) ≤ score a at ha
  change 𝒞              (v b) ≤ score b at hb
  have he : v (fun x ↦ p*a x + q*b x) = p*v a + q*v b := by
    simp [v, mean, add_mul, mul_assoc, 𝒻                        , 𝒳                ]
  change 𝒞              (v _) ≤ _
  rw [he]
  have hx := norm_add_le (p * v a) (q * v b)
  simp only [𝓎                 ] at hx
  nlinarith [mul_le_mul_of_nonneg_left ha (𝓁                     p),
    mul_le_mul_of_nonneg_left hb (𝓁                     q)]

private lemma rs_linear {n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (p q : ℂ) (a b : Cube n → ℂ) :
    rr r score (fun x ↦ p*a x + q*b x) ≤
    2*𝒞              p * rr r score a + 2*𝒞              q * rr r score b := by
  simp only [rr, mass, 𝒯             , ← 𝓆                     ]
  apply 𝒬                
  intro s _
  rw [mul_left_comm (2 * 𝒞              p), mul_left_comm (2 * 𝒞              q), ← mul_add]
  apply mul_le_mul_of_nonneg_left
  · simp only [mean, 𝒳                , ← 𝒻                        ]
    apply 𝒶                      
    intro z _
    exact score_linear p q (rest s z a) (rest s z b)
  · apply 𝓨                 
    intro i _
    cases hs : s i <;> simp [coin, h0,sub_nonneg.mpr h1]

/- For equal-energy rows the four phases cancel the terms of odd phase degree.
The surviving mixed swap term is bounded by the induction hypothesis on the sum. -/
private lemma balanced_step {n : ℕ} {p H K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (ih : ∀ f : Cube n → ℂ, stat f f ≤ H*twonorm f^2+K*twonorm f*rr p score f)
    (a b : Cube n → ℂ) (h : twonorm a = twonorm b) :
    6*stat a b ≤ H*(4*twonorm a^2 + 2*𝒞              (innerC a b)) +
      8*K*twonorm a*(rr p score a + rr p score b) := by
  have hpoint (j) : stat (blend (phase j) a b) (blend (phase j) a b) ≤
      H*twonorm (blend (phase j) a b)^2 + 8*K*twonorm a*(rr p score a + rr p score b) := by
    apply (ih _).trans
    apply add_le_add (le_refl _)
    have hn := blend_bound (phase j) a b
    simp only [phase_unit, one_mul, ← h] at hn
    have hs := rs_linear hp hp1 1 (phase j) a b
    simp only [𝕱                 , phase_unit, mul_one, one_mul] at hs
    change rr p score (blend (phase j) a b) ≤ _ at hs
    have hh := mul_le_mul hn hs (rs_nn hp hp1 _) (by nlinarith [norm_nn a])
    nlinarith [mul_le_mul_of_nonneg_left hh hK]
  have hb := 𝒶                       (s := 𝒦          ) (fun j _ ↦ hpoint j)
  change (mean fun j ↦ stat (blend (phase j) a b) (blend (phase j) a b)) ≤ _ at hb
  rw [stat_blend] at hb
  simp only [𝒻                        , ← 𝒳                , 𝓀                   ] at hb
  have hm := norm_blend_second a b
  unfold mean at hm
  rw [hm, ← h] at hb
  nlinarith [stat_mixed_le a b]

private lemma zero_norm {n : ℕ} {a : Cube n → ℂ} (ha : twonorm a = 0) : a = 0 := by
  simp [twonorm, mean, 𝒥                             ] at ha
  have h := (𝖄                                (fun x (_ : x ∈ 𝒦          ) ↦ 𝓁                     (a x))).mp ha
  funext x
  simpa using h x (𝒪               _)

private lemma slices_step {n : ℕ} {p H K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (ih : ∀ f : Cube n → ℂ, stat f f ≤ H*twonorm f^2+K*twonorm f*rr p score f)
    (a b : Cube n → ℂ) :
    6*stat a b ≤ H*(4*(twonorm a * twonorm b) + 2*𝒞              (innerC a b)) +
      16*K*(twonorm b * rr p score a + twonorm a * rr p score b) := by
  have hz (x : Cube n → ℂ) : stat 0 x = 0 ∧ stat x 0 = 0 := by simp [stat, mix, mean]
  have rhs : 0 ≤ H*(4*(twonorm a * twonorm b) + 2*𝒞              (innerC a b)) +
      16*K*(twonorm b * rr p score a + twonorm a * rr p score b) :=
    add_nonneg (mul_nonneg hH (add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (norm_nn a) (norm_nn b)))
      (mul_nonneg (by norm_num) (𝓁                     _))))
      (mul_nonneg (mul_nonneg (by norm_num) hK) (add_nonneg
        (mul_nonneg (norm_nn b) (rs_nn hp hp1 a)) (mul_nonneg (norm_nn a) (rs_nn hp hp1 b))))
  rcases (norm_nn a).eq_or_lt with h | ha
  · exact le_trans (by rw [zero_norm h.symm, (hz b).1, mul_zero]) rhs
  rcases (norm_nn b).eq_or_lt with h | hb
  · exact le_trans (by rw [zero_norm h.symm, (hz a).2, mul_zero]) rhs
  let c : ℂ := 𝒰         (twonorm b)
  let d : ℂ := 𝒰         (twonorm a)
  have hc : 𝒞              c = twonorm b := by simp [c, 𝓫                    , 𝓸                  hb.le]
  have hd : 𝒞              d = twonorm a := by simp [d, 𝓫                    , 𝓸                  ha.le]
  have h := balanced_step hp hp1 hK ih (scale c a) (scale d b) (by rw [norm_scale,norm_scale,hc,hd,mul_comm])
  have hscale (v : Cube n → ℂ) (k : ℂ) : rr p score (scale k v) ≤ 2*𝒞              k * rr p score v := by
    change rr p score (fun x ↦ k*v x) ≤ _
    simpa only [zero_mul, add_zero, 𝕰                  , mul_zero] using rs_linear hp hp1 k 0 v v
  have hm := add_le_add (hscale a c) (hscale b d)
  rw [hc,hd] at hm
  simp only [stat_scale, norm_scale, inner_scale, 𝓎                 , 𝕳                  ,hc,hd] at h
  apply le_of_mul_le_mul_left (a := twonorm b * twonorm a) _ (mul_pos hb ha)
  nlinarith only [h, mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*K*(twonorm b*twonorm a) by positivity)]

private noncomputable def cutAvg {n : ℕ} (f : Cube n → ℂ)
    (F : (Cube n → ℂ) → (Cube n → ℂ) → ℝ) : ℝ :=
  mean fun s : Mask n ↦ mean fun z : Cube n ↦ mean fun w : Cube n ↦ F (rest s z f) (rest s w f)

private lemma cut_le {n : ℕ} (f : Cube n → ℂ) {F G : (Cube n → ℂ) → (Cube n → ℂ) → ℝ}
    (h : ∀ a b, F a b ≤ G a b) : cutAvg f F ≤ cutAvg f G := by
  repeat' apply 𝒶                      ; intro _ _
  exact h _ _

private lemma cut_add {n : ℕ} (f : Cube n → ℂ) (F G : (Cube n → ℂ) → (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ F a b + G a b) = cutAvg f F + cutAvg f G := by
  simp only [cutAvg,mean,𝒻                        ]

private lemma cut_mul {n : ℕ} (f : Cube n → ℂ) (k : ℝ) (F : (Cube n → ℂ) → (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ k * F a b) = k * cutAvg f F := by
  simp only [cutAvg,mean,𝒳                ]

private lemma rr_half {n : ℕ} (f : Cube n → ℂ) (F : (Cube n → ℂ) → ℝ) :
    rr (1/2) F f = mean (fun s ↦ mean (fun z ↦ F (rest s z f))) := by
  have hc : coin (1/2) = uniform Bool := by funext b; cases b <;> norm_num [uniform,coin]
  exact (congrArg (fun p ↦ mass p (fun s ↦ mean (fun z ↦ F (rest s z f)))) hc).trans (mass_uniform _)

private lemma cut_prod {n : ℕ} (f : Cube n → ℂ) (F G : (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ F a * G b) = mean (fun s : Mask n ↦
      (mean fun z ↦ F (rest s z f)) * mean (fun w ↦ G (rest s w f))) := by
  simp only [cutAvg, mean, 𝔀                        ]

private lemma norm_product_avg {n : ℕ} (f : Cube n → ℂ) (F : (Cube n → ℂ) → ℝ) :
    cutAvg f (fun a b ↦ twonorm b * F a) = twonorm f * rr (1/2) F f ∧
    cutAvg f (fun a b ↦ twonorm a * F b) = twonorm f * rr (1/2) F f := by
  constructor
  · simp_rw [mul_comm (twonorm _) (F _)]
    rw [cut_prod, rr_half]
    simp_rw [cut_norm]
    unfold mean
    rw [← 𝕗                , mul_comm]
  · rw [cut_prod, rr_half]
    simp_rw [cut_norm]
    exact (𝒳                 ..).symm

private lemma rr_score_ge {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (g : Cube n → ℂ) :
    score g ≤ rr q score g := by
  rw [← rr_const q (score g) g]
  unfold rr
  apply 𝒬                
  intro s _
  apply mul_le_mul_of_nonneg_left
  · change (mean fun _ : Cube n ↦ score g) ≤ _
    rw [show (mean fun _ : Cube n ↦ score g) = score g from 𝓀                    _]
    exact score_restr g s
  · apply 𝓨                 
    intro i _
    cases hs : s i <;> simp [coin, hq, sub_nonneg.mpr hq1]

/- Average the two-slice inequality over the cut and both frozen assignments. -/
private lemma improvement {n : ℕ} {p H K : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H)
    (hH1 : H ≤ 1/2) (hK : 0 ≤ K)
    (ih : ∀ f : Cube n → ℂ, stat f f ≤ H*twonorm f^2+K*twonorm f*rr p score f)
    (f : Cube n → ℂ) :
    stat f f ≤ ((4/5)*H)*twonorm f^2 + (8*K)*twonorm f*rr ((1/2)*p) score f := by
  have hb := cut_le f (slices_step hp hp1 hK hH ih)
  simp only [cut_mul,cut_add] at hb
  have hs : stat f f ≤ cutAvg f stat := by
    rw [← 𝓀                    (ι := Mask n) (stat f f)]
    exact 𝒶                       (fun s _ ↦ cut_mix f s)
  have hn : cutAvg f (fun a b ↦ twonorm a * twonorm b) = twonorm f ^ 2 := by
    rw [cut_prod]
    simp only [cut_norm, mean, 𝓀                   , sq]
  rw [hn, show cutAvg f (fun a b ↦ 𝒞              (innerC a b)) = stat f f from cut_inner f,
    (norm_product_avg f (rr p score)).1, (norm_product_avg f (rr p score)).2, rr_comp] at hb
  have hm : 0 ≤ K * twonorm f * rr ((1/2)*p) score f :=
    mul_nonneg (mul_nonneg hK (norm_nn _)) (rs_nn (by positivity) (by linarith) _)
  have he : 0 ≤ stat f f := 𝓱                    (fun _ _ ↦ 𝓁                     _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hH1) he]

private lemma iterated {n : ℕ} (t : ℕ) (f : Cube n → ℂ) :
    stat f f ≤ ((1/2)*(4/5)^t)*twonorm f^2 +
      (8:ℝ)^t * twonorm f * rr ((1/2)^t) score f := by
  induction t generalizing f with
  | zero =>
    have h := score_sound f
    have hm := mul_le_mul_of_nonneg_right (rr_score_ge (by norm_num : (0:ℝ) ≤ 1) le_rfl f) (norm_nn f)
    simp
    nlinarith [mul_nonneg (score_nn f) (norm_nn f)]
  | succ t ih =>
    have ht : (4/5 : ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs := improvement (p := (1/2:ℝ)^t) (H := (1/2:ℝ)*(4/5)^t) (K := (8:ℝ)^t)
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (by linarith) (by positivity) ih f
    simp only [pow_succ']
    convert hs using 1
    ring

private lemma bounded_norm {n : ℕ} (f : Cube n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : twonorm f ≤ 1 := by
  rw [← 𝓀                    (ι := Cube n) (1:ℝ)]
  apply 𝒶                      
  intro x _
  simpa only [𝓵              , one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2

private lemma restricted_iteration {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) (t : ℕ) :
    InverseRestriction.swap α f ≤ (1/2)*(4/5)^t + (8:ℝ)^t *
      rr (α*(1/2)^t) score (realLift f) := by
  let H := (1/2:ℝ)*(4/5)^t
  let K := (8:ℝ)^t
  let p := (1/2:ℝ)^t
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h (s : Mask n) (z : Cube n) : let g := rest s z (realLift f)
      stat g g ≤ H + K * rr p score g := by
    intro g
    have hu : twonorm g ≤ 1 := bounded_norm g (fun x ↦ by simpa [g, rest,realLift] using hf (choose s x z))
    have hx := iterated t g
    change stat g g ≤ H*twonorm g^2+K*twonorm g*rr p score g at hx
    apply hx.trans
    apply add_le_add (mul_le_of_le_one_right hH (by simpa using pow_le_pow_left₀ (norm_nn g) hu 2))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hu) (rs_nn hp hp1 _)
  rw [rr_stat]
  change _ ≤ H + K * rr (α*p) score (realLift f)
  rw [← rr_comp, ← rr_const α H (realLift f)]
  simp only [rr, mass, 𝒯             , ← 𝓆                     ]
  apply 𝒬                
  intro s _
  rw [mul_left_comm K, ← mul_add]
  apply mul_le_mul_of_nonneg_left
  · simp only [mean, 𝒳                , ← 𝒻                        ]
    apply 𝒶                      
    intro z _
    simpa only [rr,mass,mean,𝒳                ] using h s z
  · apply 𝓨                 
    intro i _
    cases hi : s i <;> simp [coin, hα, sub_nonneg.mpr hα1]

private lemma prefix_decay {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : 4*η⁻¹ ≤ t) :
    (4/5 : ℝ)^t ≤ η := by
  have hh := one_add_mul_le_pow (a := (1/4:ℝ)) (by norm_num) t
  norm_num at hh
  have h' : η⁻¹ ≤ (5/4:ℝ)^t := by linarith
  have hi := inv_anti₀ (inv_pos.mpr hη) h'
  simpa [← inv_pow] using hi

private lemma threshold_bound {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hη1 : η ≤ 1)
    {t : ℕ} (ht : (t:ℝ) ≤ 4*η⁻¹+1) :
    𝒜        (-((20+α⁻¹) * η ^ (-(20+α⁻¹)))) ≤ α*η / (4*(8:ℝ)^t) := by
  let C := 20 + α⁻¹
  have hC : 1 ≤ C := by dsimp [C]; linarith [inv_pos.mpr hα]
  have hu : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hp : η⁻¹ ≤ η ^ (-C) := by
    rw [← 𝔡                ]
    exact 𝓔                                hη hη1 (by linarith)
  have hex : (3:ℝ)*t + 4*η⁻¹ + α⁻¹ ≤ C * η ^ (-C) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by linarith))
    dsimp [C]
    nlinarith [mul_nonneg (inv_pos.mpr hα).le (sub_nonneg.mpr hu)]
  have htwo : (2:ℝ) ≤ 𝒜        1 := by linarith [𝓖                   (1:ℝ)]
  have h8 : (8:ℝ)^t ≤ 𝒜        (3*t) := by
    rw [mul_comm (3:ℝ), 𝓓               ]
    apply pow_le_pow_left₀ (by norm_num)
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) htwo 3
    rw [← 𝓓               ] at h
    norm_num at h
    exact h
  have hh : (8:ℝ)^t * (4*η⁻¹) * α⁻¹ ≤ 𝒜        (C * η ^ (-C)) := by
    apply le_trans _ (𝓑.mpr               hex)
    rw [𝓏           , 𝓏           ]
    apply mul_le_mul _ (le_trans (by linarith) (𝓖                   (α⁻¹))) (inv_pos.mpr hα).le (by positivity)
    exact mul_le_mul h8 (by linarith [𝓖                   (4*η⁻¹)]) (by positivity) (𝓋            _).le
  change 𝒜        (-(C * η ^ (-C))) ≤ _
  rw [𝔟           , ← one_div, div_le_div_iff₀ (𝓋            _) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hh (mul_pos hα hη).le
  field_simp at hm ⊢
  linarith

end ProductTest

open InverseRestriction ProductTest in
theorem Green17_green_17_variants_bklm_case2Proof : OMA.R_Green17_green_17_variants_bklm_R2.H2 := by
  intro α hα hα1
  refine ⟨20+α⁻¹, by linarith [inv_pos.mpr hα], ?_⟩
  intro η hη hη1
  let t := ⌈4*η⁻¹⌉₊
  have ht0 : 4*η⁻¹ ≤ t := 𝓻           _
  have ht1 : (t:ℝ) ≤ 4*η⁻¹+1 := (𝓧                   (by positivity : 0 ≤ 4*η⁻¹)).le
  let δ := α*η / (4*(8:ℝ)^t)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hk : (1:ℝ) ≤ 8^t := one_le_pow₀ (by norm_num)
  have hd4 : 4*(8:ℝ)^t*δ = α*η := by dsimp [δ]; field_simp
  have hd1 : δ ≤ 1/2 := by nlinarith [mul_le_mul hα1 hη1 hη.le zero_le_one, mul_nonneg (sub_nonneg.mpr hk) hd.le]
  refine ⟨δ, threshold_bound hα hη hη1 ht1, hd1, ?_⟩
  intro n f hf hs
  change η ≤ swap α f at hs
  change δ ≤ hit δ f
  by_cases hn : (n : ℝ)*δ ≤ 1/2
  · have hδη : 4*δ ≤ η := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hd.le, mul_le_of_le_one_left hη.le hα1]
    exact finite_prefix hα.le hα1 hd hd1 hδη hn f hf hs
  let p := α*(1/2:ℝ)^t
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := mul_le_one₀ hα1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hdp : δ ≤ p := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 8) t
    dsimp [p,δ]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hα.le,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le hη1) (by positivity : (0:ℝ) ≤ 2^t)]
  have ht := score_thin hp.le hp1 (div_nonneg hd.le hp.le) ((div_le_one hp).mpr hdp) (realLift f)
  rw [mul_div_cancel₀ _ hp.ne'] at ht
  have ha := restricted_iteration α hα.le hα1 f hf t
  have hb := prefix_decay hη t ht0
  have hc := rr_score_good hd.le (by linarith) f hf
  have hfinal : η/2 ≤ (8:ℝ)^t * (hit δ f + δ^2) := by
    have hu := mul_le_mul_of_nonneg_left (ht.trans hc) (by positivity : 0 ≤ (8:ℝ)^t)
    change _ ≤ (8:ℝ)^t * _ at hu
    dsimp only [p] at hu
    linarith
  by_contra! hn
  have hδ2 : δ^2 ≤ δ := by nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ 1-δ)]
  have hl := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hn hδ2) (by positivity : (0:ℝ) < 8^t)
  nlinarith [mul_le_of_le_one_left hη.le hα1]

end OMACombCase2


theorem OMA.solution : type_of% @Green17.green_17.variants.bklm :=
  OMA.R_Green17_green_17_variants_bklm_R2.main OMACombCase1.Green17_green_17_variants_bklm_case1Proof OMACombCase2.Green17_green_17_variants_bklm_case2Proof
