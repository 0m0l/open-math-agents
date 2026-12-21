import OMAStatements.S_mo_394467
import Mathlib
open Bool renaming false_ne_true → 𝓐,noConfusion → 𝕙,false_eq_true → 𝕚
open Finset renaming sum_congr → 𝒞,sum_le_sum → 𝒢,univ → 𝒥,mul_sum → 𝒩,range → 𝒬,sum_sub_distrib → 𝒯,mem_filter → 𝒱,mem_univ → 𝒲,sum_add_distrib → 𝒳,sum_nonneg → 𝒴,abs_sum_le_sum_abs → 𝒵,prod_congr → 𝒶,sum_filter → 𝒸,sum_comm → 𝓁,single_le_sum → 𝓃,sum_eq_zero → 𝓊,mem_image_of_mem → 𝓏,sum_div → 𝓒,sum_eq_single → 𝓓,sum_mul → 𝓘,mem_image → 𝓚,prod_fiberwise → 𝓠,sum_le_sum_of_subset_of_nonneg → 𝓣,prod_le_prod → 𝓥,sum_ite_eq → 𝓩,not_nonempty_iff_eq_empty → 𝓪,sum_const → 𝓯,card_univ → 𝓰,prod_mul_distrib → 𝓴,sum_neg_distrib → 𝓶,prod_const_one → 𝓷,induction_on → 𝓺,sum_mul_sum → 𝓼,prod_nonneg → 𝓽,sum_insert → 𝔀,prod_const → 𝔁,max'_mem → 𝔄,abs_prod → 𝔅,mem_coe → 𝔇,le_max' → 𝔈,univ_nonempty → 𝔡,sum_union_inter → 𝔢,sum_range_succ → 𝔣,sum_pos → 𝔤,sum_mul_sq_le_sq_mul_sq → 𝔥,sum_le_univ_sum_of_nonneg → 𝔦,sum_ite_eq' → 𝔧,sum_ite → 𝔨,sum_image → 𝔩,sum_const_zero → 𝔪,sum_biUnion → 𝔫,prod_pos → 𝔬,prod_eq_zero → 𝔭,min'_mem → 𝔮,min'_le → 𝔯,mem_singleton → 𝔰,mem_range → 𝔱,mem_insert → 𝔲,image_subset_image → 𝔳,filter_subset → 𝔴,filter_ne' → 𝔵,exists_min_image → 𝔶,disjoint_left → 𝔷,card_range → 𝔸,card_erase_of_mem → 𝔹,biUnion_insert → 𝔾
open Fintype renaming sum_prod_type → 𝓇,card_fin → 𝓈,prod_prod_type' → 𝓉,sum_prod_type' → 𝓑,sum_bool → 𝓬,prod_sum → 𝓭,sum_equiv → 𝓻,prod_equiv → 𝔗,prod_congr → 𝔘
open Function renaming update → 𝒹,update_self → 𝓜,update_of_ne → 𝓳,Injective → 𝓹,onFun → 𝔖
open Matrix renaming smul_apply → 𝓿,mulVec → 𝔎,smul_mulVec → 𝔙,one_apply → 𝔚,neg_apply → 𝔛,mul_apply → 𝔜,mulVec_smul → 𝔞,mulVec_mulVec → 𝔟
open Nat renaming sub_add_cancel → 𝒷,eq_zero_or_pos → 𝒿,cast_nonneg → 𝓂,find → 𝓋,find_spec → 𝓍,zero_le → 𝓖,add_sub_cancel → 𝓙,pos_of_ne_zero → 𝓫,lt_or_ge → 𝓱,find_min → 𝓲,lt_floor_add_one → 𝓾,floor_le_floor → 𝔃,cast_zero → 𝔔
open Real renaming exp → 𝒜,sqrt → 𝒦,log → 𝒪,exp_pos → 𝒰,exp_add → 𝒻,add_one_le_exp → 𝒽,exp_le_exp → 𝒾,sq_sqrt → 𝓀,sqrt_le_sqrt → 𝓅,exp_nat_mul → 𝓆,sqrt_nonneg → 𝓌,log_le_log → 𝓎,rpow_pos_of_pos → 𝓔,sqrt_sq → 𝓗,exp_neg → 𝓛,le_sqrt_of_sq_le → 𝓢,rpow_neg → 𝓦,log_two_gt_d9 → 𝓧,exp_one_lt_d9 → 𝓨,log_pow → 𝓮,div_rpow → 𝓵,exp_log → 𝓸,rpow_natCast → 𝔂,one_le_exp → 𝔊,log_nonpos → 𝔍,sqrt_mul → 𝔏,rpow_mul → 𝔐,inv_rpow → 𝔑,exp_zero → 𝔒,log_exp → 𝔓,summable_pow_div_factorial → 𝕀,sqrt_pos → 𝕁,sqrt_mul_self → 𝕂,sqrt_le_iff → 𝕃,sinh_eq → 𝕄,self_le_sinh_iff → 𝕆,rpow_zero → 𝕊,rpow_sub → 𝕌,rpow_one → 𝕍,rpow_nonneg → 𝕎,rpow_def_of_pos → 𝕏,one_sub_inv_le_log_of_pos → 𝕐,norm_eq_abs → 𝕒,log_nonneg → 𝕓,log_le_rpow_div → 𝕔,log_le_log_iff → 𝕕,geom_mean_le_arith_mean2_weighted → 𝕖,exp_sum → 𝕗,exp_mul → 𝕘
open Set renaming InjOn → 𝔉


/-!
# mo-394467: sparse Erdos-Renyi adjacency and Laplacian concentration

Proof of the statement `OMA.S_mo_394467.main` (Benaych-Georges, Bordenave and Knowles,
Spectral radii of sparse random matrices, AIHP 2020, Theorem 2.7, with (2.4) and a
Bernstein bound for the Laplacian part).

Outline.
1. Finite bit model: independence over bit positions, Talagrand concentration of the spectral
   norm (lemmas copied from the accepted proof `proofs/mo-428252.lean`, credit line below),
   median versus mean, Bernstein tails of the row sums. The tail and Laplacian parts of `main`
   follow from the expectation bound `P1`.
2. Deterministic comparison with the nonbacktracking matrix (BBK Theorem 2.2, real form,
   `thm22`): eigenvalues of the nonbacktracking matrix bounded by `R` give
   `|v^T H v| <= s (l + 1/l + 5 l / s)`.
3. Path count (a simplified form of BBK Proposition 5.1): the expected squared Frobenius norm
   of `B^m` is at most `n` times a sum over closed walks of length `2m` that are
   nonbacktracking except for one forced backtrack and cross every pair at least twice
   (`E_trace_le`, `glue_le`). These walks are counted by a weighted transfer argument
   (`transfer`): a bit is chosen at the first visit of every vertex of degree at least three
   (and of the two special vertices), steps at the other vertices are forced, choices at
   flagged vertices cost at most a factor `4 deg`, and each extra crossing gains a factor
   `1 / sqrt d`. Graph facts (handshake, degree bounds, genus) bound the free choices by
   `12 g + 4`, which gives `E |B^m|_F^2 <= C n^2 D^m (2m+1)^3` for `m` up to `sqrt D log n / 1280`
   (`count_total`, `trace_bound`).
4. Assembly (`P1_large`, `P1`): Markov's inequality for the trace, a union bound for the row
   norms and `thm22` give `fN <= 2 sqrt d + C sqrt (log n)` with probability more than one half;
   `mean_le_of_prob` turns this into the expectation bound. Small `n` use `fN <= n^2`.
-/
namespace OMA.P394467
open OMA.S_mo_394467 Finset

noncomputable def w1 (p : ℝ) (β : Bool) : ℝ := if β then p else 1 - p

lemma weight_eq (n : ℕ) (p : ℝ) (b : Bits n) :
    weight n p b = ∏ i : Fin n, ∏ j : Fin n, w1 p (b i j) := rfl

lemma sum_weight_mul_prod (n : ℕ) (p : ℝ) (φ : Fin n → Fin n → Bool → ℝ) :
    ∑ b : Bits n, weight n p b * ∏ i : Fin n, ∏ j : Fin n, φ i j (b i j)
      = ∏ i : Fin n, ∏ j : Fin n, (p * φ i j true + (1 - p) * φ i j false) := by
  have h1 : ∀ b : Bits n, weight n p b * ∏ i : Fin n, ∏ j : Fin n, φ i j (b i j)
      = ∏ i : Fin n, ∏ j : Fin n, (w1 p (b i j) * φ i j (b i j)) := by
    intro b
    rw [weight_eq, ← 𝓴                      ]
    refine 𝒶                 rfl (fun i _ => ?_)
    rw [← 𝓴                      ]
  simp_rw [h1]
  calc ∑ b : Bits n, ∏ i : Fin n, ∏ j : Fin n, (w1 p (b i j) * φ i j (b i j))
      = ∏ i : Fin n, ∑ r : Fin n → Bool, ∏ j : Fin n, (w1 p (r j) * φ i j (r j)) :=
        (𝓭                (fun i (r : Fin n → Bool) => ∏ j : Fin n, (w1 p (r j) * φ i j (r j)))).symm
    _ = ∏ i : Fin n, ∏ j : Fin n, ∑ β : Bool, (w1 p β * φ i j β) := by
        refine 𝒶                 rfl (fun i _ => ?_)
        exact (𝓭                (fun j (β : Bool) => w1 p β * φ i j β)).symm
    _ = _ := by
        refine 𝒶                 rfl (fun i _ => 𝒶                 rfl (fun j _ => ?_))
        simp [w1]

lemma sum_weight (n : ℕ) (p : ℝ) : ∑ b : Bits n, weight n p b = 1 := by
  have := sum_weight_mul_prod n p (fun _ _ _ => 1)
  simp only [𝓷                    , mul_one] at this
  rw [this]; simp

lemma w1_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (β : Bool) : 0 ≤ w1 p β := by
  cases β <;> simp [w1] <;> linarith

lemma weight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bits n) :
    0 ≤ weight n p b := by
  rw [weight_eq]
  exact 𝓽                  (fun i _ => 𝓽                  (fun j _ => w1_nonneg hp0 hp1 _))

lemma prob_eq_sum (n : ℕ) (p : ℝ) (P : Bits n → Prop) [DecidablePred P] :
    prob n p P = ∑ b : Bits n, weight n p b * (if P b then 1 else 0) := by
  unfold prob
  rw [𝒸                ]
  refine 𝒞                rfl (fun b _ => ?_)
  split_ifs <;> simp

lemma prob_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Bits n → Prop) :
    0 ≤ prob n p P := by
  classical
  unfold prob
  exact 𝒴                 (fun b _ => weight_nonneg hp0 hp1 b)

lemma prob_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : Bits n → Prop}
    (h : ∀ b, P b → Q b) : prob n p P ≤ prob n p Q := by
  classical
  unfold prob
  apply 𝓣                                    
  · intro b hb; simp only [𝒱                , 𝒲              , true_and] at hb ⊢
    convert h b (by convert hb)
  · intro b _ _; exact weight_nonneg hp0 hp1 b

lemma prob_or_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P Q : Bits n → Prop) :
    prob n p (fun b => P b ∨ Q b) ≤ prob n p P + prob n p Q := by
  classical
  simp only [prob_eq_sum]
  rw [← 𝒳                     ]
  refine 𝒢                 (fun b _ => ?_)
  have hw := weight_nonneg hp0 hp1 b
  by_cases hP : P b <;> by_cases hQ : Q b <;> simp [hP, hQ] <;> nlinarith

lemma prob_exists_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} (s : Finset ι)
    (P : ι → Bits n → Prop) :
    prob n p (fun b => ∃ i ∈ s, P i b) ≤ ∑ i ∈ s, prob n p (P i) := by
  classical
  induction s using 𝓺                   with
  | empty => simp [prob]
  | @insert a s ha ih =>
    rw [𝔀                 ha]
    calc prob n p (fun b => ∃ i ∈ insert a s, P i b)
        ≤ prob n p (fun b => P a b ∨ ∃ i ∈ s, P i b) := by
          apply prob_mono hp0 hp1
          intro b hb
          obtain ⟨i, hi, hPi⟩ := hb
          rcases 𝔲.mp                 hi with h | h
          · exact Or.inl (h ▸ hPi)
          · exact Or.inr ⟨i, h, hPi⟩
      _ ≤ prob n p (P a) + prob n p (fun b => ∃ i ∈ s, P i b) := prob_or_le hp0 hp1 _ _
      _ ≤ _ := by linarith

lemma prob_compl {n : ℕ} (p : ℝ) (P : Bits n → Prop) :
    prob n p P + prob n p (fun b => ¬ P b) = 1 := by
  classical
  simp only [prob_eq_sum]
  rw [← 𝒳                     ]
  have h : ∀ b : Bits n, weight n p b * (if P b then (1:ℝ) else 0) +
      weight n p b * (if ¬ P b then 1 else 0) = weight n p b := by
    intro b; by_cases hb : P b <;> simp [hb]
  rw [𝒞                rfl (fun b _ => h b)]
  exact sum_weight n p

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22ffe7378dfbae3a056e09f92414dbed71e0299c/proofs/mo-428252.lean#L11-L608 (via LTS Wiki)
private lemma exp_quarter_le : 𝒜        (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ 𝒜        (-(1 / 4 : ℝ)) := by
    have := 𝒽                   (-(1 / 4 : ℝ))
    linarith
  rw [show (1 / 4 : ℝ) = -(-(1 / 4 : ℝ)) by ring, 𝓛           ]
  calc (𝒜        (-(1 / 4 : ℝ)))⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h1
    _ = 4 / 3 := by norm_num

private lemma exp_neg_half_le : 𝒜        (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ 𝒜        (1 / 2 : ℝ) := by
    have := 𝒽                   (1 / 2 : ℝ)
    linarith
  rw [𝓛           ]
  calc (𝒜        (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h1
    _ = 2 / 3 := by norm_num

private lemma talagrand_1d_aux (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    𝒜        (s - s ^ 2) + 𝒜        (-s) ≤ 2 := by
  let f : ℝ → ℝ := fun t => 𝒜        (t - t ^ 2) + 𝒜        (-t)
  have hf_hasDeriv : ∀ t : ℝ, HasDerivAt f
      ((1 - 2 * t) * 𝒜        (t - t ^ 2) - 𝒜        (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * t) t := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hid.sub hpow
    have h2 : HasDerivAt (fun x : ℝ => 𝒜        (x - x ^ 2))
        (𝒜        (t - t ^ 2) * (1 - 2 * t)) t := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => 𝒜        (-x)) (𝒜        (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have h4 : HasDerivAt f (𝒜        (t - t ^ 2) * (1 - 2 * t) + 𝒜        (-t) * (-1)) t :=
      h2.add h3
    convert h4 using 1
    ring
  have hf_diff : Differentiable ℝ f := fun t => (hf_hasDeriv t).differentiableAt
  have hf_anti : AntitoneOn f (Set.Icc 0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
    · exact hf_diff.continuous.continuousOn
    · exact hf_diff.differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_hasDeriv t).deriv]
      have h_lin : 1 - 2 * t ≤ 𝒜        (-2 * t) := by
        have := 𝒽                   (-2 * t)
        linarith
      have h_mul : (1 - 2 * t) * 𝒜        (t - t ^ 2) ≤
          𝒜        (-2 * t) * 𝒜        (t - t ^ 2) :=
        mul_le_mul_of_nonneg_right h_lin (𝒰            _).le
      rw [← 𝒻           ] at h_mul
      have h_exp : 𝒜        (-2 * t + (t - t ^ 2)) ≤ 𝒜        (-t) := by
        apply 𝒾.mpr              
        nlinarith [sq_nonneg t]
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hs : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs0, hs1⟩
  have hle := hf_anti h0 hs hs0
  dsimp only [f] at hle
  norm_num at hle
  exact hle

private lemma talagrand_1d (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ r ^ (-lam) * 𝒜        ((1 - lam) ^ 2 / 4) ≤ 2 - r := by
  by_cases h : 𝒜        (-(1 / 2 : ℝ)) ≤ r
  · refine ⟨1 + 2 * 𝒪        r, ?_, ?_, ?_⟩
    · have hlog : -(1 / 2 : ℝ) ≤ 𝒪        r := by
        rw [← 𝔓            (-(1 / 2 : ℝ))]
        exact 𝓎               (𝒰            _) h
      linarith
    · have hlog : 𝒪        r ≤ 0 := 𝔍               hr0.le hr1
      linarith
    · set s := -𝒪        r
      have hs0 : 0 ≤ s := neg_nonneg.mpr (𝔍               hr0.le hr1)
      have hs1 : s ≤ 1 / 2 := by
        have hlog : -(1 / 2 : ℝ) ≤ 𝒪        r := by
          rw [← 𝔓            (-(1 / 2 : ℝ))]
          exact 𝓎               (𝒰            _) h
        linarith
      have hr_eq : r = 𝒜        (-s) := by
        simp only [s, neg_neg, 𝓸            hr0]
      have hlhs : r ^ (-(1 + 2 * 𝒪        r)) * 𝒜        ((1 - (1 + 2 * 𝒪        r)) ^ 2 / 4) =
          𝒜        (s - s ^ 2) := by
        rw [𝕏                    hr0, ← 𝒻           ]
        congr 1
        simp only [s]
        ring
      rw [hlhs, hr_eq]
      have := talagrand_1d_aux s hs0 hs1
      linarith
  · push Not at h
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simp only [neg_zero, 𝕊             , one_mul, sub_zero, one_pow]
    have h1 := exp_quarter_le
    have h2 := exp_neg_half_le
    linarith

section Talagrand

private def prodW {Ω : Type*} (w : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) : ℝ :=
  ∏ i : Fin n, w (x i)

private def tprob {Ω : Type*} (w : Ω → ℝ) {n : ℕ} (A : Finset (Fin n → Ω)) : ℝ :=
  ∑ x ∈ A, prodW w x

private lemma prodW_pos {Ω : Type*} {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) {n : ℕ} (x : Fin n → Ω) :
    0 < prodW w x :=
  𝔬               fun i _ => hw (x i)

private lemma prob_pos {Ω : Type*} {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) {n : ℕ}
    {A : Finset (Fin n → Ω)} (hA : A.Nonempty) :
    0 < tprob w A :=
  𝔤              (fun x _ => prodW_pos hw x) hA

private lemma prob_union_le {Ω : Type*} {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) {n : ℕ}
    [DecidableEq Ω] (A B : Finset (Fin n → Ω)) :
    tprob w (A ∪ B) ≤ tprob w A + tprob w B := by
  unfold tprob
  have h := 𝔢                      (s₁ := A) (s₂ := B) (f := prodW w)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, prodW w x := 𝒴                 fun x _ => (prodW_pos hw x).le
  linarith

private lemma prob_biUnion_le {Ω ι : Type*} [DecidableEq Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω)
    {n : ℕ} (I : Finset ι) (f : ι → Finset (Fin n → Ω)) :
    tprob w (I.biUnion f) ≤ ∑ i ∈ I, tprob w (f i) := by
  classical
  induction I using 𝓺                   with
  | empty => simp [tprob]
  | @insert a s ha ih =>
    rw [𝔾                    , 𝔀                 ha]
    have h1 := prob_union_le hw (f a) (s.biUnion f)
    linarith

private lemma sum_prodW {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw1 : ∑ ω : Ω, w ω = 1) (n : ℕ) :
    ∑ x : Fin n → Ω, prodW w x = 1 := by
  have := (𝓭                (fun (_ : Fin n) (ω : Ω) => w ω)).symm
  simp only [hw1, 𝓷                    ] at this
  exact this

private noncomputable def dTSet {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) (A : Finset (Fin n → Ω)) : Set ℝ :=
  { t : ℝ | ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i : Fin n, (α i) ^ 2 ≤ 1) ∧
    ∀ y ∈ A, t ≤ ∑ i ∈ 𝒥.filter           (fun i => x i ≠ y i), α i }

private noncomputable def dT {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) (A : Finset (Fin n → Ω)) : ℝ :=
  sSup (dTSet x A)

private lemma zero_mem_dTSet {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) (A : Finset (Fin n → Ω)) :
    (0 : ℝ) ∈ dTSet x A :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp, fun _ _ => by simp⟩

private lemma bddAbove_dTSet {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) {A : Finset (Fin n → Ω)} (hA : A.Nonempty) : BddAbove (dTSet x A) := by
  obtain ⟨y₀, hy₀⟩ := hA
  refine ⟨(n : ℝ), ?_⟩
  rintro t ⟨α, hα0, hα2, hle⟩
  calc t ≤ ∑ i ∈ 𝒥.filter           (fun i => x i ≠ y₀ i), α i := hle y₀ hy₀
    _ ≤ ∑ i : Fin n, α i := 𝔦                                hα0
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply 𝒢                
        intro i _
        have hsq : (α i) ^ 2 ≤ 1 :=
          (𝓃                    (f := fun j => (α j) ^ 2)
            (fun j _ => sq_nonneg (α j)) (𝒲               i)).trans hα2
        nlinarith [hα0 i]
    _ = (n : ℝ) := by simp

private lemma dT_nonneg {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) {A : Finset (Fin n → Ω)} (hA : A.Nonempty) :
    0 ≤ dT x A :=
  le_csSup (bddAbove_dTSet x hA) (zero_mem_dTSet x A)

private lemma le_dT_of_mem {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    {x : Fin n → Ω} {A : Finset (Fin n → Ω)} (hA : A.Nonempty)
    {t : ℝ} (ht : t ∈ dTSet x A) : t ≤ dT x A :=
  le_csSup (bddAbove_dTSet x hA) ht

private lemma exists_mem_sum_le_mul_dT {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (x : Fin n → Ω) {A : Finset (Fin n → Ω)}
    (hA : A.Nonempty) (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    ∃ y ∈ A, (∑ i ∈ 𝒥.filter           (fun i => x i ≠ y i), α i) ≤
      𝒦         (∑ i : Fin n, (α i) ^ 2) * dT x A := by
  by_cases hS : ∑ i : Fin n, (α i) ^ 2 = 0
  · obtain ⟨y, hy⟩ := hA
    have hα_zero : ∀ i, α i = 0 := by
      intro i
      have hsq : (α i) ^ 2 = 0 := le_antisymm
        ((𝓃                    (f := fun j => (α j) ^ 2)
          (fun j _ => sq_nonneg (α j)) (𝒲               i)).trans hS.le)
        (sq_nonneg (α i))
      exact sq_eq_zero_iff.mp hsq
    refine ⟨y, hy, ?_⟩
    simp [hα_zero]
  · have hS_pos : 0 < ∑ i : Fin n, (α i) ^ 2 :=
      lt_of_le_of_ne (𝒴                 fun i _ => sq_nonneg (α i)) (Ne.symm hS)
    set s := 𝒦         (∑ i : Fin n, (α i) ^ 2)
    have hs_pos : 0 < s := 𝕁.mpr             hS_pos
    let β : Fin n → ℝ := fun i => α i / s
    have hβ0 : ∀ i, 0 ≤ β i := fun i => div_nonneg (hα i) hs_pos.le
    have hβ2 : ∑ i : Fin n, (β i) ^ 2 ≤ 1 := by
      have : ∑ i : Fin n, (β i) ^ 2 = (∑ i : Fin n, (α i) ^ 2) / s ^ 2 := by
        simp only [β, div_pow, ← 𝓒             ]
      rw [this, 𝓀            hS_pos.le, div_self hS_pos.ne']
    obtain ⟨y, hyA, hy_min⟩ := 𝔶                       A
      (fun z => ∑ i ∈ 𝒥.filter           (fun i => x i ≠ z i), β i) hA
    have hmem : (∑ i ∈ 𝒥.filter           (fun i => x i ≠ y i), β i) ∈ dTSet x A :=
      ⟨β, hβ0, hβ2, fun z hz => hy_min z hz⟩
    have hle : (∑ i ∈ 𝒥.filter           (fun i => x i ≠ y i), β i) ≤ dT x A :=
      le_dT_of_mem hA hmem
    refine ⟨y, hyA, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hle hs_pos.le
    have hsum_eq : s * (∑ i ∈ 𝒥.filter           (fun i => x i ≠ y i), β i) =
        ∑ i ∈ 𝒥.filter           (fun i => x i ≠ y i), α i := by
      rw [𝒩             ]
      refine 𝒞                rfl fun i _ => ?_
      simp only [β]
      field_simp
    linarith

private lemma dT_cons_sq_le_of_nonempty {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (ω : Ω) (x' : Fin n → Ω)
    {A : Finset (Fin (n + 1) → Ω)} (hA : A.Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hslice : ((A.filter (fun y => y 0 = ω)).image Fin.tail).Nonempty) :
    (dT (Fin.cons ω x') A) ^ 2 ≤
      (1 - lam) ^ 2 +
      lam * (dT x' ((A.filter (fun y => y 0 = ω)).image Fin.tail)) ^ 2 +
      (1 - lam) * (dT x' (A.image Fin.tail)) ^ 2 := by
  set Aω := (A.filter (fun y => y 0 = ω)).image Fin.tail
  set B := A.image Fin.tail
  have hB : B.Nonempty := hA.image _
  set R := (1 - lam) ^ 2 + lam * (dT x' Aω) ^ 2 + (1 - lam) * (dT x' B) ^ 2
  have hR0 : 0 ≤ R := by
    have := sub_nonneg.mpr hlam1
    positivity
  have hle_sqrt : dT (Fin.cons ω x') A ≤ 𝒦         R := by
    apply csSup_le ⟨0, zero_mem_dTSet _ _⟩
    rintro t ⟨α, hα0, hα2, htle⟩
    by_cases ht0 : t ≤ 0
    · exact ht0.trans (𝓌                R)
    · push Not at ht0
      set a₀ := α 0
      let α' : Fin n → ℝ := Fin.tail α
      have hα'0 : ∀ i, 0 ≤ α' i := fun i => hα0 i.succ
      set s := 𝒦         (∑ i : Fin n, (α' i) ^ 2)
      have ha₀s : a₀ ^ 2 + s ^ 2 ≤ 1 := by
        rw [𝓀            (𝒴                 fun i _ => sq_nonneg (α' i))]
        have hsplit : ∑ i : Fin (n + 1), (α i) ^ 2 = a₀ ^ 2 + ∑ i : Fin n, (α' i) ^ 2 :=
          Fin.sum_univ_succ (fun i => (α i) ^ 2)
        linarith
      obtain ⟨y₁', hy₁', hsum₁⟩ := exists_mem_sum_le_mul_dT x' hslice α' hα'0
      obtain ⟨y₁, hy₁_filt, rfl⟩ := 𝓚.mp                hy₁'
      obtain ⟨hy₁A, hy₁0⟩ := 𝒱.mp                 hy₁_filt
      let x : Fin (n + 1) → Ω := Fin.cons ω x'
      have ht1 : t ≤ s * dT x' Aω := by
        have hsum1_eq : (∑ i ∈ 𝒥.filter           (fun i : Fin (n + 1) => x i ≠ y₁ i), α i) =
            ∑ i ∈ 𝒥.filter           (fun i : Fin n => x' i ≠ Fin.tail y₁ i), α' i := by
          rw [𝒸                , 𝒸                ]
          rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) => if x i ≠ y₁ i then α i else 0)]
          simp [x, hy₁0, α', Fin.tail]
        have := htle y₁ hy₁A
        linarith
      obtain ⟨y₂', hy₂', hsum₂⟩ := exists_mem_sum_le_mul_dT x' hB α' hα'0
      obtain ⟨y₂, hy₂A, rfl⟩ := 𝓚.mp                hy₂'
      have ht2 : t ≤ a₀ + s * dT x' B := by
        have hsum2_le : (∑ i ∈ 𝒥.filter           (fun i : Fin (n + 1) => x i ≠ y₂ i), α i) ≤
            a₀ + ∑ i ∈ 𝒥.filter           (fun i : Fin n => x' i ≠ Fin.tail y₂ i), α' i := by
          rw [𝒸                , 𝒸                ]
          rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) => if x i ≠ y₂ i then α i else 0)]
          have h0 : (if x 0 ≠ y₂ 0 then α 0 else 0) ≤ a₀ := by
            split_ifs <;> linarith [hα0 0]
          have htail : (∑ i : Fin n,
              if x i.succ ≠ y₂ i.succ then α i.succ else 0) =
              ∑ i : Fin n, if x' i ≠ Fin.tail y₂ i then α' i else 0 := by
            refine 𝒞                rfl fun i _ => ?_
            simp [x, α', Fin.tail]
          linarith
        have := htle y₂ hy₂A
        linarith
      set D := lam * dT x' Aω + (1 - lam) * dT x' B
      have ht_comb : t ≤ (1 - lam) * a₀ + s * D := by
        have h1 := mul_le_mul_of_nonneg_left ht1 hlam0
        have h2 := mul_le_mul_of_nonneg_left ht2 (sub_nonneg.mpr hlam1)
        linarith
      have ht_sq : t ^ 2 ≤ R := by
        have hcs : ((1 - lam) * a₀ + s * D) ^ 2 ≤ ((1 - lam) ^ 2 + D ^ 2) * (a₀ ^ 2 + s ^ 2) := by
          nlinarith [sq_nonneg ((1 - lam) * s - a₀ * D)]
        have hD_sq : D ^ 2 ≤ lam * (dT x' Aω) ^ 2 + (1 - lam) * (dT x' B) ^ 2 := by
          have hnn : 0 ≤ lam * (1 - lam) * (dT x' Aω - dT x' B) ^ 2 := by
            have := sub_nonneg.mpr hlam1
            positivity
          nlinarith
        have htsq1 : t ^ 2 ≤ ((1 - lam) * a₀ + s * D) ^ 2 := by
          nlinarith [ht0.le, ht_comb]
        have hnorm : ((1 - lam) ^ 2 + D ^ 2) * (a₀ ^ 2 + s ^ 2) ≤ (1 - lam) ^ 2 + D ^ 2 := by
          nlinarith [sq_nonneg (1 - lam), sq_nonneg D]
        linarith
      exact 𝓢                     ht_sq
  have hnn : 0 ≤ dT (Fin.cons ω x') A := dT_nonneg _ hA
  calc (dT (Fin.cons ω x') A) ^ 2 ≤ (𝒦         R) ^ 2 := by nlinarith
    _ = R := 𝓀            hR0

private lemma dT_cons_sq_le_empty {Ω : Type*} [DecidableEq Ω] {n : ℕ}
    (ω : Ω) (x' : Fin n → Ω)
    {A : Finset (Fin (n + 1) → Ω)} (hA : A.Nonempty) :
    (dT (Fin.cons ω x') A) ^ 2 ≤ 1 + (dT x' (A.image Fin.tail)) ^ 2 := by
  set B := A.image Fin.tail
  have hB : B.Nonempty := hA.image _
  set R := 1 + (dT x' B) ^ 2
  have hR0 : 0 ≤ R := by positivity
  have hle_sqrt : dT (Fin.cons ω x') A ≤ 𝒦         R := by
    apply csSup_le ⟨0, zero_mem_dTSet _ _⟩
    rintro t ⟨α, hα0, hα2, htle⟩
    by_cases ht0 : t ≤ 0
    · exact ht0.trans (𝓌                R)
    · push Not at ht0
      set a₀ := α 0
      let α' : Fin n → ℝ := Fin.tail α
      have hα'0 : ∀ i, 0 ≤ α' i := fun i => hα0 i.succ
      set s := 𝒦         (∑ i : Fin n, (α' i) ^ 2)
      have ha₀s : a₀ ^ 2 + s ^ 2 ≤ 1 := by
        rw [𝓀            (𝒴                 fun i _ => sq_nonneg (α' i))]
        have hsplit : ∑ i : Fin (n + 1), (α i) ^ 2 = a₀ ^ 2 + ∑ i : Fin n, (α' i) ^ 2 :=
          Fin.sum_univ_succ (fun i => (α i) ^ 2)
        linarith
      obtain ⟨y₂', hy₂', hsum₂⟩ := exists_mem_sum_le_mul_dT x' hB α' hα'0
      obtain ⟨y₂, hy₂A, rfl⟩ := 𝓚.mp                hy₂'
      let x : Fin (n + 1) → Ω := Fin.cons ω x'
      have ht2 : t ≤ a₀ + s * dT x' B := by
        have hsum2_le : (∑ i ∈ 𝒥.filter           (fun i : Fin (n + 1) => x i ≠ y₂ i), α i) ≤
            a₀ + ∑ i ∈ 𝒥.filter           (fun i : Fin n => x' i ≠ Fin.tail y₂ i), α' i := by
          rw [𝒸                , 𝒸                ]
          rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) => if x i ≠ y₂ i then α i else 0)]
          have h0 : (if x 0 ≠ y₂ 0 then α 0 else 0) ≤ a₀ := by
            split_ifs <;> linarith [hα0 0]
          have htail : (∑ i : Fin n,
              if x i.succ ≠ y₂ i.succ then α i.succ else 0) =
              ∑ i : Fin n, if x' i ≠ Fin.tail y₂ i then α' i else 0 := by
            refine 𝒞                rfl fun i _ => ?_
            simp [x, α', Fin.tail]
          linarith
        have := htle y₂ hy₂A
        linarith
      have ht_sq : t ^ 2 ≤ R := by
        have hcs : (a₀ + s * dT x' B) ^ 2 ≤ (1 + (dT x' B) ^ 2) * (a₀ ^ 2 + s ^ 2) := by
          nlinarith [sq_nonneg (s - a₀ * dT x' B)]
        have htsq1 : t ^ 2 ≤ (a₀ + s * dT x' B) ^ 2 := by nlinarith [ht0.le, ht2]
        nlinarith [sq_nonneg (dT x' B)]
      exact 𝓢                     ht_sq
  have hnn : 0 ≤ dT (Fin.cons ω x') A := dT_nonneg _ hA
  calc (dT (Fin.cons ω x') A) ^ 2 ≤ (𝒦         R) ^ 2 := by nlinarith
    _ = R := 𝓀            hR0

private lemma sum_fin_succ_equiv {Ω : Type*} [Fintype Ω] {n : ℕ} (f : (Fin (n + 1) → Ω) → ℝ) :
    ∑ x : Fin (n + 1) → Ω, f x = ∑ ω : Ω, ∑ x' : Fin n → Ω, f (Fin.cons ω x') := by
  let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨ω, x'⟩ => Prod.ext (by simp) (by ext i; simp)
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
  rw [← 𝓻                 e (fun p => f (e p)) f (fun _ => rfl)]
  exact 𝓇                     _

private lemma prob_succ_eq_sum_slices {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} {n : ℕ} (A : Finset (Fin (n + 1) → Ω)) :
    tprob w A = ∑ ω : Ω, w ω * tprob w ((A.filter (fun y => y 0 = ω)).image Fin.tail) := by
  unfold tprob
  conv_lhs =>
    rw [show A = 𝒥.biUnion           (fun ω : Ω => A.filter (fun y => y 0 = ω)) by
      ext y; simp]
  rw [𝔫                 ]
  · refine 𝒞                rfl fun ω _ => ?_
    have hinj : 𝔉         Fin.tail (A.filter (fun y => y 0 = ω) : Set (Fin (n + 1) → Ω)) := by
      intro x hx y hy hxy
      simp only [𝔇             , 𝒱                ] at hx hy
      ext i
      refine Fin.cases ?_ ?_ i
      · rw [hx.2, hy.2]
      · intro j
        exact congrFun hxy j
    rw [𝔩                hinj, 𝒩             ]
    refine 𝒞                rfl fun y hy => ?_
    simp only [𝒱                ] at hy
    simp only [prodW, Fin.prod_univ_succ, hy.2, Fin.tail]
  · intro ω₁ _ ω₂ _ hne
    rw [𝔖             , 𝔷                   ]
    intro y hy₁ hy₂
    simp only [𝒱                ] at hy₁ hy₂
    exact hne (hy₁.2.symm.trans hy₂.2)

private theorem talagrand_inequality {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw_pos : ∀ ω, 0 < w ω) (hw1 : ∑ ω : Ω, w ω = 1) :
    ∀ (n : ℕ) (A : Finset (Fin n → Ω)), A.Nonempty →
      ∑ x : Fin n → Ω, prodW w x * 𝒜        ((dT x A) ^ 2 / 4) ≤ (tprob w A)⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro A hA
    have ⟨y₀, hy₀⟩ := hA
    have hA_univ : A = 𝒥           := by
      ext x
      simp only [𝒲              , iff_true]
      have : x = y₀ := Subsingleton.elim x y₀
      rwa [this]
    have hprob : tprob w A = 1 := by
      rw [hA_univ]
      simp [tprob, prodW]
    have hdT0 : ∀ x : Fin 0 → Ω, dT x A = 0 := by
      intro x
      apply le_antisymm _ (dT_nonneg x hA)
      apply csSup_le ⟨0, zero_mem_dTSet x A⟩
      rintro t ⟨α, _, _, htle⟩
      simpa using htle y₀ hy₀
    simp [hprob, hdT0, prodW]
  | succ n ih =>
    intro A hA
    set B := A.image Fin.tail
    have hB : B.Nonempty := hA.image _
    have hprobB_pos : 0 < tprob w B := prob_pos hw_pos hB
    have hprobA_pos : 0 < tprob w A := prob_pos hw_pos hA
    rw [sum_fin_succ_equiv]
    have hrewrite :
        ∑ ω : Ω, ∑ x' : Fin n → Ω,
          prodW w (Fin.cons ω x') * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4) =
        ∑ ω : Ω, w ω * ∑ x' : Fin n → Ω,
          prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4) := by
      refine 𝒞                rfl fun ω _ => ?_
      rw [𝒩             ]
      refine 𝒞                rfl fun x' _ => ?_
      simp only [prodW, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hrewrite]
    have hslice_bound : ∀ ω : Ω,
        ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
          (2 - tprob w ((A.filter (fun y => y 0 = ω)).image Fin.tail) / tprob w B) / tprob w B := by
      intro ω
      set Aω := (A.filter (fun y => y 0 = ω)).image Fin.tail
      by_cases hAω : Aω.Nonempty
      · have hprobAω_pos : 0 < tprob w Aω := prob_pos hw_pos hAω
        have hsub : Aω ⊆ B := 𝔳                         (𝔴                    _ _)
        have hleB : tprob w Aω ≤ tprob w B :=
          𝓣                                     hsub fun _ _ _ => (prodW_pos hw_pos _).le
        set r := tprob w Aω / tprob w B
        have hr0 : 0 < r := div_pos hprobAω_pos hprobB_pos
        have hr1 : r ≤ 1 := (div_le_one hprobB_pos).mpr hleB
        obtain ⟨lam, hlam0, hlam1, h1d⟩ := talagrand_1d r hr0 hr1
        set P := (tprob w Aω)⁻¹
        set Q := (tprob w B)⁻¹
        have hP_pos : 0 < P := inv_pos.mpr hprobAω_pos
        have hQ_pos : 0 < Q := inv_pos.mpr hprobB_pos
        have hsum_Aω : ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT x' Aω) ^ 2 / 4) ≤ P :=
          ih Aω hAω
        have hsum_B : ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT x' B) ^ 2 / 4) ≤ Q :=
          ih B hB
        have hpt : ∀ x' : Fin n → Ω,
            𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
              𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                (lam * (𝒜        ((dT x' Aω) ^ 2 / 4) / P) +
                  (1 - lam) * (𝒜        ((dT x' B) ^ 2 / 4) / Q)) := by
          intro x'
          set u := 𝒜        ((dT x' Aω) ^ 2 / 4)
          set v := 𝒜        ((dT x' B) ^ 2 / 4)
          have hu_pos : 0 < u := 𝒰            _
          have hv_pos : 0 < v := 𝒰            _
          have hsq := dT_cons_sq_le_of_nonempty ω x' hA hlam0 hlam1 hAω
          have hexp_le : 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
              𝒜        ((1 - lam) ^ 2 / 4) * (u ^ lam * v ^ (1 - lam)) := by
            have h1 : (dT (Fin.cons ω x') A) ^ 2 / 4 ≤
                (1 - lam) ^ 2 / 4 + (lam * ((dT x' Aω) ^ 2 / 4) +
                  (1 - lam) * ((dT x' B) ^ 2 / 4)) := by linarith
            calc 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4)
                ≤ 𝒜        ((1 - lam) ^ 2 / 4 + (lam * ((dT x' Aω) ^ 2 / 4) +
                    (1 - lam) * ((dT x' B) ^ 2 / 4))) := 𝒾.mpr               h1
              _ = 𝒜        ((1 - lam) ^ 2 / 4) * (u ^ lam * v ^ (1 - lam)) := by
                  rw [𝒻           , 𝒻           ]
                  simp only [u, v, ← 𝕘           ]
                  ring_nf
          have hamgm := 𝕖                                      hlam0 (sub_nonneg.mpr hlam1)
            (div_nonneg hu_pos.le hP_pos.le) (div_nonneg hv_pos.le hQ_pos.le) (by ring)
          have hmul_amgm : u ^ lam * v ^ (1 - lam) ≤
              (P ^ lam * Q ^ (1 - lam)) * (lam * (u / P) + (1 - lam) * (v / Q)) := by
            have hPQ_pos : 0 ≤ P ^ lam * Q ^ (1 - lam) := by positivity
            have := mul_le_mul_of_nonneg_left hamgm hPQ_pos
            have hlhs_eq : P ^ lam * Q ^ (1 - lam) * ((u / P) ^ lam * (v / Q) ^ (1 - lam)) =
                u ^ lam * v ^ (1 - lam) := by
              rw [𝓵             hu_pos.le hP_pos.le, 𝓵             hv_pos.le hQ_pos.le]
              have hPne : P ^ lam ≠ 0 := (𝓔                    hP_pos _).ne'
              have hQne : Q ^ (1 - lam) ≠ 0 := (𝓔                    hQ_pos _).ne'
              field_simp
            linarith
          calc 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4)
              ≤ 𝒜        ((1 - lam) ^ 2 / 4) * (u ^ lam * v ^ (1 - lam)) := hexp_le
            _ ≤ 𝒜        ((1 - lam) ^ 2 / 4) *
                ((P ^ lam * Q ^ (1 - lam)) * (lam * (u / P) + (1 - lam) * (v / Q))) :=
                mul_le_mul_of_nonneg_left hmul_amgm (𝒰            _).le
            _ = 𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                (lam * (u / P) + (1 - lam) * (v / Q)) := by ring
        have hsum_le :
            ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4) ≤
              𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) := by
          calc ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4)
              ≤ ∑ x' : Fin n → Ω, prodW w x' *
                  (𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                    (lam * (𝒜        ((dT x' Aω) ^ 2 / 4) / P) +
                      (1 - lam) * (𝒜        ((dT x' B) ^ 2 / 4) / Q))) := by
                apply 𝒢                
                intro x' _
                exact mul_le_mul_of_nonneg_left (hpt x') (prodW_pos hw_pos x').le
            _ = 𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) *
                  (lam * ((∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT x' Aω) ^ 2 / 4)) / P) +
                   (1 - lam) * ((∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT x' B) ^ 2 / 4)) / Q)) := by
                simp only [𝓒             , 𝒩             , ← 𝒳                     ]
                refine 𝒞                rfl fun x' _ => by ring
            _ ≤ 𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) * (lam * 1 + (1 - lam) * 1) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have h1 : (∑ x', prodW w x' * 𝒜        ((dT x' Aω) ^ 2 / 4)) / P ≤ 1 :=
                  (div_le_one hP_pos).mpr hsum_Aω
                have h2 : (∑ x', prodW w x' * 𝒜        ((dT x' B) ^ 2 / 4)) / Q ≤ 1 :=
                  (div_le_one hQ_pos).mpr hsum_B
                have := mul_le_mul_of_nonneg_left h1 hlam0
                have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlam1)
                linarith
            _ = 𝒜        ((1 - lam) ^ 2 / 4) * (P ^ lam * Q ^ (1 - lam)) := by ring
        have hPQ_eq : P ^ lam * Q ^ (1 - lam) = r ^ (-lam) / tprob w B := by
          have h1 : P ^ lam = (tprob w Aω) ^ (-lam) := by
            simp only [P, 𝔑             hprobAω_pos.le, 𝓦             hprobAω_pos.le]
          have h2 : Q ^ (1 - lam) = (tprob w B) ^ (lam - 1) := by
            rw [show Q = (tprob w B)⁻¹ from rfl, 𝔑             hprobB_pos.le,
              ← 𝓦             hprobB_pos.le, neg_sub]
          rw [h1, h2, 𝓵             hprobAω_pos.le hprobB_pos.le,
            𝓦             hprobB_pos.le, 𝓦             hprobAω_pos.le,
            𝕌             hprobB_pos, 𝕍            ]
          have hBne : (tprob w B) ^ lam ≠ 0 := (𝓔                    hprobB_pos _).ne'
          have hAne : (tprob w Aω) ^ lam ≠ 0 := (𝓔                    hprobAω_pos _).ne'
          field_simp
        rw [hPQ_eq] at hsum_le
        calc ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4)
            ≤ 𝒜        ((1 - lam) ^ 2 / 4) * (r ^ (-lam) / tprob w B) := hsum_le
          _ = (r ^ (-lam) * 𝒜        ((1 - lam) ^ 2 / 4)) / tprob w B := by ring
          _ ≤ (2 - r) / tprob w B := div_le_div_of_nonneg_right h1d hprobB_pos.le
      · rw [𝓪                               ] at hAω
        have hprob0 : tprob w Aω = 0 := by simp [tprob, hAω]
        rw [hprob0, zero_div, sub_zero]
        have hsum_B := ih B hB
        calc ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4)
            ≤ ∑ x' : Fin n → Ω, prodW w x' *
                (𝒜        (1 / 4 : ℝ) * 𝒜        ((dT x' B) ^ 2 / 4)) := by
              apply 𝒢                
              intro x' _
              apply mul_le_mul_of_nonneg_left _ (prodW_pos hw_pos x').le
              rw [← 𝒻           ]
              apply 𝒾.mpr              
              have := dT_cons_sq_le_empty ω x' hA
              linarith
          _ = 𝒜        (1 / 4 : ℝ) *
                ∑ x' : Fin n → Ω, prodW w x' * 𝒜        ((dT x' B) ^ 2 / 4) := by
              rw [𝒩             ]
              refine 𝒞                rfl fun x' _ => by ring
          _ ≤ 𝒜        (1 / 4 : ℝ) * (tprob w B)⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_B (𝒰            _).le
          _ ≤ 2 * (tprob w B)⁻¹ :=
              mul_le_mul_of_nonneg_right (exp_quarter_le.trans (by norm_num))
                (inv_nonneg.mpr hprobB_pos.le)
          _ = 2 / tprob w B := by ring
    calc ∑ ω : Ω, w ω * ∑ x' : Fin n → Ω,
            prodW w x' * 𝒜        ((dT (Fin.cons ω x') A) ^ 2 / 4)
        ≤ ∑ ω : Ω, w ω *
            ((2 - tprob w ((A.filter (fun y => y 0 = ω)).image Fin.tail) / tprob w B) / tprob w B) := by
          apply 𝒢                
          intro ω _
          exact mul_le_mul_of_nonneg_left (hslice_bound ω) (hw_pos ω).le
      _ = (2 * (∑ ω : Ω, w ω) -
            (∑ ω : Ω, w ω * tprob w ((A.filter (fun y => y 0 = ω)).image Fin.tail)) / tprob w B) /
            tprob w B := by
          rw [𝒩             , 𝓒             , ← 𝒯                     , 𝓒             ]
          refine 𝒞                rfl fun ω _ => by ring
      _ = (2 - tprob w A / tprob w B) / tprob w B := by
          rw [hw1, mul_one, ← prob_succ_eq_sum_slices]
      _ ≤ (tprob w A)⁻¹ := by
          rw [div_le_iff₀ hprobB_pos]
          have hneA : tprob w A ≠ 0 := hprobA_pos.ne'
          have hneB : tprob w B ≠ 0 := hprobB_pos.ne'
          have hquad : (2 - tprob w A / tprob w B) * tprob w A ≤ tprob w B := by
            have h1 : (2 - tprob w A / tprob w B) * tprob w A * tprob w B =
                2 * tprob w A * tprob w B - (tprob w A) ^ 2 := by field_simp
            nlinarith [sq_nonneg (tprob w B - tprob w A)]
          calc 2 - tprob w A / tprob w B
              = ((2 - tprob w A / tprob w B) * tprob w A) * (tprob w A)⁻¹ := by field_simp
            _ ≤ tprob w B * (tprob w A)⁻¹ :=
                mul_le_mul_of_nonneg_right hquad (inv_nonneg.mpr hprobA_pos.le)
            _ = (tprob w A)⁻¹ * tprob w B := by ring

end Talagrand

section SymNorm
variable {n : ℕ}

lemma abs_le_one_of_sum_sq {x : Fin n → ℝ} (hx : ∑ i, (x i) ^ 2 ≤ 1) (i : Fin n) : |x i| ≤ 1 := by
  have h : (x i) ^ 2 ≤ 1 :=
    le_trans (𝓃                    (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _)
      (𝒲               i)) hx
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma symNorm_bdd (A : Mat n) : BddAbove {v : Real | exists x : Fin n -> Real,
    𝒥.sum           (fun i : Fin n => (x i)^2) <= 1 /\
    v = abs (𝒥.sum           (fun i : Fin n => 𝒥.sum           (fun j : Fin n => x i*A i j*x j)))} := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  calc |∑ i, ∑ j, x i * A i j * x j| ≤ ∑ i, |∑ j, x i * A i j * x j| :=
        𝒵                         _ _
    _ ≤ ∑ i, ∑ j, |x i * A i j * x j| :=
        𝒢                 (fun i _ => 𝒵                         _ _)
    _ ≤ ∑ i, ∑ j, |A i j| := by
        refine 𝒢                 (fun i _ => 𝒢                 (fun j _ => ?_))
        rw [abs_mul, abs_mul]
        have h1 := abs_le_one_of_sum_sq hx i
        have h2 := abs_le_one_of_sum_sq hx j
        have h3 := abs_nonneg (A i j)
        have h4 := abs_nonneg (x i)
        have h5 := abs_nonneg (x j)
        have h12 : |x i| * |x j| ≤ 1 := by nlinarith
        nlinarith

lemma le_symNorm (A : Mat n) (x : Fin n → ℝ) (hx : ∑ i, (x i) ^ 2 ≤ 1) :
    |∑ i, ∑ j, x i * A i j * x j| ≤ symNorm n A :=
  le_csSup (symNorm_bdd A) ⟨x, hx, rfl⟩

lemma symNorm_nonneg (A : Mat n) : 0 ≤ symNorm n A :=
  le_trans (abs_nonneg _) (le_symNorm A (fun _ => 0) (by simp))

lemma symNorm_le (A : Mat n) (c : ℝ)
    (h : ∀ x : Fin n → ℝ, ∑ i, (x i) ^ 2 ≤ 1 → |∑ i, ∑ j, x i * A i j * x j| ≤ c) :
    symNorm n A ≤ c :=
  csSup_le ⟨0, ⟨fun _ => 0, by simp, by simp⟩⟩ (by rintro v ⟨x, hx, rfl⟩; exact h x hx)

lemma exists_near (A : Mat n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℝ, ∑ i, (x i) ^ 2 ≤ 1 ∧ symNorm n A - ε < |∑ i, ∑ j, x i * A i j * x j| := by
  have hne : Set.Nonempty {v : Real | exists x : Fin n -> Real,
      𝒥.sum           (fun i : Fin n => (x i)^2) <= 1 /\
      v = abs (𝒥.sum           (fun i : Fin n => 𝒥.sum           (fun j : Fin n => x i*A i j*x j)))} :=
    ⟨0, ⟨fun _ => 0, by simp, by simp⟩⟩
  have hlt : symNorm n A - ε < symNorm n A := by linarith
  obtain ⟨v, ⟨x, hx, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨x, hx, hv⟩

end SymNorm

section Conc
variable {n : ℕ}

/-- disagreement indicator -/
def dis {n : ℕ} (b b' : Bits n) (i j : Fin n) : ℝ := if b i j = b' i j then 0 else 1

lemma dis_nonneg (b b' : Bits n) (i j : Fin n) : 0 ≤ dis b b' i j := by
  unfold dis; split_ifs <;> norm_num

lemma adj_sub_le (b b' : Bits n) (i j : Fin n) :
    |adj n b i j - adj n b' i j| ≤ dis b b' i j + dis b b' j i := by
  have h0 := dis_nonneg b b' i j
  have h0' := dis_nonneg b b' j i
  unfold adj
  by_cases hij : i = j
  · subst hij
    simp only [if_true, sub_self, abs_zero]
    exact add_nonneg (dis_nonneg _ _ _ _) (dis_nonneg _ _ _ _)
  · rw [if_neg hij, if_neg hij]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
      unfold dis at h0' ⊢
      cases hb : b i j <;> cases hb' : b' i j <;> simp <;> linarith
    · rw [min_eq_right h, max_eq_left h]
      unfold dis at h0 ⊢
      cases hb : b j i <;> cases hb' : b' j i <;> simp <;> linarith

lemma qf_centered_sub (p : ℝ) (b b' : Bits n) (x : Fin n → ℝ) :
    (∑ i, ∑ j, x i * centered n p b i j * x j) - (∑ i, ∑ j, x i * centered n p b' i j * x j)
      = ∑ i, ∑ j, x i * x j * (adj n b i j - adj n b' i j) := by
  rw [← 𝒯                     ]
  refine 𝒞                rfl (fun i _ => ?_)
  rw [← 𝒯                     ]
  refine 𝒞                rfl (fun j _ => ?_)
  simp only [centered]; ring

lemma qf_centered_dev (p : ℝ) (b b' : Bits n) (x : Fin n → ℝ) :
    |(∑ i, ∑ j, x i * centered n p b i j * x j) - (∑ i, ∑ j, x i * centered n p b' i j * x j)|
      ≤ ∑ i, ∑ j, 2 * |x i| * |x j| * dis b b' i j := by
  rw [qf_centered_sub]
  calc |∑ i, ∑ j, x i * x j * (adj n b i j - adj n b' i j)|
      ≤ ∑ i, ∑ j, |x i * x j * (adj n b i j - adj n b' i j)| :=
        le_trans (𝒵                         _ _)
          (𝒢                 (fun i _ => 𝒵                         _ _))
    _ ≤ ∑ i, ∑ j, (|x i| * |x j| * dis b b' i j + |x j| * |x i| * dis b b' j i) := by
        refine 𝒢                 (fun i _ => 𝒢                 (fun j _ => ?_))
        rw [abs_mul, abs_mul]
        have := adj_sub_le b b' i j
        have hx : 0 ≤ |x i| * |x j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
    _ = ∑ i, ∑ j, 2 * |x i| * |x j| * dis b b' i j := by
        simp only [𝒳                     ]
        rw [𝓁               (f := fun i j => |x j| * |x i| * dis b b' j i)]
        rw [← 𝒳                     ]
        refine 𝒞                rfl (fun i _ => ?_)
        rw [← 𝒳                     ]
        refine 𝒞                rfl (fun j _ => ?_)
        ring

/-- the equivalence between flat bit vectors and bit matrices -/
def flat (n : ℕ) : (Fin (n * n) → Bool) ≃ Bits n where
  toFun z := fun i j => z (finProdFinEquiv (i, j))
  invFun b := fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv z := by
    funext k
    show z (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = z k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv b := by funext i j; simp

lemma flat_apply (z : Fin (n * n) → Bool) (i j : Fin n) :
    flat n z i j = z (finProdFinEquiv (i, j)) := rfl

lemma prodW_flat (p : ℝ) (z : Fin (n * n) → Bool) :
    prodW (w1 p) z = weight n p (flat n z) := by
  unfold prodW
  rw [weight_eq]
  simp only [flat_apply]
  rw [← 𝓉                       (fun i j => w1 p (z (finProdFinEquiv (i, j))))]
  exact (𝔗                  finProdFinEquiv (fun ij => w1 p (z (finProdFinEquiv ij)))
    (fun k => w1 p (z k)) (fun _ => rfl)).symm

lemma tprob_flat (p : ℝ) (P : Bits n → Prop) [DecidablePred P] :
    tprob (w1 p) (𝒥.filter           (fun z : Fin (n * n) → Bool => P (flat n z))) = prob n p P := by
  unfold tprob prob
  rw [𝒸                , 𝒸                ]
  rw [← Equiv.sum_comp (flat n)]
  refine 𝒞                rfl (fun z _ => ?_)
  by_cases h : P (flat n z) <;> simp [h, prodW_flat]

/-- the spectral norm of the centered matrix as a function of the bits -/
noncomputable def fN (n : ℕ) (p : ℝ) (b : Bits n) : ℝ := symNorm n (centered n p b)

lemma key_dT (p a : ℝ) (A : Finset (Fin (n * n) → Bool)) (hA : A.Nonempty)
    (hAa : ∀ y ∈ A, fN n p (flat n y) ≤ a) (z : Fin (n * n) → Bool) :
    fN n p (flat n z) ≤ a + 2 * dT z A := by
  have hdT := dT_nonneg z hA
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨x, hx, hnear⟩ := exists_near (centered n p (flat n z)) hε
  set α : Fin (n * n) → ℝ := fun k =>
    2 * |x (finProdFinEquiv.symm k).1| * |x (finProdFinEquiv.symm k).2| with hαdef
  have hα0 : ∀ k, 0 ≤ α k := fun k => by
    simp only [hαdef]; positivity
  obtain ⟨y, hyA, hy⟩ := exists_mem_sum_le_mul_dT z hA α hα0
  have hsq : ∑ k, (α k) ^ 2 ≤ 4 := by
    have h1 : ∑ k, (α k) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, 4 * ((x i) ^ 2 * (x j) ^ 2) := by
      rw [← 𝓑                      (fun i j => 4 * ((x i) ^ 2 * (x j) ^ 2))]
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine 𝒞                rfl (fun ij _ => ?_)
      simp only [hαdef, Equiv.symm_apply_apply]
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    rw [h1]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, 4 * ((x i) ^ 2 * (x j) ^ 2) =
        4 * ((∑ i, (x i) ^ 2) * (∑ j, (x j) ^ 2)) := by
      rw [𝓼                 , 𝒩             ]
      refine 𝒞                rfl (fun i _ => ?_)
      rw [𝒩             ]
    rw [h2]
    have h3 : 0 ≤ ∑ i, (x i) ^ 2 := 𝒴                 (fun i _ => sq_nonneg _)
    nlinarith
  have hsqrt : 𝒦         (∑ k, (α k) ^ 2) ≤ 2 := by
    rw [show (2:ℝ) = 𝒦         4 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, 𝓗            (by norm_num)]]
    exact 𝓅                 hsq
  have hsum : ∑ i, ∑ j, 2 * |x i| * |x j| * dis (flat n z) (flat n y) i j
      = ∑ k ∈ 𝒥.filter           (fun k => z k ≠ y k), α k := by
    rw [𝒸                ]
    rw [← 𝓑                      (fun i j => 2 * |x i| * |x j| * dis (flat n z) (flat n y) i j)]
    rw [← Equiv.sum_comp finProdFinEquiv (fun k => if z k ≠ y k then α k else 0)]
    refine 𝒞                rfl (fun ij _ => ?_)
    simp only [hαdef, Equiv.symm_apply_apply, dis, flat_apply]
    by_cases h : z (finProdFinEquiv ij) = y (finProdFinEquiv ij)
    · simp [h]
    · simp [h]
  have hdev := qf_centered_dev p (flat n z) (flat n y) x
  have hy' := le_symNorm (centered n p (flat n y)) x hx
  have hfy := hAa y hyA
  unfold fN at hfy ⊢
  have habs : |∑ i, ∑ j, x i * centered n p (flat n z) i j * x j| ≤
      |∑ i, ∑ j, x i * centered n p (flat n y) i j * x j| +
      |(∑ i, ∑ j, x i * centered n p (flat n z) i j * x j) -
        (∑ i, ∑ j, x i * centered n p (flat n y) i j * x j)| := by
    have := abs_sub_abs_le_abs_sub (∑ i, ∑ j, x i * centered n p (flat n z) i j * x j)
      (∑ i, ∑ j, x i * centered n p (flat n y) i j * x j)
    linarith
  have hmul : 𝒦         (∑ k, (α k) ^ 2) * dT z A ≤ 2 * dT z A :=
    mul_le_mul_of_nonneg_right hsqrt hdT
  linarith

lemma conc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a u : ℝ) (hu : 0 ≤ u) :
    prob n p (fun b => a + u ≤ fN n p b) * prob n p (fun b => fN n p b ≤ a) ≤
      𝒜        (-(u ^ 2) / 16) := by
  have hw_pos : ∀ β, 0 < w1 p β := fun β => by cases β <;> simp [w1] <;> linarith
  have hw1 : ∑ β : Bool, w1 p β = 1 := by simp [w1]
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin (n * n) → Bool),
      A = 𝒥.filter           (fun z => fN n p (flat n z) ≤ a) := ⟨_, rfl⟩
  have hPA : tprob (w1 p) A = prob n p (fun b => fN n p b ≤ a) := by
    rw [hAdef]; exact tprob_flat p (fun b => fN n p b ≤ a)
  have hPB : tprob (w1 p) (𝒥.filter           (fun z => a + u ≤ fN n p (flat n z))) =
      prob n p (fun b => a + u ≤ fN n p b) := tprob_flat p (fun b => a + u ≤ fN n p b)
  by_cases hA : A.Nonempty
  · have hprobA : 0 < tprob (w1 p) A := prob_pos hw_pos hA
    have htal := talagrand_inequality (w1 p) hw_pos hw1 (n * n) A hA
    have hAa : ∀ y ∈ A, fN n p (flat n y) ≤ a := fun y hy => by
      rw [hAdef, 𝒱                ] at hy; exact hy.2
    have hlow : tprob (w1 p) (𝒥.filter           (fun z => a + u ≤ fN n p (flat n z))) *
        𝒜        (u ^ 2 / 16) ≤
        ∑ z : Fin (n * n) → Bool, prodW (w1 p) z * 𝒜        ((dT z A) ^ 2 / 4) := by
      unfold tprob
      rw [𝓘             , 𝒸                ]
      refine 𝒢                 (fun z _ => ?_)
      have hpz := prodW_pos hw_pos z
      split_ifs with hz
      · apply mul_le_mul_of_nonneg_left _ hpz.le
        apply 𝒾.mpr              
        have hk := key_dT p a A hA hAa z
        have hd : u / 2 ≤ dT z A := by linarith
        have hu2 : 0 ≤ u / 2 := by linarith
        have : (u / 2) ^ 2 ≤ (dT z A) ^ 2 := pow_le_pow_left₀ hu2 hd 2
        nlinarith
      · have := 𝒰            ((dT z A) ^ 2 / 4)
        positivity
    rw [hPB] at hlow
    rw [← hPA]
    have h1 : prob n p (fun b => a + u ≤ fN n p b) * 𝒜        (u ^ 2 / 16) ≤
        (tprob (w1 p) A)⁻¹ := le_trans hlow htal
    have h2 := mul_le_mul_of_nonneg_right h1 hprobA.le
    rw [inv_mul_cancel₀ hprobA.ne'] at h2
    have h3 : 𝒜        (-(u ^ 2) / 16) * 𝒜        (u ^ 2 / 16) = 1 := by
      rw [← 𝒻           , show -(u ^ 2) / 16 + u ^ 2 / 16 = 0 by ring, 𝔒            ]
    have h4 := 𝒰            (u ^ 2 / 16)
    have h5 : 0 ≤ prob n p (fun b => a + u ≤ fN n p b) * tprob (w1 p) A := by
      have := prob_nonneg (n := n) hp0.le hp1.le (fun b => a + u ≤ fN n p b)
      positivity
    nlinarith [𝒰            (-(u ^ 2) / 16)]
  · have hA0 : A = ∅ := 𝓪.mp                                hA
    have : prob n p (fun b => fN n p b ≤ a) = 0 := by
      rw [← hPA, hA0]; simp [tprob]
    rw [this, mul_zero]; exact (𝒰            _).le

/-- existence of a median for any function of the bits -/
lemma exists_median {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Bits n → ℝ) :
    ∃ M : ℝ, 1 / 2 ≤ prob n p (fun b => g b ≤ M) ∧ 1 / 2 ≤ prob n p (fun b => M ≤ g b) := by
  classical
  set V := 𝒥.image           g with hV
  have hVne : V.Nonempty := 𝔡.image                    g
  set S := V.filter (fun t => 1 / 2 ≤ prob n p (fun b => g b ≤ t)) with hS
  have hmaxS : V.max' hVne ∈ S := by
    simp only [hS, 𝒱                ]
    refine ⟨𝔄               _ _, ?_⟩
    have : prob n p (fun b => g b ≤ V.max' hVne) = 1 := by
      have hc := prob_compl p (fun b => g b ≤ V.max' hVne)
      have h0 : prob n p (fun b => ¬ g b ≤ V.max' hVne) = 0 := by
        unfold prob
        apply 𝓊                 
        intro b hb
        simp only [𝒱                ] at hb
        exact absurd (𝔈              V (g b) (𝓏                       g (𝒲               b))) hb.2
      linarith
    rw [this]; norm_num
  have hSne : S.Nonempty := ⟨_, hmaxS⟩
  set M := S.min' hSne with hM
  have hMS : M ∈ S := 𝔮               S hSne
  refine ⟨M, (𝒱.mp                 hMS).2, ?_⟩
  have hlt : prob n p (fun b => g b < M) ≤ 1 / 2 := by
    by_cases hT : ∃ b, g b < M
    · set T := (𝒥.filter           (fun b => g b < M)).image g with hTdef
      have hTne : T.Nonempty := by
        obtain ⟨b, hb⟩ := hT
        exact ⟨g b, 𝓏                       g (by simp [hb])⟩
      set t' := T.max' hTne with ht'
      have ht'T : t' ∈ T := 𝔄               T hTne
      obtain ⟨b0, hb0, hb0t⟩ := 𝓚.mp                ht'T
      have ht'M : t' < M := by
        simp only [𝒱                ] at hb0; rw [← hb0t]; exact hb0.2
      have ht'V : t' ∈ V := by rw [← hb0t]; exact 𝓏                       g (𝒲               _)
      have hnot : ¬ (1 / 2 ≤ prob n p (fun b => g b ≤ t')) := by
        intro h
        have : t' ∈ S := 𝒱.mpr                 ⟨ht'V, h⟩
        have := 𝔯              S t' this
        linarith
      push Not at hnot
      calc prob n p (fun b => g b < M) ≤ prob n p (fun b => g b ≤ t') := by
            apply prob_mono hp0 hp1
            intro b hb
            exact 𝔈              T (g b) (𝓏                       g (by simp [hb]))
        _ ≤ 1 / 2 := hnot.le
    · push Not at hT
      have : prob n p (fun b => g b < M) = 0 := by
        unfold prob
        apply 𝓊                 
        intro b hb
        simp only [𝒱                ] at hb
        exact absurd hb.2 (not_lt.mpr (hT b))
      rw [this]; norm_num
  have hc := prob_compl p (fun b => M ≤ g b)
  have : prob n p (fun b => ¬ M ≤ g b) = prob n p (fun b => g b < M) := by
    unfold prob; congr 1; ext b; simp
  linarith

end Conc

end OMA.P394467

namespace OMA.P394467
open Finset Matrix

section NBsec
variable {n : ℕ}

/-- the nonbacktracking matrix of `H` on oriented pairs `(i, j)` -/
def NB (H : Fin n → Fin n → ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  fun e f => if e.2 = f.1 ∧ e.1 ≠ f.2 then H f.1 f.2 else 0

lemma NB_mulVec (H : Fin n → Fin n → ℝ) (x : Fin n × Fin n → ℝ) (e : Fin n × Fin n) :
    (NB H *ᵥ x) e = ∑ l, if l = e.1 then 0 else H e.2 l * x (e.2, l) := by
  simp only [𝔎            , dotProduct, NB]
  rw [𝓇                    ]
  rw [𝓓                    e.2]
  · refine 𝒞                rfl (fun l _ => ?_)
    by_cases h : l = e.1
    · subst h; simp
    · have h' : e.1 ≠ l := fun h'' => h h''.symm
      simp [h', h]
  · intro k _ hk
    apply 𝓊                 
    intro l _
    have : ¬ (e.2 = k) := fun h => hk h.symm
    simp [this]
  · simp

noncomputable def Hl (H : Fin n → Fin n → ℝ) (l : ℝ) (i j : Fin n) : ℝ :=
  l * H i j / (l ^ 2 - (H i j) ^ 2)

noncomputable def ml (H : Fin n → Fin n → ℝ) (l : ℝ) (i : Fin n) : ℝ :=
  1 + ∑ k, (H i k) ^ 2 / (l ^ 2 - (H i k) ^ 2)

/-- Ihara-Bass direction (BBK Lemma 4.1, real version, zero diagonal) -/
lemma eig_of_ker (H : Fin n → Fin n → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0)
    {l : ℝ} (hl : 0 < l) (hden : ∀ i j, (H i j) ^ 2 < l ^ 2) (y : Fin n → ℝ)
    (hy : ∀ i, ml H l i * y i = ∑ k, Hl H l i k * y k) (hy0 : y ≠ 0) :
    ∃ x : Fin n × Fin n → ℝ, x ≠ 0 ∧ NB H *ᵥ x = l • x := by
  have hD : ∀ i j, l ^ 2 - (H i j) ^ 2 ≠ 0 := fun i j => by have := hden i j; linarith
  have hlne : l ≠ 0 := hl.ne'
  let x : Fin n × Fin n → ℝ := fun e =>
    (l * y e.2 - H e.2 e.1 * y e.1) / (l ^ 2 - (H e.2 e.1) ^ 2)
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    apply hy0
    funext i
    have h1 : x (i, i) = 0 := by rw [hx0]; rfl
    have h2 : x (i, i) = y i / l := by
      show (l * y i - H i i * y i) / (l ^ 2 - (H i i) ^ 2) = y i / l
      rw [hdiag i]
      field_simp
      try ring
    rw [h2] at h1
    simpa [hlne] using h1
  · funext e
    obtain ⟨j, i⟩ := e
    rw [NB_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k, H i k * x (i, k) = y i := by
      have hk : ∀ k, H i k * x (i, k) =
          Hl H l i k * y k - (H i k) ^ 2 / (l ^ 2 - (H i k) ^ 2) * y i := by
        intro k
        show H i k * ((l * y k - H k i * y i) / (l ^ 2 - (H k i) ^ 2)) =
          l * H i k / (l ^ 2 - (H i k) ^ 2) * y k - (H i k) ^ 2 / (l ^ 2 - (H i k) ^ 2) * y i
        rw [hsym k i]
        have := hD i k
        field_simp
        try ring
      rw [𝒞                rfl (fun k _ => hk k), 𝒯                     , ← hy i,
        ← 𝓘             ]
      simp only [ml]; ring
    have hite : ∑ k, (if k = j then 0 else H i k * x (i, k)) =
        ∑ k, H i k * x (i, k) - H i j * x (i, j) := by
      have h1 : ∑ k, H i k * x (i, k) = ∑ k, ((if k = j then H i k * x (i, k) else 0) +
          (if k = j then 0 else H i k * x (i, k))) := by
        refine 𝒞                rfl (fun k _ => ?_); split_ifs <;> simp
      rw [h1, 𝒳                     ]
      simp [𝔧                 ]
    show ∑ k, (if k = j then 0 else H i k * x (i, k)) = l * x (j, i)
    rw [hite, hsum]
    show y i - H i j * ((l * y j - H j i * y i) / (l ^ 2 - (H j i) ^ 2)) =
      l * ((l * y i - H i j * y j) / (l ^ 2 - (H i j) ^ 2))
    rw [hsym j i]
    have := hD i j
    field_simp
    try ring

/-- a real eigenvalue of the nonbacktracking matrix is bounded by a trace of powers -/
lemma eig_le_trace (H : Fin n → Fin n → ℝ) {l : ℝ} (x : Fin n × Fin n → ℝ) (hx : x ≠ 0)
    (hB : NB H *ᵥ x = l • x) (m : ℕ) :
    l ^ (2 * m) ≤ ∑ e, ∑ f, ((NB H ^ m) e f) ^ 2 := by
  have hpow : (NB H ^ m) *ᵥ x = l ^ m • x := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← 𝔟                   , hB, 𝔞                 , ih, smul_smul, pow_succ,
        mul_comm l (l ^ k)]
  have hX : 0 < ∑ e, (x e) ^ 2 := by
    obtain ⟨e0, he0⟩ : ∃ e0, x e0 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact lt_of_lt_of_le (by positivity) (𝓃                    (f := fun e => (x e) ^ 2)
      (fun e _ => sq_nonneg _) (𝒲               e0))
  have hCS : ∀ e, (((NB H ^ m) *ᵥ x) e) ^ 2 ≤ (∑ f, ((NB H ^ m) e f) ^ 2) * ∑ f, (x f) ^ 2 := by
    intro e
    simp only [𝔎            , dotProduct]
    exact 𝔥                              _ _ _
  have hsum : ∑ e, (((NB H ^ m) *ᵥ x) e) ^ 2 = l ^ (2 * m) * ∑ e, (x e) ^ 2 := by
    rw [hpow, 𝒩             ]
    refine 𝒞                rfl (fun e _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : l ^ (2 * m) * ∑ e, (x e) ^ 2 ≤ (∑ e, ∑ f, ((NB H ^ m) e f) ^ 2) * ∑ f, (x f) ^ 2 := by
    rw [← hsum, 𝓘             ]
    exact 𝒢                 (fun e _ => hCS e)
  exact le_of_mul_le_mul_right h2 hX

/-- quadratic form of `M(l) - H(l)` -/
noncomputable def Qf (H : Fin n → Fin n → ℝ) (l : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ml H l i * (v i) ^ 2 - ∑ i, ∑ j, v i * Hl H l i j * v j

lemma Qf_smul (H : Fin n → Fin n → ℝ) (l c : ℝ) (v : Fin n → ℝ) :
    Qf H l (c • v) = c ^ 2 * Qf H l v := by
  simp only [Qf, Pi.smul_apply, smul_eq_mul, 𝒩             , mul_sub]
  congr 1
  · refine 𝒞                rfl (fun i _ => ?_); ring
  · refine 𝒞                rfl (fun i _ => 𝒞                rfl (fun j _ => ?_)); ring

lemma psd_ker {A : Fin n → Fin n → ℝ} (hsymA : ∀ i j, A i j = A j i)
    (hpsd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j) (v : Fin n → ℝ)
    (hv : ∑ i, ∑ j, v i * A i j * v j = 0) : ∀ i, ∑ j, A i j * v j = 0 := by
  set w : Fin n → ℝ := fun i => ∑ j, A i j * v j with hw
  have hexp : ∀ t : ℝ, ∑ i, ∑ j, (v i + t * w i) * A i j * (v j + t * w j) =
      2 * t * ∑ i, (w i) ^ 2 + t ^ 2 * ∑ i, ∑ j, w i * A i j * w j := by
    intro t
    have e1 : ∀ i j, (v i + t * w i) * A i j * (v j + t * w j) =
        v i * A i j * v j + t * (w i * (A i j * v j)) + t * (w j * (A j i * v i)) +
          t ^ 2 * (w i * A i j * w j) := by
      intro i j; rw [hsymA j i]; ring
    simp only [e1, 𝒳                     , ← 𝒩             , hv, zero_add]
    have e2 : ∑ i, w i * ∑ j, A i j * v j = ∑ i, (w i) ^ 2 := by
      refine 𝒞                rfl (fun i _ => ?_); rw [hw]; ring
    have e3 : ∑ i, ∑ j, w j * (A j i * v i) = ∑ i, (w i) ^ 2 := by
      rw [𝓁              ]
      refine 𝒞                rfl (fun j _ => ?_)
      rw [← 𝒩             ]; rw [hw]; ring
    rw [e2, e3]; ring
  have hW : ∑ i, (w i) ^ 2 = 0 := by
    have hW0 : 0 ≤ ∑ i, (w i) ^ 2 := 𝒴                 (fun i _ => sq_nonneg _)
    set Qw := ∑ i, ∑ j, w i * A i j * w j
    by_contra hne
    have hpos : 0 < ∑ i, (w i) ^ 2 := lt_of_le_of_ne hW0 (Ne.symm hne)
    -- choose t = -s with s small
    have hQw : 0 ≤ Qw := hpsd w
    set s := (∑ i, (w i) ^ 2) / (Qw + 1) with hs
    have hs0 : 0 < s := by positivity
    have h := hpsd (fun i => v i + (-s) * w i)
    rw [hexp (-s)] at h
    have : s * Qw < ∑ i, (w i) ^ 2 := by
      rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  intro i
  have : (w i) ^ 2 = 0 := by
    have hle := 𝓃                    (f := fun j => (w j) ^ 2) (fun j _ => sq_nonneg _)
      (𝒲               i)
    have := sq_nonneg (w i)
    try simp only at hle
    linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

end NBsec

end OMA.P394467

namespace OMA.P394467
open Finset Matrix

section Thm22
variable {n : ℕ}

lemma abs_le_one_of_sq_sum_eq {x : Fin n → ℝ} (hx : ∑ i, (x i) ^ 2 = 1) (i : Fin n) : |x i| ≤ 1 := by
  have h : (x i) ^ 2 ≤ 1 :=
    le_trans (𝓃                    (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _)
      (𝒲               i)) hx.le
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma sphere_compact : IsCompact {v : Fin n → ℝ | ∑ i, (v i) ^ 2 = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2))
      continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    rw [𝕒               ]
    exact abs_le_one_of_sq_sum_eq hv i

lemma schur {E : Fin n → Fin n → ℝ} (hsym : ∀ i j, E i j = E j i) {c : ℝ}
    (hrow : ∀ i, ∑ j, |E i j| ≤ c) (v : Fin n → ℝ) :
    |∑ i, ∑ j, v i * E i j * v j| ≤ c * ∑ i, (v i) ^ 2 := by
  have h1 : ∀ i j, |v i * E i j * v j| ≤ |E i j| * (v i) ^ 2 / 2 + |E i j| * (v j) ^ 2 / 2 := by
    intro i j
    rw [abs_mul, abs_mul]
    have hE := abs_nonneg (E i j)
    have h2 : |v i| * |v j| ≤ (v i) ^ 2 / 2 + (v j) ^ 2 / 2 := by
      have := sq_nonneg (|v i| - |v j|)
      rw [← sq_abs (v i), ← sq_abs (v j)]
      nlinarith
    calc |v i| * |E i j| * |v j| = |E i j| * (|v i| * |v j|) := by ring
      _ ≤ |E i j| * ((v i) ^ 2 / 2 + (v j) ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hE
      _ = _ := by ring
  have hA : ∑ i, ∑ j, |E i j| * (v i) ^ 2 / 2 ≤ c / 2 * ∑ i, (v i) ^ 2 := by
    have : ∀ i, ∑ j, |E i j| * (v i) ^ 2 / 2 = (v i) ^ 2 / 2 * ∑ j, |E i j| := by
      intro i; rw [𝒩             ]; refine 𝒞                rfl (fun j _ => ?_); ring
    rw [𝒞                rfl (fun i _ => this i), 𝒩             ]
    refine 𝒢                 (fun i _ => ?_)
    have := hrow i
    have h0 : 0 ≤ (v i) ^ 2 / 2 := by positivity
    nlinarith
  have hB : ∑ i, ∑ j, |E i j| * (v j) ^ 2 / 2 ≤ c / 2 * ∑ i, (v i) ^ 2 := by
    rw [𝓁              ]
    have : ∀ j, ∑ i, |E i j| * (v j) ^ 2 / 2 = (v j) ^ 2 / 2 * ∑ i, |E j i| := by
      intro j; rw [𝒩             ]; refine 𝒞                rfl (fun i _ => ?_)
      rw [hsym i j]; ring
    rw [𝒞                rfl (fun j _ => this j), 𝒩             ]
    refine 𝒢                 (fun j _ => ?_)
    have := hrow j
    have h0 : 0 ≤ (v j) ^ 2 / 2 := by positivity
    nlinarith
  calc |∑ i, ∑ j, v i * E i j * v j| ≤ ∑ i, ∑ j, |v i * E i j * v j| :=
        le_trans (𝒵                         _ _)
          (𝒢                 (fun i _ => 𝒵                         _ _))
    _ ≤ ∑ i, ∑ j, (|E i j| * (v i) ^ 2 / 2 + |E i j| * (v j) ^ 2 / 2) :=
        𝒢                 (fun i _ => 𝒢                 (fun j _ => h1 i j))
    _ = ∑ i, ∑ j, |E i j| * (v i) ^ 2 / 2 + ∑ i, ∑ j, |E i j| * (v j) ^ 2 / 2 := by
        rw [← 𝒳                     ]
        refine 𝒞                rfl (fun i _ => ?_)
        rw [← 𝒳                     ]
    _ ≤ c * ∑ i, (v i) ^ 2 := by linarith

lemma Hl_sym (H : Fin n → Fin n → ℝ) (hsym : ∀ i j, H i j = H j i) (l : ℝ) (i j : Fin n) :
    Hl H l i j = Hl H l j i := by
  simp only [Hl, hsym i j]

lemma sq_le_one_of_abs {a : ℝ} (h : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  rw [← sq_abs]; nlinarith [abs_nonneg a]

lemma Qf_cont (H : Fin n → Fin n → ℝ) (hH1 : ∀ i j, |H i j| ≤ 1) {l1 : ℝ} (hl1 : 1 < l1) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => Qf H (max p.1 l1) p.2) := by
  have hden : ∀ (t : ℝ) i j, (max t l1) ^ 2 - (H i j) ^ 2 ≠ 0 := by
    intro t i j
    have h1 : l1 ≤ max t l1 := le_max_right _ _
    have h2 := sq_le_one_of_abs (hH1 i j)
    nlinarith
  have hm : Continuous (fun p : ℝ × (Fin n → ℝ) => max p.1 l1) :=
    continuous_fst.max continuous_const
  unfold Qf ml Hl
  refine Continuous.sub ?_ ?_
  · refine continuous_finset_sum _ (fun i _ => ?_)
    refine Continuous.mul ?_ (((continuous_apply i).comp continuous_snd).pow 2)
    refine continuous_const.add (continuous_finset_sum _ (fun k _ => ?_))
    exact continuous_const.div ((hm.pow 2).sub continuous_const) (fun p => hden p.1 i k)
  · refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => ?_))
    refine Continuous.mul (Continuous.mul ((continuous_apply i).comp continuous_snd) ?_)
      ((continuous_apply j).comp continuous_snd)
    exact (hm.mul continuous_const).div ((hm.pow 2).sub continuous_const) (fun p => hden p.1 i j)

lemma Qf_eq (H : Fin n → Fin n → ℝ) (l : ℝ) (v : Fin n → ℝ) :
    Qf H l v = ∑ i, ∑ j, v i * ((if i = j then ml H l i else 0) - Hl H l i j) * v j := by
  unfold Qf
  rw [← 𝒯                     ]
  refine 𝒞                rfl (fun i _ => ?_)
  have : ∑ j, v i * ((if i = j then ml H l i else 0) - Hl H l i j) * v j =
      ∑ j, (if i = j then v i * ml H l i * v j else 0) - ∑ j, v i * Hl H l i j * v j := by
    rw [← 𝒯                     ]
    refine 𝒞                rfl (fun j _ => ?_)
    split_ifs <;> ring
  rw [this, 𝓩                ]
  simp only [𝒲              , if_true]
  ring

lemma Q_large (H : Fin n → Fin n → ℝ) (hH1 : ∀ i j, |H i j| ≤ 1) {L : ℝ}
    (hL : 4 * (n : ℝ) + 4 ≤ L) (hsym : ∀ i j, H i j = H j i) (v : Fin n → ℝ) :
    (1 / 2) * ∑ i, (v i) ^ 2 ≤ Qf H L v := by
  have hL2 : 2 ≤ L := by have : (0:ℝ) ≤ n := 𝓂               n; linarith
  have hden : ∀ i j, 0 < L ^ 2 - (H i j) ^ 2 := by
    intro i j; have := sq_le_one_of_abs (hH1 i j); nlinarith
  have hml : ∀ i, 1 ≤ ml H L i := by
    intro i
    unfold ml
    have : 0 ≤ ∑ k, (H i k) ^ 2 / (L ^ 2 - (H i k) ^ 2) :=
      𝒴                 (fun k _ => div_nonneg (sq_nonneg _) (hden i k).le)
    linarith
  have hHl : ∀ i j, |Hl H L i j| ≤ 2 / L := by
    intro i j
    unfold Hl
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0:ℝ) < L), abs_of_pos (hden i j)]
    rw [div_le_div_iff₀ (hden i j) (by linarith)]
    have h1 := hH1 i j
    have h2 := sq_le_one_of_abs (hH1 i j)
    have h3 := abs_nonneg (H i j)
    nlinarith
  have hrow : ∀ i, ∑ j, |Hl H L i j| ≤ 1 / 2 := by
    intro i
    calc ∑ j, |Hl H L i j| ≤ ∑ _j : Fin n, 2 / L := 𝒢                 (fun j _ => hHl i j)
      _ = (n : ℝ) * (2 / L) := by simp
      _ ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          linarith
  have hS := schur (Hl_sym H hsym L) hrow v
  have hM : ∑ i, (v i) ^ 2 ≤ ∑ i, ml H L i * (v i) ^ 2 :=
    𝒢                 (fun i _ => by nlinarith [hml i, sq_nonneg (v i)])
  unfold Qf
  have := (abs_le.mp hS).2
  linarith

lemma ivt_zero {f : ℝ → (Fin n → ℝ) → ℝ} (hf : Continuous ↿f) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) {a b : ℝ} (hab : a ≤ b)
    (ha : ∃ v ∈ K, f a v ≤ 0) (hb : ∀ v ∈ K, 0 ≤ f b v) :
    ∃ t ∈ Set.Icc a b, ∃ v0 ∈ K, f t v0 = 0 ∧ ∀ v ∈ K, 0 ≤ f t v := by
  have hft : ∀ t, Continuous (f t) := fun t => hf.comp (Continuous.prodMk_right t)
  have hφ : Continuous (fun t => sInf (f t '' K)) := hK.continuous_sInf hf
  have hbdd : ∀ t, BddBelow (f t '' K) := fun t => (hK.image (hft t)).bddBelow
  have hφa : sInf (f a '' K) ≤ 0 := by
    obtain ⟨v, hv, hfv⟩ := ha
    exact le_trans (csInf_le (hbdd a) ⟨v, hv, rfl⟩) hfv
  have hφb : 0 ≤ sInf (f b '' K) :=
    le_csInf (hKne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hb v hv)
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hab hφ.continuousOn ⟨hφa, hφb⟩
  have hφt' : sInf (f t '' K) = 0 := hφt
  obtain ⟨v0, hv0K, hv0⟩ := (hK.image (hft t)).sInf_mem (hKne.image _)
  refine ⟨t, ht, v0, hv0K, ?_, ?_⟩
  · rw [hv0]; exact hφt'
  · intro v hv
    have := csInf_le (hbdd t) ⟨v, hv, rfl⟩
    linarith

lemma unit_of_pos {v : Fin n → ℝ} (hN : 0 < ∑ i, (v i) ^ 2) :
    ∑ i, (((𝒦         (∑ i, (v i) ^ 2))⁻¹ • v) i) ^ 2 = 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← 𝒩             , inv_pow, 𝓀            hN.le, inv_mul_cancel₀ hN.ne']

lemma zero_of_sum_sq {v : Fin n → ℝ} (h : ∑ i, (v i) ^ 2 = 0) : ∀ i, v i = 0 := by
  intro i
  have h1 := 𝓃                    (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg _)
    (𝒲               i)
  have h2 : (v i) ^ 2 ≤ 0 := by
    have : (fun j => (v j) ^ 2) i = (v i) ^ 2 := rfl
    linarith
  nlinarith [sq_nonneg (v i)]

/-- positive semidefiniteness of `M(l) - H(l)` above the nonbacktracking eigenvalues -/
lemma psd_all (H : Fin n → Fin n → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0)
    (hH1 : ∀ i j, |H i j| ≤ 1) {l0 : ℝ} (hl0 : 1 ≤ l0)
    (hno : ∀ l, l0 < l → ∀ x : Fin n × Fin n → ℝ, NB H *ᵥ x = l • x → x = 0) :
    ∀ l, l0 < l → ∀ v, 0 ≤ Qf H l v := by
  intro l1 hl1 v1
  by_contra hneg
  push Not at hneg
  have hl1' : 1 < l1 := by linarith
  have hN : 0 < ∑ i, (v1 i) ^ 2 := by
    rcases (𝒴                 (fun i _ => sq_nonneg (v1 i)) :
      0 ≤ ∑ i, (v1 i) ^ 2).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := zero_of_sum_sq h.symm
      have : Qf H l1 v1 = 0 := by simp [Qf, hz]
      linarith
  have hu1 := unit_of_pos hN
  have hQu1 : Qf H l1 ((𝒦         (∑ i, (v1 i) ^ 2))⁻¹ • v1) < 0 := by
    rw [Qf_smul]
    have : 0 < ((𝒦         (∑ i, (v1 i) ^ 2))⁻¹) ^ 2 := by positivity
    nlinarith
  have hK : IsCompact {v : Fin n → ℝ | ∑ i, (v i) ^ 2 = 1} := sphere_compact
  have hL1 : l1 ≤ max (4 * (n : ℝ) + 4) (l1 + 1) := by
    have := le_max_right (4 * (n : ℝ) + 4) (l1 + 1); linarith
  have hlarge : ∀ v ∈ {v : Fin n → ℝ | ∑ i, (v i) ^ 2 = 1},
      0 ≤ Qf H (max (max (4 * (n : ℝ) + 4) (l1 + 1)) l1) v := by
    intro v hv
    rw [max_eq_left hL1]
    have := Q_large H hH1 (le_max_left _ _ : 4 * (n : ℝ) + 4 ≤ max (4 * (n : ℝ) + 4) (l1 + 1))
      hsym v
    have hv' : ∑ i, (v i) ^ 2 = 1 := hv
    rw [hv'] at this
    linarith
  have hstart : ∃ v ∈ {v : Fin n → ℝ | ∑ i, (v i) ^ 2 = 1}, Qf H (max l1 l1) v ≤ 0 :=
    ⟨_, hu1, by rw [max_self]; exact hQu1.le⟩
  obtain ⟨t, ht, v0, hv0K, hv0, hpsdK⟩ :=
    ivt_zero (f := fun t v => Qf H (max t l1) v) (Qf_cont H hH1 hl1') hK ⟨_, hu1⟩ hL1
      hstart hlarge
  have htl : max t l1 = t := max_eq_left ht.1
  have hv0' : Qf H t v0 = 0 := by have := hv0; simp only [htl] at this; exact this
  have hpsdK' : ∀ v ∈ {v : Fin n → ℝ | ∑ i, (v i) ^ 2 = 1}, 0 ≤ Qf H t v := by
    intro v hv; have := hpsdK v hv; simp only [htl] at this; exact this
  have hpsdt : ∀ v, 0 ≤ Qf H t v := by
    intro v
    by_cases hv : ∑ i, (v i) ^ 2 = 0
    · have hz := zero_of_sum_sq hv
      simp [Qf, hz]
    · have hpos : 0 < ∑ i, (v i) ^ 2 :=
        lt_of_le_of_ne (𝒴                 (fun i _ => sq_nonneg _)) (Ne.symm hv)
      have h1 := hpsdK' _ (unit_of_pos hpos)
      rw [Qf_smul] at h1
      have : 0 < ((𝒦         (∑ i, (v i) ^ 2))⁻¹) ^ 2 := by positivity
      nlinarith
  have hsymA : ∀ i j, ((if i = j then ml H t i else 0) - Hl H t i j) =
      ((if j = i then ml H t j else 0) - Hl H t j i) := by
    intro i j
    rw [Hl_sym H hsym t i j]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hker := psd_ker (A := fun i j => (if i = j then ml H t i else 0) - Hl H t i j) hsymA
    (fun v => by rw [← Qf_eq]; exact hpsdt v) v0 (by rw [← Qf_eq]; exact hv0')
  have hy : ∀ i, ml H t i * v0 i = ∑ k, Hl H t i k * v0 k := by
    intro i
    have h := hker i
    simp only [sub_mul, 𝒯                     , ite_mul, zero_mul, 𝓩                ,
      𝒲              , if_true] at h
    linarith
  have hv00 : v0 ≠ 0 := by
    intro h
    have : ∑ i, (v0 i) ^ 2 = 1 := hv0K
    rw [h] at this; simp at this
  have htpos : 0 < t := by linarith [ht.1]
  have hden : ∀ i j, (H i j) ^ 2 < t ^ 2 := by
    intro i j; have := sq_le_one_of_abs (hH1 i j); nlinarith [ht.1]
  obtain ⟨x, hx0, hx⟩ := eig_of_ker H hsym hdiag htpos hden v0 hy hv00
  exact hx0 (hno t (by linarith [ht.1]) x hx)

/-- BBK Proposition 4.2 (one side), real version -/
lemma bound42 (H : Fin n → Fin n → ℝ) (hsym : ∀ i j, H i j = H j i) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hHε : ∀ i j, |H i j| ≤ ε) (hrow : ∀ i, ∑ j, (H i j) ^ 2 ≤ 1 + ε)
    {l : ℝ} (hl : 1 + ε ≤ l) (hpsd : ∀ v, 0 ≤ Qf H l v) (v : Fin n → ℝ)
    (hv : ∑ i, (v i) ^ 2 ≤ 1) :
    ∑ i, ∑ j, v i * H i j * v j ≤ l + 1 / l + 5 * ε * l := by
  have hl1 : 1 ≤ l := by linarith
  have hlpos : 0 < l := by linarith
  have hHsq : ∀ i j, (H i j) ^ 2 ≤ ε ^ 2 := by
    intro i j; have := hHε i j; rw [← sq_abs]; nlinarith [abs_nonneg (H i j)]
  have hden : ∀ i j, 1 ≤ l ^ 2 - (H i j) ^ 2 := by
    intro i j; have := hHsq i j; nlinarith
  have hdenpos : ∀ i j, 0 < l ^ 2 - (H i j) ^ 2 := fun i j => by linarith [hden i j]
  -- (a) the error matrix E = Hl - H / l
  set E : Fin n → Fin n → ℝ := fun i j => Hl H l i j - H i j / l with hE
  have hEsym : ∀ i j, E i j = E j i := by intro i j; simp only [hE, Hl_sym H hsym l i j, hsym i j]
  have hEij : ∀ i j, |E i j| ≤ ε * (H i j) ^ 2 := by
    intro i j
    have hEform : E i j = (H i j) ^ 3 / (l * (l ^ 2 - (H i j) ^ 2)) := by
      simp only [hE, Hl]
      have := hdenpos i j
      field_simp
      try ring
    have hpos : 0 < l * (l ^ 2 - (H i j) ^ 2) := mul_pos hlpos (hdenpos i j)
    rw [hEform, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : |H i j ^ 3| = |H i j| * (H i j) ^ 2 := by
      rw [abs_pow, show |H i j| ^ 3 = |H i j| * |H i j| ^ 2 by ring, sq_abs]
    rw [h1]
    have h2 : 1 ≤ l * (l ^ 2 - (H i j) ^ 2) := by nlinarith [hden i j]
    have h3 := hHε i j
    have h4 := sq_nonneg (H i j)
    have h5 : |H i j| * (H i j) ^ 2 ≤ ε * (H i j) ^ 2 := mul_le_mul_of_nonneg_right h3 h4
    have h6 : ε * (H i j) ^ 2 * 1 ≤ ε * (H i j) ^ 2 * (l * (l ^ 2 - (H i j) ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hErow : ∀ i, ∑ j, |E i j| ≤ 2 * ε := by
    intro i
    calc ∑ j, |E i j| ≤ ∑ j, ε * (H i j) ^ 2 := 𝒢                 (fun j _ => hEij i j)
      _ = ε * ∑ j, (H i j) ^ 2 := by rw [𝒩             ]
      _ ≤ ε * (1 + ε) := mul_le_mul_of_nonneg_left (hrow i) hε0
      _ ≤ 2 * ε := by nlinarith
  have hEb := schur hEsym hErow v
  -- (b) the diagonal
  have hml : ∀ i, ml H l i ≤ 1 + 1 / l ^ 2 + 3 * ε := by
    intro i
    unfold ml
    have hk : ∀ k, (H i k) ^ 2 / (l ^ 2 - (H i k) ^ 2) ≤ (H i k) ^ 2 / l ^ 2 + ε ^ 2 * (H i k) ^ 2 := by
      intro k
      have hd := hdenpos i k
      have hd1 := hden i k
      have hl2 : 0 < l ^ 2 := by positivity
      have hsplit : (H i k) ^ 2 / (l ^ 2 - (H i k) ^ 2) =
          (H i k) ^ 2 / l ^ 2 + (H i k) ^ 4 / (l ^ 2 * (l ^ 2 - (H i k) ^ 2)) := by
        (field_simp; try ring)
      rw [hsplit]
      have h4 : (H i k) ^ 4 / (l ^ 2 * (l ^ 2 - (H i k) ^ 2)) ≤ ε ^ 2 * (H i k) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h5 : (H i k) ^ 4 = (H i k) ^ 2 * (H i k) ^ 2 := by ring
        have h6 : 1 ≤ l ^ 2 * (l ^ 2 - (H i k) ^ 2) := by nlinarith
        have h7 := hHsq i k
        have h8 := sq_nonneg (H i k)
        nlinarith [mul_le_mul_of_nonneg_left h7 h8]
      linarith
    have hs : ∑ k, (H i k) ^ 2 / (l ^ 2 - (H i k) ^ 2) ≤
        (∑ k, (H i k) ^ 2) / l ^ 2 + ε ^ 2 * ∑ k, (H i k) ^ 2 := by
      rw [𝓒             , 𝒩             , ← 𝒳                     ]
      exact 𝒢                 (fun k _ => hk k)
    have hr := hrow i
    have hl2 : 1 ≤ l ^ 2 := by nlinarith
    have hA : (∑ k, (H i k) ^ 2) / l ^ 2 ≤ 1 / l ^ 2 + ε := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 / l ^ 2 + ε) * l ^ 2 = 1 + ε * l ^ 2 := by field_simp
      rw [this]; nlinarith
    have hB : ε ^ 2 * ∑ k, (H i k) ^ 2 ≤ 2 * ε := by
      have hS0 : 0 ≤ ∑ k, (H i k) ^ 2 := 𝒴                 (fun k _ => sq_nonneg _)
      nlinarith
    linarith
  have hMv : ∑ i, ml H l i * (v i) ^ 2 ≤ 1 + 1 / l ^ 2 + 3 * ε := by
    have hc : 0 ≤ 1 + 1 / l ^ 2 + 3 * ε := by positivity
    calc ∑ i, ml H l i * (v i) ^ 2 ≤ ∑ i, (1 + 1 / l ^ 2 + 3 * ε) * (v i) ^ 2 :=
          𝒢                 (fun i _ => mul_le_mul_of_nonneg_right (hml i) (sq_nonneg _))
      _ = (1 + 1 / l ^ 2 + 3 * ε) * ∑ i, (v i) ^ 2 := by rw [𝒩             ]
      _ ≤ (1 + 1 / l ^ 2 + 3 * ε) * 1 := mul_le_mul_of_nonneg_left hv hc
      _ = _ := mul_one _
  have hQ := hpsd v
  unfold Qf at hQ
  have hsplitH : ∑ i, ∑ j, v i * H i j * v j =
      l * (∑ i, ∑ j, v i * Hl H l i j * v j - ∑ i, ∑ j, v i * E i j * v j) := by
    rw [← 𝒯                     , 𝒩             ]
    refine 𝒞                rfl (fun i _ => ?_)
    rw [← 𝒯                     , 𝒩             ]
    refine 𝒞                rfl (fun j _ => ?_)
    simp only [hE]
    field_simp
    try ring
  rw [hsplitH]
  have hEv := (abs_le.mp hEb).1
  have h2e : 2 * ε * ∑ i, (v i) ^ 2 ≤ 2 * ε := by nlinarith [𝒴                 (fun i (_ : i ∈ (𝒥           : Finset (Fin n))) => sq_nonneg (v i))]
  have hinner : ∑ i, ∑ j, v i * Hl H l i j * v j - ∑ i, ∑ j, v i * E i j * v j ≤
      1 + 1 / l ^ 2 + 5 * ε := by linarith
  have hfin : l * (1 + 1 / l ^ 2 + 5 * ε) = l + 1 / l + 5 * ε * l := by
    (field_simp; try ring)
  calc l * (∑ i, ∑ j, v i * Hl H l i j * v j - ∑ i, ∑ j, v i * E i j * v j)
      ≤ l * (1 + 1 / l ^ 2 + 5 * ε) := mul_le_mul_of_nonneg_left hinner hlpos.le
    _ = _ := hfin

end Thm22

end OMA.P394467

namespace OMA.P394467
open Finset Matrix

section Thm22final
variable {n : ℕ}

lemma NB_neg (H : Fin n → Fin n → ℝ) : NB (fun i j => -H i j) = -NB H := by
  ext e f; simp only [NB, 𝔛               ]; split_ifs <;> simp

lemma NB_div (H : Fin n → Fin n → ℝ) (s : ℝ) : NB (fun i j => H i j / s) = s⁻¹ • NB H := by
  ext e f; simp only [NB, 𝓿                , smul_eq_mul]; split_ifs <;> simp [div_eq_inv_mul]

/-- any real eigenvalue of the nonbacktracking matrix is bounded by `R` when `R^(2m)` bounds
the squared Frobenius norm of the `m`-th power -/
lemma eig_abs_le (H : Fin n → Fin n → ℝ) {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R)
    (hT : ∑ e, ∑ f, ((NB H ^ m) e f) ^ 2 ≤ R ^ (2 * m)) {l : ℝ} (x : Fin n × Fin n → ℝ)
    (hx : x ≠ 0) (hB : NB H *ᵥ x = l • x) : |l| ≤ R := by
  have h := le_trans (eig_le_trace H x hx hB m) hT
  have h2 : |l| ^ (2 * m) ≤ R ^ (2 * m) := by
    rw [pow_abs]; rw [abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg l) m)]; exact h
  exact (pow_le_pow_iff_left₀ (abs_nonneg l) hR (by omega)).mp h2

/-- BBK Theorem 2.2, real form with an explicit row-norm scale `s` -/
theorem thm22 (H : Fin n → Fin n → ℝ) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 0)
    {s : ℝ} (hs1 : 1 ≤ s) (hH1 : ∀ i j, |H i j| ≤ 1) (hrow : ∀ i, ∑ j, (H i j) ^ 2 ≤ s ^ 2)
    {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R)
    (hT : ∑ e, ∑ f, ((NB H ^ m) e f) ^ 2 ≤ R ^ (2 * m))
    {l : ℝ} (hl1 : 1 + 1 / s < l) (hlR : R / s < l) (v : Fin n → ℝ) (hv : ∑ i, (v i) ^ 2 ≤ 1) :
    |∑ i, ∑ j, v i * H i j * v j| ≤ s * (l + 1 / l + 5 * (1 / s) * l) := by
  have hspos : 0 < s := by linarith
  set ε := 1 / s with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one hspos]; exact hs1
  -- the scaled matrices G = ± H / s
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∑ i, ∑ j, v i * (σ * H i j / s) * v j ≤ l + 1 / l + 5 * ε * l := by
    intro σ hσ
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    set G : Fin n → Fin n → ℝ := fun i j => σ * H i j / s with hG
    have hGsym : ∀ i j, G i j = G j i := by intro i j; simp only [hG, hsym i j]
    have hGdiag : ∀ i, G i i = 0 := by intro i; simp [hG, hdiag i]
    have hGε : ∀ i j, |G i j| ≤ ε := by
      intro i j
      simp only [hG, abs_div, abs_mul, hσabs, one_mul, abs_of_pos hspos, hεdef]
      exact div_le_div_of_nonneg_right (hH1 i j) hspos.le
    have hG1 : ∀ i j, |G i j| ≤ 1 := fun i j => le_trans (hGε i j) hε1
    have hGrow : ∀ i, ∑ j, (G i j) ^ 2 ≤ 1 + ε := by
      intro i
      have h1 : ∑ j, (G i j) ^ 2 = (∑ j, (H i j) ^ 2) / s ^ 2 := by
        rw [𝓒             ]
        refine 𝒞                rfl (fun j _ => ?_)
        simp only [hG, div_pow, mul_pow]
        rw [show σ ^ 2 = 1 by rcases hσ with h | h <;> simp [h]]
        ring
      rw [h1, div_le_iff₀ (by positivity)]
      have := hrow i
      have : 0 ≤ ε * s ^ 2 := by positivity
      nlinarith
    have hNBG : NB G = (σ / s) • NB H := by
      ext e f
      simp only [NB, hG, 𝓿                , smul_eq_mul]
      split_ifs <;> ring
    have hno : ∀ l', max (1 + ε) (R / s) < l' → ∀ x : Fin n × Fin n → ℝ,
        NB G *ᵥ x = l' • x → x = 0 := by
      intro l' hl' x hx
      by_contra hx0
      have hl'pos : 0 < l' := lt_of_le_of_lt (le_trans (by linarith) (le_max_left _ _)) hl'
      have hBx : NB H *ᵥ x = (σ * s * l') • x := by
        have h1 : (σ / s) • (NB H *ᵥ x) = l' • x := by
          rw [← 𝔙                 , ← hNBG]; exact hx
        have h2 : NB H *ᵥ x = (s / σ) • ((σ / s) • (NB H *ᵥ x)) := by
          rw [smul_smul]
          have : s / σ * (σ / s) = 1 := by
            rcases hσ with h | h <;> subst h <;> field_simp
          rw [this, one_smul]
        rw [h2, h1, smul_smul]
        congr 1
        rcases hσ with h | h <;> subst h <;> field_simp
      have habs := eig_abs_le H hm hR hT x hx0 hBx
      rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hspos, abs_of_pos hl'pos] at habs
      have : R / s < l' := lt_of_le_of_lt (le_max_right _ _) hl'
      rw [div_lt_iff₀ hspos] at this
      linarith
    have hl0 : 1 ≤ max (1 + ε) (R / s) := le_trans (by linarith) (le_max_left _ _)
    have hpsd := psd_all G hGsym hGdiag hG1 hl0 hno l (max_lt (by rw [hεdef]; linarith) hlR)
    have hb := bound42 G hGsym hε0 hε1 hGε hGrow (by rw [hεdef]; linarith) hpsd v hv
    simpa [hG] using hb
  have hp := key 1 (Or.inl rfl)
  have hn := key (-1) (Or.inr rfl)
  have hq : ∑ i, ∑ j, v i * H i j * v j = s * ∑ i, ∑ j, v i * (1 * H i j / s) * v j := by
    rw [𝒩             ]
    refine 𝒞                rfl (fun i _ => ?_)
    rw [𝒩             ]
    refine 𝒞                rfl (fun j _ => ?_)
    field_simp
  have hq' : ∑ i, ∑ j, v i * (-1 * H i j / s) * v j = -∑ i, ∑ j, v i * (1 * H i j / s) * v j := by
    rw [← 𝓶                     ]
    refine 𝒞                rfl (fun i _ => ?_)
    rw [← 𝓶                     ]
    refine 𝒞                rfl (fun j _ => ?_)
    ring
  rw [hq', hεdef] at hn
  rw [hεdef] at hp
  rw [hq, abs_mul, abs_of_pos hspos]
  apply mul_le_mul_of_nonneg_left _ hspos.le
  exact abs_le.mpr ⟨by linarith, hp⟩

end Thm22final

end OMA.P394467

namespace OMA.P394467
open Finset Matrix

section Paths
variable {n : ℕ}

/-- nonbacktracking paths of length `m` from the oriented pair `e` to the oriented pair `f`:
`γ 0, γ 1` is `e`, the last two vertices are `f`, and `γ t ≠ γ (t + 2)` -/
def NBP (m : ℕ) (e f : Fin n × Fin n) (γ : Fin (m + 2) → Fin n) : Prop :=
  γ 0 = e.1 ∧ γ 1 = e.2 ∧ γ (Fin.last (m + 1)) = f.2 ∧ γ (Fin.last m).castSucc = f.1 ∧
    ∀ t : Fin m, γ t.castSucc.castSucc ≠ γ t.succ.succ

/-- the weight of a path: the product of the entries along its last `m` steps -/
noncomputable def pw (H : Fin n → Fin n → ℝ) (m : ℕ) (γ : Fin (m + 2) → Fin n) : ℝ :=
  ∏ t : Fin m, H (γ t.succ.castSucc) (γ t.succ.succ)

lemma sum_cons {m : ℕ} (F : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ γ : Fin (m + 1) → Fin n, F γ = ∑ a : Fin n, ∑ γ : Fin m → Fin n, F (Fin.cons a γ) := by
  rw [← 𝓑                     ]
  exact (𝓻                 (Fin.consEquiv (fun _ => Fin n)).symm F
    (fun p => F (Fin.cons p.1 p.2)) (fun γ => by simp [Fin.consEquiv])).trans rfl

lemma NBP_cons (m : ℕ) (e f : Fin n × Fin n) (a : Fin n) (γ : Fin (m + 2) → Fin n) :
    NBP (m + 1) e f (Fin.cons a γ) ↔
      a = e.1 ∧ γ 0 = e.2 ∧ e.1 ≠ γ 1 ∧ NBP m (γ 0, γ 1) f γ := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have h0' : a = e.1 := h0
    have h1' : γ 0 = e.2 := h1
    refine ⟨h0', h1', ?_, rfl, rfl, h2, h3, ?_⟩
    · have := h4 0; rw [← h0']; exact this
    · intro t; exact h4 t.succ
  · rintro ⟨h0, h1, h2, -, -, h3, h4, h5⟩
    refine ⟨h0, h1, h3, h4, ?_⟩
    intro t
    refine Fin.cases ?_ (fun t' => ?_) t
    · show a ≠ γ 1; rw [h0]; exact h2
    · exact h5 t'

lemma pw_cons (H : Fin n → Fin n → ℝ) (m : ℕ) (a : Fin n) (γ : Fin (m + 2) → Fin n) :
    pw H (m + 1) (Fin.cons a γ) = H (γ 0) (γ 1) * pw H m γ := by
  unfold pw
  rw [Fin.prod_univ_succ]
  rfl

open Classical in
/-- path expansion of the powers of the nonbacktracking matrix -/
lemma NB_pow_eq (H : Fin n → Fin n → ℝ) (m : ℕ) (e f : Fin n × Fin n) :
    (NB H ^ m) e f = ∑ γ : Fin (m + 2) → Fin n, if NBP m e f γ then pw H m γ else 0 := by
  induction m generalizing e with
  | zero =>
    rw [pow_zero, 𝔚               ]
    have hP : ∀ γ : Fin 2 → Fin n,
        NBP 0 e f γ ↔ γ 0 = e.1 ∧ γ 1 = e.2 ∧ γ 1 = f.2 ∧ γ 0 = f.1 := by
      intro γ
      unfold NBP
      constructor
      · rintro ⟨h0, h1, h2, h3, -⟩; exact ⟨h0, h1, h2, h3⟩
      · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h0, h1, h2, h3, fun t => t.elim0⟩
    have hpw : ∀ γ : Fin 2 → Fin n, pw H 0 γ = 1 := fun γ => by simp [pw]
    simp only [hpw]
    by_cases hef : e = f
    · rw [if_pos hef]
      subst hef
      rw [𝓓                    ![e.1, e.2]]
      · rw [if_pos]; exact (hP _).mpr ⟨rfl, rfl, rfl, rfl⟩
      · intro γ _ hγ
        rw [if_neg]
        intro h
        obtain ⟨h0, h1, -, -⟩ := (hP γ).mp h
        apply hγ
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
      · simp
    · rw [if_neg hef]
      symm
      apply 𝓊                 
      intro γ _
      rw [if_neg]
      intro h
      obtain ⟨h0, h1, h2, h3⟩ := (hP γ).mp h
      exact hef (Prod.ext (h0.symm.trans h3) (h1.symm.trans h2))
  | succ m ih =>
    have hR : (∑ γ : Fin (m + 1 + 2) → Fin n,
        if NBP (m + 1) e f γ then pw H (m + 1) γ else 0) =
        ∑ γ : Fin (m + 2) → Fin n, if NBP (m + 1) e f (Fin.cons e.1 γ) then
          pw H (m + 1) (Fin.cons e.1 γ) else 0 := by
      refine (sum_cons _).trans ?_
      rw [𝓓                    e.1]
      · intro b _ hb
        apply 𝓊                 
        intro γ _
        rw [if_neg]
        rw [NBP_cons]
        rintro ⟨h0, -⟩
        exact hb h0
      · simp
    rw [pow_succ', 𝔜               , hR]
    simp_rw [ih, 𝒩             ]
    rw [𝓁              ]
    refine 𝒞                rfl (fun γ _ => ?_)
    rw [𝓓                    (γ 0, γ 1)]
    · simp only [NB, NBP_cons, pw_cons]
      by_cases h1 : γ 0 = e.2
      · rw [h1]; split_ifs <;> simp_all
      · have h1' : ¬ e.2 = γ 0 := fun h => h1 h.symm
        simp [h1, h1']
    · intro g _ hg
      rw [if_neg (by rintro ⟨h0, h1, -⟩; exact hg (Prod.ext h0.symm h1.symm)), mul_zero]
    · simp

end Paths

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset

section Moments
variable {n : ℕ}

/-- the centered Bernoulli moment `E (b - p)^k` -/
noncomputable def cmom (p : ℝ) (k : ℕ) : ℝ := p * (1 - p) ^ k + (1 - p) * (-p) ^ k

lemma cmom_zero (p : ℝ) : cmom p 0 = 1 := by simp [cmom]

lemma cmom_one (p : ℝ) : cmom p 1 = 0 := by simp [cmom]; ring

lemma abs_cmom_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (hk : 2 ≤ k) : |cmom p k| ≤ p := by
  unfold cmom
  have h1p : 0 ≤ 1 - p := by linarith
  have ha : (1 - p) ^ k ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one h1p (by linarith) hk
  have hb : |(-p) ^ k| ≤ p ^ 2 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hp0]
    exact pow_le_pow_of_le_one hp0 hp1 hk
  calc |p * (1 - p) ^ k + (1 - p) * (-p) ^ k| ≤ |p * (1 - p) ^ k| + |(1 - p) * (-p) ^ k| :=
        abs_add_le _ _
    _ = p * (1 - p) ^ k + (1 - p) * |(-p) ^ k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (pow_nonneg h1p k),
          abs_of_nonneg h1p]
    _ ≤ p * (1 - p) ^ 2 + (1 - p) * p ^ 2 := by
        have := mul_le_mul_of_nonneg_left ha hp0
        have := mul_le_mul_of_nonneg_left hb h1p
        linarith
    _ = p * (1 - p) := by ring
    _ ≤ p := by nlinarith

/-- the position of an off-diagonal entry in the upper triangle -/
def posn (i j : Fin n) : Fin n × Fin n := (min i j, max i j)

/-- multiplicity of a position in a word of entries -/
noncomputable def mult {K : ℕ} (u w : Fin K → Fin n) (a c : Fin n) : ℕ :=
  (𝒥.filter           (fun s => posn (u s) (w s) = (a, c))).card

/-- moment factorisation for products of entries of the centered adjacency matrix -/
lemma E_prod_centered (p : ℝ) {K : ℕ} (u w : Fin K → Fin n) (hoff : ∀ s, u s ≠ w s) :
    ∑ b : Bits n, weight n p b * ∏ s : Fin K, centered n p b (u s) (w s)
      = ∏ a : Fin n, ∏ c : Fin n, cmom p (mult u w a c) := by
  classical
  set g : Bool → ℝ := fun β => (if β then (1:ℝ) else 0) - p with hg
  have hent : ∀ b : Bits n, ∀ s, centered n p b (u s) (w s) =
      g (b (posn (u s) (w s)).1 (posn (u s) (w s)).2) := by
    intro b s
    simp only [centered, adj, posn, hg, if_neg (hoff s)]
  have hprod : ∀ b : Bits n, ∏ s : Fin K, centered n p b (u s) (w s) =
      ∏ a : Fin n, ∏ c : Fin n, g (b a c) ^ (mult u w a c) := by
    intro b
    rw [𝒶                 rfl (fun s _ => hent b s)]
    rw [← 𝓠                     𝒥           (fun s => posn (u s) (w s))
      (fun s => g (b (posn (u s) (w s)).1 (posn (u s) (w s)).2))]
    rw [← 𝓉                       (fun a c => g (b a c) ^ (mult u w a c))]
    refine 𝒶                 rfl (fun ac _ => ?_)
    rw [𝒶                 rfl (fun s hs => by
      rw [(𝒱.mp                 hs).2]), 𝔁                ]
    rfl
  rw [𝒞                rfl (fun b _ => by rw [hprod b])]
  rw [sum_weight_mul_prod n p (fun a c β => g β ^ (mult u w a c))]
  refine 𝒶                 rfl (fun a _ => 𝒶                 rfl (fun c _ => ?_))
  simp [hg, cmom]

/-- consequence: the moment vanishes if a position occurs once, and is at most `p` per
distinct position otherwise -/
lemma abs_E_prod_centered_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K : ℕ} (u w : Fin K → Fin n)
    (hoff : ∀ s, u s ≠ w s) :
    |∑ b : Bits n, weight n p b * ∏ s : Fin K, centered n p b (u s) (w s)|
      ≤ ∏ a : Fin n, ∏ c : Fin n, (if mult u w a c = 0 then 1 else
          if mult u w a c = 1 then 0 else p) := by
  rw [E_prod_centered p u w hoff, 𝔅              ]
  refine 𝓥                   (fun a _ => abs_nonneg _) (fun a _ => ?_)
  rw [𝔅              ]
  refine 𝓥                   (fun c _ => abs_nonneg _) (fun c _ => ?_)
  by_cases h0 : mult u w a c = 0
  · rw [if_pos h0, h0, cmom_zero, abs_one]
  · rw [if_neg h0]
    by_cases h1 : mult u w a c = 1
    · rw [if_pos h1, h1, cmom_one, abs_zero]
    · rw [if_neg h1]
      exact abs_cmom_le hp0 hp1 (by omega)

end Moments

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset

section TraceWords
variable {n : ℕ}

/-- the word of the `2m` entries crossed by a pair of paths -/
def wordU {m : ℕ} (γ1 γ2 : Fin (m + 2) → Fin n) : Fin (m + m) → Fin n :=
  Fin.append (fun t : Fin m => γ1 t.succ.castSucc) (fun t : Fin m => γ2 t.succ.castSucc)

def wordW {m : ℕ} (γ1 γ2 : Fin (m + 2) → Fin n) : Fin (m + m) → Fin n :=
  Fin.append (fun t : Fin m => γ1 t.succ.succ) (fun t : Fin m => γ2 t.succ.succ)

/-- the deterministic weight of a pair of paths -/
noncomputable def Wt (p : ℝ) {m : ℕ} (γ1 γ2 : Fin (m + 2) → Fin n) : ℝ := by
  classical
  exact if ∃ s, wordU γ1 γ2 s = wordW γ1 γ2 s then 0 else
    ∏ a : Fin n, ∏ c : Fin n, (if mult (wordU γ1 γ2) (wordW γ1 γ2) a c = 0 then 1 else
      if mult (wordU γ1 γ2) (wordW γ1 γ2) a c = 1 then 0 else p)

lemma pw_mul_pw (H : Fin n → Fin n → ℝ) {m : ℕ} (γ1 γ2 : Fin (m + 2) → Fin n) :
    pw H m γ1 * pw H m γ2 = ∏ s : Fin (m + m), H (wordU γ1 γ2 s) (wordW γ1 γ2 s) := by
  rw [Fin.prod_univ_add]
  simp only [wordU, wordW, Fin.append_left, Fin.append_right]
  rfl

open Classical in
/-- BBK (5.2) before gluing: the expected Frobenius norm of `B^m` is at most a deterministic
sum over pairs of nonbacktracking paths -/
lemma E_trace_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    ∑ b : Bits n, weight n p b * ∑ e, ∑ f, ((NB (centered n p b) ^ m) e f) ^ 2
      ≤ ∑ e, ∑ f, ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n,
          (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0) := by
  have hsq : ∀ b : Bits n, ∀ e f, ((NB (centered n p b) ^ m) e f) ^ 2 =
      ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n,
        (if NBP m e f γ1 ∧ NBP m e f γ2 then
          ∏ s : Fin (m + m), centered n p b (wordU γ1 γ2 s) (wordW γ1 γ2 s) else 0) := by
    intro b e f
    rw [NB_pow_eq, sq, 𝓼                 ]
    refine 𝒞                rfl (fun γ1 _ => 𝒞                rfl (fun γ2 _ => ?_))
    by_cases h1 : NBP m e f γ1 <;> by_cases h2 : NBP m e f γ2 <;> simp [h1, h2, pw_mul_pw]
  simp_rw [hsq, 𝒩             ]
  -- exchange the expectation with the finite sums
  rw [𝓁              ]
  refine 𝒢                 (fun e _ => ?_)
  rw [𝓁              ]
  refine 𝒢                 (fun f _ => ?_)
  rw [𝓁              ]
  refine 𝒢                 (fun γ1 _ => ?_)
  rw [𝓁              ]
  refine 𝒢                 (fun γ2 _ => ?_)
  by_cases hN : NBP m e f γ1 ∧ NBP m e f γ2
  · simp only [if_pos hN]
    unfold Wt
    by_cases hd : ∃ s, wordU γ1 γ2 s = wordW γ1 γ2 s
    · rw [if_pos hd]
      obtain ⟨s, hs⟩ := hd
      apply le_of_eq
      apply 𝓊                 
      intro b _
      rw [𝔭                   (𝒲               s), mul_zero]
      simp [centered, adj, hs]
    · rw [if_neg hd]
      push Not at hd
      exact le_trans (le_abs_self _) (abs_E_prod_centered_le hp0 hp1 _ _ hd)
  · simp [if_neg hN]

end TraceWords

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset

section Bern
variable {n : ℕ}

lemma sum_weight_mul_prod_inj (p : ℝ) {J : Type*} [Fintype J] [DecidableEq J]
    (π : J → Fin n × Fin n) (hπ : 𝓹                  π) (g : J → Bool → ℝ) :
    ∑ b : Bits n, weight n p b * ∏ j : J, g j (b (π j).1 (π j).2)
      = ∏ j : J, (p * g j true + (1 - p) * g j false) := by
  classical
  have key := sum_weight_mul_prod n p
    (fun a c β => ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j β)
  have hL : ∀ b : Bits n, ∏ j : J, g j (b (π j).1 (π j).2) =
      ∏ a : Fin n, ∏ c : Fin n, ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j (b a c) := by
    intro b
    rw [← 𝓉                       (fun a c =>
      ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j (b a c))]
    rw [← 𝓠                     𝒥           π (fun j => g j (b (π j).1 (π j).2))]
    refine 𝒶                 rfl (fun ac _ => 𝒶                 rfl (fun j hj => ?_))
    simp only [𝒱                ] at hj
    rw [hj.2]
  have hfib : ∀ ac : Fin n × Fin n,
      (p * ∏ j ∈ 𝒥.filter           (fun j => π j = ac), g j true
        + (1 - p) * ∏ j ∈ 𝒥.filter           (fun j => π j = ac), g j false)
      = ∏ j ∈ 𝒥.filter           (fun j => π j = ac), (p * g j true + (1 - p) * g j false) := by
    intro ac
    by_cases h : ∃ j, π j = ac
    · obtain ⟨j0, hj0⟩ := h
      have hf : 𝒥.filter           (fun j => π j = ac) = {j0} := by
        ext j
        simp only [𝒱                , 𝒲              , true_and, 𝔰                   ]
        constructor
        · intro hj; exact hπ (hj.trans hj0.symm)
        · intro hj; rw [hj]; exact hj0
      rw [hf]; simp
    · push Not at h
      have hf : 𝒥.filter           (fun j => π j = ac) = ∅ := by
        ext j; simp [h j]
      rw [hf]; simp
  have hR : ∏ a : Fin n, ∏ c : Fin n,
      (p * ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j true
        + (1 - p) * ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j false)
      = ∏ j : J, (p * g j true + (1 - p) * g j false) := by
    rw [← 𝓉                       (fun a c =>
      (p * ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j true
        + (1 - p) * ∏ j ∈ 𝒥.filter           (fun j => π j = (a, c)), g j false))]
    rw [𝒶                 rfl (fun ac _ => hfib ac)]
    exact 𝓠                     𝒥           π _
  rw [𝒞                rfl (fun b _ => by rw [hL b]), key, hR]

lemma mgf_bit (p lam : ℝ) :
    p * 𝒜        (lam * ((1:ℝ) - p)) + (1 - p) * 𝒜        (lam * ((0:ℝ) - p))
      ≤ 𝒜        (p * (𝒜        lam - 1 - lam)) := by
  have hA : 𝒜        (lam * (1 - p)) = 𝒜        lam * 𝒜        (-(lam * p)) := by
    rw [← 𝒻           ]; congr 1; ring
  have hB : 𝒜        (lam * (0 - p)) = 𝒜        (-(lam * p)) := by congr 1; ring
  rw [hA, hB]
  have h2 := 𝒽                   (p * (𝒜        lam - 1))
  have h3 := 𝒰            (-(lam * p))
  calc p * (𝒜        lam * 𝒜        (-(lam * p))) + (1 - p) * 𝒜        (-(lam * p))
      = 𝒜        (-(lam * p)) * (p * (𝒜        lam - 1) + 1) := by ring
    _ ≤ 𝒜        (-(lam * p)) * 𝒜        (p * (𝒜        lam - 1)) :=
        mul_le_mul_of_nonneg_left h2 h3.le
    _ = 𝒜        (p * (𝒜        lam - 1 - lam)) := by rw [← 𝒻           ]; congr 1; ring

/-- row sums of the centered matrix -/
noncomputable def rowS (n : ℕ) (p : ℝ) (b : Bits n) (i : Fin n) : ℝ := ∑ j, centered n p b i j

lemma pos_inj (i : Fin n) : 𝓹                  (fun j : Fin n => (min i j, max i j)) := by
  intro j j' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total i j with hj | hj <;> rcases le_total i j' with hj' | hj'
  · rw [max_eq_right hj, max_eq_right hj'] at h2; exact h2
  · rw [max_eq_right hj, max_eq_left hj'] at h2
    rw [min_eq_left hj, min_eq_right hj'] at h1
    exact h2.trans h1
  · rw [max_eq_left hj, max_eq_right hj'] at h2
    rw [min_eq_right hj, min_eq_left hj'] at h1
    exact h1.trans h2
  · rw [min_eq_right hj, min_eq_right hj'] at h1; exact h1

lemma psi_nonneg (lam : ℝ) : 0 ≤ 𝒜        lam - 1 - lam := by
  have := 𝒽                   lam; linarith

lemma mgf_row {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) (i : Fin n) :
    ∑ b : Bits n, weight n p b * 𝒜        (lam * rowS n p b i)
      ≤ 𝒜        ((n : ℝ) * p * (𝒜        lam - 1 - lam)) := by
  classical
  set g : Fin n → Bool → ℝ := fun j β =>
    if j = i then 1 else 𝒜        (lam * ((if β then (1:ℝ) else 0) - p)) with hg
  have hexp : ∀ b : Bits n, 𝒜        (lam * rowS n p b i) =
      ∏ j : Fin n, g j (b ((fun j : Fin n => (min i j, max i j)) j).1
        ((fun j : Fin n => (min i j, max i j)) j).2) := by
    intro b
    rw [rowS, 𝒩             , 𝕗           ]
    refine 𝒶                 rfl (fun j _ => ?_)
    simp only [hg, centered, adj]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := fun h => hji h.symm
      simp only [hji, hij, if_false]
      try (by_cases hb : b (min i j) (max i j) <;> simp [hb])
  rw [𝒞                rfl (fun b _ => by rw [hexp b])]
  rw [sum_weight_mul_prod_inj p _ (pos_inj i) g]
  have hfac : ∀ j : Fin n, p * g j true + (1 - p) * g j false ≤
      𝒜        (p * (𝒜        lam - 1 - lam)) := by
    intro j
    by_cases hji : j = i
    · simp only [hg, hji, if_true]
      have : 0 ≤ p * (𝒜        lam - 1 - lam) := mul_nonneg hp0 (psi_nonneg lam)
      have := 𝔊               this
      linarith
    · simp only [hg, hji, if_false, if_true]
      exact mgf_bit p lam
  have hfac0 : ∀ j : Fin n, 0 ≤ p * g j true + (1 - p) * g j false := by
    intro j
    have hg0 : ∀ β, 0 ≤ g j β := by
      intro β
      simp only [hg]
      split_ifs <;> positivity
    have h1 := mul_nonneg hp0 (hg0 true)
    have h2 := mul_nonneg (sub_nonneg.mpr hp1) (hg0 false)
    linarith
  calc ∏ j : Fin n, (p * g j true + (1 - p) * g j false)
      ≤ ∏ _j : Fin n, 𝒜        (p * (𝒜        lam - 1 - lam)) :=
        𝓥                   (fun j _ => hfac0 j) (fun j _ => hfac j)
    _ = 𝒜        ((n : ℝ) * p * (𝒜        lam - 1 - lam)) := by
        rw [𝔁                , 𝓰               , 𝓈               , ← 𝓆               ]
        congr 1; ring

lemma chernoff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ)
    (Y : Bits n → ℝ) :
    prob n p (fun b => t < Y b) ≤
      𝒜        (-(lam * t)) * ∑ b : Bits n, weight n p b * 𝒜        (lam * Y b) := by
  classical
  rw [prob_eq_sum, 𝒩             ]
  refine 𝒢                 (fun b _ => ?_)
  have hw := weight_nonneg hp0 hp1 b
  split_ifs with h
  · have h1 : 1 ≤ 𝒜        (-(lam * t)) * 𝒜        (lam * Y b) := by
      rw [← 𝒻           ]; apply 𝔊              ; nlinarith
    nlinarith
  · have := 𝒰            (-(lam * t))
    have := 𝒰            (lam * Y b)
    simp only [mul_zero]; positivity

lemma fact_ge (m : ℕ) : (2 : ℝ) * 3 ^ m ≤ ((m + 2).factorial : ℝ) := by
  induction m with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ]
    push_cast
    have h0 : (0:ℝ) ≤ 2 * 3 ^ k := by positivity
    have h1 : (3:ℝ) ≤ (k:ℝ) + 2 + 1 := by
      have : (0:ℝ) ≤ k := 𝓂               k
      linarith
    calc (2:ℝ) * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ ((k:ℝ) + 2 + 1) * ((k + 2).factorial : ℝ) :=
          mul_le_mul h1 ih h0 (by linarith)

lemma exp_le_bern {lam : ℝ} (h0 : 0 ≤ lam) (h3 : lam < 3) :
    𝒜        lam - 1 - lam ≤ lam ^ 2 / (2 * (1 - lam / 3)) := by
  have hs := 𝕀                               lam
  have he : 𝒜        lam = ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hr0 : 0 ≤ lam / 3 := by positivity
  have hr1 : lam / 3 < 1 := by linarith
  have hgs : Summable (fun m : ℕ => lam ^ 2 / 2 * (lam / 3) ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hs2 : Summable (fun m : ℕ => lam ^ (m + 2) / ((m + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr hs
  have hle : ∑' m : ℕ, lam ^ (m + 2) / ((m + 2).factorial : ℝ) ≤
      ∑' m : ℕ, lam ^ 2 / 2 * (lam / 3) ^ m := by
    refine Summable.tsum_le_tsum (fun m => ?_) hs2 hgs
    have hf := fact_ge m
    have hfp : (0:ℝ) < ((m + 2).factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfp]
    have hpow : lam ^ (m + 2) = lam ^ 2 / 2 * (lam / 3) ^ m * (2 * 3 ^ m) := by
      rw [div_pow]; (field_simp; try ring)
    rw [hpow]
    apply mul_le_mul_of_nonneg_left hf; positivity
  have hgeo : ∑' m : ℕ, lam ^ 2 / 2 * (lam / 3) ^ m = lam ^ 2 / (2 * (1 - lam / 3)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have : (1 - lam / 3) ≠ 0 := by linarith
    field_simp
  have h2 : ∑ i ∈ 𝒬            2, lam ^ i / (i.factorial : ℝ) = 1 + lam := by
    simp [𝔣                    ]
  rw [he, ← hsplit, h2]
  linarith

lemma bern_exp {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    -(t / (d + t / 3) * t) + d * (𝒜        (t / (d + t / 3)) - 1 - t / (d + t / 3))
      ≤ -(t ^ 2) / (2 * (d + t / 3)) := by
  have hpos : 0 < d + t / 3 := by positivity
  have hne : d + t / 3 ≠ 0 := hpos.ne'
  have hdne : d ≠ 0 := hd.ne'
  set lam := t / (d + t / 3) with hlam
  have h0 : 0 ≤ lam := by positivity
  have h3 : lam < 3 := by rw [hlam, div_lt_iff₀ hpos]; linarith
  have hb := exp_le_bern h0 h3
  have h1m : 1 - lam / 3 = d / (d + t / 3) := by rw [hlam]; (field_simp; try ring)
  have h1 : d * (lam ^ 2 / (2 * (1 - lam / 3))) = t ^ 2 / (2 * (d + t / 3)) := by
    rw [h1m, hlam]; (field_simp; try ring)
  have h2 : lam * t = t ^ 2 / (d + t / 3) := by rw [hlam]; (field_simp; try ring)
  have hdm : d * (𝒜        lam - 1 - lam) ≤ d * (lam ^ 2 / (2 * (1 - lam / 3))) :=
    mul_le_mul_of_nonneg_left hb hd.le
  rw [h1] at hdm
  rw [h2]
  have h4 : -(t ^ 2 / (d + t / 3)) + t ^ 2 / (2 * (d + t / 3)) = -(t ^ 2) / (2 * (d + t / 3)) := by
    (field_simp; try ring)
  linarith

lemma psi_neg_le {lam : ℝ} (h : 0 ≤ lam) :
    𝒜        (-lam) - 1 - (-lam) ≤ 𝒜        lam - 1 - lam := by
  have hs := 𝕆.mpr                     h
  rw [𝕄           ] at hs
  linarith

lemma row_tail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < (n:ℝ) * p) (i : Fin n)
    {t : ℝ} (ht : 0 < t) :
    prob n p (fun b => t < |rowS n p b i|) ≤
      2 * 𝒜        (-(t ^ 2) / (2 * ((n:ℝ) * p + t / 3))) := by
  have hpos : 0 < (n:ℝ) * p + t / 3 := by positivity
  have hlam0 : 0 ≤ t / ((n:ℝ) * p + t / 3) := by positivity
  have hU : prob n p (fun b => t < rowS n p b i) ≤
      𝒜        (-(t ^ 2) / (2 * ((n:ℝ) * p + t / 3))) := by
    calc prob n p (fun b => t < rowS n p b i)
        ≤ 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t)) * ∑ b : Bits n, weight n p b *
            𝒜        (t / ((n:ℝ) * p + t / 3) * rowS n p b i) :=
          chernoff hp0 hp1 hlam0 t _
      _ ≤ 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t)) *
            𝒜        ((n : ℝ) * p * (𝒜        (t / ((n:ℝ) * p + t / 3)) - 1 -
              t / ((n:ℝ) * p + t / 3))) :=
          mul_le_mul_of_nonneg_left (mgf_row hp0 hp1 _ i) (𝒰            _).le
      _ = 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t) + (n : ℝ) * p *
            (𝒜        (t / ((n:ℝ) * p + t / 3)) - 1 - t / ((n:ℝ) * p + t / 3))) := by
          rw [← 𝒻           ]
      _ ≤ _ := 𝒾.mpr               (bern_exp hd ht)
  have hL : prob n p (fun b => t < -rowS n p b i) ≤
      𝒜        (-(t ^ 2) / (2 * ((n:ℝ) * p + t / 3))) := by
    have hm := mgf_row hp0 hp1 (-(t / ((n:ℝ) * p + t / 3))) i
    have hpsi := psi_neg_le hlam0
    calc prob n p (fun b => t < -rowS n p b i)
        ≤ 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t)) * ∑ b : Bits n, weight n p b *
            𝒜        (t / ((n:ℝ) * p + t / 3) * -rowS n p b i) :=
          chernoff hp0 hp1 hlam0 t _
      _ = 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t)) * ∑ b : Bits n, weight n p b *
            𝒜        (-(t / ((n:ℝ) * p + t / 3)) * rowS n p b i) := by
          congr 1; refine 𝒞                rfl (fun b _ => ?_); congr 2; ring
      _ ≤ 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t)) *
            𝒜        ((n : ℝ) * p * (𝒜        (t / ((n:ℝ) * p + t / 3)) - 1 -
              t / ((n:ℝ) * p + t / 3))) := by
          apply mul_le_mul_of_nonneg_left _ (𝒰            _).le
          refine le_trans hm (𝒾.mpr               ?_)
          exact mul_le_mul_of_nonneg_left hpsi hd.le
      _ = 𝒜        (-(t / ((n:ℝ) * p + t / 3) * t) + (n : ℝ) * p *
            (𝒜        (t / ((n:ℝ) * p + t / 3)) - 1 - t / ((n:ℝ) * p + t / 3))) := by
          rw [← 𝒻           ]
      _ ≤ _ := 𝒾.mpr               (bern_exp hd ht)
  have hor : prob n p (fun b => t < |rowS n p b i|) ≤
      prob n p (fun b => t < rowS n p b i ∨ t < -rowS n p b i) :=
    prob_mono hp0 hp1 (fun b hb => lt_abs.mp hb)
  have := prob_or_le hp0 hp1 (fun b => t < rowS n p b i) (fun b => t < -rowS n p b i)
  linarith

lemma qf_lap (p : ℝ) (b : Bits n) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * lap n p b i j * x j =
      ∑ i, (x i) ^ 2 * rowS n p b i - ∑ i, ∑ j, x i * centered n p b i j * x j := by
  have h : ∀ i, ∑ j, x i * lap n p b i j * x j =
      (x i) ^ 2 * rowS n p b i - ∑ j, x i * centered n p b i j * x j := by
    intro i
    simp only [lap, mul_sub, sub_mul, 𝒯                     ]
    congr 1
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, 𝓩                , 𝒲              , if_true,
      rowS]
    ring
  rw [𝒞                rfl (fun i _ => h i), 𝒯                     ]

lemma symNorm_lap_le (p : ℝ) (b : Bits n) {t : ℝ} (ht : 0 ≤ t)
    (hrow : ∀ i, |rowS n p b i| ≤ t) : symNorm n (lap n p b) ≤ t + fN n p b := by
  apply symNorm_le
  intro x hx
  rw [qf_lap]
  have h1 : |∑ i, (x i) ^ 2 * rowS n p b i| ≤ t := by
    calc |∑ i, (x i) ^ 2 * rowS n p b i| ≤ ∑ i, |(x i) ^ 2 * rowS n p b i| :=
          𝒵                         _ _
      _ ≤ ∑ i, (x i) ^ 2 * t := by
          refine 𝒢                 (fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = t * ∑ i, (x i) ^ 2 := by
          rw [𝒩             ]; exact 𝒞                rfl (fun i _ => mul_comm _ _)
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hx ht
      _ = t := mul_one t
  have h2 := le_symNorm (centered n p b) x hx
  unfold fN
  calc |∑ i, (x i) ^ 2 * rowS n p b i - ∑ i, ∑ j, x i * centered n p b i j * x j|
      ≤ |∑ i, (x i) ^ 2 * rowS n p b i| + |∑ i, ∑ j, x i * centered n p b i j * x j| :=
        abs_sub _ _
    _ ≤ t + symNorm n (centered n p b) := add_le_add h1 h2

end Bern

section MeanMedian
variable {n : ℕ}

lemma exp4_le : 𝒜        4 ≤ 55 := by
  have h := 𝓨                 
  have h4 : 𝒜        4 = 𝒜        1 ^ 4 := by
    rw [← 𝓆               ]; norm_num
  rw [h4]
  have h0 : 0 ≤ 𝒜        1 := (𝒰            1).le
  calc 𝒜        1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h.le 4
    _ ≤ 55 := by norm_num

lemma r_le : 𝒜        (-(1/2 : ℝ)) ≤ 2 / 3 := by
  have h := 𝒽                   (1/2 : ℝ)
  rw [𝓛           ]
  have hp := 𝒰            (1/2 : ℝ)
  rw [inv_le_comm₀ hp (by norm_num)]
  linarith

lemma geo_le (K : ℕ) : ∑ k ∈ 𝒬            K, 𝒜        (-(1/2 : ℝ)) ^ k ≤ 3 := by
  have hr := r_le
  have hr0 := (𝒰            (-(1/2 : ℝ))).le
  have hr1 : 𝒜        (-(1/2 : ℝ)) ≠ 1 := by intro h; rw [h] at hr; norm_num at hr
  rw [geom_sum_eq hr1, div_le_iff_of_neg (by linarith)]
  have := pow_nonneg hr0 K
  linarith

lemma tail_sum_le (K : ℕ) : ∑ k ∈ 𝒬            K, 2 * 𝒜        (-((k:ℝ) ^ 2) / 16) ≤ 330 := by
  have hb : ∀ k : ℕ, 𝒜        (-((k:ℝ) ^ 2) / 16) ≤ 𝒜        4 * 𝒜        (-(1/2 : ℝ)) ^ k := by
    intro k
    rw [← 𝓆               , ← 𝒻           ]
    apply 𝒾.mpr              
    nlinarith [sq_nonneg ((k:ℝ) - 4)]
  calc ∑ k ∈ 𝒬            K, 2 * 𝒜        (-((k:ℝ) ^ 2) / 16)
      ≤ ∑ k ∈ 𝒬            K, 2 * (𝒜        4 * 𝒜        (-(1/2 : ℝ)) ^ k) :=
        𝒢                 (fun k _ => by linarith [hb k])
    _ = 2 * 𝒜        4 * ∑ k ∈ 𝒬            K, 𝒜        (-(1/2 : ℝ)) ^ k := by
        rw [𝒩             ]; refine 𝒞                rfl (fun k _ => ?_); ring
    _ ≤ 2 * 55 * 3 := by
        have h1 := exp4_le
        have h2 := geo_le K
        have h3 : 0 ≤ ∑ k ∈ 𝒬            K, 𝒜        (-(1/2 : ℝ)) ^ k :=
          𝒴                 (fun k _ => pow_nonneg (𝒰            _).le k)
        have h4 := (𝒰            4).le
        nlinarith
    _ = 330 := by norm_num

lemma count_ge {t : ℝ} (ht : 0 ≤ t) {K : ℕ} (hK : ⌊t⌋₊ < K) :
    t ≤ ∑ k ∈ 𝒬            K, (if (k:ℝ) ≤ t then (1:ℝ) else 0) := by
  rw [← 𝒸                ]
  simp only [𝓯               , nsmul_eq_mul, mul_one]
  have hf : (𝒬            K).filter (fun k : ℕ => (k:ℝ) ≤ t) = 𝒬            (⌊t⌋₊ + 1) := by
    ext k
    simp only [𝒱                , 𝔱               ]
    constructor
    · rintro ⟨_, hk⟩; exact Nat.lt_succ_of_le (Nat.le_floor hk)
    · intro hk
      refine ⟨by omega, ?_⟩
      exact (Nat.le_floor_iff ht).mp (Nat.le_of_lt_succ hk)
  rw [hf, 𝔸                ]
  push_cast
  exact (𝓾                    t).le

lemma median_le_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (M : ℝ)
    (hM : 1 / 2 ≤ prob n p (fun b => M ≤ fN n p b)) :
    M ≤ ∑ b : Bits n, weight n p b * fN n p b + 330 := by
  classical
  have hlow : ∀ k : ℕ, prob n p (fun b => fN n p b ≤ M - k) ≤ 2 * 𝒜        (-((k:ℝ) ^ 2) / 16) := by
    intro k
    have hc := conc (n := n) hp0 hp1 (M - k) k (𝓂               k)
    simp only [sub_add_cancel] at hc
    have h0 := prob_nonneg (n := n) hp0.le hp1.le (fun b => fN n p b ≤ M - k)
    nlinarith
  set K := ⌊max M 0⌋₊ + 1 with hK
  have hpt : ∀ b : Bits n, M - fN n p b ≤
      ∑ k ∈ 𝒬            K, (if fN n p b ≤ M - k then (1:ℝ) else 0) := by
    intro b
    have hf0 : 0 ≤ fN n p b := symNorm_nonneg _
    by_cases ht : 0 ≤ M - fN n p b
    · have hfl : ⌊M - fN n p b⌋₊ < K := by
        rw [hK]
        have : ⌊M - fN n p b⌋₊ ≤ ⌊max M 0⌋₊ :=
          𝔃                  (by have := le_max_left M 0; linarith)
        omega
      have := count_ge ht hfl
      calc M - fN n p b ≤ ∑ k ∈ 𝒬            K, (if (k:ℝ) ≤ M - fN n p b then (1:ℝ) else 0) := this
        _ = ∑ k ∈ 𝒬            K, (if fN n p b ≤ M - k then (1:ℝ) else 0) := by
          refine 𝒞                rfl (fun k _ => ?_)
          congr 1; apply propext; constructor <;> intro h <;> linarith
    · push Not at ht
      have : 0 ≤ ∑ k ∈ 𝒬            K, (if fN n p b ≤ M - k then (1:ℝ) else 0) :=
        𝒴                 (fun k _ => by split_ifs <;> norm_num)
      linarith
  have hsum : M - ∑ b : Bits n, weight n p b * fN n p b ≤
      ∑ k ∈ 𝒬            K, prob n p (fun b => fN n p b ≤ M - k) := by
    have h1 : M - ∑ b : Bits n, weight n p b * fN n p b =
        ∑ b : Bits n, weight n p b * (M - fN n p b) := by
      rw [𝒞                rfl (fun b _ => mul_sub (weight n p b) M (fN n p b)),
        𝒯                     , ← 𝓘             , sum_weight, one_mul]
    rw [h1]
    calc ∑ b : Bits n, weight n p b * (M - fN n p b)
        ≤ ∑ b : Bits n, weight n p b *
            ∑ k ∈ 𝒬            K, (if fN n p b ≤ M - k then (1:ℝ) else 0) :=
          𝒢                 (fun b _ =>
            mul_le_mul_of_nonneg_left (hpt b) (weight_nonneg hp0.le hp1.le b))
      _ = ∑ k ∈ 𝒬            K, prob n p (fun b => fN n p b ≤ M - k) := by
          simp only [𝒩             ]
          rw [𝓁              ]
          refine 𝒞                rfl (fun k _ => ?_)
          rw [prob_eq_sum]
  have := tail_sum_le K
  have h2 : ∑ k ∈ 𝒬            K, prob n p (fun b => fN n p b ≤ M - k) ≤
      ∑ k ∈ 𝒬            K, 2 * 𝒜        (-((k:ℝ) ^ 2) / 16) :=
    𝒢                 (fun k _ => hlow k)
  linarith

end MeanMedian

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset

section RowNorms
variable {n : ℕ}

/-- squared row norms of the centered adjacency are affine in the row sums (bits are 0/1) -/
lemma rownorm_eq (p : ℝ) (b : Bits n) (i : Fin n) :
    ∑ j, (centered n p b i j) ^ 2 = (1 - 2 * p) * rowS n p b i + ((n : ℝ) - 1) * (p * (1 - p)) := by
  have hterm : ∀ j, (centered n p b i j) ^ 2 =
      (1 - 2 * p) * centered n p b i j + (if j = i then 0 else p * (1 - p)) := by
    intro j
    unfold centered adj
    by_cases hij : i = j
    · subst hij; simp
    · have hji : ¬ j = i := fun h => hij h.symm
      rw [if_neg hij, if_neg hij, if_neg hji]
      split_ifs <;> ring
  rw [𝒞                rfl (fun j _ => hterm j), 𝒳                     , ← 𝒩             ]
  congr 1
  rw [𝔨             , 𝔪                    , zero_add, 𝓯               , nsmul_eq_mul]
  congr 1
  have : (𝒥.filter           (fun j : Fin n => ¬ j = i)).card = n - 1 := by
    rw [𝔵                 𝒥           i, 𝔹                        (𝒲               i),
      𝓰               , 𝓈               ]
  rw [this]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 i)
  push_cast [hn]
  ring

lemma rownorm_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bits n) (i : Fin n) :
    ∑ j, (centered n p b i j) ^ 2 ≤ (n : ℝ) * p + |rowS n p b i| := by
  rw [rownorm_eq]
  have h1 : (1 - 2 * p) * rowS n p b i ≤ |rowS n p b i| := by
    have habs : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (1 - 2 * p) * rowS n p b i ≤ |(1 - 2 * p) * rowS n p b i| := le_abs_self _
      _ = |1 - 2 * p| * |rowS n p b i| := abs_mul _ _
      _ ≤ 1 * |rowS n p b i| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |rowS n p b i| := one_mul _
  have h2 : ((n : ℝ) - 1) * (p * (1 - p)) ≤ (n : ℝ) * p := by
    have : 0 ≤ p * p := mul_nonneg hp0 hp0
    nlinarith
  linarith

end RowNorms

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset

section HighProb
variable {n : ℕ}

lemma fN_le_sq (p : ℝ) (b : Bits n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : fN n p b ≤ (n : ℝ) ^ 2 := by
  unfold fN
  apply symNorm_le
  intro x hx
  calc |∑ i, ∑ j, x i * centered n p b i j * x j| ≤ ∑ i, ∑ j, |x i * centered n p b i j * x j| :=
        le_trans (𝒵                         _ _)
          (𝒢                 (fun i _ => 𝒵                         _ _))
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
        refine 𝒢                 (fun i _ => 𝒢                 (fun j _ => ?_))
        rw [abs_mul, abs_mul]
        have h1 := abs_le_one_of_sum_sq hx i
        have h2 := abs_le_one_of_sum_sq hx j
        have h3 : |centered n p b i j| ≤ 1 := by
          unfold centered adj
          split_ifs <;> simp [abs_le] <;> constructor <;> linarith
        have := abs_nonneg (x i); have := abs_nonneg (x j)
        have := abs_nonneg (centered n p b i j)
        have h12 : |x i| * |centered n p b i j| ≤ 1 := by nlinarith
        nlinarith
    _ = (n : ℝ) ^ 2 := by simp; ring

/-- the expectation exceeds the median by at most 330 (upper-tail twin of `median_le_mean`) -/
lemma mean_le_median {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (M : ℝ)
    (hM : 1 / 2 ≤ prob n p (fun b => fN n p b ≤ M)) :
    ∑ b : Bits n, weight n p b * fN n p b ≤ M + 330 := by
  classical
  have hup : ∀ k : ℕ, prob n p (fun b => M + k ≤ fN n p b) ≤ 2 * 𝒜        (-((k:ℝ) ^ 2) / 16) := by
    intro k
    have hc := conc (n := n) hp0 hp1 M k (𝓂               k)
    have h0 := prob_nonneg (n := n) hp0.le hp1.le (fun b => M + k ≤ fN n p b)
    nlinarith
  set K := ⌊(n : ℝ) ^ 2 + |M|⌋₊ + 1 with hK
  have hpt : ∀ b : Bits n, fN n p b - M ≤
      ∑ k ∈ 𝒬            K, (if M + k ≤ fN n p b then (1:ℝ) else 0) := by
    intro b
    by_cases ht : 0 ≤ fN n p b - M
    · have hfl : ⌊fN n p b - M⌋₊ < K := by
        rw [hK]
        have hle : fN n p b - M ≤ (n : ℝ) ^ 2 + |M| := by
          have := fN_le_sq p b hp0.le hp1.le
          have := neg_abs_le M
          linarith
        have : ⌊fN n p b - M⌋₊ ≤ ⌊(n : ℝ) ^ 2 + |M|⌋₊ := 𝔃                  hle
        omega
      have := count_ge ht hfl
      calc fN n p b - M ≤ ∑ k ∈ 𝒬            K, (if (k:ℝ) ≤ fN n p b - M then (1:ℝ) else 0) := this
        _ = ∑ k ∈ 𝒬            K, (if M + k ≤ fN n p b then (1:ℝ) else 0) := by
          refine 𝒞                rfl (fun k _ => ?_)
          congr 1; apply propext; constructor <;> intro h <;> linarith
    · push Not at ht
      have : 0 ≤ ∑ k ∈ 𝒬            K, (if M + k ≤ fN n p b then (1:ℝ) else 0) :=
        𝒴                 (fun k _ => by split_ifs <;> norm_num)
      linarith
  have hsum : ∑ b : Bits n, weight n p b * fN n p b - M ≤
      ∑ k ∈ 𝒬            K, prob n p (fun b => M + k ≤ fN n p b) := by
    have h1 : ∑ b : Bits n, weight n p b * fN n p b - M =
        ∑ b : Bits n, weight n p b * (fN n p b - M) := by
      rw [𝒞                rfl (fun b _ => mul_sub (weight n p b) (fN n p b) M),
        𝒯                     , ← 𝓘             , sum_weight, one_mul]
    rw [h1]
    calc ∑ b : Bits n, weight n p b * (fN n p b - M)
        ≤ ∑ b : Bits n, weight n p b *
            ∑ k ∈ 𝒬            K, (if M + k ≤ fN n p b then (1:ℝ) else 0) :=
          𝒢                 (fun b _ =>
            mul_le_mul_of_nonneg_left (hpt b) (weight_nonneg hp0.le hp1.le b))
      _ = ∑ k ∈ 𝒬            K, prob n p (fun b => M + k ≤ fN n p b) := by
          simp only [𝒩             ]
          rw [𝓁              ]
          refine 𝒞                rfl (fun k _ => ?_)
          rw [prob_eq_sum]
  have := tail_sum_le K
  have h2 : ∑ k ∈ 𝒬            K, prob n p (fun b => M + k ≤ fN n p b) ≤
      ∑ k ∈ 𝒬            K, 2 * 𝒜        (-((k:ℝ) ^ 2) / 16) :=
    𝒢                 (fun k _ => hup k)
  linarith

/-- reduction of the expectation bound to a probability-below-one-half bound -/
lemma mean_le_of_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℝ)
    (hβ : prob n p (fun b => β < fN n p b) < 1 / 2) :
    ∑ b : Bits n, weight n p b * fN n p b ≤ β + 330 := by
  obtain ⟨M, hM1, hM2⟩ := exists_median hp0.le hp1.le (fN n p)
  have hMβ : M ≤ β := by
    by_contra h
    push Not at h
    have : prob n p (fun b => M ≤ fN n p b) ≤ prob n p (fun b => β < fN n p b) :=
      prob_mono hp0.le hp1.le (fun b hb => by linarith)
    linarith
  have := mean_le_median hp0 hp1 M hM1
  linarith

end HighProb

end OMA.P394467
namespace OMA.P394467
open Finset

section Transfer

/-- extension of a finite tuple to all of `ℕ` by a default value -/
def extD {β : Type*} {L : ℕ} (d0 : β) (ξ : Fin L → β) (t : ℕ) : β :=
  if h : t < L then ξ ⟨t, h⟩ else d0

lemma extD_lt {β : Type*} {L : ℕ} (d0 : β) (ξ : Fin L → β) {t : ℕ} (h : t < L) :
    extD d0 ξ t = ξ ⟨t, h⟩ := by
  simp [extD, h]

/-- transfer bound: if at every step the weights of all one-step extensions sum to at most `c`,
the total weight of all sequences of length `L` is at most `c ^ L` -/
theorem transfer {α : Type*} [Fintype α] (d0 : α) (W : ℕ → (ℕ → α) → ℝ)
    (hloc : ∀ k (f g : ℕ → α), (∀ i ≤ k, f i = g i) → W k f = W k g)
    (hnn : ∀ k f, 0 ≤ W k f) (c : ℝ) (hc0 : 0 ≤ c) :
    ∀ L : ℕ, (∀ k < L, ∀ f : ℕ → α, ∑ a : α, W k (𝒹               f k a) ≤ c) →
      ∑ ξ : Fin L → α, ∏ k ∈ range L, W k (extD d0 ξ) ≤ c ^ L := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hc
    have ih' := ih (fun k hk f => hc k (by omega) f)
    have hsplit : ∀ F : (Fin (L + 1) → α) → ℝ,
        ∑ ξ : Fin (L + 1) → α, F ξ = ∑ ξ : Fin L → α, ∑ a : α, F (Fin.snoc ξ a) := by
      intro F
      rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, 𝓇                    , sum_comm]
      rfl
    rw [hsplit]
    have key : ∀ (a : α) (ξ : Fin L → α),
        ∏ k ∈ range (L + 1), W k (extD d0 (Fin.snoc ξ a : Fin (L + 1) → α)) =
          (∏ k ∈ range L, W k (extD d0 ξ)) * W L (𝒹               (extD d0 ξ) L a) := by
      intro a ξ
      rw [prod_range_succ]
      congr 1
      · refine prod_congr rfl (fun k hk => hloc k _ _ (fun i hi => ?_))
        have hk' := mem_range.mp hk
        have hiL : i < L := by omega
        rw [extD_lt _ _ (by omega : i < L + 1), extD_lt _ _ hiL]
        exact Fin.snoc_castSucc (α := fun _ => α) (p := ξ) (x := a) ⟨i, hiL⟩
      · refine hloc L _ _ (fun i hi => ?_)
        rcases lt_or_eq_of_le hi with h | h
        · rw [extD_lt _ _ (by omega : i < L + 1), 𝓳                     (by omega),
            extD_lt _ _ h]
          exact Fin.snoc_castSucc (α := fun _ => α) (p := ξ) (x := a) ⟨i, h⟩
        · subst h
          rw [extD_lt _ _ (by omega : i < i + 1), 𝓜                   ]
          exact Fin.snoc_last (α := fun _ => α) (p := ξ) (x := a)
    simp only [key]
    calc ∑ ξ : Fin L → α, ∑ a : α, (∏ k ∈ range L, W k (extD d0 ξ)) *
          W L (𝒹               (extD d0 ξ) L a)
        = ∑ ξ : Fin L → α, (∏ k ∈ range L, W k (extD d0 ξ)) *
            ∑ a : α, W L (𝒹               (extD d0 ξ) L a) := by
          simp only [mul_sum]
      _ ≤ ∑ ξ : Fin L → α, (∏ k ∈ range L, W k (extD d0 ξ)) * c := by
          refine sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_left (hc L (by omega) _) ?_)
          exact prod_nonneg (fun k _ => hnn k _)
      _ = (∑ ξ : Fin L → α, ∏ k ∈ range L, W k (extD d0 ξ)) * c := by rw [sum_mul]
      _ ≤ c ^ L * c := mul_le_mul_of_nonneg_right ih' hc0
      _ = c ^ (L + 1) := by rw [pow_succ]

end Transfer

section Walks
variable {n : ℕ}

lemma posn_comm (a b : Fin n) : posn a b = posn b a := by
  simp [posn, min_comm, max_comm]

lemma posn_mem {a b v : Fin n} : ((posn a b).1 = v ∨ (posn a b).2 = v) ↔ (v = a ∨ v = b) := by
  simp only [posn]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]; tauto
  · rw [min_eq_right hab, max_eq_left hab]; tauto

lemma posn_cancel {a b c : Fin n} (h : posn a b = posn a c) : b = c := by
  have h1 : c = a ∨ c = b := posn_mem.mp (by rw [h]; exact posn_mem.mpr (Or.inr rfl))
  have h2 : b = a ∨ b = c := posn_mem.mp (by rw [← h]; exact posn_mem.mpr (Or.inr rfl))
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact h2.trans h1.symm
    · exact h2
  · exact h1.symm

lemma posn_ne {a b : Fin n} (h : a ≠ b) : (posn a b).1 ≠ (posn a b).2 :=
  (min_lt_max.mpr h).ne

/-- the pair crossed at step `t + 1` -/
def ed (x : ℕ → Fin n) (t : ℕ) : Fin n × Fin n := posn (x t) (x (t + 1))

/-- number of crossings of `e` among the first `j` steps -/
def cnt (x : ℕ → Fin n) (j : ℕ) (e : Fin n × Fin n) : ℕ :=
  ((range j).filter (fun t => ed x t = e)).card

def edges (x : ℕ → Fin n) (L : ℕ) : Finset (Fin n × Fin n) := (range L).image (ed x)

def verts (x : ℕ → Fin n) (L : ℕ) : Finset (Fin n) := (range (L + 1)).image x

def deg (x : ℕ → Fin n) (L : ℕ) (v : Fin n) : ℕ :=
  ((edges x L).filter (fun e => e.1 = v ∨ e.2 = v)).card

def isNew (x : ℕ → Fin n) (k : ℕ) (w : Fin n) : Prop := ∀ t < k, x t ≠ w

instance (x : ℕ → Fin n) (k : ℕ) (w : Fin n) : Decidable (isNew x k w) := by
  unfold isNew; infer_instance

/-- closed walks of length `2m`, nonbacktracking except for the forced backtrack at step `m+1`,
without loops, crossing every pair at least twice -/
structure Valid (x : ℕ → Fin n) (m L : ℕ) : Prop where
  hL : L = 2 * m
  hm : 1 ≤ m
  noloop : ∀ t < L, x t ≠ x (t + 1)
  nb : ∀ k, 2 ≤ k → k ≤ L → k ≠ m + 1 → x (k - 2) ≠ x k
  back : x (m + 1) = x (m - 1)
  closed : x L = x 0
  twice : ∀ t < L, 2 ≤ cnt x L (ed x t)

lemma cnt_succ (x : ℕ → Fin n) (j : ℕ) (e : Fin n × Fin n) :
    cnt x (j + 1) e = cnt x j e + (if ed x j = e then 1 else 0) := by
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => by simp at hm)]
  · rfl

lemma cnt_mono (x : ℕ → Fin n) {j j' : ℕ} (h : j ≤ j') (e : Fin n × Fin n) :
    cnt x j e ≤ cnt x j' e :=
  card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

lemma cnt_pos (x : ℕ → Fin n) {s j : ℕ} (hs : s < j) {e : Fin n × Fin n} (he : ed x s = e) :
    0 < cnt x j e :=
  card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_range.mpr hs, he⟩⟩

lemma cnt_zero (x : ℕ → Fin n) (e : Fin n × Fin n) : cnt x 0 e = 0 := by simp [cnt]

lemma cnt_eq_zero_iff (x : ℕ → Fin n) (j : ℕ) (e : Fin n × Fin n) :
    cnt x j e = 0 ↔ ∀ s < j, ed x s ≠ e := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  simp

/-- first crossings correspond to pairs -/
lemma card_first (x : ℕ → Fin n) (L : ℕ) :
    ((range L).filter (fun t => cnt x t (ed x t) = 0)).card = (edges x L).card := by
  refine card_bij (fun t _ => ed x t) (fun t ht => ?_) (fun t1 h1 t2 h2 h => ?_) (fun e he => ?_)
  · exact mem_image.mpr ⟨t, (mem_filter.mp ht).1, rfl⟩
  · have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rcases lt_trichotomy t1 t2 with h12 | h12 | h12
    · exact absurd h2' (cnt_pos x h12 h).ne'
    · exact h12
    · exact absurd h1' (cnt_pos x h12 h.symm).ne'
  · obtain ⟨s, hs, hse⟩ := mem_image.mp he
    have hex : ∃ t, t < L ∧ ed x t = e := ⟨s, mem_range.mp hs, hse⟩
    refine ⟨𝓋        hex, mem_filter.mpr ⟨mem_range.mpr (𝓍             hex).1, ?_⟩,
      (𝓍             hex).2⟩
    rw [(𝓍             hex).2, cnt_eq_zero_iff]
    intro r hr hre
    exact 𝓲            hex hr ⟨by have := (𝓍             hex).1; omega, hre⟩

/-- first visits correspond to vertices other than the start -/
lemma card_new (x : ℕ → Fin n) (L : ℕ) :
    ((range L).filter (fun t => isNew x (t + 1) (x (t + 1)))).card = (verts x L).card - 1 := by
  have h0 : x 0 ∈ verts x L := mem_image.mpr ⟨0, by simp, rfl⟩
  rw [← card_erase_of_mem h0]
  refine card_bij (fun t _ => x (t + 1)) (fun t ht => ?_) (fun t1 h1 t2 h2 h => ?_) (fun v hv => ?_)
  · obtain ⟨htL, hnew⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨fun h => hnew 0 (by omega) h.symm, mem_image.mpr ⟨t + 1, ?_, rfl⟩⟩
    simp only [mem_range] at htL ⊢; omega
  · have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rcases lt_trichotomy t1 t2 with h12 | h12 | h12
    · exact absurd h (h2' (t1 + 1) (by omega))
    · exact h12
    · exact absurd h.symm (h1' (t2 + 1) (by omega))
  · obtain ⟨hv0, hv⟩ := mem_erase.mp hv
    obtain ⟨j, hj, hjv⟩ := mem_image.mp hv
    have hex : ∃ j, j ≤ L ∧ x j = v := ⟨j, by simp at hj; omega, hjv⟩
    have hspec := 𝓍             hex
    have hpos : 0 < 𝓋        hex := by
      rcases 𝒿                  (𝓋        hex) with h | h
      · rw [h] at hspec; exact absurd hspec.2.symm hv0
      · exact h
    refine ⟨𝓋        hex - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [𝒷                  hpos, hspec.2]
      intro r hr hrv
      exact 𝓲            hex hr ⟨by omega, hrv⟩
    · rw [𝒷                  hpos, hspec.2]

lemma mem_posn_left (a b : Fin n) : (posn a b).1 = a ∨ (posn a b).2 = a :=
  posn_mem.mpr (Or.inl rfl)

lemma mem_posn_right (a b : Fin n) : (posn a b).1 = b ∨ (posn a b).2 = b :=
  posn_mem.mpr (Or.inr rfl)

/-- a step to a new vertex crosses a new pair -/
lemma cnt_of_new (x : ℕ → Fin n) {t : ℕ} (h : isNew x (t + 1) (x (t + 1))) :
    cnt x t (ed x t) = 0 := by
  rw [cnt_eq_zero_iff]
  intro s hs hse
  have hm : x (t + 1) = x s ∨ x (t + 1) = x (s + 1) := by
    apply posn_mem.mp
    unfold ed at hse; rw [hse]; exact mem_posn_right _ _
  rcases hm with hm | hm
  · exact h s (by omega) hm.symm
  · exact h (s + 1) (by omega) hm.symm

/-- second crossings correspond to pairs, when every pair is crossed at least twice -/
lemma card_second (x : ℕ → Fin n) (L : ℕ) (htw : ∀ t < L, 2 ≤ cnt x L (ed x t)) :
    ((range L).filter (fun t => cnt x t (ed x t) = 1)).card = (edges x L).card := by
  refine card_bij (fun t _ => ed x t) (fun t ht => ?_) (fun t1 h1 t2 h2 h => ?_) (fun e he => ?_)
  · exact mem_image.mpr ⟨t, (mem_filter.mp ht).1, rfl⟩
  · have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rcases lt_trichotomy t1 t2 with h12 | h12 | h12
    · have := cnt_mono x (show t1 + 1 ≤ t2 by omega) (ed x t2)
      rw [cnt_succ, if_pos h, h2', ← h, h1'] at this; omega
    · exact h12
    · have := cnt_mono x (show t2 + 1 ≤ t1 by omega) (ed x t1)
      rw [cnt_succ, if_pos h.symm, h1', h, h2'] at this; omega
  · obtain ⟨s, hs, hse⟩ := mem_image.mp he
    have hsL := mem_range.mp hs
    have h2 : 2 ≤ cnt x L e := hse ▸ htw s hsL
    have hex : ∃ j, 2 ≤ cnt x (j + 1) e :=
      ⟨L - 1, by rw [𝒷                  (by omega)]; exact h2⟩
    have hspec := 𝓍             hex
    have hle : cnt x (𝓋        hex) e ≤ 1 := by
      rcases 𝒿                  (𝓋        hex) with h | h
      · rw [h, cnt_zero]; omega
      · have := 𝓲            hex (show 𝓋        hex - 1 < 𝓋        hex by omega)
        rw [𝒷                  h] at this; omega
    have hsucc := cnt_succ x (𝓋        hex) e
    have het : ed x (𝓋        hex) = e := by
      by_contra hne; rw [if_neg hne] at hsucc; omega
    have ht0L : 𝓋        hex < L := by
      have := Nat.find_min' hex (show 2 ≤ cnt x (L - 1 + 1) e by
        rw [𝒷                  (by omega)]; exact h2)
      omega
    refine ⟨𝓋        hex, mem_filter.mpr ⟨mem_range.mpr ht0L, ?_⟩, het⟩
    rw [het]; rw [if_pos het] at hsucc; omega

end Walks

end OMA.P394467
namespace OMA.P394467
open Finset

section Graph
variable {n : ℕ}

lemma ed_mem_edges (x : ℕ → Fin n) {L t : ℕ} (ht : t < L) : ed x t ∈ edges x L :=
  mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩

lemma mem_verts (x : ℕ → Fin n) {L t : ℕ} (ht : t ≤ L) : x t ∈ verts x L :=
  mem_image.mpr ⟨t, mem_range.mpr (by omega), rfl⟩

lemma three_le_card {β : Type*} [DecidableEq β] {s : Finset β} {a b c : β} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  have h : ({a, b, c} : Finset β) ⊆ s := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset β).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  exact h3 ▸ card_le_card h

/-- endpoints of a crossed pair are visited and distinct -/
lemma edges_ends {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) {e : Fin n × Fin n}
    (he : e ∈ edges x L) : e.1 ∈ verts x L ∧ e.2 ∈ verts x L ∧ e.1 ≠ e.2 := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp he
  have htL := mem_range.mp ht
  refine ⟨?_, ?_, posn_ne (hv.noloop t htL)⟩
  · show min (x t) (x (t + 1)) ∈ verts x L
    rcases min_choice (x t) (x (t + 1)) with h | h <;> rw [h]
    · exact mem_verts x (by omega)
    · exact mem_verts x (by omega)
  · show max (x t) (x (t + 1)) ∈ verts x L
    rcases max_choice (x t) (x (t + 1)) with h | h <;> rw [h]
    · exact mem_verts x (by omega)
    · exact mem_verts x (by omega)

lemma handshake {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) :
    ∑ v ∈ verts x L, deg x L v = 2 * (edges x L).card := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  obtain ⟨h1, h2, h12⟩ := edges_ends hv he
  rw [← card_filter]
  have : (verts x L).filter (fun v => e.1 = v ∨ e.2 = v) = {e.1, e.2} := by
    ext v; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h | h⟩
      · left; exact h.symm
      · right; exact h.symm
    · rintro (h | h)
      · rw [h]; exact ⟨h1, Or.inl rfl⟩
      · rw [h]; exact ⟨h2, Or.inr rfl⟩
  rw [this, card_pair h12]
  rfl

lemma two_le_deg {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) {v : Fin n}
    (hvs : v ∈ verts x L) (h0 : v ≠ x 0) (hm : v ≠ x m) : 2 ≤ deg x L v := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hvs
  have hjL : j ≤ L := by simp at hj; omega
  have hj0 : j ≠ 0 := by rintro rfl; exact h0 rfl
  have hjm : j ≠ m := by rintro rfl; exact hm rfl
  have hjL' : j ≠ L := by rintro rfl; exact h0 hv.closed
  have hnb := hv.nb (j + 1) (by omega) (by omega) (by omega)
  have e1 : ed x (j - 1) ∈ (edges x L).filter (fun e => e.1 = x j ∨ e.2 = x j) := by
    refine mem_filter.mpr ⟨ed_mem_edges x (by omega), ?_⟩
    unfold ed; rw [𝒷                  (by omega)]; exact mem_posn_right _ _
  have e2 : ed x j ∈ (edges x L).filter (fun e => e.1 = x j ∨ e.2 = x j) :=
    mem_filter.mpr ⟨ed_mem_edges x (by omega), mem_posn_left _ _⟩
  have hne : ed x (j - 1) ≠ ed x j := by
    intro h
    unfold ed at h
    rw [𝒷                  (by omega), posn_comm] at h
    exact hnb (by rw [show j + 1 - 2 = j - 1 by omega]; exact posn_cancel h)
  unfold deg
  calc 2 = ({ed x (j - 1), ed x j} : Finset _).card := (card_pair hne).symm
    _ ≤ _ := card_le_card (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> assumption)

lemma one_le_deg {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) {v : Fin n}
    (hvs : v ∈ verts x L) : 1 ≤ deg x L v := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hvs
  have hjL : j ≤ L := by simp at hj; omega
  have hL1 : 1 ≤ L := by have := hv.hm; have := hv.hL; omega
  unfold deg
  apply card_pos.mpr
  rcases lt_or_eq_of_le hjL with h | h
  · exact ⟨ed x j, mem_filter.mpr ⟨ed_mem_edges x h, mem_posn_left _ _⟩⟩
  · refine ⟨ed x (L - 1), mem_filter.mpr ⟨ed_mem_edges x (by omega), ?_⟩⟩
    unfold ed; rw [𝒷                  hL1, h]; exact mem_posn_right _ _

/-- the vertices where choices are recorded: degree at least three, start, turning point -/
def VU (x : ℕ → Fin n) (m L : ℕ) : Finset (Fin n) :=
  (verts x L).filter (fun v => 3 ≤ deg x L v ∨ v = x 0 ∨ v = x m)

/-- the genus (cyclomatic number) of the walk -/
def gen (x : ℕ → Fin n) (L : ℕ) : ℕ := (edges x L).card + 1 - (verts x L).card

lemma verts_le_edges (x : ℕ → Fin n) (L : ℕ) : (verts x L).card ≤ (edges x L).card + 1 := by
  have h1 := card_new x L
  have h2 := card_first x L
  have h3 : ((range L).filter (fun t => isNew x (t + 1) (x (t + 1)))).card ≤
      ((range L).filter (fun t => cnt x t (ed x t) = 0)).card :=
    card_le_card (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, cnt_of_new x (mem_filter.mp ht).2⟩)
  omega

lemma VU_bounds {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) :
    (VU x m L).card ≤ 2 * gen x L + 2 ∧ ∑ v ∈ VU x m L, deg x L v ≤ 6 * gen x L + 2 := by
  have hA := handshake hv
  have hsplit := sum_filter_add_sum_filter_not (verts x L)
    (fun v => 3 ≤ deg x L v ∨ v = x 0 ∨ v = x m) (deg x L)
  have hrest : ∑ v ∈ (verts x L).filter (fun v => ¬(3 ≤ deg x L v ∨ v = x 0 ∨ v = x m)),
      deg x L v = 2 * ((verts x L).filter
        (fun v => ¬(3 ≤ deg x L v ∨ v = x 0 ∨ v = x m))).card := by
    rw [card_eq_sum_ones, mul_sum]
    refine sum_congr rfl (fun v hv' => ?_)
    obtain ⟨hvs, hn⟩ := mem_filter.mp hv'
    push Not at hn
    have := two_le_deg hv hvs hn.2.1 hn.2.2
    omega
  have hcard := card_filter_add_card_filter_not (s := verts x L)
    (fun v => 3 ≤ deg x L v ∨ v = x 0 ∨ v = x m)
  have hD : 3 * (VU x m L).card ≤ ∑ v ∈ VU x m L, deg x L v + 4 := by
    have h1 : ∀ v ∈ VU x m L, 3 ≤ deg x L v + 2 * (if v = x 0 then 1 else 0) +
        2 * (if v = x m then 1 else 0) := by
      intro v hv'
      obtain ⟨hvs, h⟩ := mem_filter.mp hv'
      have := one_le_deg hv hvs
      rcases h with h | h | h
      · omega
      · rw [if_pos h]; omega
      · rw [if_pos h]; omega
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
    have h3 : ∀ a : Fin n, ∑ v ∈ VU x m L, (if v = a then 1 else 0) ≤ 1 := by
      intro a
      rw [← card_filter]
      calc ((VU x m L).filter (fun v => v = a)).card ≤ ({a} : Finset (Fin n)).card :=
            card_le_card (by intro v hv'; simp only [mem_filter] at hv'; simp [hv'.2])
        _ = 1 := card_singleton a
    have := h3 (x 0)
    have := h3 (x m)
    omega
  have hle := verts_le_edges x L
  unfold gen
  unfold VU at hD ⊢
  omega

lemma card_X {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) :
    ((range L).filter (fun t => ¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (ed x t) = 0)).card
      = gen x L := by
  have h1 := card_new x L
  have h2 := card_first x L
  have hs := card_filter_add_card_filter_not
    (s := (range L).filter (fun t => cnt x t (ed x t) = 0)) (fun t => isNew x (t + 1) (x (t + 1)))
  rw [filter_filter, filter_filter] at hs
  have e1 : (range L).filter (fun t => cnt x t (ed x t) = 0 ∧ isNew x (t + 1) (x (t + 1))) =
      (range L).filter (fun t => isNew x (t + 1) (x (t + 1))) :=
    filter_congr (fun t _ => ⟨fun h => h.2, fun h => ⟨cnt_of_new x h, h⟩⟩)
  have e2 : (range L).filter (fun t => cnt x t (ed x t) = 0 ∧ ¬ isNew x (t + 1) (x (t + 1))) =
      (range L).filter (fun t => ¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (ed x t) = 0) :=
    filter_congr (fun t _ => and_comm)
  rw [e1, e2] at hs
  have hle := verts_le_edges x L
  have hpos : 1 ≤ (verts x L).card := card_pos.mpr ⟨x 0, mem_verts x (𝓖           _)⟩
  unfold gen
  omega

lemma card_three {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) :
    ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card + 2 * (edges x L).card = L := by
  have h1 := card_first x L
  have h2 := card_second x L hv.twice
  have hs0 := card_filter_add_card_filter_not (s := range L)
    (fun t => cnt x t (ed x t) = 0)
  have hs1 := card_filter_add_card_filter_not
    (s := (range L).filter (fun t => ¬ cnt x t (ed x t) = 0)) (fun t => cnt x t (ed x t) = 1)
  rw [filter_filter, filter_filter] at hs1
  have e1 : (range L).filter (fun t => ¬ cnt x t (ed x t) = 0 ∧ cnt x t (ed x t) = 1) =
      (range L).filter (fun t => cnt x t (ed x t) = 1) :=
    filter_congr (fun t _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩)
  have e2 : (range L).filter (fun t => ¬ cnt x t (ed x t) = 0 ∧ ¬ cnt x t (ed x t) = 1) =
      (range L).filter (fun t => 2 ≤ cnt x t (ed x t)) :=
    filter_congr (fun t _ => ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩)
  rw [e1, e2] at hs1
  rw [card_range] at hs0
  omega

/-- old nonbacktracking options at step `k`: already joined neighbours of `x (k-1)` other than
`x (k-2)` -/
def onS (x : ℕ → Fin n) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun z => z ≠ x (k - 2) ∧ 0 < cnt x (k - 1) (posn (x (k - 1)) z))

lemma posn_mem_edges_of_cnt {x : ℕ → Fin n} {L j : ℕ} (hj : j ≤ L) {e : Fin n × Fin n}
    (h : 0 < cnt x j e) : e ∈ edges x L := by
  obtain ⟨s, hs⟩ := card_pos.mp h
  obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
  rw [← hs2]; exact ed_mem_edges x (by have := mem_range.mp hs1; omega)

lemma onS_card_le (x : ℕ → Fin n) {L t : ℕ} (ht : t ≤ L) :
    (onS x (t + 1)).card ≤ deg x L (x t) := by
  unfold deg
  refine card_le_card_of_injOn (fun z => posn (x t) z) (by
    intro z hz
    obtain ⟨-, -, hc⟩ := mem_filter.mp hz
    simp only [𝓙                 ] at hc
    exact mem_filter.mpr ⟨posn_mem_edges_of_cnt ht hc, mem_posn_left _ _⟩) ?_
  intro z1 _ z2 _ h
  exact posn_cancel h

/-- at a vertex outside `VU` with an old option, the step is forced -/
lemma forced {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) {t : ℕ} (ht : t < L) (htm : t ≠ m)
    (hU : x t ∉ VU x m L) (ho : 0 < (onS x (t + 1)).card) :
    x (t + 1) ∈ onS x (t + 1) ∧ (onS x (t + 1)).card = 1 := by
  have ht1 : 1 ≤ t := by
    rcases 𝒿                  t with h | h
    · subst h
      exfalso
      obtain ⟨z, hz⟩ := card_pos.mp ho
      obtain ⟨-, -, hc⟩ := mem_filter.mp hz
      simp [cnt_zero] at hc
    · exact h
  have hdeg : deg x L (x t) < 3 := by
    by_contra h
    exact hU (mem_filter.mpr ⟨mem_verts x (by omega), Or.inl (by omega)⟩)
  set F := (edges x L).filter (fun e => e.1 = x t ∨ e.2 = x t) with hF
  have hu : posn (x t) (x (t - 1)) ∈ F := by
    refine mem_filter.mpr ⟨?_, mem_posn_left _ _⟩
    have := ed_mem_edges x (show t - 1 < L by omega)
    unfold ed at this; rw [𝒷                  ht1, posn_comm] at this; exact this
  have hz : ∀ z ∈ onS x (t + 1), posn (x t) z ∈ F ∧ z ≠ x (t - 1) := by
    intro z hz
    obtain ⟨-, h1, hc⟩ := mem_filter.mp hz
    simp only [𝓙                 , show t + 1 - 2 = t - 1 by omega] at h1 hc
    exact ⟨mem_filter.mpr ⟨posn_mem_edges_of_cnt (by omega) hc, mem_posn_left _ _⟩, h1⟩
  obtain ⟨z, hzS⟩ := card_pos.mp ho
  obtain ⟨hzF, hzu⟩ := hz z hzS
  have hdeg' : F.card < 3 := hdeg
  have hcard : (onS x (t + 1)).card = 1 := by
    apply le_antisymm _ ho
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨haF, hau⟩ := hz a ha
    obtain ⟨hbF, hbu⟩ := hz b hb
    have := three_le_card hu haF hbF (fun h => hau (posn_cancel h).symm)
      (fun h => hbu (posn_cancel h).symm) (fun h => hab (posn_cancel h))
    omega
  refine ⟨?_, hcard⟩
  by_contra hnot
  have hnb := hv.nb (t + 1) (by omega) (by omega) (by omega)
  rw [show t + 1 - 2 = t - 1 by omega] at hnb
  have hxz : x (t + 1) ≠ z := fun h => hnot (h ▸ hzS)
  have hxF : posn (x t) (x (t + 1)) ∈ F :=
    mem_filter.mpr ⟨ed_mem_edges x ht, mem_posn_left _ _⟩
  have := three_le_card hu hzF hxF (fun h => hzu (posn_cancel h).symm)
    (fun h => hnb (posn_cancel h)) (fun h => hxz (posn_cancel h).symm)
  omega

/-- steps at `VU` vertices crossing pairwise distinct pairs are at most `∑_{VU} deg` -/
lemma card_le_sumdeg {x : ℕ → Fin n} {m L : ℕ} (T : Finset ℕ)
    (hT : ∀ t ∈ T, t < L ∧ x t ∈ VU x m L)
    (hinj : ∀ t1 ∈ T, ∀ t2 ∈ T, ed x t1 = ed x t2 → t1 = t2) :
    T.card ≤ ∑ v ∈ VU x m L, deg x L v := by
  set P := ((VU x m L) ×ˢ (edges x L)).filter (fun q => q.2.1 = q.1 ∨ q.2.2 = q.1) with hP
  have hPc : P.card = ∑ v ∈ VU x m L, deg x L v := by
    rw [hP, card_filter, sum_product]
    refine sum_congr rfl (fun v _ => ?_)
    unfold deg; rw [card_filter]
  rw [← hPc]
  refine card_le_card_of_injOn (fun t => (x t, ed x t)) (by
    intro t htT
    obtain ⟨htL, htU⟩ := hT t htT
    exact mem_filter.mpr ⟨mem_product.mpr ⟨htU, ed_mem_edges x htL⟩, mem_posn_left _ _⟩) ?_
  intro t1 h1 t2 h2 h
  exact hinj t1 h1 t2 h2 (Prod.ext_iff.mp h).2

end Graph

end OMA.P394467
namespace OMA.P394467
open Finset

section Weights
variable {n : ℕ}

/-- `v` was flagged (bit `true`) at some visit before time `k` -/
def inS (x : ℕ → Fin n) (σ : ℕ → Bool) (k : ℕ) (v : Fin n) : Prop :=
  ∃ t < k, x t = v ∧ σ t = true

open Classical in
/-- the weight of step `k` from its local data: next vertex `w`, its bit `b`, current vertex `v`,
previous vertex `u`, pair counts `cv`, newness `nw`, flag of `v` `sv`, number `o` of old options -/
noncomputable def wloc (n m : ℕ) (Q τ wX : ℝ) (k : ℕ) (w : Fin n) (b : Bool) (v u : Fin n)
    (cv : Fin n → ℕ) (nw sv : Prop) (o : ℕ) : ℝ :=
  if k = 0 then (if b = true then 1 / (n : ℝ) else 0)
  else if k = m + 1 then
    (if w = u ∧ b = false then (if 2 ≤ cv w then 1 / Q else 1) else 0)
  else if w = v ∨ w = u then 0
  else if nw then
    (if sv ∧ 0 < o then 1 / (4 * (n : ℝ)) else if 0 < o then 0 else 1 / (n : ℝ)) *
      (if b = true then τ else 1)
  else if b = true then 0
  else if cv w = 0 then (if ¬ sv ∧ 0 < o then 0 else wX)
  else if sv then (if cv w = 1 then 1 / (4 * (o : ℝ)) else 1 / max Q (4 * (o : ℝ)))
  else (1 / (o : ℝ)) * (if cv w = 1 then 1 else 1 / Q)

/-- the weight of step `k` of a vertex sequence `x` with bits `σ` -/
noncomputable def wraw (n m : ℕ) (Q τ wX : ℝ) (k : ℕ) (x : ℕ → Fin n) (σ : ℕ → Bool) : ℝ :=
  wloc n m Q τ wX k (x k) (σ k) (x (k - 1)) (x (k - 2))
    (fun z => cnt x (k - 1) (posn (x (k - 1)) z)) (isNew x k (x k)) (inS x σ k (x (k - 1)))
    (onS x k).card

noncomputable def Wt2 (n m : ℕ) (Q τ wX : ℝ) (k : ℕ) (f : ℕ → Fin n × Bool) : ℝ :=
  wraw n m Q τ wX k (fun t => (f t).1) (fun t => (f t).2)

lemma cnt_congr {x x' : ℕ → Fin n} {j : ℕ} (h : ∀ t ≤ j, x t = x' t) : cnt x j = cnt x' j := by
  funext e
  unfold cnt ed
  congr 1
  refine filter_congr (fun t ht => ?_)
  have := mem_range.mp ht
  rw [h t (by omega), h (t + 1) (by omega)]

lemma isNew_congr {x x' : ℕ → Fin n} {k : ℕ} (h : ∀ t < k, x t = x' t) :
    isNew x k = isNew x' k := by
  funext w
  unfold isNew
  apply propext
  constructor
  · intro hw t ht; rw [← h t ht]; exact hw t ht
  · intro hw t ht; rw [h t ht]; exact hw t ht

lemma inS_congr {x x' : ℕ → Fin n} {σ σ' : ℕ → Bool} {k : ℕ} (h : ∀ t < k, x t = x' t)
    (hσ : ∀ t < k, σ t = σ' t) : inS x σ k = inS x' σ' k := by
  funext v
  unfold inS
  apply propext
  constructor
  · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ht, (h t ht) ▸ h1, (hσ t ht) ▸ h2⟩
  · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ht, (h t ht).symm ▸ h1, (hσ t ht).symm ▸ h2⟩

lemma onS_congr {x x' : ℕ → Fin n} {k : ℕ} (h : ∀ t ≤ k - 1, x t = x' t) :
    onS x k = onS x' k := by
  unfold onS
  rw [cnt_congr h, h (k - 1) le_rfl, h (k - 2) (by omega)]

lemma wraw_congr (m : ℕ) (Q τ wX : ℝ) {k : ℕ} {x x' : ℕ → Fin n} {σ σ' : ℕ → Bool}
    (hx : ∀ t ≤ k, x t = x' t) (hσ : ∀ t ≤ k, σ t = σ' t) :
    wraw n m Q τ wX k x σ = wraw n m Q τ wX k x' σ' := by
  unfold wraw
  rw [cnt_congr (fun t ht => hx t (by omega)), isNew_congr (fun t ht => hx t (by omega)),
    inS_congr (fun t ht => hx t (by omega)) (fun t ht => hσ t (by omega)),
    onS_congr (fun t ht => hx t (by omega)), hx k le_rfl, hx (k - 1) (by omega),
    hx (k - 2) (by omega), hσ k le_rfl]

lemma Wt2_loc (m : ℕ) (Q τ wX : ℝ) (k : ℕ) (f g : ℕ → Fin n × Bool)
    (h : ∀ i ≤ k, f i = g i) : Wt2 n m Q τ wX k f = Wt2 n m Q τ wX k g := by
  unfold Wt2
  exact wraw_congr m Q τ wX (fun t ht => by rw [h t ht]) (fun t ht => by rw [h t ht])

lemma wloc_nonneg (m : ℕ) {Q τ wX : ℝ} (hQ : 0 < Q) (hτ : 0 ≤ τ) (hwX : 0 ≤ wX) (k : ℕ)
    (w : Fin n) (b : Bool) (v u : Fin n) (cv : Fin n → ℕ) (nw sv : Prop) (o : ℕ) :
    0 ≤ wloc n m Q τ wX k w b v u cv nw sv o := by
  unfold wloc
  have h4o : (0:ℝ) < max Q (4 * (o : ℝ)) := lt_of_lt_of_le hQ (le_max_left _ _)
  split_ifs <;> first
    | positivity
    | exact le_refl _
    | exact mul_nonneg (by positivity) (by positivity)
    | exact mul_nonneg (by positivity) hτ
    | exact (one_div_pos.mpr h4o).le
    | exact hwX
    | skip
  all_goals (try positivity)

lemma Wt2_nonneg (m : ℕ) {Q τ wX : ℝ} (hQ : 0 < Q) (hτ : 0 ≤ τ) (hwX : 0 ≤ wX) (k : ℕ)
    (f : ℕ → Fin n × Bool) : 0 ≤ Wt2 n m Q τ wX k f := by
  unfold Wt2 wraw; exact
    wloc_nonneg m hQ hτ hwX k _ _ _ _ _ _ _ _


section WlocEval
variable {n m : ℕ} {Q τ wX : ℝ} {k : ℕ} {w : Fin n} {b : Bool} {v u : Fin n} {cv : Fin n → ℕ}
  {nw sv : Prop} {o : ℕ}

open Classical in
lemma wloc_back (hk0 : k ≠ 0) (hkm : k = m + 1) :
    wloc n m Q τ wX k w b v u cv nw sv o =
      if w = u ∧ b = false then (if 2 ≤ cv w then 1 / Q else 1) else 0 := by
  unfold wloc; rw [if_neg hk0, if_pos hkm]

open Classical in
lemma wloc_vu (hk0 : k ≠ 0) (hkm : k ≠ m + 1) (hvu : w = v ∨ w = u) :
    wloc n m Q τ wX k w b v u cv nw sv o = 0 := by
  unfold wloc; rw [if_neg hk0, if_neg hkm, if_pos hvu]

open Classical in
lemma wloc_new (hk0 : k ≠ 0) (hkm : k ≠ m + 1) (hvu : ¬ (w = v ∨ w = u)) (hnw : nw) :
    wloc n m Q τ wX k w b v u cv nw sv o =
      (if sv ∧ 0 < o then 1 / (4 * (n : ℝ)) else if 0 < o then 0 else 1 / (n : ℝ)) *
        (if b = true then τ else 1) := by
  unfold wloc; rw [if_neg hk0, if_neg hkm, if_neg hvu, if_pos hnw]

open Classical in
lemma wloc_old (hk0 : k ≠ 0) (hkm : k ≠ m + 1) (hvu : ¬ (w = v ∨ w = u)) (hnw : ¬ nw) :
    wloc n m Q τ wX k w b v u cv nw sv o =
      if b = true then 0
      else if cv w = 0 then (if ¬ sv ∧ 0 < o then 0 else wX)
      else if sv then (if cv w = 1 then 1 / (4 * (o : ℝ)) else 1 / max Q (4 * (o : ℝ)))
      else (1 / (o : ℝ)) * (if cv w = 1 then 1 else 1 / Q) := by
  unfold wloc; rw [if_neg hk0, if_neg hkm, if_neg hvu, if_neg hnw]

end WlocEval

/-- one-step bound on the local weights -/
lemma wloc_sum (hn : 0 < n) (m : ℕ) {Q τ wX : ℝ} (hQ : 1 ≤ Q) (hτ : 0 ≤ τ) (hwX : 0 ≤ wX)
    {k : ℕ} (hk0 : k ≠ 0) (v u : Fin n) (cv : Fin n → ℕ) (nw : Fin n → Prop) [DecidablePred nw]
    (sv : Prop) (hvis : (univ.filter (fun w => ¬ nw w)).card ≤ k) :
    ∑ a : Fin n × Bool, wloc n m Q τ wX k a.1 a.2 v u cv (nw a.1) sv
      (univ.filter (fun z => z ≠ u ∧ 0 < cv z)).card ≤ 1 + τ + k * wX := by
  classical
  obtain ⟨ON, hON⟩ : ∃ ON : Finset (Fin n), ON = univ.filter (fun z => z ≠ u ∧ 0 < cv z) :=
    ⟨_, rfl⟩
  rw [← hON]
  obtain ⟨o, ho⟩ : ∃ o : ℕ, o = ON.card := ⟨_, rfl⟩
  rw [← ho]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hQ0 : (0:ℝ) < Q := by linarith
  have hkw : 0 ≤ (k:ℝ) * wX := by positivity
  rw [𝓇                    ]
  by_cases hkm : k = m + 1
  · -- the forced backtrack
    calc ∑ w : Fin n, ∑ b : Bool, wloc n m Q τ wX k w b v u cv (nw w) sv o
        ≤ ∑ w : Fin n, (if w = u then (1:ℝ) else 0) := by
          refine sum_le_sum (fun w _ => ?_)
          rw [𝓬               , wloc_back hk0 hkm, wloc_back hk0 hkm]
          have hle : (if 2 ≤ cv w then 1 / Q else (1:ℝ)) ≤ 1 := by
            split_ifs
            · rw [div_le_one hQ0]; exact hQ
            · exact le_refl _
          have hT : ¬ (w = u ∧ true = false) := fun h => 𝕙                h.2
          rw [if_neg hT, zero_add]
          by_cases hwu : w = u
          · rw [if_pos ⟨hwu, rfl⟩, if_pos hwu]; exact hle
          · rw [if_neg (fun h => hwu h.1), if_neg hwu]
      _ = 1 := by rw [sum_ite_eq']; simp
      _ ≤ 1 + τ + k * wX := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (if sv ∧ 0 < o then 1 / (4 * (n : ℝ)) else if 0 < o then 0
      else 1 / (n : ℝ)) * (1 + τ) := ⟨_, rfl⟩
  obtain ⟨wX', hwX'⟩ : ∃ wX' : ℝ, wX' = if ¬ sv ∧ 0 < o then 0 else wX := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = if sv then 1 / (4 * (o : ℝ)) else 1 / (o : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; split_ifs <;> positivity
  have hwX'0 : 0 ≤ wX' := by rw [hwX']; split_ifs <;> linarith
  have hβ0 : 0 ≤ β := by rw [hβ]; split_ifs <;> positivity
  have hind : ∀ (P : Prop) [Decidable P] (c : ℝ), 0 ≤ c → 0 ≤ c * (if P then (1:ℝ) else 0) := by
    intro P _ c hc; split_ifs <;> simp [hc]
  have hpt : ∀ w : Fin n, ∑ b : Bool, wloc n m Q τ wX k w b v u cv (nw w) sv o ≤
      A * (if nw w then 1 else 0) + wX' * (if ¬ nw w then 1 else 0) +
        β * (if w ∈ ON then 1 else 0) := by
    intro w
    have h1 := hind (nw w) A hA0
    have h2 := hind (¬ nw w) wX' hwX'0
    have h3 := hind (w ∈ ON) β hβ0
    rw [𝓬               ]
    by_cases hvu : w = v ∨ w = u
    · rw [wloc_vu hk0 hkm hvu, wloc_vu hk0 hkm hvu]; linarith
    by_cases hnw : nw w
    · rw [wloc_new hk0 hkm hvu hnw, wloc_new hk0 hkm hvu hnw, if_pos rfl,
        if_neg 𝓐                 ]
      have hval : (if sv ∧ 0 < o then 1 / (4 * (n : ℝ)) else if 0 < o then 0 else 1 / (n : ℝ)) * τ +
          (if sv ∧ 0 < o then 1 / (4 * (n : ℝ)) else if 0 < o then 0 else 1 / (n : ℝ)) * 1 = A := by
        rw [hA]; ring
      rw [hval, if_pos hnw, if_neg (not_not.mpr hnw)]
      linarith
    · rw [wloc_old hk0 hkm hvu hnw, wloc_old hk0 hkm hvu hnw, if_pos rfl,
        if_neg 𝓐                 , zero_add, if_neg hnw, if_pos hnw]
      have hwu : w ≠ u := fun h => hvu (Or.inr h)
      by_cases hc0 : cv w = 0
      · rw [if_pos hc0, ← hwX']
        linarith
      · rw [if_neg hc0]
        have hwON : w ∈ ON := by
          rw [hON, mem_filter]; exact ⟨mem_univ _, hwu, 𝓫                  hc0⟩
        have ho0 : 0 < o := by rw [ho]; exact card_pos.mpr ⟨w, hwON⟩
        have hoR : (0:ℝ) < o := by exact_mod_cast ho0
        rw [if_pos hwON]
        have hle : (if sv then (if cv w = 1 then 1 / (4 * (o : ℝ)) else 1 / max Q (4 * (o : ℝ)))
            else (1 / (o : ℝ)) * (if cv w = 1 then 1 else 1 / Q)) ≤ β := by
          rw [hβ]
          by_cases hsv : sv
          · rw [if_pos hsv, if_pos hsv]
            split_ifs
            · exact le_refl _
            · exact one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
          · rw [if_neg hsv, if_neg hsv]
            split_ifs
            · rw [mul_one]
            · have hq : 1 / Q ≤ 1 := by rw [div_le_one hQ0]; exact hQ
              have h0 : 0 < 1 / (o : ℝ) := by positivity
              calc 1 / (o : ℝ) * (1 / Q) ≤ 1 / (o : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hq h0.le
                _ = 1 / (o : ℝ) := mul_one _
        linarith
  have hsum := sum_le_sum (fun w (_ : w ∈ (univ : Finset (Fin n))) => hpt w)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_boole, sum_boole,
    sum_boole] at hsum
  have hONf : (univ.filter (fun w => w ∈ ON)) = ON := by ext z; simp
  rw [hONf, ← ho] at hsum
  have hcn : ((univ.filter (fun w => nw w)).card : ℝ) ≤ n := by
    have := card_le_univ (univ.filter (fun w => nw w))
    simp only [𝓈               ] at this
    exact_mod_cast this
  have hck : ((univ.filter (fun w => ¬ nw w)).card : ℝ) ≤ k := by exact_mod_cast hvis
  obtain ⟨c1, hc1e⟩ : ∃ c1 : ℝ, c1 = ((univ.filter (fun w => nw w)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨c2, hc2e⟩ : ∃ c2 : ℝ, c2 = ((univ.filter (fun w => ¬ nw w)).card : ℝ) := ⟨_, rfl⟩
  rw [← hc1e, ← hc2e] at hsum
  rw [← hc1e] at hcn
  rw [← hc2e] at hck
  have hc1 : 0 ≤ c1 := by rw [hc1e]; exact 𝓂               _
  have hc2 : 0 ≤ c2 := by rw [hc2e]; exact 𝓂               _
  refine le_trans hsum ?_
  by_cases hd : sv ∧ 0 < o
  · have hA' : A = (1 + τ) / (4 * n) := by rw [hA, if_pos hd]; ring
    have hX' : wX' = wX := by rw [hwX', if_neg (fun h => h.1 hd.1)]
    have hoR : (0:ℝ) < o := by exact_mod_cast hd.2
    have hβ' : β * o = 1 / 4 := by rw [hβ, if_pos hd.1]; field_simp
    rw [hA', hX', hβ']
    have e1 : (1 + τ) / (4 * n) * c1 ≤ (1 + τ) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : wX * c2 ≤ k * wX := by nlinarith
    linarith
  · by_cases ho0 : 0 < o
    · have hsv : ¬ sv := fun h => hd ⟨h, ho0⟩
      have hA' : A = 0 := by rw [hA, if_neg hd, if_pos ho0]; ring
      have hX' : wX' = 0 := by rw [hwX', if_pos ⟨hsv, ho0⟩]
      have hoR : (0:ℝ) < o := by exact_mod_cast ho0
      have hβ' : β * o = 1 := by rw [hβ, if_neg hsv]; field_simp
      rw [hA', hX', hβ']
      linarith
    · have ho' : o = 0 := by omega
      have hA' : A = (1 + τ) / n := by rw [hA, if_neg hd, if_neg ho0]; ring
      have hX' : wX' = wX := by rw [hwX', if_neg (fun h => ho0 h.2)]
      rw [hA', hX', ho']
      have e1 : (1 + τ) / n * c1 ≤ 1 + τ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hnR]; nlinarith
      have e2 : wX * c2 ≤ k * wX := by nlinarith
      simp only [𝔔            , mul_zero, add_zero]
      linarith

end Weights

end OMA.P394467
namespace OMA.P394467
open Finset

section Accounting
variable {n : ℕ}

/-- the canonical bits of a walk: flag the first visit of every vertex of `VU` -/
def sig (x : ℕ → Fin n) (m L : ℕ) (t : ℕ) : Bool := decide (isNew x t (x t) ∧ x t ∈ VU x m L)

lemma inS_canon {x : ℕ → Fin n} {m L : ℕ} {k t0 : ℕ} (ht0 : t0 < k) :
    inS x (sig x m L) k (x t0) ↔ x t0 ∈ VU x m L := by
  constructor
  · rintro ⟨t, -, h1, h2⟩
    simp only [sig, decide_eq_true_eq] at h2
    exact h1 ▸ h2.2
  · intro hU
    have hex : ∃ j, j < k ∧ x j = x t0 := ⟨t0, ht0, rfl⟩
    have hspec := 𝓍             hex
    refine ⟨𝓋        hex, hspec.1, hspec.2, ?_⟩
    simp only [sig, decide_eq_true_eq]
    refine ⟨fun r hr hrv => 𝓲            hex hr ⟨by have := hspec.1; omega, hrv.trans hspec.2⟩, ?_⟩
    rw [hspec.2]; exact hU

/-- the factorised form of the weight of step `t + 1` along a valid walk -/
noncomputable def Fst (n m L : ℕ) (Q τ wX : ℝ) (x : ℕ → Fin n) (t : ℕ) : ℝ :=
  (if isNew x (t + 1) (x (t + 1)) then 1 / (n : ℝ) else 1) *
  (if sig x m L (t + 1) = true then τ else 1) *
  (if ¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (ed x t) = 0 then wX else 1) *
  (if 2 ≤ cnt x t (ed x t) then 1 / Q else 1) *
  (if t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card then
     (if isNew x (t + 1) (x (t + 1)) then 1 / 4 else if cnt x t (ed x t) = 0 then 1
      else if cnt x t (ed x t) = 1 then 1 / (4 * ((onS x (t + 1)).card : ℝ))
      else Q / max Q (4 * ((onS x (t + 1)).card : ℝ))) else 1)

lemma mem_onS_of {x : ℕ → Fin n} {t : ℕ} (hu : x (t + 1) ≠ x (t - 1))
    (hc : 0 < cnt x t (ed x t)) : x (t + 1) ∈ onS x (t + 1) := by
  unfold onS
  simp only [mem_filter, mem_univ, true_and, 𝓙                 ,
    show t + 1 - 2 = t - 1 by omega]
  exact ⟨hu, hc⟩

lemma step_eq {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) {Q τ wX : ℝ} (hQ : 0 < Q)
    {t : ℕ} (ht : t < L) :
    wraw n m Q τ wX (t + 1) x (sig x m L) = Fst n m L Q τ wX x t := by
  have hloop := hv.noloop t ht
  have hS := inS_canon (x := x) (m := m) (L := L) (show t < t + 1 by omega)
  have hnc : isNew x (t + 1) (x (t + 1)) → cnt x t (posn (x t) (x (t + 1))) = 0 := cnt_of_new x
  have hsig : sig x m L (t + 1) = true → isNew x (t + 1) (x (t + 1)) := by
    intro h; simp only [sig, decide_eq_true_eq] at h; exact h.1
  have hk0 : t + 1 ≠ 0 := by omega
  unfold wraw
  rw [show t + 1 - 1 = t by omega, show t + 1 - 2 = t - 1 by omega]
  unfold Fst ed
  by_cases htm : t = m
  · have hback : x (t + 1) = x (t - 1) := by rw [htm]; exact hv.back
    have hm1 := hv.hm
    have hnotnew : ¬ isNew x (t + 1) (x (t + 1)) := fun h => h (t - 1) (by omega) hback.symm
    have hsigf : sig x m L (t + 1) = false := by
      cases h : sig x m L (t + 1)
      · rfl
      · exact absurd (hsig h) hnotnew
    have hc1 : 0 < cnt x t (posn (x t) (x (t + 1))) := by
      refine cnt_pos x (show t - 1 < t by omega) ?_
      unfold ed; rw [𝒷                  (by omega), hback, posn_comm]
    have hX : ¬ (¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (posn (x t) (x (t + 1))) = 0) :=
      fun h => (Nat.pos_iff_ne_zero.mp hc1) h.2
    rw [wloc_back hk0 (by omega), if_pos ⟨hback, hsigf⟩, if_neg hnotnew, hsigf,
      if_neg 𝓐                 , if_neg hX, if_neg (show ¬ (t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card) from fun h => h.1 htm)]
    ring
  have hkm : t + 1 ≠ m + 1 := by omega
  have hu : x (t + 1) ≠ x (t - 1) := by
    rcases 𝒿                  t with h0 | h0
    · subst h0; intro h; apply hloop; rw [h]
    · have := hv.nb (t + 1) (by omega) (by omega) (by omega)
      rw [show t + 1 - 2 = t - 1 by omega] at this
      exact fun h => this h.symm
  have hvu : ¬ (x (t + 1) = x t ∨ x (t + 1) = x (t - 1)) := by
    rintro (h | h)
    · exact hloop h.symm
    · exact hu h
  have hforced : x t ∉ VU x m L → 0 < (onS x (t + 1)).card →
      x (t + 1) ∈ onS x (t + 1) ∧ (onS x (t + 1)).card = 1 := forced hv ht htm
  have hcnt_of_mem : x (t + 1) ∈ onS x (t + 1) → 0 < cnt x t (posn (x t) (x (t + 1))) := by
    intro h
    unfold onS at h
    simp only [mem_filter, 𝓙                 ] at h
    exact h.2.2
  by_cases hnw : isNew x (t + 1) (x (t + 1))
  · have hc0 := hnc hnw
    rw [wloc_new hk0 hkm hvu hnw, if_pos hnw, if_neg (show ¬ (¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (posn (x t) (x (t + 1))) = 0) from fun h => h.1 hnw),
      if_neg (show ¬ 2 ≤ cnt x t (posn (x t) (x (t + 1))) by omega), if_pos hnw]
    by_cases hd : x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card
    · rw [if_pos (show (inS x (sig x m L) (t + 1) (x t) ∧ 0 < (onS x (t + 1)).card) from ⟨hS.mpr hd.1, hd.2⟩), if_pos (show (t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card) from ⟨htm, hd.1, hd.2⟩)]; ring
    · rw [if_neg (show ¬ (inS x (sig x m L) (t + 1) (x t) ∧ 0 < (onS x (t + 1)).card) from fun h => hd ⟨hS.mp h.1, h.2⟩),
        if_neg (show ¬ (t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card) from fun h => hd ⟨h.2.1, h.2.2⟩)]
      by_cases ho : 0 < (onS x (t + 1)).card
      · have hU : x t ∉ VU x m L := fun h => hd ⟨h, ho⟩
        have := hcnt_of_mem (hforced hU ho).1
        omega
      · rw [if_neg ho]; ring
  · have hsigf : sig x m L (t + 1) = false := by
      cases h : sig x m L (t + 1)
      · rfl
      · exact absurd (hsig h) hnw
    rw [wloc_old hk0 hkm hvu hnw, hsigf, if_neg 𝓐                 , if_neg 𝓐                 ,
      if_neg hnw, if_neg hnw]
    by_cases hc0 : cnt x t (posn (x t) (x (t + 1))) = 0
    · have hnotforced : ¬ (¬ inS x (sig x m L) (t + 1) (x t) ∧ 0 < (onS x (t + 1)).card) := by
        rintro ⟨h1, h2⟩
        have := hcnt_of_mem (hforced (fun h => h1 (hS.mpr h)) h2).1
        omega
      rw [if_pos hc0, if_neg hnotforced, if_pos (show (¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (posn (x t) (x (t + 1))) = 0) from ⟨hnw, hc0⟩),
        if_neg (show ¬ 2 ≤ cnt x t (posn (x t) (x (t + 1))) by omega), if_pos hc0, ite_self]
      ring
    · have hcpos : 0 < cnt x t (posn (x t) (x (t + 1))) := 𝓫                  hc0
      have hmem : x (t + 1) ∈ onS x (t + 1) := mem_onS_of hu hcpos
      have ho : 0 < (onS x (t + 1)).card := card_pos.mpr ⟨_, hmem⟩
      rw [if_neg hc0, if_neg (show ¬ (¬ isNew x (t + 1) (x (t + 1)) ∧ cnt x t (posn (x t) (x (t + 1))) = 0) from fun h => hc0 h.2), if_neg hc0]
      by_cases hsv : inS x (sig x m L) (t + 1) (x t)
      · rw [if_pos hsv, if_pos (show (t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card) from ⟨htm, hS.mp hsv, ho⟩)]
        by_cases hc1 : cnt x t (posn (x t) (x (t + 1))) = 1
        · rw [if_pos hc1, if_pos hc1, if_neg (show ¬ 2 ≤ cnt x t (posn (x t) (x (t + 1))) by omega)]; ring
        · rw [if_neg hc1, if_neg hc1, if_pos (show 2 ≤ cnt x t (posn (x t) (x (t + 1))) by omega)]
          field_simp
      · rw [if_neg hsv, if_neg (show ¬ (t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card) from fun h => hsv (hS.mpr h.2.1))]
        have h1 := (hforced (fun h => hsv (hS.mpr h)) ho).2
        rw [h1]
        by_cases hc1 : cnt x t (posn (x t) (x (t + 1))) = 1
        · rw [if_pos hc1, if_neg (show ¬ 2 ≤ cnt x t (posn (x t) (x (t + 1))) by omega)]; simp
        · rw [if_neg hc1, if_pos (show 2 ≤ cnt x t (posn (x t) (x (t + 1))) by omega)]; simp

end Accounting

end OMA.P394467
namespace OMA.P394467
open Finset

section CountBound
variable {n : ℕ}

lemma prod_if_const (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (a : ℝ) :
    ∏ t ∈ s, (if P t then a else 1) = a ^ (s.filter P).card := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma ed_inj_first (x : ℕ → Fin n) {t1 t2 : ℕ} (h1 : cnt x t1 (ed x t1) = 0)
    (h2 : cnt x t2 (ed x t2) = 0) (h : ed x t1 = ed x t2) : t1 = t2 := by
  rcases lt_trichotomy t1 t2 with h12 | h12 | h12
  · exact absurd h2 (cnt_pos x h12 h).ne'
  · exact h12
  · exact absurd h1 (cnt_pos x h12 h.symm).ne'

lemma ed_inj_second (x : ℕ → Fin n) {t1 t2 : ℕ} (h1 : cnt x t1 (ed x t1) = 1)
    (h2 : cnt x t2 (ed x t2) = 1) (h : ed x t1 = ed x t2) : t1 = t2 := by
  rcases lt_trichotomy t1 t2 with h12 | h12 | h12
  · have := cnt_mono x (show t1 + 1 ≤ t2 by omega) (ed x t2)
    rw [cnt_succ, if_pos h, h2, ← h, h1] at this; omega
  · exact h12
  · have := cnt_mono x (show t2 + 1 ≤ t1 by omega) (ed x t1)
    rw [cnt_succ, if_pos h.symm, h1, h, h2] at this; omega

lemma wraw_zero (x : ℕ → Fin n) (m L : ℕ) (Q τ wX : ℝ) :
    wraw n m Q τ wX 0 x (sig x m L) = 1 / (n : ℝ) := by
  have h : sig x m L 0 = true := by
    simp only [sig, decide_eq_true_eq]
    refine ⟨fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
    exact mem_filter.mpr ⟨mem_verts x (𝓖           L), Or.inr (Or.inl rfl)⟩
  unfold wraw wloc
  rw [if_pos rfl, if_pos h]

/-- the number of flagged steps is at most `|VU| - 1 ≤ 2 gen + 1` -/
lemma card_sig {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) :
    ((range L).filter (fun t => sig x m L (t + 1) = true)).card ≤ 2 * gen x L + 1 := by
  have hb := (VU_bounds hv).1
  have h0 : x 0 ∈ VU x m L := mem_filter.mpr ⟨mem_verts x (𝓖           L), Or.inr (Or.inl rfl)⟩
  have : ((range L).filter (fun t => sig x m L (t + 1) = true)).card ≤ ((VU x m L).erase (x 0)).card := by
    refine card_le_card_of_injOn (fun t => x (t + 1)) (by
      intro t ht
      obtain ⟨-, hs⟩ := mem_filter.mp ht
      simp only [sig, decide_eq_true_eq] at hs
      exact mem_erase.mpr ⟨fun h => hs.1 0 (by omega) h.symm, hs.2⟩) ?_
    intro t1 h1 t2 h2 h
    obtain ⟨-, hs1⟩ := mem_filter.mp h1
    obtain ⟨-, hs2⟩ := mem_filter.mp h2
    simp only [sig, decide_eq_true_eq] at hs1 hs2
    rcases lt_trichotomy t1 t2 with h12 | h12 | h12
    · exact absurd h (hs2.1 (t1 + 1) (by omega))
    · exact h12
    · exact absurd h.symm (hs1.1 (t2 + 1) (by omega))
  rw [card_erase_of_mem h0] at this
  omega

/-- lower bound for the total step weight along a valid walk -/
theorem walk_prod_lower {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) {Q τ wX : ℝ}
    (hQ : 1 ≤ Q) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hwX : 0 ≤ wX) (hn : 0 < n) :
    (1 / (n : ℝ)) ^ (verts x L).card * τ ^ (2 * gen x L + 1) * wX ^ gen x L *
      (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card *
      ((1 / 4) ^ (6 * gen x L + 2) * (1 / (4 * (6 * gen x L + 2 : ℝ))) ^ (6 * gen x L + 2) *
        (Q / max Q (4 * (6 * gen x L + 2 : ℝ))) ^ L)
    ≤ ∏ k ∈ range (L + 1), wraw n m Q τ wX k x (sig x m L) := by
  have hQ0 : (0:ℝ) < Q := by linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set g := gen x L with hg
  set D : ℝ := 6 * g + 2 with hD
  have hD1 : (1:ℝ) ≤ D := by rw [hD]; have : (0:ℝ) ≤ g := 𝓂               _; linarith
  rw [prod_range_succ', wraw_zero,
    prod_congr rfl (fun t ht => step_eq hv hQ0 (mem_range.mp ht))]
  unfold Fst
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  rw [prod_if_const, prod_if_const, prod_if_const, prod_if_const, card_new, card_X hv]
  -- the decision factor
  set dec : ℕ → Prop := fun t => t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card with hdec
  have hoD : ∀ t ∈ range L, dec t → ((onS x (t + 1)).card : ℝ) ≤ D := by
    intro t ht hdt
    have h1 := onS_card_le x (L := L) (show t ≤ L by have := mem_range.mp ht; omega)
    have h2 := single_le_sum (f := deg x L) (fun v _ => 𝓖           _) hdt.2.1
    have h3 := (VU_bounds hv).2
    rw [hD]; exact_mod_cast (le_trans h1 (le_trans h2 h3))
  have hge : ∀ t ∈ range L,
      (if dec t ∧ isNew x (t + 1) (x (t + 1)) then (1/4 : ℝ) else 1) *
      (if dec t ∧ cnt x t (ed x t) = 1 then 1 / (4 * D) else 1) *
      (if dec t ∧ 2 ≤ cnt x t (ed x t) then Q / max Q (4 * D) else 1) ≤
      (if t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card then
        (if isNew x (t + 1) (x (t + 1)) then 1 / 4 else if cnt x t (ed x t) = 0 then 1
         else if cnt x t (ed x t) = 1 then 1 / (4 * ((onS x (t + 1)).card : ℝ))
         else Q / max Q (4 * ((onS x (t + 1)).card : ℝ))) else 1) := by
    intro t ht
    by_cases hd : dec t
    · have hd' : t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card := hd
      rw [if_pos hd']
      have ho := hoD t ht hd
      have hop : (0:ℝ) < (onS x (t + 1)).card := by exact_mod_cast hd'.2.2
      by_cases hnw : isNew x (t + 1) (x (t + 1))
      · have hc0 := cnt_of_new x hnw
        rw [if_pos (show (dec t ∧ isNew x (t + 1) (x (t + 1))) from ⟨hd, hnw⟩),
          if_neg (show ¬ (dec t ∧ cnt x t (ed x t) = 1) from fun h => by have := h.2; omega),
          if_neg (show ¬ (dec t ∧ 2 ≤ cnt x t (ed x t)) from fun h => by have := h.2; omega), if_pos hnw]
        norm_num
      · rw [if_neg (show ¬ (dec t ∧ isNew x (t + 1) (x (t + 1))) from fun h => hnw h.2),
          if_neg hnw, one_mul]
        by_cases hc0 : cnt x t (ed x t) = 0
        · rw [if_neg (show ¬ (dec t ∧ cnt x t (ed x t) = 1) from fun h => by have := h.2; omega),
            if_neg (show ¬ (dec t ∧ 2 ≤ cnt x t (ed x t)) from fun h => by have := h.2; omega), if_pos hc0, mul_one]
        · rw [if_neg hc0]
          by_cases hc1 : cnt x t (ed x t) = 1
          · rw [if_pos (show (dec t ∧ cnt x t (ed x t) = 1) from ⟨hd, hc1⟩),
              if_neg (show ¬ (dec t ∧ 2 ≤ cnt x t (ed x t)) from fun h => by have := h.2; omega),
              if_pos hc1, mul_one]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          · rw [if_neg (show ¬ (dec t ∧ cnt x t (ed x t) = 1) from fun h => hc1 h.2),
              if_pos (show dec t ∧ 2 ≤ cnt x t (ed x t) from ⟨hd, by omega⟩), if_neg hc1, one_mul]
            exact div_le_div_of_nonneg_left hQ0.le (lt_of_lt_of_le hQ0 (le_max_left _ _))
              (max_le_max (le_refl _) (by linarith))
    · have hd' : ¬ (t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card) := hd
      rw [if_neg hd', if_neg (show ¬ (dec t ∧ isNew x (t + 1) (x (t + 1))) from fun h => hd h.1),
        if_neg (show ¬ (dec t ∧ cnt x t (ed x t) = 1) from fun h => hd h.1), if_neg (show ¬ (dec t ∧ 2 ≤ cnt x t (ed x t)) from fun h => hd h.1)]
      norm_num
  have hY : (1 / 4 : ℝ) ^ (6 * g + 2) * (1 / (4 * D)) ^ (6 * g + 2) * (Q / max Q (4 * D)) ^ L ≤
      ∏ t ∈ range L, (if t ≠ m ∧ x t ∈ VU x m L ∧ 0 < (onS x (t + 1)).card then
        (if isNew x (t + 1) (x (t + 1)) then 1 / 4 else if cnt x t (ed x t) = 0 then 1
         else if cnt x t (ed x t) = 1 then 1 / (4 * ((onS x (t + 1)).card : ℝ))
         else Q / max Q (4 * ((onS x (t + 1)).card : ℝ))) else 1) := by
    refine le_trans ?_ (prod_le_prod (fun t _ => by positivity) hge)
    rw [prod_mul_distrib, prod_mul_distrib, prod_if_const, prod_if_const, prod_if_const]
    have hq1 : Q / max Q (4 * D) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le hQ0 (le_max_left _ _))]; exact le_max_left _ _
    have hq0 : 0 ≤ Q / max Q (4 * D) := by positivity
    have hd1 : 1 / (4 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hU := (VU_bounds hv).2
    have hc1 : ((range L).filter (fun t => dec t ∧ isNew x (t + 1) (x (t + 1)))).card ≤ 6 * g + 2 := by
      refine le_trans (card_le_sumdeg _ (fun t ht => ?_) (fun t1 h1 t2 h2 h => ?_)) hU
      · obtain ⟨ht, hd, -⟩ := mem_filter.mp ht; exact ⟨mem_range.mp ht, hd.2.1⟩
      · exact ed_inj_first x (cnt_of_new x (mem_filter.mp h1).2.2)
          (cnt_of_new x (mem_filter.mp h2).2.2) h
    have hc2 : ((range L).filter (fun t => dec t ∧ cnt x t (ed x t) = 1)).card ≤ 6 * g + 2 := by
      refine le_trans (card_le_sumdeg _ (fun t ht => ?_) (fun t1 h1 t2 h2 h => ?_)) hU
      · obtain ⟨ht, hd, -⟩ := mem_filter.mp ht; exact ⟨mem_range.mp ht, hd.2.1⟩
      · exact ed_inj_second x (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2 h
    have hc3 : ((range L).filter (fun t => dec t ∧ 2 ≤ cnt x t (ed x t))).card ≤ L := by
      have := card_filter_le (range L) (fun t => dec t ∧ 2 ≤ cnt x t (ed x t))
      rwa [card_range] at this
    have e1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num) hc1
    have e2 := pow_le_pow_of_le_one (by positivity : (0:ℝ) ≤ 1 / (4 * D)) hd1 hc2
    have e3 := pow_le_pow_of_le_one hq0 hq1 hc3
    have p1 : (0:ℝ) ≤ (1 / 4) ^ (6 * g + 2) := by positivity
    have p2 : (0:ℝ) ≤ (1 / (4 * D)) ^ (6 * g + 2) := by positivity
    have p3 : (0:ℝ) ≤ (Q / max Q (4 * D)) ^ L := by positivity
    exact mul_le_mul (mul_le_mul e1 e2 p2 (by positivity)) e3 p3 (by positivity)
  have hsig := pow_le_pow_of_le_one hτ0 hτ1 (card_sig hv)
  have hs1 : 1 ≤ (verts x L).card := card_pos.mpr ⟨x 0, mem_verts x (𝓖           _)⟩
  have hsplit : (1 / (n : ℝ)) ^ (verts x L).card =
      (1 / (n : ℝ)) ^ ((verts x L).card - 1) * (1 / (n : ℝ)) := by
    rw [← pow_succ, 𝒷                  hs1]
  rw [hsplit]
  have q1 : (0:ℝ) ≤ (1 / (n : ℝ)) ^ ((verts x L).card - 1) := by positivity
  have q2 : (0:ℝ) ≤ τ ^ (2 * g + 1) := by positivity
  have q3 : (0:ℝ) ≤ wX ^ g := by positivity
  have q4 : (0:ℝ) ≤ (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card := by
    positivity
  have q5 : (0:ℝ) ≤ (1 / 4 : ℝ) ^ (6 * g + 2) * (1 / (4 * D)) ^ (6 * g + 2) *
      (Q / max Q (4 * D)) ^ L := by positivity
  have hn1 : (0:ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hPe := le_trans q5 hY
  calc (1 / (n : ℝ)) ^ ((verts x L).card - 1) * (1 / (n : ℝ)) * τ ^ (2 * g + 1) * wX ^ g *
        (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card *
        ((1 / 4 : ℝ) ^ (6 * g + 2) * (1 / (4 * D)) ^ (6 * g + 2) * (Q / max Q (4 * D)) ^ L)
      = ((((1 / (n : ℝ)) ^ ((verts x L).card - 1) * τ ^ (2 * g + 1)) * wX ^ g) *
        (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card *
        ((1 / 4 : ℝ) ^ (6 * g + 2) * (1 / (4 * D)) ^ (6 * g + 2) * (Q / max Q (4 * D)) ^ L)) *
        (1 / (n : ℝ)) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hn1
        apply mul_le_mul _ hY q5 (by positivity)
        apply mul_le_mul_of_nonneg_right _ q4
        apply mul_le_mul_of_nonneg_right _ q3
        exact mul_le_mul_of_nonneg_left hsig q1

end CountBound

end OMA.P394467
namespace OMA.P394467
open Finset

section CountG0
variable {n : ℕ}

lemma pE_le {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) (hn : 0 < n) {p D' Q : ℝ} (hp : 0 ≤ p)
    (hpD : (n : ℝ) * p ≤ D') (hQ : 0 < Q) (hQD : Q ^ 2 = D') :
    p ^ (edges x L).card * (n : ℝ) ^ gen x L ≤
      (n : ℝ) * D' ^ m * ((1 / (n : ℝ)) ^ (verts x L).card *
        (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hnR.ne'
  have hQ0 : Q ≠ 0 := hQ.ne'
  have h3 := card_three hv
  have hle := verts_le_edges x L
  have hs1 : 1 ≤ (verts x L).card := card_pos.mpr ⟨x 0, mem_verts x (𝓖           _)⟩
  obtain ⟨s', hs'⟩ : ∃ s', (verts x L).card = s' + 1 := ⟨_, (𝒷                  hs1).symm⟩
  have hgen : gen x L = (edges x L).card + 1 - (verts x L).card := rfl
  have hLm := hv.hL
  obtain ⟨a, ha'⟩ : ∃ a, a = (edges x L).card := ⟨_, rfl⟩
  obtain ⟨n3, hn3⟩ : ∃ n3, n3 = ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card :=
    ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = gen x L := ⟨_, rfl⟩
  rw [← ha', ← hn3, ← hg']
  rw [← ha', ← hn3] at h3
  rw [← ha'] at hle hgen
  have ha : a = s' + g := by omega
  have hm : 2 * m = n3 + 2 * (s' + g) := by omega
  have hpn : p ≤ D' / n := by rw [le_div_iff₀ hnR]; linarith
  have e2 : D' ^ m = D' ^ a * Q ^ n3 := by
    rw [← hQD, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  calc p ^ a * (n:ℝ) ^ g ≤ (D' / n) ^ a * (n:ℝ) ^ g :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hpn a) (by positivity)
    _ = (n:ℝ) * D' ^ m * ((1 / (n:ℝ)) ^ (verts x L).card * (1 / Q) ^ n3) := by
        rw [div_pow, e2, hs', ha, pow_add (n:ℝ) s' g, one_div_pow, one_div_pow, pow_succ]
        first | (field_simp; ring) | field_simp

lemma Wt2_update (m : ℕ) (Q τ wX : ℝ) {k : ℕ} (hk : k ≠ 0) (f : ℕ → Fin n × Bool)
    (a : Fin n × Bool) :
    Wt2 n m Q τ wX k (𝒹               f k a) =
      wloc n m Q τ wX k a.1 a.2 (f (k - 1)).1 (f (k - 2)).1
        (fun z => cnt (fun t => (f t).1) (k - 1) (posn (f (k - 1)).1 z))
        (isNew (fun t => (f t).1) k a.1)
        (inS (fun t => (f t).1) (fun t => (f t).2) k (f (k - 1)).1)
        (onS (fun t => (f t).1) k).card := by
  have hx : ∀ t < k, 𝒹               f k a t = f t := fun t ht =>
    𝓳                     (by omega) _ _
  unfold Wt2 wraw
  rw [cnt_congr (x := fun t => (𝒹               f k a t).1) (x' := fun t => (f t).1)
      (fun t ht => by simp only [hx t (by omega)]),
    isNew_congr (x := fun t => (𝒹               f k a t).1) (x' := fun t => (f t).1)
      (fun t ht => by simp only [hx t ht]),
    inS_congr (x := fun t => (𝒹               f k a t).1) (x' := fun t => (f t).1)
      (σ := fun t => (𝒹               f k a t).2) (σ' := fun t => (f t).2)
      (fun t ht => by simp only [hx t ht]) (fun t ht => by simp only [hx t ht]),
    onS_congr (x := fun t => (𝒹               f k a t).1) (x' := fun t => (f t).1)
      (fun t ht => by simp only [hx t (by omega)])]
  simp only [𝓜                   , hx (k - 1) (by omega), hx (k - 2) (by omega)]

lemma Wt2_update_zero (m : ℕ) (Q τ wX : ℝ) (f : ℕ → Fin n × Bool) (a : Fin n × Bool) :
    Wt2 n m Q τ wX 0 (𝒹               f 0 a) = if a.2 = true then 1 / (n : ℝ) else 0 := by
  unfold Wt2 wraw wloc
  rw [if_pos rfl]
  simp only [𝓜                   ]

/-- one-step bound for the transfer -/
lemma step_bound (hn : 0 < n) (m : ℕ) {Q τ wX : ℝ} (hQ : 1 ≤ Q) (hτ : 0 ≤ τ) (hwX : 0 ≤ wX)
    (L k : ℕ) (hk : k < L + 1) (f : ℕ → Fin n × Bool) :
    ∑ a : Fin n × Bool, Wt2 n m Q τ wX k (𝒹               f k a) ≤ 1 + τ + L * wX := by
  have hLw : (k:ℝ) * wX ≤ L * wX := by
    apply mul_le_mul_of_nonneg_right _ hwX; exact_mod_cast (show k ≤ L by omega)
  rcases 𝒿                  k with hk0 | hk0
  · subst hk0
    simp only [Wt2_update_zero]
    rw [𝓇                    ]
    simp only [𝓬               , if_true, 𝕚                 , if_false,
      add_zero, sum_const, card_univ, 𝓈               , nsmul_eq_mul]
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    rw [mul_one_div_cancel hnR.ne']
    have : 0 ≤ (L:ℝ) * wX := by positivity
    linarith
  · have hk0' : k ≠ 0 := by omega
    simp only [Wt2_update m Q τ wX hk0']
    have hvis : (univ.filter (fun w => ¬ isNew (fun t => (f t).1) k w)).card ≤ k := by
      calc (univ.filter (fun w => ¬ isNew (fun t => (f t).1) k w)).card
          ≤ ((range k).image (fun t => (f t).1)).card := by
            apply card_le_card
            intro w hw
            simp only [mem_filter, mem_univ, true_and, isNew, not_forall, not_not] at hw
            obtain ⟨t, ht, htw⟩ := hw
            exact mem_image.mpr ⟨t, mem_range.mpr ht, htw⟩
        _ ≤ (range k).card := card_image_le
        _ = k := card_range k
    have := wloc_sum hn m hQ hτ hwX hk0' (f (k - 1)).1 (f (k - 2)).1
      (fun z => cnt (fun t => (f t).1) (k - 1) (posn (f (k - 1)).1 z))
      (isNew (fun t => (f t).1) k) (inS (fun t => (f t).1) (fun t => (f t).2) k (f (k - 1)).1) hvis
    unfold onS
    exact le_trans this (by linarith)

open Classical in
/-- weight bound for the walks of one genus value -/
theorem count_g0 (hn : 0 < n) {m L : ℕ} (g0 : ℕ) {p D' Q τ wX : ℝ} (hp : 0 ≤ p)
    (hpD : (n : ℝ) * p ≤ D') (hQ : 1 ≤ Q) (hQD : Q ^ 2 = D') (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hwX : 0 ≤ wX) :
    (∑ ξ : Fin (L + 1) → Fin n, (if Valid (extD ⟨0, hn⟩ ξ) m L ∧ gen (extD ⟨0, hn⟩ ξ) L = g0
        then p ^ (edges (extD ⟨0, hn⟩ ξ) L).card else 0)) *
      (τ ^ (2 * g0 + 1) * wX ^ g0 * (n : ℝ) ^ g0 *
        ((1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * g0 + 2 : ℝ))) ^ (6 * g0 + 2) *
          (Q / max Q (4 * (6 * g0 + 2 : ℝ))) ^ L))
    ≤ (n : ℝ) * D' ^ m * (1 + τ + L * wX) ^ (L + 1) := by
  have hQ0 : (0:ℝ) < Q := by linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hD'0 : 0 ≤ D' := by rw [← hQD]; positivity
  set d0 : Fin n := ⟨0, hn⟩
  set Y : ℝ := (1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * g0 + 2 : ℝ))) ^ (6 * g0 + 2) *
      (Q / max Q (4 * (6 * g0 + 2 : ℝ))) ^ L with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  set η : (Fin (L + 1) → Fin n) → (Fin (L + 1) → Fin n × Bool) :=
    fun ξ i => (ξ i, sig (extD d0 ξ) m L i) with hη
  set F : (Fin (L + 1) → Fin n × Bool) → ℝ :=
    fun ζ => ∏ k ∈ range (L + 1), Wt2 n m Q τ wX k (extD (d0, false) ζ) with hF
  have hF0 : ∀ ζ, 0 ≤ F ζ := fun ζ => prod_nonneg (fun k _ => Wt2_nonneg m hQ0 hτ0 hwX k _)
  -- per walk
  have hper : ∀ ξ : Fin (L + 1) → Fin n,
      (if Valid (extD d0 ξ) m L ∧ gen (extD d0 ξ) L = g0
        then p ^ (edges (extD d0 ξ) L).card else 0) *
      (τ ^ (2 * g0 + 1) * wX ^ g0 * (n : ℝ) ^ g0 * Y) ≤ (n : ℝ) * D' ^ m * F (η ξ) := by
    intro ξ
    by_cases hvg : Valid (extD d0 ξ) m L ∧ gen (extD d0 ξ) L = g0
    · rw [if_pos hvg]
      obtain ⟨hv, hg⟩ := hvg
      set x := extD d0 ξ with hx
      have hlow := walk_prod_lower hv hQ hτ0 hτ1 hwX hn (m := m)
      have hpe := pE_le hv hn hp hpD hQ0 hQD
      rw [hg] at hlow hpe
      have hFeq : F (η ξ) = ∏ k ∈ range (L + 1), wraw n m Q τ wX k x (sig x m L) := by
        rw [hF]
        refine prod_congr rfl (fun k hk => ?_)
        have hkL := mem_range.mp hk
        unfold Wt2
        refine wraw_congr m Q τ wX (fun t ht => ?_) (fun t ht => ?_)
        · simp only [hη, extD_lt _ _ (show t < L + 1 by omega), hx]
        · simp only [hη, extD_lt _ _ (show t < L + 1 by omega), hx]
      rw [hFeq]
      have hW0 : 0 ≤ τ ^ (2 * g0 + 1) * wX ^ g0 * Y := by positivity
      calc p ^ (edges x L).card * (τ ^ (2 * g0 + 1) * wX ^ g0 * (n : ℝ) ^ g0 * Y)
          = (p ^ (edges x L).card * (n : ℝ) ^ g0) * (τ ^ (2 * g0 + 1) * wX ^ g0 * Y) := by ring
        _ ≤ ((n : ℝ) * D' ^ m * ((1 / (n : ℝ)) ^ (verts x L).card *
              (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card)) *
              (τ ^ (2 * g0 + 1) * wX ^ g0 * Y) := mul_le_mul_of_nonneg_right hpe hW0
        _ = (n : ℝ) * D' ^ m * ((1 / (n : ℝ)) ^ (verts x L).card * τ ^ (2 * g0 + 1) * wX ^ g0 *
              (1 / Q) ^ ((range L).filter (fun t => 2 ≤ cnt x t (ed x t))).card * Y) := by ring
        _ ≤ (n : ℝ) * D' ^ m * ∏ k ∈ range (L + 1), wraw n m Q τ wX k x (sig x m L) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    · rw [if_neg hvg, zero_mul]
      exact mul_nonneg (by positivity) (hF0 _)
  have hinj : 𝔉         η (univ : Finset (Fin (L + 1) → Fin n)) := by
    intro ξ1 _ ξ2 _ h
    funext i
    have := congrFun h i
    simp only [hη, Prod.mk.injEq] at this
    exact this.1
  have hc0 : (0:ℝ) ≤ 1 + τ + L * wX := by positivity
  have htr := transfer (d0, false) (Wt2 n m Q τ wX) (Wt2_loc m Q τ wX) (Wt2_nonneg m hQ0 hτ0 hwX)
    (1 + τ + L * wX) hc0 (L + 1) (fun k hk f => step_bound hn m hQ hτ0 hwX L k hk f)
  rw [sum_mul]
  calc ∑ ξ : Fin (L + 1) → Fin n, (if Valid (extD d0 ξ) m L ∧ gen (extD d0 ξ) L = g0
        then p ^ (edges (extD d0 ξ) L).card else 0) *
        (τ ^ (2 * g0 + 1) * wX ^ g0 * (n : ℝ) ^ g0 * Y)
      ≤ ∑ ξ : Fin (L + 1) → Fin n, (n : ℝ) * D' ^ m * F (η ξ) := sum_le_sum (fun ξ _ => hper ξ)
    _ = (n : ℝ) * D' ^ m * ∑ ζ ∈ univ.image η, F ζ := by
        rw [← mul_sum, sum_image hinj]
    _ ≤ (n : ℝ) * D' ^ m * ∑ ζ : Fin (L + 1) → Fin n × Bool, F ζ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ζ _ _ => hF0 ζ)
    _ ≤ (n : ℝ) * D' ^ m * (1 + τ + L * wX) ^ (L + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact htr

end CountG0

end OMA.P394467
namespace OMA.P394467
open Finset

section CountTotal
variable {n : ℕ}

lemma gen_le {x : ℕ → Fin n} {m L : ℕ} (hv : Valid x m L) : gen x L ≤ L := by
  have h1 : (edges x L).card ≤ L := by
    unfold edges; exact le_trans card_image_le (by simp)
  have hs1 : 1 ≤ (verts x L).card := card_pos.mpr ⟨x 0, mem_verts x (𝓖           _)⟩
  have := hv.hm
  unfold gen; omega

lemma c_pow_le (L g0 : ℕ) :
    (1 + 1 / ((L:ℝ) + 1) + L * (g0 / ((L:ℝ) + 1) ^ 2)) ^ (L + 1) ≤ 𝒜        1 * 𝒜        1 ^ g0 := by
  have hL : (0:ℝ) < L + 1 := by positivity
  have hg : (0:ℝ) ≤ g0 := 𝓂               _
  have hy : 1 + 1 / ((L:ℝ) + 1) + L * (g0 / ((L:ℝ) + 1) ^ 2) ≤ 1 + (1 + g0) / ((L:ℝ) + 1) := by
    have h1 : (L:ℝ) * (g0 / ((L:ℝ) + 1) ^ 2) ≤ g0 / ((L:ℝ) + 1) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hL]
      nlinarith
    have h2 : (1 + (g0:ℝ)) / ((L:ℝ) + 1) = 1 / ((L:ℝ) + 1) + g0 / ((L:ℝ) + 1) := by ring
    rw [h2]; linarith
  calc _ ≤ (1 + (1 + g0) / ((L:ℝ) + 1)) ^ (L + 1) := pow_le_pow_left₀ (by positivity) hy _
    _ ≤ (𝒜        ((1 + g0) / ((L:ℝ) + 1))) ^ (L + 1) := by
        apply pow_le_pow_left₀ (by positivity)
        have := 𝒽                   ((1 + g0) / ((L:ℝ) + 1)); linarith
    _ = 𝒜        1 * 𝒜        1 ^ g0 := by
        rw [← 𝓆               , ← 𝓆               , ← 𝒻           ]
        congr 1; push_cast; field_simp

lemma weight_g0_bound {L g0 : ℕ} (hg1 : 1 ≤ g0) (hgL : g0 ≤ L) {Q nR : ℝ} (hQ8 : 8 ≤ Q)
    (hn1 : 1 ≤ nR)
    (hA1 : 2 * 𝒜        1 * 2 ^ 42 * ((L:ℝ) + 1) ^ 4 * Q ^ 5 ≤ nR)
    (hA2 : 2 * 𝒜        1 * 2 ^ 42 * ((L:ℝ) + 1) ^ 9 ≤ nR * 𝒜        (-(𝒪        nR) / 20))
    (hA3 : 640 * (L:ℝ) ≤ Q * 𝒪        nR) :
    𝒜        1 * 𝒜        1 ^ g0 ≤ 16384 * 𝒜        1 * ((L:ℝ) + 1) ^ 3 * (1 / 2) ^ g0 *
      ((1 / ((L:ℝ) + 1)) ^ (2 * g0 + 1) * (g0 / ((L:ℝ) + 1) ^ 2) ^ g0 * nR ^ g0 *
        ((1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * g0 + 2 : ℝ))) ^ (6 * g0 + 2) *
          (Q / max Q (4 * (6 * g0 + 2 : ℝ))) ^ L)) := by
  have hG : (1:ℝ) ≤ g0 := by exact_mod_cast hg1
  have hGL : (g0:ℝ) ≤ L := by exact_mod_cast hgL
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (L:ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = (g0:ℝ) := ⟨_, rfl⟩
  rw [← hΛ, ← hGd]
  rw [← hΛ] at hA1 hA2
  rw [← hGd] at hG hGL
  have hGΛ : G ≤ Λ := by rw [hΛ]; linarith
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hG0 : 0 < G := by linarith
  have hQ0 : 0 < Q := by linarith
  have hn0 : 0 < nR := by linarith
  have he0 : 0 < 𝒜        1 := 𝒰            1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max Q (32 * G) / Q := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM, le_div_iff₀ hQ0, one_mul]; exact le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hY : (1 / 4 : ℝ) ^ (6 * g0 + 2) * (1 / (32 * G)) ^ (6 * g0 + 2) * (1 / M) ^ L ≤
      (1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * G + 2))) ^ (6 * g0 + 2) *
        (Q / max Q (4 * (6 * G + 2))) ^ L := by
    have h1 : 1 / (32 * G) ≤ 1 / (4 * (6 * G + 2)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / M ≤ Q / max Q (4 * (6 * G + 2)) := by
      rw [hM, one_div_div]
      exact div_le_div_of_nonneg_left hQ0.le (lt_of_lt_of_le hQ0 (le_max_left _ _))
        (max_le_max le_rfl (by linarith))
    gcongr
  -- the key estimate
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 𝒜        1 * 2 ^ 42 * Λ ^ 4 * G ^ 5 / nR := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hkey : B ^ g0 * M ^ L ≤ 1 := by
    by_cases hcase : 32 * G ≤ Q
    · have hMe : M = 1 := by rw [hM, max_eq_left hcase, div_self hQ0.ne']
      rw [hMe, one_pow, mul_one]
      apply pow_le_one₀ hB0
      rw [hB, div_le_one hn0]
      have hG5 : G ^ 5 ≤ Q ^ 5 := pow_le_pow_left₀ hG0.le (by linarith) 5
      calc 2 * 𝒜        1 * 2 ^ 42 * Λ ^ 4 * G ^ 5 ≤ 2 * 𝒜        1 * 2 ^ 42 * Λ ^ 4 * Q ^ 5 := by
            gcongr
        _ ≤ nR := hA1
    · push Not at hcase
      have hMe : M = 32 * G / Q := by rw [hM, max_eq_right hcase.le]
      have hBle : B ≤ 𝒜        (-(𝒪        nR) / 20) := by
        rw [hB, div_le_iff₀ hn0]
        have hG5 : G ^ 5 ≤ Λ ^ 5 := pow_le_pow_left₀ hG0.le hGΛ 5
        calc 2 * 𝒜        1 * 2 ^ 42 * Λ ^ 4 * G ^ 5 ≤ 2 * 𝒜        1 * 2 ^ 42 * Λ ^ 4 * Λ ^ 5 := by
              gcongr
          _ = 2 * 𝒜        1 * 2 ^ 42 * Λ ^ 9 := by ring
          _ ≤ nR * 𝒜        (-(𝒪        nR) / 20) := hA2
          _ = 𝒜        (-(𝒪        nR) / 20) * nR := by ring
      have hMle : M ^ L ≤ 𝒜        (G * 𝒪        nR / 20) := by
        have h1 : M ≤ 𝒜        M := by have := 𝒽                   M; linarith
        calc M ^ L ≤ 𝒜        M ^ L := pow_le_pow_left₀ hM0.le h1 L
          _ = 𝒜        (L * M) := by rw [← 𝓆               ]
          _ ≤ 𝒜        (G * 𝒪        nR / 20) := by
              apply 𝒾.mpr              
              rw [hMe]
              rw [mul_div_assoc', div_le_div_iff₀ hQ0 (by norm_num)]
              have hlog : 0 ≤ 𝒪        nR := 𝕓               hn1
              nlinarith
      have hBg : B ^ g0 ≤ 𝒜        (-(G * 𝒪        nR) / 20) := by
        calc B ^ g0 ≤ 𝒜        (-(𝒪        nR) / 20) ^ g0 := pow_le_pow_left₀ hB0 hBle g0
          _ = 𝒜        (-(G * 𝒪        nR) / 20) := by
              rw [← 𝓆               , hGd]; congr 1; ring
      calc B ^ g0 * M ^ L ≤ 𝒜        (-(G * 𝒪        nR) / 20) * 𝒜        (G * 𝒪        nR / 20) :=
            mul_le_mul hBg hMle (by positivity) (by positivity)
        _ = 1 := by rw [← 𝒻           ]; ring_nf; exact 𝔒            
  -- assemble
  set X : ℝ := 16384 * Λ ^ 3 * (1 / 2) ^ g0 * ((1 / Λ) ^ (2 * g0 + 1) * (G / Λ ^ 2) ^ g0 * nR ^ g0 *
      ((1 / 4) ^ (6 * g0 + 2) * (1 / (32 * G)) ^ (6 * g0 + 2) * (1 / M) ^ L)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hiden : X * (B ^ g0 * M ^ L) = (Λ / G) ^ 2 * 𝒜        1 ^ g0 := by
    have h1 := hΛ0.ne'
    have h2 := hG0.ne'
    have h3 := hM0.ne'
    have h4 := hn0.ne'
    have e1 : (1 / Λ) ^ (2 * g0 + 1) = (1 / Λ) * ((1 / Λ) ^ 2) ^ g0 := by
      rw [pow_succ, pow_mul]; ring
    have e2 : (1 / 4 : ℝ) ^ (6 * g0 + 2) = (1 / 16) * ((1 / 4) ^ 6) ^ g0 := by
      rw [pow_add, pow_mul]; ring
    have e3 : (1 / (32 * G)) ^ (6 * g0 + 2) = (1 / (32 * G)) ^ 2 * ((1 / (32 * G)) ^ 6) ^ g0 := by
      rw [pow_add, pow_mul]; ring
    have e4 : ((1 / 2) * ((1 / Λ) ^ 2) * (G / Λ ^ 2) * nR * ((1 / 4) ^ 6) * ((1 / (32 * G)) ^ 6)) * B
        = 𝒜        1 := by
      rw [hB]; field_simp; ring
    have e5 : (1 / M) ^ L * M ^ L = 1 := by rw [← mul_pow, one_div_mul_cancel h3, one_pow]
    calc X * (B ^ g0 * M ^ L)
        = (16384 * Λ ^ 3 * (1 / Λ) * (1 / 16) * (1 / (32 * G)) ^ 2) *
          (((1 / 2) * ((1 / Λ) ^ 2) * (G / Λ ^ 2) * nR * ((1 / 4) ^ 6) * ((1 / (32 * G)) ^ 6)) * B) ^ g0 *
          ((1 / M) ^ L * M ^ L) := by rw [hX, e1, e2, e3]; simp only [mul_pow]; ring
      _ = (Λ / G) ^ 2 * 𝒜        1 ^ g0 := by rw [e4, e5]; field_simp; ring
  have hΛG : 1 ≤ (Λ / G) ^ 2 := by
    apply one_le_pow₀; rw [le_div_iff₀ hG0, one_mul]; exact hGΛ
  have hmain : 𝒜        1 ^ g0 ≤ X := by
    calc 𝒜        1 ^ g0 ≤ (Λ / G) ^ 2 * 𝒜        1 ^ g0 := by
          have : 0 ≤ 𝒜        1 ^ g0 := by positivity
          nlinarith
      _ = X * (B ^ g0 * M ^ L) := hiden.symm
      _ ≤ X * 1 := mul_le_mul_of_nonneg_left hkey hX0
      _ = X := mul_one X
  have hfin : X ≤ 16384 * Λ ^ 3 * (1 / 2) ^ g0 * ((1 / Λ) ^ (2 * g0 + 1) * (G / Λ ^ 2) ^ g0 *
      nR ^ g0 * ((1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * G + 2))) ^ (6 * g0 + 2) *
        (Q / max Q (4 * (6 * G + 2))) ^ L)) := by
    rw [hX]; gcongr
  calc 𝒜        1 * 𝒜        1 ^ g0 ≤ 𝒜        1 * X := mul_le_mul_of_nonneg_left hmain he0.le
    _ ≤ 𝒜        1 * (16384 * Λ ^ 3 * (1 / 2) ^ g0 * ((1 / Λ) ^ (2 * g0 + 1) * (G / Λ ^ 2) ^ g0 *
        nR ^ g0 * ((1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * G + 2))) ^ (6 * g0 + 2) *
          (Q / max Q (4 * (6 * G + 2))) ^ L))) := mul_le_mul_of_nonneg_left hfin he0.le
    _ = _ := by ring

open Classical in
/-- the total weight of the valid walks -/
theorem count_total (hn : 0 < n) {m L : ℕ} (hL1 : 1 ≤ L) {p D' Q : ℝ} (hp : 0 ≤ p)
    (hpD : (n : ℝ) * p ≤ D') (hQ8 : 8 ≤ Q) (hQD : Q ^ 2 = D')
    (hA1 : 2 * 𝒜        1 * 2 ^ 42 * ((L:ℝ) + 1) ^ 4 * Q ^ 5 ≤ n)
    (hA2 : 2 * 𝒜        1 * 2 ^ 42 * ((L:ℝ) + 1) ^ 9 ≤ n * 𝒜        (-(𝒪        n) / 20))
    (hA3 : 640 * (L:ℝ) ≤ Q * 𝒪        n) :
    ∑ ξ : Fin (L + 1) → Fin n, (if Valid (extD ⟨0, hn⟩ ξ) m L
        then p ^ (edges (extD ⟨0, hn⟩ ξ) L).card else 0)
      ≤ 200000 * n * D' ^ m * ((L:ℝ) + 1) ^ 3 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hQ0 : (0:ℝ) < Q := by linarith
  have hD'0 : 0 ≤ D' := by rw [← hQD]; positivity
  have he0 : 0 < 𝒜        1 := 𝒰            1
  set d0 : Fin n := ⟨0, hn⟩
  set S : ℕ → ℝ := fun g0 => ∑ ξ : Fin (L + 1) → Fin n,
    (if Valid (extD d0 ξ) m L ∧ gen (extD d0 ξ) L = g0
      then p ^ (edges (extD d0 ξ) L).card else 0) with hS
  -- split by genus
  have hsplit : ∑ ξ : Fin (L + 1) → Fin n, (if Valid (extD d0 ξ) m L
      then p ^ (edges (extD d0 ξ) L).card else 0) = ∑ g0 ∈ range (L + 1), S g0 := by
    rw [hS, sum_comm]
    refine sum_congr rfl (fun ξ _ => ?_)
    by_cases hv : Valid (extD d0 ξ) m L
    · rw [if_pos hv]
      have hg := gen_le hv
      rw [sum_eq_single (gen (extD d0 ξ) L)]
      · rw [if_pos ⟨hv, rfl⟩]
      · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · rw [if_neg hv]; symm
      exact sum_eq_zero (fun g0 _ => if_neg (fun h => hv h.1))
  rw [hsplit]
  -- each genus value
  have hbound : ∀ g0 ∈ range (L + 1), S g0 ≤ n * D' ^ m *
      (32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3 * (1 / 2) ^ g0) := by
    intro g0 hg0
    have hgL : g0 ≤ L := by have := mem_range.mp hg0; omega
    set τ : ℝ := 1 / ((L:ℝ) + 1) with hτ
    set wX : ℝ := g0 / ((L:ℝ) + 1) ^ 2 with hwX
    have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
    have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; linarith
    have hwX0 : 0 ≤ wX := by rw [hwX]; positivity
    have hc := count_g0 hn (m := m) (L := L) g0 hp hpD (by linarith) hQD hτ0 hτ1 hwX0
    have hcp := c_pow_le L g0
    set K0 : ℝ := τ ^ (2 * g0 + 1) * wX ^ g0 * (n : ℝ) ^ g0 *
        ((1 / 4) ^ (6 * g0 + 2) * (1 / (4 * (6 * g0 + 2 : ℝ))) ^ (6 * g0 + 2) *
          (Q / max Q (4 * (6 * g0 + 2 : ℝ))) ^ L) with hK0
    have hK0pos : 0 < K0 := by
      rw [hK0]
      rcases 𝒿                  g0 with h0 | h0
      · subst h0; simp only [pow_zero, mul_one]
        have : (0:ℝ) < max Q (4 * (6 * (0:ℕ) + 2 : ℝ)) := lt_of_lt_of_le hQ0 (le_max_left _ _)
        positivity
      · have : (0:ℝ) < g0 := by exact_mod_cast h0
        have : (0:ℝ) < max Q (4 * (6 * g0 + 2 : ℝ)) := lt_of_lt_of_le hQ0 (le_max_left _ _)
        positivity
    have hW : 𝒜        1 * 𝒜        1 ^ g0 ≤
        32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3 * (1 / 2) ^ g0 * K0 := by
      rcases 𝒿                  g0 with h0 | h0
      · subst h0
        rw [hK0, hτ]
        simp only [pow_zero, mul_one, 𝔔            , mul_zero, zero_add]
        have hmax : max Q (4 * 2 : ℝ) = Q := max_eq_left (by linarith)
        rw [hmax, div_self hQ0.ne', one_pow, mul_one]
        have hL0 : (1:ℝ) ≤ (L:ℝ) + 1 := by have : (0:ℝ) ≤ L := 𝓂               _; linarith
        have : (1:ℝ) ≤ ((L:ℝ) + 1) ^ 2 := one_le_pow₀ hL0
        field_simp
        nlinarith
      · have hw := weight_g0_bound (L := L) (g0 := g0) h0 hgL hQ8 hn1 hA1 hA2 hA3
        rw [hK0, hτ, hwX]
        exact le_trans hw (by gcongr <;> norm_num)
    have hSK : S g0 * K0 ≤ n * D' ^ m * (𝒜        1 * 𝒜        1 ^ g0) := by
      calc S g0 * K0 ≤ n * D' ^ m * (1 + τ + L * wX) ^ (L + 1) := hc
        _ ≤ n * D' ^ m * (𝒜        1 * 𝒜        1 ^ g0) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hτ, hwX]; exact hcp
    have hfin : S g0 * K0 ≤ (n * D' ^ m * (32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3 * (1 / 2) ^ g0)) * K0 := by
      calc S g0 * K0 ≤ n * D' ^ m * (𝒜        1 * 𝒜        1 ^ g0) := hSK
        _ ≤ n * D' ^ m * (32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3 * (1 / 2) ^ g0 * K0) :=
            mul_le_mul_of_nonneg_left hW (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hfin hK0pos
  calc ∑ g0 ∈ range (L + 1), S g0
      ≤ ∑ g0 ∈ range (L + 1), (n : ℝ) * D' ^ m *
          (32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3 * (1 / 2) ^ g0) := sum_le_sum hbound
    _ = (n : ℝ) * D' ^ m * (32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3) *
          ∑ g0 ∈ range (L + 1), (1 / 2 : ℝ) ^ g0 := by
        rw [mul_sum]; refine sum_congr rfl (fun g0 _ => by ring)
    _ ≤ (n : ℝ) * D' ^ m * (32768 * 𝒜        1 * ((L:ℝ) + 1) ^ 3) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 0) (n := L + 1)
          (by norm_num) (by norm_num)
        rw [Nat.Ico_zero_eq_range] at this
        linarith [show (1:ℝ) / (1 - 1 / 2) = 2 by norm_num]
    _ ≤ 200000 * n * D' ^ m * ((L:ℝ) + 1) ^ 3 := by
        have he3 : 𝒜        1 < 3 := lt_trans 𝓨                  (by norm_num)
        have : (0:ℝ) ≤ (n : ℝ) * D' ^ m * ((L:ℝ) + 1) ^ 3 := by positivity
        nlinarith

end CountTotal

end OMA.P394467
namespace OMA.P394467
open Finset

section Glue
variable {n : ℕ}

/-- the closed walk obtained by running `γ1` forward and `γ2` backward (first vertex dropped) -/
def gl (m : ℕ) (γ1 γ2 : Fin (m + 2) → Fin n) (t : ℕ) : Fin n :=
  if h : t ≤ m then γ1 ⟨t + 1, by omega⟩ else γ2 ⟨2 * m + 1 - t, by omega⟩

lemma gl_le' {m : ℕ} (γ1 γ2 : Fin (m + 2) → Fin n) {t : ℕ} (h : t ≤ m) (j : Fin (m + 2))
    (hj : (j : ℕ) = t + 1) : gl m γ1 γ2 t = γ1 j := by
  have : j = ⟨t + 1, by omega⟩ := Fin.ext hj
  simp [gl, h, this]

lemma gl_gt' {m : ℕ} (γ1 γ2 : Fin (m + 2) → Fin n) {t : ℕ} (h : m < t) (j : Fin (m + 2))
    (hj : (j : ℕ) = 2 * m + 1 - t) : gl m γ1 γ2 t = γ2 j := by
  have : j = ⟨2 * m + 1 - t, by omega⟩ := Fin.ext hj
  simp [gl, show ¬ t ≤ m by omega, this]

/-- index map from the word positions to the walk steps -/
def sidx (m v : ℕ) : ℕ := if v < m then v else 3 * m - 1 - v

lemma gl_key {m : ℕ} (hm : 1 ≤ m) (γ1 γ2 : Fin (m + 2) → Fin n)
    (hlast : γ1 (Fin.last (m + 1)) = γ2 (Fin.last (m + 1))) (s : Fin (m + m)) :
    ed (gl m γ1 γ2) (sidx m s) = posn (wordU γ1 γ2 s) (wordW γ1 γ2 s) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s
  · have hi := i.isLt
    have hs : sidx m (Fin.castAdd m i : Fin (m + m)) = i := by simp [sidx, hi]
    rw [hs]
    simp only [wordU, wordW, Fin.append_left]
    unfold ed
    rw [gl_le' _ _ (by omega) i.succ.castSucc (by simp),
      gl_le' _ _ (by omega) i.succ.succ (by simp)]
  · have hi := i.isLt
    have hs : sidx m (Fin.natAdd m i : Fin (m + m)) = 2 * m - 1 - i := by
      simp only [sidx, Fin.coe_natAdd]; rw [if_neg (by omega)]; omega
    rw [hs]
    simp only [wordU, wordW, Fin.append_right]
    unfold ed
    rcases 𝓱            ((i : ℕ) + 1) m with h | h
    · rw [gl_gt' _ _ (by omega) i.succ.succ (by simp <;> omega),
        gl_gt' _ _ (by omega) i.succ.castSucc (by simp <;> omega), posn_comm]
    · have e : (i.succ.succ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp <;> omega)
      rw [gl_le' _ _ (by omega) (Fin.last (m + 1)) (by simp <;> omega),
        gl_gt' _ _ (by omega) i.succ.castSucc (by simp <;> omega), e, hlast, posn_comm]

lemma exists_sidx {m t : ℕ} (ht : t < 2 * m) : ∃ s : Fin (m + m), sidx m s = t := by
  refine ⟨⟨if t < m then t else 3 * m - 1 - t, by split_ifs <;> omega⟩, ?_⟩
  simp only [sidx]
  split_ifs with h1 h2 h2 <;> omega

lemma mult_eq_cnt {m : ℕ} (hm : 1 ≤ m) (γ1 γ2 : Fin (m + 2) → Fin n)
    (hlast : γ1 (Fin.last (m + 1)) = γ2 (Fin.last (m + 1))) (a c : Fin n) :
    mult (wordU γ1 γ2) (wordW γ1 γ2) a c = cnt (gl m γ1 γ2) (2 * m) (a, c) := by
  unfold mult cnt
  refine card_bij (fun s _ => sidx m s) (fun s hs => ?_) (fun s1 _ s2 _ h => ?_) (fun t ht => ?_)
  · have hs' := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have := s.isLt; unfold sidx; split_ifs <;> omega
    · rw [gl_key hm γ1 γ2 hlast s]; exact hs'
  · apply Fin.ext
    have := s1.isLt; have := s2.isLt
    simp only [sidx] at h
    split_ifs at h <;> omega
  · obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
    obtain ⟨s, hs⟩ := exists_sidx (mem_range.mp ht1)
    refine ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩, hs⟩
    rw [← gl_key hm γ1 γ2 hlast s, hs]; exact ht2

lemma edges_congr {x x' : ℕ → Fin n} {L : ℕ} (h : ∀ t ≤ L, x t = x' t) :
    edges x L = edges x' L := by
  unfold edges
  refine image_congr (fun t ht => ?_)
  have := mem_range.mp (𝔇.mp              ht)
  unfold ed; rw [h t (by omega), h (t + 1) (by omega)]

lemma valid_congr {x x' : ℕ → Fin n} {m L : ℕ} (h : ∀ t ≤ L, x t = x' t) (hv : Valid x m L) :
    Valid x' m L := by
  have hL := hv.hL
  have hm := hv.hm
  have hed : ∀ t < L, ed x t = ed x' t := by
    intro t ht; unfold ed; rw [h t (by omega), h (t + 1) (by omega)]
  refine ⟨hL, hm, fun t ht => ?_, fun k hk2 hkL hkm => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [← h t (by omega), ← h (t + 1) (by omega)]; exact hv.noloop t ht
  · rw [← h k hkL, ← h (k - 2) (by omega)]; exact hv.nb k hk2 hkL hkm
  · rw [← h (m + 1) (by omega), ← h (m - 1) (by omega)]; exact hv.back
  · rw [← h L le_rfl, ← h 0 (by omega)]; exact hv.closed
  · rw [← cnt_congr h, ← hed t ht]; exact hv.twice t ht

open Classical in
lemma Wt_le_glue {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) (γ1 γ2 : Fin (m + 2) → Fin n)
    (e f : Fin n × Fin n) (h1 : NBP m e f γ1) (h2 : NBP m e f γ2) :
    Wt p γ1 γ2 ≤
      if Valid (gl m γ1 γ2) m (2 * m) then p ^ (edges (gl m γ1 γ2) (2 * m)).card else 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h1
  obtain ⟨b0, b1, b2, b3, b4⟩ := h2
  have hlast : γ1 (Fin.last (m + 1)) = γ2 (Fin.last (m + 1)) := a2.trans b2.symm
  have hR0 : 0 ≤ (if Valid (gl m γ1 γ2) m (2 * m) then p ^ (edges (gl m γ1 γ2) (2 * m)).card
      else 0) := by split_ifs <;> positivity
  unfold Wt
  by_cases hloop : ∃ s, wordU γ1 γ2 s = wordW γ1 γ2 s
  · rw [if_pos hloop]; exact hR0
  rw [if_neg hloop]
  push Not at hloop
  by_cases hone : ∃ a c, mult (wordU γ1 γ2) (wordW γ1 γ2) a c = 1
  · obtain ⟨a, c, hac⟩ := hone
    rw [prod_eq_zero (mem_univ a) (prod_eq_zero (mem_univ c)
      (by rw [if_neg (by omega), if_pos hac]))]
    exact hR0
  push Not at hone
  set x := gl m γ1 γ2 with hx
  have hcnt : ∀ q : Fin n × Fin n,
      mult (wordU γ1 γ2) (wordW γ1 γ2) q.1 q.2 = cnt x (2 * m) q :=
    fun q => mult_eq_cnt hm γ1 γ2 hlast q.1 q.2
  have hvalid : Valid x m (2 * m) := by
    refine ⟨rfl, hm, fun t ht => ?_, fun k hk2 hkL hkm => ?_, ?_, ?_, fun t ht => ?_⟩
    · intro heq
      obtain ⟨s, hs⟩ := exists_sidx ht
      have hne := posn_ne (hloop s)
      rw [← gl_key hm γ1 γ2 hlast s, hs] at hne
      unfold ed at hne
      rw [← hx, heq] at hne
      simp [posn] at hne
    · rcases 𝓱            k (m + 1) with hk | hk
      · rw [hx, gl_le' _ _ (by omega) (⟨k - 1, by omega⟩ : Fin m).castSucc.castSucc
          (by simp <;> omega),
          gl_le' _ _ (by omega) (⟨k - 1, by omega⟩ : Fin m).succ.succ (by simp <;> omega)]
        exact a4 ⟨k - 1, by omega⟩
      · have hk2 : m + 2 ≤ k := by omega
        rw [hx, gl_gt' _ _ (by omega : m < k)
          (⟨2 * m + 1 - k, by omega⟩ : Fin m).castSucc.castSucc (by simp)]
        rcases 𝓱            m (k - 2) with h3 | h3
        · rw [gl_gt' _ _ h3 (⟨2 * m + 1 - k, by omega⟩ : Fin m).succ.succ (by simp <;> omega)]
          exact fun heq => b4 _ heq.symm
        · have ej : ((⟨2 * m + 1 - k, by omega⟩ : Fin m).succ.succ : Fin (m + 2)) =
              Fin.last (m + 1) := Fin.ext (by simp <;> omega)
          rw [gl_le' _ _ h3 (Fin.last (m + 1)) (by simp <;> omega), hlast, ← ej]
          exact fun heq => b4 _ heq.symm
    · rw [hx, gl_gt' _ _ (by omega) (Fin.last m).castSucc (by simp <;> omega),
        gl_le' _ _ (by omega) (Fin.last m).castSucc (by simp <;> omega), a3, b3]
    · rw [hx, gl_gt' _ _ (by omega) 1 (by simp <;> omega), gl_le' _ _ (by omega) 1 (by simp),
        a1, b1]
    · have h1 : 0 < cnt x (2 * m) (ed x t) := cnt_pos x ht rfl
      have h2 := hone (ed x t).1 (ed x t).2
      rw [hcnt (ed x t)] at h2
      omega
  rw [if_pos hvalid]
  apply le_of_eq
  rw [← 𝓉                       (fun a c => if mult (wordU γ1 γ2) (wordW γ1 γ2) a c = 0
    then (1:ℝ) else if mult (wordU γ1 γ2) (wordW γ1 γ2) a c = 1 then 0 else p)]
  have hfun : ∀ q : Fin n × Fin n, (if mult (wordU γ1 γ2) (wordW γ1 γ2) q.1 q.2 = 0 then (1:ℝ)
      else if mult (wordU γ1 γ2) (wordW γ1 γ2) q.1 q.2 = 1 then 0 else p) =
      (if mult (wordU γ1 γ2) (wordW γ1 γ2) q.1 q.2 = 0 then 1 else p) := by
    intro q; rw [if_neg (hone q.1 q.2)]
  rw [𝔘                  _ _ hfun]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and, hcnt q, edges, mem_image, mem_range]
  constructor
  · intro hq
    obtain ⟨s, hs⟩ := card_pos.mp (𝓫                  hq)
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact ⟨s, mem_range.mp hs1, hs2⟩
  · rintro ⟨t, ht, rfl⟩
    exact (cnt_pos x ht rfl).ne'

open Classical in
/-- gluing the two nonbacktracking paths of `E_trace_le` into one closed walk -/
theorem glue_le (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) :
    ∑ e, ∑ f, ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n,
        (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0)
      ≤ n * ∑ ξ : Fin (2 * m + 1) → Fin n,
          (if Valid (extD ⟨0, hn⟩ ξ) m (2 * m)
            then p ^ (edges (extD ⟨0, hn⟩ ξ) (2 * m)).card else 0) := by
  set H : (Fin (2 * m + 1) → Fin n) → ℝ := fun ξ => if Valid (extD ⟨0, hn⟩ ξ) m (2 * m)
      then p ^ (edges (extD ⟨0, hn⟩ ξ) (2 * m)).card else 0 with hH
  have hH0 : ∀ ξ, 0 ≤ H ξ := by intro ξ; rw [hH]; dsimp only; split_ifs <;> positivity
  set gξ : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) → (Fin (2 * m + 1) → Fin n) :=
    fun q i => gl m q.1 q.2 i with hgξ
  have hagree : ∀ q : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n), ∀ t ≤ 2 * m,
      gl m q.1 q.2 t = extD ⟨0, hn⟩ (gξ q) t := by
    intro q t ht; rw [extD_lt _ _ (by omega)]
  set C : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) → Prop := fun q =>
    NBP m (q.1 0, q.1 1) (q.1 (Fin.last m).castSucc, q.1 (Fin.last (m + 1))) q.1 ∧
    NBP m (q.1 0, q.1 1) (q.1 (Fin.last m).castSucc, q.1 (Fin.last (m + 1))) q.2 with hC
  have hstep1 : ∀ γ1 γ2 : Fin (m + 2) → Fin n,
      ∑ e, ∑ f, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0)
        ≤ if C (γ1, γ2) then H (gξ (γ1, γ2)) else 0 := by
    intro γ1 γ2
    have hcol : ∑ e, ∑ f, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0)
        = (if NBP m (γ1 0, γ1 1) (γ1 (Fin.last m).castSucc, γ1 (Fin.last (m + 1))) γ1 ∧
            NBP m (γ1 0, γ1 1) (γ1 (Fin.last m).castSucc, γ1 (Fin.last (m + 1))) γ2
          then Wt p γ1 γ2 else 0) := by
      rw [sum_eq_single (γ1 0, γ1 1),
        sum_eq_single (γ1 (Fin.last m).castSucc, γ1 (Fin.last (m + 1)))]
      · intro f _ hf; rw [if_neg]; rintro ⟨⟨-, -, h2, h3, -⟩, -⟩
        exact hf (Prod.ext h3.symm h2.symm)
      · intro h; exact absurd (mem_univ _) h
      · intro e _ he; apply sum_eq_zero; intro f _; rw [if_neg]
        rintro ⟨⟨h0, h1, -⟩, -⟩; exact he (Prod.ext h0.symm h1.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hcol]
    by_cases hc : NBP m (γ1 0, γ1 1) (γ1 (Fin.last m).castSucc, γ1 (Fin.last (m + 1))) γ1 ∧
        NBP m (γ1 0, γ1 1) (γ1 (Fin.last m).castSucc, γ1 (Fin.last (m + 1))) γ2
    · have hc' : C (γ1, γ2) := hc
      rw [if_pos hc, if_pos hc']
      refine le_trans (Wt_le_glue hm hp γ1 γ2 _ _ hc.1 hc.2) (le_of_eq ?_)
      rw [hH]; dsimp only
      by_cases hv : Valid (gl m γ1 γ2) m (2 * m)
      · rw [if_pos hv, if_pos (valid_congr (hagree (γ1, γ2)) hv), edges_congr (hagree (γ1, γ2))]
      · rw [if_neg hv,
          if_neg (fun h => hv (valid_congr (fun t ht => (hagree (γ1, γ2) t ht).symm) h))]
    · have hc' : ¬ C (γ1, γ2) := hc
      rw [if_neg hc, if_neg hc']
  have hstep2 : ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n,
      (if C (γ1, γ2) then H (gξ (γ1, γ2)) else 0) ≤ n * ∑ ξ, H ξ := by
    rw [← 𝓑                      (fun γ1 γ2 => if C (γ1, γ2) then H (gξ (γ1, γ2)) else 0)]
    rw [← sum_filter]
    set φ : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) → Fin n × (Fin (2 * m + 1) → Fin n) :=
      fun q => (q.1 0, gξ q) with hφ
    have hinj : 𝔉         φ (univ.filter (fun q : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) =>
        C (q.1, q.2)) : Finset _) := by
      intro q hq q' hq' hφq
      have hq1 := (mem_filter.mp hq).2
      have hq1' := (mem_filter.mp hq').2
      simp only [hφ, Prod.mk.injEq] at hφq
      obtain ⟨h0, hg⟩ := hφq
      have hval : ∀ t ≤ 2 * m, gl m q.1 q.2 t = gl m q'.1 q'.2 t := by
        intro t ht
        have := congrFun hg ⟨t, by omega⟩
        simpa [hgξ] using this
      have e1 : q.1 = q'.1 := by
        funext j
        rcases 𝒿                  j.val with hj | hj
        · have : j = 0 := Fin.ext hj
          rw [this]; exact h0
        · have := hval (j.val - 1) (by omega)
          rwa [gl_le' _ _ (by omega) j (by omega), gl_le' _ _ (by omega) j (by omega)] at this
      have e2 : q.2 = q'.2 := by
        funext j
        obtain ⟨c0, -, c2, -, -⟩ := hq1.2
        obtain ⟨c0', -, c2', -, -⟩ := hq1'.2
        dsimp only at c0 c2 c0' c2'
        rcases 𝒿                  j.val with hj | hj
        · have : j = 0 := Fin.ext hj
          rw [this, c0, c0']; exact h0
        · rcases 𝓱            j.val (m + 1) with hj2 | hj2
          · have := hval (2 * m + 1 - j.val) (by omega)
            rwa [gl_gt' _ _ (by omega) j (by omega), gl_gt' _ _ (by omega) j (by omega)] at this
          · have : j = Fin.last (m + 1) := Fin.ext (by simp <;> omega)
            rw [this, c2, c2', e1]
      exact Prod.ext e1 e2
    calc ∑ q ∈ univ.filter (fun q : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) =>
          C (q.1, q.2)), H (gξ (q.1, q.2))
        = ∑ q ∈ univ.filter (fun q : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) =>
            C (q.1, q.2)), H (φ q).2 := rfl
      _ = ∑ y ∈ (univ.filter (fun q : (Fin (m + 2) → Fin n) × (Fin (m + 2) → Fin n) =>
            C (q.1, q.2))).image φ, H y.2 := (sum_image (f := fun y => H y.2) hinj).symm
      _ ≤ ∑ y : Fin n × (Fin (2 * m + 1) → Fin n), H y.2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hH0 _)
      _ = n * ∑ ξ, H ξ := by
          rw [𝓇                    ]
          simp only [sum_const, card_univ, 𝓈               , nsmul_eq_mul]
  have hswap : ∑ e, ∑ f, ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n,
      (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0)
      = ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n, ∑ e, ∑ f,
        (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0) := by
    calc ∑ e, ∑ f, ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0)
        = ∑ e, ∑ γ1 : Fin (m + 2) → Fin n, ∑ f, ∑ γ2 : Fin (m + 2) → Fin n, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0) :=
          sum_congr rfl (fun e _ => sum_comm)
      _ = ∑ e, ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n, ∑ f, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0) :=
          sum_congr rfl (fun e _ => sum_congr rfl (fun γ1 _ => sum_comm))
      _ = ∑ γ1 : Fin (m + 2) → Fin n, ∑ e, ∑ γ2 : Fin (m + 2) → Fin n, ∑ f, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0) := sum_comm
      _ = ∑ γ1 : Fin (m + 2) → Fin n, ∑ γ2 : Fin (m + 2) → Fin n, ∑ e, ∑ f, (if NBP m e f γ1 ∧ NBP m e f γ2 then Wt p γ1 γ2 else 0) :=
          sum_congr rfl (fun γ1 _ => sum_comm)
  rw [hswap]
  exact le_trans (sum_le_sum (fun γ1 _ => sum_le_sum (fun γ2 _ => hstep1 γ1 γ2))) hstep2

end Glue

end OMA.P394467
namespace OMA.P394467
open OMA.S_mo_394467 Finset

section P1proof
variable {n : ℕ}

lemma prob_markov {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Bits n → ℝ) (hX : ∀ b, 0 ≤ X b)
    {c : ℝ} (hc : 0 < c) :
    prob n p (fun b => c < X b) ≤ (∑ b : Bits n, weight n p b * X b) / c := by
  classical
  rw [prob_eq_sum, le_div_iff₀ hc, sum_mul]
  refine sum_le_sum (fun b _ => ?_)
  have hw := weight_nonneg hp0 hp1 b
  have hXb := hX b
  split_ifs with h
  · nlinarith
  · rw [mul_zero, zero_mul]; exact mul_nonneg hw hXb

lemma centered_symm (p : ℝ) (b : Bits n) (i j : Fin n) :
    centered n p b i j = centered n p b j i := by
  unfold centered adj
  by_cases h : i = j
  · subst h; rfl
  · simp only [if_neg h, if_neg (Ne.symm h)]
    rw [min_comm, max_comm]

lemma centered_diag (p : ℝ) (b : Bits n) (i : Fin n) : centered n p b i i = 0 := by
  unfold centered adj; simp

lemma abs_centered_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bits n) (i j : Fin n) :
    |centered n p b i j| ≤ 1 := by
  unfold centered adj
  split_ifs <;> simp [abs_le] <;> constructor <;> linarith

/-- the expected squared Frobenius norm of `B^m` (BBK Prop. 5.1, simplified count) -/
lemma trace_bound (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m) {p D' Q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpD : (n : ℝ) * p ≤ D') (hQ8 : 8 ≤ Q) (hQD : Q ^ 2 = D')
    (hA1 : 2 * 𝒜        1 * 2 ^ 42 * (((2 * m : ℕ) : ℝ) + 1) ^ 4 * Q ^ 5 ≤ n)
    (hA2 : 2 * 𝒜        1 * 2 ^ 42 * (((2 * m : ℕ) : ℝ) + 1) ^ 9 ≤
      n * 𝒜        (-(𝒪        n) / 20))
    (hA3 : 640 * ((2 * m : ℕ) : ℝ) ≤ Q * 𝒪        n) :
    ∑ b : Bits n, weight n p b * ∑ e, ∑ f, ((NB (centered n p b) ^ m) e f) ^ 2
      ≤ 200000 * (n : ℝ) ^ 2 * D' ^ m * (((2 * m : ℕ) : ℝ) + 1) ^ 3 := by
  have h1 := E_trace_le (n := n) hp0 hp1 m
  have h2 := glue_le hn hm hp0
  have h3 := count_total hn (m := m) (L := 2 * m) (by omega) hp0 hpD hQ8 hQD hA1 hA2 hA3
  have hnR : (0:ℝ) ≤ n := 𝓂               _
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ (n : ℝ) * (200000 * n * D' ^ m * (((2 * m : ℕ) : ℝ) + 1) ^ 3) :=
        mul_le_mul_of_nonneg_left h3 hnR
    _ = 200000 * (n : ℝ) ^ 2 * D' ^ m * (((2 * m : ℕ) : ℝ) + 1) ^ 3 := by ring

lemma aux_half_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η / 2 ≤ 1 - (1 + η)⁻¹ := by
  rw [show 1 - (1 + η)⁻¹ = η / (1 + η) by first | (field_simp; ring) | field_simp]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith

lemma aux_linv {η : ℝ} (h0 : 0 ≤ η) : (1 + 2 * η) + 1 / (1 + 2 * η) ≤ 2 + 4 * η ^ 2 := by
  have hpos : 0 < 1 + 2 * η := by linarith
  rw [add_div' _ _ _ hpos.ne', div_le_iff₀ hpos]
  nlinarith [pow_nonneg h0 3]

lemma aux_sq_bound {d lam : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ lam) :
    d + 2 ^ 30 * lam + (3 * 𝒦         (d * lam) + 3 * lam) ≤
      (𝒦         d + 32769 * 𝒦         lam) ^ 2 := by
  have hsd0 := 𝓀            hd
  have hsl0 := 𝓀            hl
  have hprod : 𝒦         (d * lam) = 𝒦         d * 𝒦         lam := 𝔏             hd lam
  rw [hprod]
  have h0 : 0 ≤ 𝒦         d * 𝒦         lam := by positivity
  nlinarith

lemma aux_t_bound {d lam t : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ lam)
    (ht : t = 3 * 𝒦         (d * lam) + 3 * lam) :
    3 * lam / 2 * (2 * (d + t / 3)) ≤ t ^ 2 := by
  have hs := 𝓀            (show 0 ≤ d * lam by positivity)
  have hs0 := 𝓌                (d * lam)
  subst ht
  nlinarith [mul_nonneg hs0 hl]

set_option maxHeartbeats 4000000 in
/-- P1 for large `n` -/
lemma P1_large (n : ℕ) (p : ℝ) (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd1 : 1 ≤ (n:ℝ) * p) (hd5 : ((n:ℝ) * p) ^ 5 ≤ (n : ℝ))
    (hy : (2:ℝ) ^ 60 ≤ (n:ℝ) ^ ((1:ℝ) / 200)) :
    ∑ b : Bits n, weight n p b * fN n p b ≤
      2 * 𝒦         ((n:ℝ) * p) + 300000 * 𝒦         (𝒪        n) := by
  have hnpos : 0 < n := by omega
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  -- basic scales
  set y : ℝ := (n:ℝ) ^ ((1:ℝ) / 200) with hydef
  have hy1 : (1:ℝ) ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy
  have hy0 : 0 < y := by linarith
  have hyn : y ^ 200 = (n:ℝ) := by
    rw [hydef, ← 𝔂                , ← 𝔐             hn0.le]; norm_num
  set lam : ℝ := 𝒪        n with hlam
  have hlam2 : 𝒪        2 ≤ lam := 𝓎               (by norm_num) hnR
  have hlog2 := 𝓧                 
  have hlam0 : 0 < lam := by linarith
  have hlamy : lam ≤ 200 * y := by
    have := 𝕔                    hn0.le (show (0:ℝ) < 1 / 200 by norm_num)
    rw [hlam]; rw [← hydef] at this; linarith [show y / (1 / 200) = 200 * y by ring]
  have hlam_logy : lam = 200 * 𝒪        y := by
    rw [hlam, ← hyn, 𝓮           ]; push_cast; ring
  have hlogy : 60 * 𝒪        2 ≤ 𝒪        y := by
    have := 𝓎               (by positivity) hy
    rwa [𝓮           ] at this
  set d : ℝ := (n:ℝ) * p with hd
  have hp_pos : 0 < p := by
    by_contra h; push Not at h
    have : p = 0 := le_antisymm h hp0
    rw [hd, this, mul_zero] at hd1; linarith
  have hp_lt : p < 1 := by
    by_contra h; push Not at h
    have hp' : p = 1 := le_antisymm hp1 h
    rw [hd, hp', mul_one] at hd5
    nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2) hnR 4]
  have hd0 : 0 < d := by linarith
  have hdy : d ≤ y ^ 40 := by
    have h5 : d ^ 5 ≤ (y ^ 40) ^ 5 := by rw [← pow_mul, hyn]; exact hd5
    exact (pow_le_pow_iff_left₀ hd0.le (by positivity) (by norm_num)).mp h5
  -- y is huge
  have hy38 : (2:ℝ) ^ 38 ≤ y := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hy
  have hy_big : ∀ k : ℕ, 1 ≤ k → y ≤ y ^ k := fun k hk => by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ k := pow_le_pow_right₀ hy1 hk
  -- D' and Q
  set A : ℝ := 2 ^ 30 with hA
  set D' : ℝ := max d (A * lam) with hD'
  have hD'd : d ≤ D' := le_max_left _ _
  have hD'A : A * lam ≤ D' := le_max_right _ _
  have hD'0 : 0 < D' := lt_of_lt_of_le hd0 hD'd
  have hD'y : D' ≤ y ^ 40 := by
    apply max_le hdy
    calc A * lam ≤ A * (200 * y) := by rw [hA]; gcongr
      _ = (A * 200) * y := by ring
      _ ≤ y * y := by
          apply mul_le_mul_of_nonneg_right _ hy0.le
          rw [hA]; linarith [show (2:ℝ) ^ 30 * 200 ≤ 2 ^ 38 by norm_num]
      _ = y ^ 2 := by ring
      _ ≤ y ^ 40 := pow_le_pow_right₀ hy1 (by norm_num)
  have hlamD : lam ≤ D' := by
    have : lam ≤ A * lam := by rw [hA]; linarith
    linarith
  set Q : ℝ := 𝒦         D' with hQ
  have hQ2 : Q ^ 2 = D' := 𝓀            hD'0.le
  have hQ0 : 0 ≤ Q := 𝓌                _
  have hQbig : (15360:ℝ) ≤ Q := by
    rw [hQ]; apply 𝓢                    
    calc (15360:ℝ) ^ 2 ≤ A * 0.6931471803 := by rw [hA]; norm_num
      _ ≤ A * lam := by rw [hA]; gcongr; linarith
      _ ≤ D' := hD'A
  have hQy : Q ≤ y ^ 20 := by
    rw [hQ, show y ^ 20 = 𝒦         ((y ^ 20) ^ 2) from (𝓗            (by positivity)).symm]
    apply 𝓅                ; rw [← pow_mul]; exact hD'y
  -- m, L
  set m : ℕ := ⌊Q * lam / 1280⌋₊ with hmdef
  have hQl : (8:ℝ) ≤ Q * lam / 1280 := by
    rw [le_div_iff₀ (by norm_num)]
    have h69 : (0.69:ℝ) ≤ lam := by linarith
    have := mul_le_mul hQbig h69 (by norm_num) hQ0
    linarith
  have hm_le : (m:ℝ) ≤ Q * lam / 1280 := Nat.floor_le (by positivity)
  have hm_gt : Q * lam / 1280 < (m:ℝ) + 1 := 𝓾                    _
  have hm1 : 1 ≤ m := by
    have : (1:ℝ) < (m:ℝ) + 1 := by linarith
    exact_mod_cast (show (0:ℝ) < m by linarith)
  have hm_ge : Q * lam / 2560 ≤ (m:ℝ) := by linarith
  have hmR : (0:ℝ) < m := by exact_mod_cast hm1
  set L : ℕ := 2 * m with hLdef
  have hLR : ((2 * m : ℕ) : ℝ) = 2 * (m:ℝ) := by push_cast; ring
  have hA3 : 640 * ((2 * m : ℕ) : ℝ) ≤ Q * lam := by rw [hLR]; linarith
  have hLy : ((2 * m : ℕ) : ℝ) + 1 ≤ 2 * y ^ 21 := by
    rw [hLR]
    have h1 : 2 * (m:ℝ) ≤ y ^ 21 := by
      calc 2 * (m:ℝ) ≤ Q * lam / 640 := by linarith
        _ ≤ y ^ 20 * (200 * y) / 640 := by gcongr
        _ = (5 / 16) * y ^ 21 := by ring
        _ ≤ y ^ 21 := by linarith [pow_pos hy0 21]
    have h2 : (1:ℝ) ≤ y ^ 21 := one_le_pow₀ hy1
    linarith
  have hL0 : (0:ℝ) ≤ ((2 * m : ℕ) : ℝ) + 1 := by positivity
  set K : ℝ := 2 * 𝒜        1 * 2 ^ 42 with hK
  have he3 : 𝒜        1 < 3 := lt_trans 𝓨                  (by norm_num)
  have hK0 : 0 < K := by rw [hK]; positivity
  have hK45 : K ≤ 2 ^ 45 := by rw [hK]; linarith
  have hA1 : K * (((2 * m : ℕ) : ℝ) + 1) ^ 4 * Q ^ 5 ≤ n := by
    calc K * (((2 * m : ℕ) : ℝ) + 1) ^ 4 * Q ^ 5 ≤ 2 ^ 45 * (2 * y ^ 21) ^ 4 * (y ^ 20) ^ 5 := by
          gcongr
      _ = 2 ^ 49 * y ^ 184 := by ring
      _ ≤ y ^ 16 * y ^ 184 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (2:ℝ) ^ 49 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ y := hy
            _ ≤ y ^ 16 := hy_big 16 (by norm_num)
      _ = n := by rw [← hyn]; ring
  have hexp : (n:ℝ) * 𝒜        (-(𝒪        n) / 20) = y ^ 190 := by
    rw [← hlam, hlam_logy]
    have e1 : 𝒜        (-(200 * 𝒪        y) / 20) = (y ^ 10)⁻¹ := by
      rw [show -(200 * 𝒪        y) / 20 = -((10:ℕ) * 𝒪        y) by push_cast; ring,
        𝓛           , 𝓆               , 𝓸            hy0]
    rw [e1, ← hyn]
    first | (field_simp; ring) | field_simp
  have hA2 : K * (((2 * m : ℕ) : ℝ) + 1) ^ 9 ≤ n * 𝒜        (-(𝒪        n) / 20) := by
    rw [hexp]
    calc K * (((2 * m : ℕ) : ℝ) + 1) ^ 9 ≤ 2 ^ 45 * (2 * y ^ 21) ^ 9 := by gcongr
      _ = 2 ^ 54 * y ^ 189 := by ring
      _ ≤ y * y ^ 189 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hy
      _ = y ^ 190 := by ring
  -- the expected trace
  have hpD : (n:ℝ) * p ≤ D' := hD'd
  have htrace := trace_bound hnpos hm1 hp0 hp1 hpD (by linarith) hQ2 hA1 hA2 hA3
  -- Markov event
  set η : ℝ := 6 * lam / m with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hmR]
    calc 6 * lam = (15360 / Q) * (Q * lam / 2560) := by field_simp; ring
      _ ≤ 1 * (m:ℝ) := by
          apply mul_le_mul _ hm_ge (by positivity) (by norm_num)
          rw [div_le_one (by linarith)]; exact hQbig
      _ = m := one_mul _
  have hη_low : 15360 / Q ≤ 2 * η := by
    rw [hη, div_le_iff₀ (by linarith)]
    have : (m:ℝ) * 2560 ≤ Q * lam * 2 := by linarith
    have : 2 * (6 * lam / m) * Q = 12 * lam * Q / m := by ring
    have h' : (m:ℝ) * 1280 ≤ Q * lam := (le_div_iff₀ (by norm_num)).mp hm_le
    rw [this, le_div_iff₀ hmR]; linarith
  have hη_up : η ≤ 15360 / Q := by
    rw [hη, div_le_div_iff₀ hmR (by linarith)]
    linarith
  set R : ℝ := (1 + η) * Q with hR
  have hR0 : 0 ≤ R := by positivity
  have hRpow : R ^ (2 * m) = (1 + η) ^ (2 * m) * D' ^ m := by
    rw [hR, mul_pow, pow_mul Q, hQ2]
  have h1η : (n:ℝ) ^ 6 ≤ (1 + η) ^ (2 * m) := by
    have hlog1 : η / 2 ≤ 𝒪        (1 + η) := by
      have := 𝕐                              (show (0:ℝ) < 1 + η by linarith)
      have h' : η / 2 ≤ 1 - (1 + η)⁻¹ := aux_half_le hη0.le hη1
      linarith
    have hlogeq : 𝒪        ((n:ℝ) ^ 6) ≤ 𝒪        ((1 + η) ^ (2 * m)) := by
      rw [𝓮           , 𝓮           ]
      push_cast
      have : (m:ℝ) * η = 6 * lam := by rw [hη]; field_simp
      rw [← hlam]
      have hm2 := mul_le_mul_of_nonneg_left hlog1 (show (0:ℝ) ≤ 2 * m by positivity)
      linarith
    exact (𝕕                   (by positivity) (by positivity)).mp hlogeq
  set X : Bits n → ℝ := fun b => ∑ e, ∑ f, ((NB (centered n p b) ^ m) e f) ^ 2 with hX
  have hX0 : ∀ b, 0 ≤ X b := fun b => sum_nonneg (fun e _ => sum_nonneg (fun f _ => sq_nonneg _))
  have hRpos : 0 < R ^ (2 * m) := by
    rw [hRpow]; positivity
  have hP1 : prob n p (fun b => R ^ (2 * m) < X b) ≤ 1 / 8 := by
    refine le_trans (prob_markov hp0 hp1 X hX0 hRpos) ?_
    rw [div_le_iff₀ hRpos, hRpow]
    have hLn : ((2 * m : ℕ) : ℝ) + 1 ≤ n := by
      calc ((2 * m : ℕ) : ℝ) + 1 ≤ 2 * y ^ 21 := hLy
        _ ≤ y ^ 22 := by
          have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ y by linarith) (pow_pos hy0 21).le
          linarith
        _ ≤ y ^ 200 := pow_le_pow_right₀ hy1 (by norm_num)
        _ = n := hyn
    have hnbig : (1600000:ℝ) ≤ n := by
      calc (1600000:ℝ) ≤ 2 ^ 60 := by norm_num
        _ ≤ y := hy
        _ ≤ y ^ 200 := hy_big 200 (by norm_num)
        _ = n := hyn
    calc ∑ b : Bits n, weight n p b * X b
        ≤ 200000 * (n : ℝ) ^ 2 * D' ^ m * (((2 * m : ℕ) : ℝ) + 1) ^ 3 := htrace
      _ ≤ 200000 * (n : ℝ) ^ 2 * D' ^ m * (n : ℝ) ^ 3 := by gcongr
      _ = (200000 / n) * (n : ℝ) ^ 6 * D' ^ m := by first | (field_simp; ring) | field_simp
      _ ≤ (1 / 8) * (n : ℝ) ^ 6 * D' ^ m := by
          have h8 : 200000 / (n : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hn0]; linarith
          have hpos : 0 ≤ (n : ℝ) ^ 6 * D' ^ m := by positivity
          have := mul_le_mul_of_nonneg_right h8 hpos
          linarith
      _ ≤ 1 / 8 * ((1 + η) ^ (2 * m) * D' ^ m) := by
          rw [mul_assoc]; gcongr
  -- row event
  set t : ℝ := 3 * 𝒦         (d * lam) + 3 * lam with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have hP2 : prob n p (fun b => ∃ i ∈ (univ : Finset (Fin n)), t < |rowS n p b i|) ≤ 1 / 8 := by
    refine le_trans (prob_exists_le hp0 hp1 _ _) ?_
    have hrt : ∀ i : Fin n, prob n p (fun b => t < |rowS n p b i|) ≤ 2 * 𝒜        (-(3 * lam / 2)) := by
      intro i
      refine le_trans (row_tail hp0 hp1 hd0 i ht0) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply 𝒾.mpr              
      have hden : 0 < 2 * (d + t / 3) := by positivity
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
      linarith [aux_t_bound hd0.le hlam0.le ht]
    calc ∑ i ∈ (univ : Finset (Fin n)), prob n p (fun b => t < |rowS n p b i|)
        ≤ ∑ _i ∈ (univ : Finset (Fin n)), 2 * 𝒜        (-(3 * lam / 2)) := sum_le_sum (fun i _ => hrt i)
      _ = n * (2 * 𝒜        (-(3 * lam / 2))) := by
          rw [sum_const, card_univ, 𝓈               , nsmul_eq_mul]
      _ ≤ 1 / 8 := by
          have hexp1 : 𝒜        (3 * lam / 2) = n * 𝒜        (lam / 2) := by
            rw [show 3 * lam / 2 = lam + lam / 2 by ring, 𝒻           , hlam, 𝓸            hn0]
          have hexp2 : (16:ℝ) ≤ 𝒜        (lam / 2) := by
            have := 𝒽                   (lam / 2)
            have : (30:ℝ) ≤ lam := by
              rw [hlam_logy]; linarith
            linarith
          rw [𝓛           , hexp1]
          rw [show (n:ℝ) * (2 * (n * 𝒜        (lam / 2))⁻¹) = 2 / 𝒜        (lam / 2) by
            field_simp]
          rw [div_le_iff₀ (𝒰            _)]; linarith
  -- deterministic bound on the good event
  set s : ℝ := 𝒦         (D' + t) with hs
  have hs2 : s ^ 2 = D' + t := 𝓀            (by positivity)
  have hsQ : Q ≤ s := 𝓅                 (by linarith)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  set l : ℝ := 1 + 2 * η with hl
  have hl1 : 1 + 1 / s < l := by
    have : 1 / s ≤ 1 / Q := one_div_le_one_div_of_le (by linarith) hsQ
    have : 1 / Q < 15360 / Q := by
      rw [div_lt_div_iff_of_pos_right (by linarith)]; norm_num
    rw [hl]; linarith
  have hlR : R / s < l := by
    rw [div_lt_iff₀ hs0, hl, hR]
    have h1 := mul_le_mul_of_nonneg_left hsQ (show (0:ℝ) ≤ 1 + η by linarith)
    have h2 := mul_pos hη0 hs0
    linarith
  set Z : ℝ := s * (l + 1 / l + 5 * (1 / s) * l) with hZ
  have hgood : ∀ b : Bits n, ¬ (R ^ (2 * m) < X b) →
      ¬ (∃ i ∈ (univ : Finset (Fin n)), t < |rowS n p b i|) → fN n p b ≤ Z := by
    intro b hb1 hb2
    push Not at hb1 hb2
    unfold fN
    apply symNorm_le
    intro v hv
    refine thm22 (centered n p b) (centered_symm p b) (centered_diag p b) hs1
      (abs_centered_le hp0 hp1 b) (fun i => ?_) (by omega) hR0 hb1 hl1 hlR v hv
    have := rownorm_le hp0 hp1 b i
    have := hb2 i (mem_univ i)
    rw [hs2]; linarith
  -- the numbers
  have hlinv : l + 1 / l ≤ 2 + 4 * η ^ 2 := by
    rw [hl]; exact aux_linv hη0.le
  have hsη : s * η ^ 2 ≤ 46080 := by
    have hts : t ≤ 6 * D' := by
      have : 𝒦         (d * lam) ≤ D' := by
        rw [show D' = 𝒦         (D' * D') from (𝕂                  hD'0.le).symm]
        exact 𝓅                 (mul_le_mul hD'd hlamD hlam0.le hD'0.le)
      rw [ht]; linarith
    have hs3 : s ≤ 3 * Q := by
      rw [hs, show 3 * Q = 𝒦         ((3 * Q) ^ 2) from (𝓗            (by positivity)).symm]
      apply 𝓅                
      rw [mul_pow, hQ2]; linarith
    have hη2 : η ^ 2 ≤ (15360 / Q) ^ 2 := pow_le_pow_left₀ hη0.le hη_up 2
    calc s * η ^ 2 ≤ 3 * Q * (15360 / Q) ^ 2 := mul_le_mul hs3 hη2 (by positivity) (by positivity)
      _ = 3 * 15360 * (15360 / Q) := by field_simp
      _ ≤ 3 * 15360 * 1 := by
          gcongr; rw [div_le_one (by linarith)]; exact hQbig
      _ = 46080 := by norm_num
  have hsd : s ≤ 𝒦         d + 32769 * 𝒦         lam := by
    rw [hs]
    apply 𝕃.mpr               
    refine ⟨by positivity, ?_⟩
    have hsd0 := 𝓀            hd0.le
    have hsl0 := 𝓀            hlam0.le
    have hprod : 𝒦         (d * lam) = 𝒦         d * 𝒦         lam := 𝔏             hd0.le lam
    have hAl : 0 ≤ A * lam := by positivity
    have hD'le : D' ≤ d + A * lam := max_le (by linarith) (by linarith)
    rw [hA] at hD'le
    have := aux_sq_bound hd0.le hlam0.le
    rw [ht]; linarith
  have hZle : Z ≤ 2 * 𝒦         d + 65538 * 𝒦         lam + 184335 := by
    rw [hZ]
    have hl3 : l ≤ 3 := by rw [hl]; linarith
    have e1 : s * (l + 1 / l + 5 * (1 / s) * l) = s * (l + 1 / l) + 5 * l := by
      field_simp
    rw [e1]
    have : s * (l + 1 / l) ≤ s * (2 + 4 * η ^ 2) := mul_le_mul_of_nonneg_left hlinv hs0.le
    linarith
  set β : ℝ := 2 * 𝒦         d + 65538 * 𝒦         lam + 184335 with hβ
  have hPβ : prob n p (fun b => β < fN n p b) < 1 / 2 := by
    have hincl : ∀ b, β < fN n p b →
        (R ^ (2 * m) < X b ∨ ∃ i ∈ (univ : Finset (Fin n)), t < |rowS n p b i|) := by
      intro b hb
      by_contra hcon
      push Not at hcon
      have := hgood b (by push Not; exact hcon.1) (by push Not; exact hcon.2)
      linarith
    calc prob n p (fun b => β < fN n p b)
        ≤ prob n p (fun b => R ^ (2 * m) < X b ∨
            ∃ i ∈ (univ : Finset (Fin n)), t < |rowS n p b i|) := prob_mono hp0 hp1 hincl
      _ ≤ prob n p (fun b => R ^ (2 * m) < X b) +
            prob n p (fun b => ∃ i ∈ (univ : Finset (Fin n)), t < |rowS n p b i|) :=
          prob_or_le hp0 hp1 _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hP1 hP2
      _ < 1 / 2 := by norm_num
  have hmean := mean_le_of_prob hp_pos hp_lt β hPβ
  have hsl : (0.8:ℝ) ≤ 𝒦         lam := by
    rw [show (0.8:ℝ) = 𝒦         0.64 by
      rw [show (0.64:ℝ) = 0.8 ^ 2 by norm_num, 𝓗            (by norm_num)]]
    exact 𝓅                 (by linarith)
  calc ∑ b : Bits n, weight n p b * fN n p b ≤ β + 330 := hmean
    _ = 2 * 𝒦         d + 65538 * 𝒦         lam + 184665 := by rw [hβ]; ring
    _ ≤ 2 * 𝒦         ((n:ℝ) * p) + 300000 * 𝒦         (𝒪        n) := by
        rw [← hd, ← hlam]; linarith

/-- P1: the sharp expectation bound (Benaych-Georges-Bordenave-Knowles, (2.6)). -/
theorem P1 : ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n : ℕ) (p : ℝ), 2 ≤ n → 0 ≤ p → p ≤ 1 →
    1 ≤ (n:ℝ) * p → ((n:ℝ) * p) ^ 5 ≤ (n : ℝ) →
    ∑ b : Bits n, weight n p b * fN n p b ≤
      2 * 𝒦         ((n:ℝ) * p) + C1 * 𝒦         (𝒪        n) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ((2:ℝ) ^ 60) ^ 400 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  refine ⟨2 * B + 300000, by positivity, ?_⟩
  intro n p hn hp0 hp1 hd1 hd5
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlog2 := 𝓧                 
  have hlam2 : 𝒪        2 ≤ 𝒪        n := 𝓎               (by norm_num) hnR
  have hsl : (0.8:ℝ) ≤ 𝒦         (𝒪        n) := by
    rw [show (0.8:ℝ) = 𝒦         0.64 by
      rw [show (0.64:ℝ) = 0.8 ^ 2 by norm_num, 𝓗            (by norm_num)]]
    exact 𝓅                 (by linarith)
  have hsd : 0 ≤ 𝒦         ((n:ℝ) * p) := 𝓌                _
  by_cases hy : (2:ℝ) ^ 60 ≤ (n:ℝ) ^ ((1:ℝ) / 200)
  · clear hBdef
    have := P1_large n p hn hp0 hp1 hd1 hd5 hy
    have hB : 0 ≤ 2 * B * 𝒦         (𝒪        n) := by positivity
    linarith
  · push Not at hy
    -- small n: the expectation is at most n^2
    have hE : ∑ b : Bits n, weight n p b * fN n p b ≤ (n:ℝ) ^ 2 := by
      calc ∑ b : Bits n, weight n p b * fN n p b ≤ ∑ b : Bits n, weight n p b * (n:ℝ) ^ 2 :=
            sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (fN_le_sq p b hp0 hp1)
              (weight_nonneg hp0 hp1 b))
        _ = (n:ℝ) ^ 2 := by rw [← sum_mul, sum_weight, one_mul]
    have hyn : ((n:ℝ) ^ ((1:ℝ) / 200)) ^ 200 = (n:ℝ) := by
      rw [← 𝔂                , ← 𝔐             hn0.le]; norm_num
    have hy0 : 0 ≤ (n:ℝ) ^ ((1:ℝ) / 200) := 𝕎                hn0.le _
    have hn2 : (n:ℝ) ^ 2 ≤ B := by
      rw [hBdef, ← hyn, ← pow_mul]
      exact pow_le_pow_left₀ hy0 hy.le _
    clear hBdef hyn
    have h8 : (2 * B + 300000) * 0.8 ≤ (2 * B + 300000) * 𝒦         (𝒪        n) :=
      mul_le_mul_of_nonneg_left hsl (by positivity)
    have h9 : B ≤ (2 * B + 300000) * 0.8 := by linarith
    calc ∑ b : Bits n, weight n p b * fN n p b ≤ B := le_trans hE hn2
      _ ≤ (2 * B + 300000) * 𝒦         (𝒪        n) := le_trans h9 h8
      _ ≤ 2 * 𝒦         ((n:ℝ) * p) + (2 * B + 300000) * 𝒦         (𝒪        n) := by linarith

end P1proof

end OMA.P394467

namespace OMA.P394467
open OMA.S_mo_394467 Finset


theorem main_proof : type_of% @OMA.S_mo_394467.main := by
  obtain ⟨C1, hC1, hP1⟩ := P1
  refine ⟨max 16 (C1 + 500), by positivity, ?_⟩
  intro n p hn hp0 hp1
  dsimp only
  intro hd1 hd5
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp_pos : 0 < p := by
    by_contra h; push Not at h
    have : p = 0 := le_antisymm h hp0
    rw [this, mul_zero] at hd1; linarith
  have hp_lt : p < 1 := by
    by_contra h; push Not at h
    have hp' : p = 1 := le_antisymm hp1 h
    rw [hp', mul_one] at hd5
    nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2) hnR 4]
  have hd : 0 < (n:ℝ) * p := by linarith
  have hlog : 𝒪        2 ≤ 𝒪        n := 𝓎               (by norm_num) hnR
  have hlog2 := 𝓧                 
  have hsq : (0.8 : ℝ) ≤ 𝒦         (𝒪        n) := by
    rw [show (0.8:ℝ) = 𝒦         0.64 by
      rw [show (0.64:ℝ) = 0.8 ^ 2 by norm_num, 𝓗            (by norm_num)]]
    exact 𝓅                 (by linarith)
  have hC : C1 + 500 ≤ max 16 (C1 + 500) := le_max_right _ _
  have hC16 : (16:ℝ) ≤ max 16 (C1 + 500) := le_max_left _ _
  have hE := hP1 n p hn hp0 hp1 hd1 hd5
  set C := max 16 (C1 + 500) with hCdef
  set B := 2 * 𝒦         ((n:ℝ) * p) + C * 𝒦         (𝒪        n) with hB
  have hsqnn : 0 ≤ 𝒦         (𝒪        n) := 𝓌                _
  have hEB : ∑ b : Bits n, weight n p b * fN n p b + 330 ≤ B := by
    have : (C1 + 500) * 𝒦         (𝒪        n) ≤ C * 𝒦         (𝒪        n) :=
      mul_le_mul_of_nonneg_right hC hsqnn
    nlinarith
  obtain ⟨M, hM1, hM2⟩ := exists_median hp0 hp1 (fN n p)
  have hMB : M ≤ B := le_trans (median_le_mean hp_pos hp_lt M hM2) hEB
  have part2 : ∀ u : ℝ, 0 < u →
      prob n p (fun b => B + u < fN n p b) ≤ 2 * 𝒜        (-(u ^ 2) / C) := by
    intro u hu
    have hc := conc (n := n) hp_pos hp_lt M u hu.le
    have h1 : prob n p (fun b => B + u < fN n p b) ≤ prob n p (fun b => M + u ≤ fN n p b) :=
      prob_mono hp0 hp1 (fun b hb => by linarith)
    have h0 := prob_nonneg (n := n) hp0 hp1 (fun b => M + u ≤ fN n p b)
    have h2 : prob n p (fun b => M + u ≤ fN n p b) ≤ 2 * 𝒜        (-(u ^ 2) / 16) := by
      nlinarith
    have h3 : 𝒜        (-(u ^ 2) / 16) ≤ 𝒜        (-(u ^ 2) / C) := by
      apply 𝒾.mpr              
      have hCpos : 0 < C := by linarith
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) hC16
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (C1 : ℝ) * 𝒦         (𝒪        n) ≤ C * 𝒦         (𝒪        n) :=
      mul_le_mul_of_nonneg_right (by linarith) hsqnn
    show ∑ b : Bits n, weight n p b * fN n p b ≤ B
    linarith
  · intro u hu
    exact part2 u hu
  · intro u t hu ht
    have hincl : ∀ b : Bits n, B + u + t < symNorm n (lap n p b) →
        (B + u < fN n p b ∨ ∃ i ∈ (𝒥           : Finset (Fin n)), t < |rowS n p b i|) := by
      intro b hb
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      have := symNorm_lap_le p b ht.le (fun i => h2 i (𝒲               i))
      linarith
    calc prob n p (fun b => B + u + t < symNorm n (lap n p b))
        ≤ prob n p (fun b => B + u < fN n p b ∨
            ∃ i ∈ (𝒥           : Finset (Fin n)), t < |rowS n p b i|) :=
          prob_mono hp0 hp1 hincl
      _ ≤ prob n p (fun b => B + u < fN n p b) +
            prob n p (fun b => ∃ i ∈ (𝒥           : Finset (Fin n)), t < |rowS n p b i|) :=
          prob_or_le hp0 hp1 _ _
      _ ≤ 2 * 𝒜        (-(u ^ 2) / C) +
            ∑ i ∈ (𝒥           : Finset (Fin n)), prob n p (fun b => t < |rowS n p b i|) :=
          add_le_add (part2 u hu) (prob_exists_le hp0 hp1 _ _)
      _ ≤ 2 * 𝒜        (-(u ^ 2) / C) +
            ∑ _i ∈ (𝒥           : Finset (Fin n)),
              2 * 𝒜        (-(t ^ 2) / (2 * ((n:ℝ) * p + t / 3))) :=
          add_le_add le_rfl (𝒢                 (fun i _ => row_tail hp0 hp1 hd i ht))
      _ = 2 * 𝒜        (-(u ^ 2) / C) +
            2 * (n:ℝ) * 𝒜        (-(t ^ 2) / (2 * ((n:ℝ) * p + t / 3))) := by
          rw [𝓯               , 𝓰               , 𝓈               , nsmul_eq_mul]; ring

end OMA.P394467

theorem OMA.solution : type_of% @OMA.S_mo_394467.main :=
  OMA.P394467.main_proof
