import OMAStatements.S_mo_80864
open Complex renaming norm_real → 𝒻,ofReal_pow → 𝓁,ofReal_sum → 𝓍,ofReal_mul → 𝓎,ofReal_re → 𝓐,conj_ofReal → 𝓔,re_sum → 𝓖,conj_mul' → 𝓗,mul_conj' → 𝓦,mul_re → 𝓬,exp → 𝓳,re → 𝓵,ofReal_inv → 𝓶,ofReal_exp → 𝓷,real_smul → 𝓽,exp_neg → 𝔃,ext → 𝔎,sub_re → 𝔘,re_le_norm → 𝔙,re_add_im → 𝔚,one_re → 𝔛,ofReal_im → 𝔜,norm_exp → 𝔞,exp_add → 𝔟
open Complex.HadamardThreeLines renaming verticalStrip → 𝓱,verticalClosedStrip → 𝓲
open Filter renaming eventually_ge_atTop → 𝓌,mem_map → 𝓠,tendsto_atTop → 𝔲
open Finset renaming sum_congr → 𝒞,sum_nonneg → 𝒥,sum_le_sum → 𝒦,mul_sum → 𝒩,sum_comm → 𝒰,univ → 𝒳,sum_subset → 𝒴,sum_eq_single → 𝒷,sum_coe_sort → 𝒽,sum_add_distrib → 𝓀,sum_mul → 𝓂,subset_union_right → 𝓅,mem_univ → 𝓆,single_le_sum → 𝓇,subset_union_left → 𝓈,sum_eq_zero → 𝓊,sum_insert → 𝓘,induction_on → 𝓢,sum_const → 𝓩,card_univ → 𝓪,mem_insert_of_mem → 𝓮,mem_insert_self → 𝓰,sum_product → 𝓻,mem_product → 𝓼,sum_ite_eq → 𝓿,sum_attach → 𝔀,sum_sub_distrib → 𝔮,sum_apply → 𝔯,mem_union → 𝔰,mem_singleton → 𝔱
open Fintype renaming sum_prod_type → 𝒲,card → 𝒹,sum_equiv → 𝓺,equivFinOfCardEq → 𝔖,card_fin → 𝔗
open List renaming isChain_cons_cons → 𝓴,length_nil → 𝔷,length_cons → 𝔸,isChain_singleton → 𝔹,isChain_nil → 𝔾,head?_cons → 𝕀
open Matrix renaming toEuclideanLin → 𝒜,conjTranspose_conjTranspose → 𝒵,toLpLin_apply → 𝒶,conjTranspose_apply → 𝓃,isHermitian_mul_conjTranspose_self → 𝓋,mulVec → 𝓑,of → 𝓚,trace_smul → 𝓧,mul_apply → 𝓨,conjTranspose_smul → 𝓭,smul_apply → 𝓾,sum_apply → 𝔁,add_apply → 𝔂,of_apply → 𝔇,trace → 𝔍,trace_mul_comm → 𝔢,trace_conjTranspose → 𝔣,toLin → 𝔤,single_apply → 𝔥,single → 𝔦,posSemidef_self_mul_conjTranspose → 𝔧,mul_assoc → 𝔨,mulVec_mulVec → 𝔩,diag_apply → 𝔪,diag → 𝔫,conjTranspose_mul → 𝔬,conjTranspose_add → 𝔭
open Real renaming sqrt → 𝒢,sum_mul_le_sqrt_mul_sqrt → 𝒪,sqrt_le_sqrt → 𝒬,mul_self_sqrt → 𝒯,sqrt_nonneg → 𝒱,sqrt_sq → 𝒸,sq_sqrt → 𝒾,norm_of_nonneg → 𝒿,rpow_mul → 𝓒,rpow_pos_of_pos → 𝓓,rpow_natCast → 𝓙,log → 𝓛,rpow_le_one_of_one_le_of_nonpos → 𝓣,sqrt_mul → 𝓥,rpow_le_rpow_of_exponent_ge → 𝓫,sqrt_pos → 𝓯,rpow_def_of_pos → 𝓸,rpow_neg_one → 𝔄,le_norm_self → 𝔅,sqrt_one → 𝔐,exp_log → 𝔑,sqrt_eq_zero → 𝔳,norm_eq_abs → 𝔴,exp_add → 𝔵,div_sqrt → 𝔶
open Set renaming range → 𝓜,ofPred_forall → 𝔈,univ → 𝔏


namespace MO80864Disproof

noncomputable section

open OMA.S_mo_80864 Filter Topology
open scoped TensorProduct InnerProductSpace ComplexOrder Matrix BigOperators

-- Section 1: Finite-dimensional Pisier row-column decomposition

section FinPisier

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

abbrev Euc (κ : Type*) := EuclideanSpace ℂ κ

def ColBound {m : ℕ} (A : Fin m → Matrix κ κ ℂ) (r : ℝ) : Prop :=
  ∀ v : Euc κ, (∑ i, ‖𝒜                     (A i) v‖ ^ 2) ≤ r ^ 2 * ‖v‖ ^ 2

def RowBound {m : ℕ} (B : Fin m → Matrix κ κ ℂ) (r : ℝ) : Prop :=
  ∀ v : Euc κ, (∑ i, ‖𝒜                     (B i)ᴴ v‖ ^ 2) ≤ r ^ 2 * ‖v‖ ^ 2

def hsNormSq (K : Matrix κ κ ℂ) : ℝ :=
  ∑ p : κ, ∑ q : κ, ‖K p q‖ ^ 2

omit [DecidableEq κ] in
lemma hsNormSq_nonneg (K : Matrix κ κ ℂ) : 0 ≤ hsNormSq K :=
  𝒥                 fun _ _ => 𝒥                 fun _ _ => sq_nonneg _

lemma entry_norm_le_of_colBound {m : ℕ} {A : Fin m → Matrix κ κ ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hA : ColBound A r) (i : Fin m) (p q : κ) : ‖A i p q‖ ≤ r := by
  have hv := hA (EuclideanSpace.single q 1)
  have h1 : ‖A i p q‖ ^ 2 ≤ ‖𝒜                     (A i) (EuclideanSpace.single q 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsingle : ‖(𝒜                     (A i) (EuclideanSpace.single q 1)).ofLp p‖ ^ 2 ≤
        ∑ x : κ, ‖(𝒜                     (A i) (EuclideanSpace.single q 1)).ofLp x‖ ^ 2 :=
      𝓇                    (f := fun x => ‖(𝒜                     (A i) (EuclideanSpace.single q 1)).ofLp x‖ ^ 2) (fun _ _ => sq_nonneg _) (𝓆               p)
    have hent : (𝒜                     (A i) (EuclideanSpace.single q 1)).ofLp p = A i p q := by
      simp [𝒜                    , 𝒶                   ]
    rwa [hent] at hsingle
  have h3 : ‖A i p q‖ ^ 2 ≤ r ^ 2 := by
    have hsum : ‖𝒜                     (A i) (EuclideanSpace.single q 1)‖ ^ 2 ≤
        ∑ j, ‖𝒜                     (A j) (EuclideanSpace.single q 1)‖ ^ 2 :=
      𝓇                    (f := fun j => ‖𝒜                     (A j) (EuclideanSpace.single q 1)‖ ^ 2) (fun _ _ => sq_nonneg _) (𝓆               i)
    have hnorm : ‖(EuclideanSpace.single q (1 : ℂ) : Euc κ)‖ = 1 := by simp
    rw [hnorm, one_pow, mul_one] at hv
    linarith [h1, hsum, hv]
  exact le_of_sq_le_sq h3 hr

lemma entry_norm_le_of_rowBound {m : ℕ} {B : Fin m → Matrix κ κ ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hB : RowBound B r) (i : Fin m) (p q : κ) : ‖B i p q‖ ≤ r := by
  have h := entry_norm_le_of_colBound hr hB i q p
  simpa [𝓃                         ] using h

def pisierSet (κ : Type*) [Fintype κ] [DecidableEq κ] (m : ℕ) (R : ℝ) :
    Set (Fin m → Matrix κ κ ℂ) :=
  {Y | ∃ (A B : Fin m → Matrix κ κ ℂ) (r₁ r₂ : ℝ),
    0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ + r₂ ≤ R ∧ (∀ i, A i + B i = Y i) ∧
    ColBound A r₁ ∧ RowBound B r₂}

lemma zero_mem_pisierSet (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (0 : Fin m → Matrix κ κ ℂ) ∈ pisierSet κ m R :=
  ⟨0, 0, 0, 0, le_rfl, le_rfl, by linarith, fun _ => by simp,
    fun v => by simp,
    fun v => by simp⟩

lemma convex_pisierSet (m : ℕ) (R : ℝ) : Convex ℝ (pisierSet κ m R) := by
  rintro Y₁ ⟨A₁, B₁, r₁, r₂, hr₁, hr₂, hr, hY₁, hA₁, hB₁⟩
    Y₂ ⟨A₂, B₂, s₁, s₂, hs₁, hs₂, hs, hY₂, hA₂, hB₂⟩ t u ht hu htu
  refine ⟨fun i => (t : ℂ) • A₁ i + (u : ℂ) • A₂ i,
    fun i => (t : ℂ) • B₁ i + (u : ℂ) • B₂ i,
    t * r₁ + u * s₁, t * r₂ + u * s₂,
    by positivity, by positivity, by nlinarith, fun i => ?_, ?_, ?_⟩
  · ext p q
    simp only [Pi.add_apply, Pi.smul_apply, 𝔂               , 𝓾                ,
      𝓽                , ← hY₁ i, ← hY₂ i]
    ring
  · intro v
    have htri : ∀ i, ‖𝒜                     ((t : ℂ) • A₁ i + (u : ℂ) • A₂ i) v‖ ^ 2 ≤
        (t * ‖𝒜                     (A₁ i) v‖ + u * ‖𝒜                     (A₂ i) v‖) ^ 2 := by
      intro i
      gcongr
      calc ‖𝒜                     ((t : ℂ) • A₁ i + (u : ℂ) • A₂ i) v‖
          = ‖(t : ℂ) • 𝒜                     (A₁ i) v +
              (u : ℂ) • 𝒜                     (A₂ i) v‖ := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        _ ≤ ‖(t : ℂ) • 𝒜                     (A₁ i) v‖ +
            ‖(u : ℂ) • 𝒜                     (A₂ i) v‖ := norm_add_le _ _
        _ = t * ‖𝒜                     (A₁ i) v‖ + u * ‖𝒜                     (A₂ i) v‖ := by
            simp [norm_smul, abs_of_nonneg ht, abs_of_nonneg hu]
    have hcs := 𝒪                             𝒳          
      (fun i => ‖𝒜                     (A₁ i) v‖)
      (fun i => ‖𝒜                     (A₂ i) v‖)
    have hc1 : 𝒢         (∑ i, ‖𝒜                     (A₁ i) v‖ ^ 2) ≤ r₁ * ‖v‖ := by
      rw [← 𝒸            (by positivity : 0 ≤ r₁ * ‖v‖)]
      exact 𝒬                 (by linarith [hA₁ v])
    have hc2 : 𝒢         (∑ i, ‖𝒜                     (A₂ i) v‖ ^ 2) ≤ s₁ * ‖v‖ := by
      rw [← 𝒸            (by positivity : 0 ≤ s₁ * ‖v‖)]
      exact 𝒬                 (by linarith [hA₂ v])
    have hcross : ∑ i, ‖𝒜                     (A₁ i) v‖ * ‖𝒜                     (A₂ i) v‖ ≤
        (r₁ * ‖v‖) * (s₁ * ‖v‖) :=
      hcs.trans (mul_le_mul hc1 hc2 (𝒱                _) (by positivity))
    calc ∑ i, ‖𝒜                     ((t : ℂ) • A₁ i + (u : ℂ) • A₂ i) v‖ ^ 2
        ≤ ∑ i, (t * ‖𝒜                     (A₁ i) v‖ + u * ‖𝒜                     (A₂ i) v‖) ^ 2 :=
          𝒦                 fun i _ => htri i
      _ = t ^ 2 * (∑ i, ‖𝒜                     (A₁ i) v‖ ^ 2) +
          u ^ 2 * (∑ i, ‖𝒜                     (A₂ i) v‖ ^ 2) +
          2 * t * u * (∑ i, ‖𝒜                     (A₁ i) v‖ *
            ‖𝒜                     (A₂ i) v‖) := by
          have hpt : ∀ i, (t * ‖𝒜                     (A₁ i) v‖ + u * ‖𝒜                     (A₂ i) v‖) ^ 2 =
              t ^ 2 * ‖𝒜                     (A₁ i) v‖ ^ 2 + u ^ 2 * ‖𝒜                     (A₂ i) v‖ ^ 2 +
              2 * t * u * (‖𝒜                     (A₁ i) v‖ * ‖𝒜                     (A₂ i) v‖) :=
            fun _ => by ring
          simp_rw [hpt, 𝓀                     , ← 𝒩             ]
      _ ≤ t ^ 2 * (r₁ ^ 2 * ‖v‖ ^ 2) + u ^ 2 * (s₁ ^ 2 * ‖v‖ ^ 2) +
          2 * t * u * ((r₁ * ‖v‖) * (s₁ * ‖v‖)) := by
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hA₁ v) (sq_nonneg t))
            (mul_le_mul_of_nonneg_left (hA₂ v) (sq_nonneg u)))
            (mul_le_mul_of_nonneg_left hcross (by positivity))
      _ = (t * r₁ + u * s₁) ^ 2 * ‖v‖ ^ 2 := by ring
  · intro v
    have htri : ∀ i, ‖𝒜                     ((t : ℂ) • B₁ i + (u : ℂ) • B₂ i)ᴴ v‖ ^ 2 ≤
        (t * ‖𝒜                     (B₁ i)ᴴ v‖ + u * ‖𝒜                     (B₂ i)ᴴ v‖) ^ 2 := by
      intro i
      gcongr
      have hct : ((t : ℂ) • B₁ i + (u : ℂ) • B₂ i)ᴴ = (t : ℂ) • (B₁ i)ᴴ + (u : ℂ) • (B₂ i)ᴴ := by
        simp [𝔭                       , 𝓭                        ]
      rw [hct]
      calc ‖𝒜                     ((t : ℂ) • (B₁ i)ᴴ + (u : ℂ) • (B₂ i)ᴴ) v‖
          = ‖(t : ℂ) • 𝒜                     (B₁ i)ᴴ v +
              (u : ℂ) • 𝒜                     (B₂ i)ᴴ v‖ := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        _ ≤ ‖(t : ℂ) • 𝒜                     (B₁ i)ᴴ v‖ +
            ‖(u : ℂ) • 𝒜                     (B₂ i)ᴴ v‖ := norm_add_le _ _
        _ = t * ‖𝒜                     (B₁ i)ᴴ v‖ + u * ‖𝒜                     (B₂ i)ᴴ v‖ := by
            simp [norm_smul, abs_of_nonneg ht, abs_of_nonneg hu]
    have hcs := 𝒪                             𝒳          
      (fun i => ‖𝒜                     (B₁ i)ᴴ v‖)
      (fun i => ‖𝒜                     (B₂ i)ᴴ v‖)
    have hc1 : 𝒢         (∑ i, ‖𝒜                     (B₁ i)ᴴ v‖ ^ 2) ≤ r₂ * ‖v‖ := by
      rw [← 𝒸            (by positivity : 0 ≤ r₂ * ‖v‖)]
      exact 𝒬                 (by linarith [hB₁ v])
    have hc2 : 𝒢         (∑ i, ‖𝒜                     (B₂ i)ᴴ v‖ ^ 2) ≤ s₂ * ‖v‖ := by
      rw [← 𝒸            (by positivity : 0 ≤ s₂ * ‖v‖)]
      exact 𝒬                 (by linarith [hB₂ v])
    have hcross : ∑ i, ‖𝒜                     (B₁ i)ᴴ v‖ * ‖𝒜                     (B₂ i)ᴴ v‖ ≤
        (r₂ * ‖v‖) * (s₂ * ‖v‖) :=
      hcs.trans (mul_le_mul hc1 hc2 (𝒱                _) (by positivity))
    calc ∑ i, ‖𝒜                     ((t : ℂ) • B₁ i + (u : ℂ) • B₂ i)ᴴ v‖ ^ 2
        ≤ ∑ i, (t * ‖𝒜                     (B₁ i)ᴴ v‖ + u * ‖𝒜                     (B₂ i)ᴴ v‖) ^ 2 :=
          𝒦                 fun i _ => htri i
      _ = t ^ 2 * (∑ i, ‖𝒜                     (B₁ i)ᴴ v‖ ^ 2) +
          u ^ 2 * (∑ i, ‖𝒜                     (B₂ i)ᴴ v‖ ^ 2) +
          2 * t * u * (∑ i, ‖𝒜                     (B₁ i)ᴴ v‖ *
            ‖𝒜                     (B₂ i)ᴴ v‖) := by
          have hpt : ∀ i, (t * ‖𝒜                     (B₁ i)ᴴ v‖ + u * ‖𝒜                     (B₂ i)ᴴ v‖) ^ 2 =
              t ^ 2 * ‖𝒜                     (B₁ i)ᴴ v‖ ^ 2 + u ^ 2 * ‖𝒜                     (B₂ i)ᴴ v‖ ^ 2 +
              2 * t * u * (‖𝒜                     (B₁ i)ᴴ v‖ * ‖𝒜                     (B₂ i)ᴴ v‖) :=
            fun _ => by ring
          simp_rw [hpt, 𝓀                     , ← 𝒩             ]
      _ ≤ t ^ 2 * (r₂ ^ 2 * ‖v‖ ^ 2) + u ^ 2 * (s₂ ^ 2 * ‖v‖ ^ 2) +
          2 * t * u * ((r₂ * ‖v‖) * (s₂ * ‖v‖)) := by
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hB₁ v) (sq_nonneg t))
            (mul_le_mul_of_nonneg_left (hB₂ v) (sq_nonneg u)))
            (mul_le_mul_of_nonneg_left hcross (by positivity))
      _ = (t * r₂ + u * s₂) ^ 2 * ‖v‖ ^ 2 := by ring

lemma isCompact_pisierSet (m : ℕ) {R : ℝ} (_hR : 0 ≤ R) :
    IsCompact (pisierSet κ m R) := by
  let param := {x : (Fin m → Matrix κ κ ℂ) × (Fin m → Matrix κ κ ℂ) × ℝ × ℝ |
    0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.2.2.1 + x.2.2.2 ≤ R ∧
    (∀ i p q, ‖x.1 i p q‖ ≤ R) ∧ (∀ i p q, ‖x.2.1 i p q‖ ≤ R) ∧
    ColBound x.1 x.2.2.1 ∧ RowBound x.2.1 x.2.2.2}
  have hclosed : IsClosed param := by
    let T := (Fin m → Matrix κ κ ℂ) × (Fin m → Matrix κ κ ℂ) × ℝ × ℝ
    have h1a : IsClosed {x : T | 0 ≤ x.2.2.1} := isClosed_le continuous_const (by fun_prop)
    have h1b : IsClosed {x : T | 0 ≤ x.2.2.2} := isClosed_le continuous_const (by fun_prop)
    have h1c : IsClosed {x : T | x.2.2.1 + x.2.2.2 ≤ R} := isClosed_le (by fun_prop) continuous_const
    have h1 : IsClosed {x : T | 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.2.2.1 + x.2.2.2 ≤ R} :=
      h1a.inter (h1b.inter h1c)
    have h2 : IsClosed {x : (Fin m → Matrix κ κ ℂ) × (Fin m → Matrix κ κ ℂ) × ℝ × ℝ |
        ∀ i p q, ‖x.1 i p q‖ ≤ R} := by
      simp_rw [𝔈                ]
      exact isClosed_iInter fun i => isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {x : (Fin m → Matrix κ κ ℂ) × (Fin m → Matrix κ κ ℂ) × ℝ × ℝ |
        ∀ i p q, ‖x.2.1 i p q‖ ≤ R} := by
      simp_rw [𝔈                ]
      exact isClosed_iInter fun i => isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_le (by fun_prop) continuous_const
    have hnorm_cont : ∀ v : Euc κ, Continuous (fun M : Matrix κ κ ℂ => ‖𝒜                     M v‖ ^ 2) := by
      intro v
      have heq : (fun M : Matrix κ κ ℂ => ‖𝒜                     M v‖ ^ 2) =
          fun M => ∑ p : κ, ‖∑ q : κ, M p q * v.ofLp q‖ ^ 2 := by
        ext M; rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [heq]; fun_prop
    have hct_cont : Continuous (fun M : Matrix κ κ ℂ => Mᴴ) :=
      continuous_pi fun p => continuous_pi fun q => continuous_star.comp ((continuous_apply p).comp (continuous_apply q))
    have h4 : IsClosed {x : T | ColBound x.1 x.2.2.1} := by
      have heq4 : {x : T | ColBound x.1 x.2.2.1} =
          ⋂ v : Euc κ, {x : T | (∑ i, ‖𝒜                     (x.1 i) v‖ ^ 2) ≤ x.2.2.1 ^ 2 * ‖v‖ ^ 2} := by
        ext x; simp [ColBound]
      rw [heq4]
      refine isClosed_iInter fun v => isClosed_le ?_ (by fun_prop)
      exact continuous_finsetSum _ fun i _ => (hnorm_cont v).comp ((continuous_apply i).comp continuous_fst)
    have h5 : IsClosed {x : T | RowBound x.2.1 x.2.2.2} := by
      have heq5 : {x : T | RowBound x.2.1 x.2.2.2} =
          ⋂ v : Euc κ, {x : T | (∑ i, ‖𝒜                     (x.2.1 i)ᴴ v‖ ^ 2) ≤ x.2.2.2 ^ 2 * ‖v‖ ^ 2} := by
        ext x; simp [RowBound]
      rw [heq5]
      refine isClosed_iInter fun v => isClosed_le ?_ (by fun_prop)
      exact continuous_finsetSum _ fun i _ =>
        ((hnorm_cont v).comp hct_cont).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    convert h1.inter (h2.inter (h3.inter (h4.inter h5))) using 1
    ext x
    exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨a, b, c⟩, d, e, f, g⟩,
      fun ⟨⟨a, b, c⟩, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
  have hcomp : IsCompact param := by
    let boxM : Set (Fin m → Matrix κ κ ℂ) :=
      Set.pi 𝔏        fun _ => Set.pi 𝔏        fun _ => Set.pi 𝔏        fun _ =>
        Metric.closedBall (0 : ℂ) R
    have hcM : IsCompact boxM :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_closedBall (0 : ℂ) R
    have hcI : IsCompact (Set.Icc (0 : ℝ) R) := isCompact_Icc
    refine (hcM.prod (hcM.prod (hcI.prod hcI))).of_isClosed_subset hclosed ?_
    rintro ⟨A, B, r₁, r₂⟩ ⟨hr1, hr2, hr, hb1, hb2, _, _⟩
    refine ⟨fun i _ p _ q _ => by simpa using hb1 i p q,
      fun i _ p _ q _ => by simpa using hb2 i p q,
      ⟨hr1, by linarith⟩, ⟨hr2, by linarith⟩⟩
  have himg : pisierSet κ m R = (fun x => x.1 + x.2.1) '' param := by
    ext Y; constructor
    · rintro ⟨A, B, r₁, r₂, hr₁, hr₂, hr, hY, hA, hB⟩
      refine ⟨(A, B, r₁, r₂), ⟨hr₁, hr₂, hr,
        fun i p q => (entry_norm_le_of_colBound hr₁ hA i p q).trans (by linarith),
        fun i p q => (entry_norm_le_of_rowBound hr₂ hB i p q).trans (by linarith),
        hA, hB⟩, funext hY⟩
    · rintro ⟨⟨A, B, r₁, r₂⟩, ⟨hr₁, hr₂, hr, _, _, hA, hB⟩, rfl⟩
      exact ⟨A, B, r₁, r₂, hr₁, hr₂, hr, fun _ => rfl, hA, hB⟩
  rw [himg]
  exact hcomp.image (by fun_prop)

/-- Represent a real-linear functional on `Fin m → Matrix κ κ ℂ` by trace pairing. -/
lemma dual_trace_repr {m : ℕ} (φ : (Fin m → Matrix κ κ ℂ) →L[ℝ] ℝ) :
    ∃ B : Fin m → Matrix κ κ ℂ, ∀ Z, φ Z = (∑ i, (B i * Z i).trace).re := by
  let singleMat (i : Fin m) (q p : κ) (c : ℂ) : Fin m → Matrix κ κ ℂ :=
    Pi.single i (𝔦             q p c)
  let W : Fin m → Matrix κ κ ℂ := fun i p q =>
    ⟨φ (singleMat i q p 1), -φ (singleMat i q p Complex.I)⟩
  refine ⟨W, fun Z => ?_⟩
  have hZ : Z = ∑ i : Fin m, ∑ q : κ, ∑ p : κ,
      ((Z i q p).re • singleMat i q p 1 + (Z i q p).im • singleMat i q p Complex.I) := by
    ext i q p
    have hsm : ∀ (j : Fin m) (a b : κ) (c : ℂ),
        singleMat j a b c i q p = if i = j then (if a = q ∧ b = p then c else 0) else 0 := by
      intro j a b c
      simp only [singleMat, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp [𝔥                  , eq_comm]
      · simp [Ne.symm hij]
    simp only [𝔯               , 𝔁               , 𝔂               , Pi.add_apply,
      Pi.smul_apply, 𝓾                , hsm, 𝓽                ]
    rw [𝒷                    i (by intro j _ hj; simp [Ne.symm hj]) (by simp)]
    rw [𝒷                    q (by intro j _ hj; simp [hj]) (by simp)]
    rw [𝒷                    p (by intro j _ hj; simp [hj]) (by simp)]
    simp [𝔚                ]
  conv_lhs => rw [hZ]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, 𝓖             , 𝔍           ,
    𝔪                ]
  refine 𝒞                rfl fun i _ => ?_
  rw [𝒰              ]
  refine 𝒞                rfl fun p _ => ?_
  have hmul : (W i * Z i) p p = ∑ q, W i p q * Z i q p := 𝓨               
  change _ = ((W i * Z i) p p).re
  rw [hmul, 𝓖             ]
  refine 𝒞                rfl fun q _ => ?_
  rw [𝓬             ]; dsimp only [W, 𝔇              ]; ring

lemma inner_toEuclideanLin_adj (M : Matrix κ κ ℂ) (u v : Euc κ) :
    ⟪𝒜                     Mᴴ u, v⟫_ℂ = ⟪u, 𝒜                     M v⟫_ℂ := by
  have hl : ⟪𝒜                     Mᴴ u, v⟫_ℂ = ∑ q, ∑ p, v.ofLp q * M p q * star (u.ofLp p) := by
    simp only [𝒜                    , 𝒶                   , EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, 𝓑            , 𝓃                         ,
      Pi.star_apply, star_sum, star_mul, star_star, 𝒩             ]
    exact 𝒞                rfl fun q _ => 𝒞                rfl fun p _ => by ring
  have hr : ⟪u, 𝒜                     M v⟫_ℂ = ∑ p, ∑ q, v.ofLp q * M p q * star (u.ofLp p) := by
    simp only [𝒜                    , 𝒶                   , EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, 𝓑            , Pi.star_apply, 𝓂             ]
    exact 𝒞                rfl fun p _ => 𝒞                rfl fun q _ => by ring
  rw [hl, hr, 𝒰              ]

lemma toEuclideanLin_mul (M N : Matrix κ κ ℂ) (v : Euc κ) :
    𝒜                     (M * N) v = 𝒜                     M (𝒜                     N v) := by
  simp [𝒜                    , 𝒶                   , 𝔩                   ]

lemma isHermitian_toEuclideanLin_eigenvector {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (p : κ) :
    𝒜                     M (hM.eigenvectorBasis p) =
      (hM.eigenvalues p : ℂ) • hM.eigenvectorBasis p := by
  ext r
  simpa [𝒜                    , 𝒶                   ] using
    congr_fun (hM.mulVec_eigenvectorBasis p) r

lemma matrix_trace_orthonormal (e : OrthonormalBasis κ ℂ (Euc κ)) (M : Matrix κ κ ℂ) :
    M.trace = ∑ p, ⟪e p, 𝒜                     M (e p)⟫_ℂ := by
  have horth2 : ∀ r s, ∑ p, star ((e p).ofLp r) * (e p).ofLp s = if r = s then 1 else 0 := by
    intro r s
    have h := e.sum_inner_mul_inner (EuclideanSpace.single s 1) (EuclideanSpace.single r 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      one_mul, star_one, starRingEnd_apply] at h
    rw [show (∑ p, star ((e p).ofLp r) * (e p).ofLp s) =
      ∑ p, (e p).ofLp s * star ((e p).ofLp r) from
      𝒞                rfl fun _ _ => mul_comm _ _, h, PiLp.single_apply]
    by_cases hrs : r = s <;> simp [hrs]
  have h1 : ∀ p, ⟪e p, 𝒜                     M (e p)⟫_ℂ =
      ∑ r, ∑ s, M r s * (star ((e p).ofLp r) * (e p).ofLp s) := by
    intro p
    simp only [𝒜                    , 𝒶                   , EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, 𝓑            , Pi.star_apply, 𝓂             ]
    exact 𝒞                rfl fun r _ => 𝒞                rfl fun s _ => by ring
  symm
  simp_rw [h1]
  rw [𝒰              ]
  calc ∑ r, ∑ p, ∑ s, M r s * (star ((e p).ofLp r) * (e p).ofLp s)
      = ∑ r, ∑ s, M r s * (∑ p, star ((e p).ofLp r) * (e p).ofLp s) :=
        𝒞                rfl fun r _ => by
          rw [𝒰              ]
          exact 𝒞                rfl fun s _ => (𝒩              _ _ _).symm
    _ = ∑ r, M r r := by simp only [horth2, mul_ite, mul_one, mul_zero, 𝓿                , 𝓆              , ↓reduceIte]
    _ = M.trace := rfl

omit [Fintype κ] [DecidableEq κ] in
lemma isHermitian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix κ κ ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using 𝓢                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝓘                 ha]
    exact (hf a (𝓰                      a s)).add
      (ih fun i hi => hf i (𝓮                        hi))

omit [Fintype κ] [DecidableEq κ] in
lemma posSemidef_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix κ κ ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using 𝓢                   with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [𝓘                 ha]
    exact (hf a (𝓰                      a s)).add
      (ih fun i hi => hf i (𝓮                        hi))

/-- Trace-square-root bound from column duality. -/
lemma trace_sqrt_le_one_of_col_dual {m : ℕ} (b : Fin m → Matrix κ κ ℂ)
    (hcol : ∀ A : Fin m → Matrix κ κ ℂ, ColBound A 1 → ‖∑ i, (b i * A i).trace‖ ≤ 1) :
    let hS : (∑ i, b i * (b i)ᴴ).IsHermitian :=
      isHermitian_finset_sum 𝒳           _ fun i _ => 𝓋                                         (b i)
    (∀ p, 0 ≤ hS.eigenvalues p) ∧ (∑ p : κ, 𝒢         (hS.eigenvalues p)) ≤ 1 := by
  intro hS
  have hpsd : (∑ i, b i * (b i)ᴴ).PosSemidef :=
    posSemidef_finset_sum 𝒳           _ fun i _ => 𝔧                                        (b i)
  have hev : ∀ p, 0 ≤ hS.eigenvalues p := hpsd.eigenvalues_nonneg
  refine ⟨hev, ?_⟩
  let e := hS.eigenvectorBasis
  have hsum_b : ∀ p, ∑ i, ‖𝒜                     (b i)ᴴ (e p)‖ ^ 2 = hS.eigenvalues p := by
    intro p
    have h1 : ∀ i, (‖𝒜                     (b i)ᴴ (e p)‖ ^ 2 : ℂ) =
        ⟪e p, 𝒜                     (b i * (b i)ᴴ) (e p)⟫_ℂ := by
      intro i
      have hadj : ⟪𝒜                     (b i)ᴴ (e p), 𝒜                     (b i)ᴴ (e p)⟫_ℂ =
          ⟪e p, 𝒜                     (b i * (b i)ᴴ) (e p)⟫_ℂ := by
        rw [inner_toEuclideanLin_adj, ← toEuclideanLin_mul]
      rw [← hadj, inner_self_eq_norm_sq_to_K]; simp
    have h2 : (∑ i, (‖𝒜                     (b i)ᴴ (e p)‖ ^ 2 : ℂ)) =
        ⟪e p, 𝒜                     (∑ i, b i * (b i)ᴴ) (e p)⟫_ℂ := by
      simp_rw [h1]
      rw [map_sum, LinearMap.sum_apply, inner_sum]
    have h3 : 𝒜                     (∑ i, b i * (b i)ᴴ) (e p) =
        (hS.eigenvalues p : ℂ) • e p := by
      exact isHermitian_toEuclideanLin_eigenvector hS p
    rw [h3, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal p p, if_pos rfl, mul_one] at h2
    exact_mod_cast h2
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (∑ p : κ, hS.eigenvalues p / 𝒢         (hS.eigenvalues p + ε)) ≤ 1 := by
    intro ε hε
    let Dinv : Euc κ →ₗ[ℂ] Euc κ :=
      e.toBasis.constr ℂ fun p => ((𝒢         (hS.eigenvalues p + ε) : ℂ)⁻¹) • e p
    let A : Fin m → Matrix κ κ ℂ := fun i =>
      LinearMap.toMatrix (EuclideanSpace.basisFun κ ℂ).toBasis
        (EuclideanSpace.basisFun κ ℂ).toBasis ((𝒜                     (b i)ᴴ).comp Dinv)
    have hA_apply : ∀ i v, 𝒜                     (A i) v =
        𝒜                     (b i)ᴴ (Dinv v) := by
      intro i v
      change 𝔤            (EuclideanSpace.basisFun κ ℂ).toBasis
        (EuclideanSpace.basisFun κ ℂ).toBasis (A i) v = _
      simp [A]
    have hDinv_e : ∀ p, Dinv (e p) = ((𝒢         (hS.eigenvalues p + ε) : ℂ)⁻¹) • e p :=
      fun p => e.toBasis.constr_basis ℂ _ p
    have hA_col : ColBound A 1 := by
      intro v
      have hv : v = ∑ p, ⟪e p, v⟫_ℂ • e p := (e.sum_repr' v).symm
      have hDv : Dinv v = ∑ p, (⟪e p, v⟫_ℂ * (𝒢         (hS.eigenvalues p + ε) : ℂ)⁻¹) • e p := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul, hDinv_e, smul_smul]
      have horth : ∑ i, ‖𝒜                     (A i) v‖ ^ 2 =
          ∑ p, ‖⟪e p, v⟫_ℂ‖ ^ 2 * (hS.eigenvalues p / (hS.eigenvalues p + ε)) := by
        have hstep : (∑ i, (‖𝒜                     (A i) v‖ ^ 2 : ℂ)) =
            ⟪Dinv v, 𝒜                     (∑ i, b i * (b i)ᴴ) (Dinv v)⟫_ℂ := by
          simp_rw [hA_apply]
          rw [map_sum, LinearMap.sum_apply, inner_sum]
          refine 𝒞                rfl fun i _ => ?_
          rw [toEuclideanLin_mul, ← inner_toEuclideanLin_adj, inner_self_eq_norm_sq_to_K]
          rfl
        have hSD : 𝒜                     (∑ i, b i * (b i)ᴴ) (Dinv v) =
            ∑ p, ((hS.eigenvalues p : ℂ) *
              (⟪e p, v⟫_ℂ * (𝒢         (hS.eigenvalues p + ε) : ℂ)⁻¹)) • e p := by
          rw [hDv, map_sum]
          refine 𝒞                rfl fun p _ => ?_
          rw [map_smul]
          have h3 : 𝒜                     (∑ i, b i * (b i)ᴴ) (e p) =
              (hS.eigenvalues p : ℂ) • e p := by
            exact isHermitian_toEuclideanLin_eigenvector hS p
          rw [h3, smul_smul, mul_comm]
        rw [hSD] at hstep
        rw [hDv, sum_inner] at hstep
        simp only [inner_sum, inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero,
          𝓿                , 𝓆              , ↓reduceIte] at hstep
        have hrhs : (∑ x : κ, starRingEnd ℂ (⟪e x, v⟫_ℂ * (↑√(hS.eigenvalues x + ε))⁻¹) *
            (↑(hS.eigenvalues x) * (⟪e x, v⟫_ℂ * (↑√(hS.eigenvalues x + ε))⁻¹))).re =
            ∑ p : κ, ‖⟪e p, v⟫_ℂ‖ ^ 2 * (hS.eigenvalues p / (hS.eigenvalues p + ε)) := by
          rw [𝓖             ]
          refine 𝒞                rfl fun p _ => ?_
          have hpos : 0 < hS.eigenvalues p + ε := by linarith [hev p]
          have hsq : 𝒢         (hS.eigenvalues p + ε) * 𝒢         (hS.eigenvalues p + ε) =
              hS.eigenvalues p + ε := 𝒯                  hpos.le
          have hc : starRingEnd ℂ (⟪e p, v⟫_ℂ * (↑√(hS.eigenvalues p + ε))⁻¹) *
              (↑(hS.eigenvalues p) * (⟪e p, v⟫_ℂ * (↑√(hS.eigenvalues p + ε))⁻¹)) =
              ((‖⟪e p, v⟫_ℂ‖ ^ 2 * (hS.eigenvalues p / (hS.eigenvalues p + ε)) : ℝ) : ℂ) := by
            simp only [map_mul, map_inv₀, 𝓔                  ]
            have hmul : starRingEnd ℂ ⟪e p, v⟫_ℂ * ⟪e p, v⟫_ℂ = ((‖⟪e p, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              simpa using 𝓗                 ⟪e p, v⟫_ℂ
            calc starRingEnd ℂ ⟪e p, v⟫_ℂ * (↑√(hS.eigenvalues p + ε))⁻¹ *
                  (↑(hS.eigenvalues p) * (⟪e p, v⟫_ℂ * (↑√(hS.eigenvalues p + ε))⁻¹))
                = (starRingEnd ℂ ⟪e p, v⟫_ℂ * ⟪e p, v⟫_ℂ) *
                  (↑(hS.eigenvalues p) * ((↑√(hS.eigenvalues p + ε))⁻¹ *
                    (↑√(hS.eigenvalues p + ε))⁻¹)) := by ring
              _ = ((‖⟪e p, v⟫_ℂ‖ ^ 2 * (hS.eigenvalues p / (hS.eigenvalues p + ε)) : ℝ) : ℂ) := by
                  rw [hmul, ← mul_inv, ← 𝓎                 , hsq, div_eq_mul_inv]
                  push_cast; rfl
          rw [hc, 𝓐                ]
        have hlhs := congr_arg 𝓵          hstep
        have hlhs' : (∑ i, ‖𝒜                     (A i) v‖ ^ 2) =
            (∑ i, (‖𝒜                     (A i) v‖ ^ 2 : ℂ)).re := by
          rw [𝓖             ]; refine 𝒞                rfl fun i _ => ?_
          rw [← 𝓁                 , 𝓐                ]
        rw [hlhs', hlhs, ← hrhs]
        congr 1; exact 𝒞                rfl fun _ _ => mul_comm _ _
      rw [horth, one_pow, one_mul, ← e.sum_sq_norm_inner_right v]
      refine 𝒦                 fun p _ => ?_
      have hpos : 0 < hS.eigenvalues p + ε := by linarith [hev p]
      have hdiv : hS.eigenvalues p / (hS.eigenvalues p + ε) ≤ 1 :=
        (div_le_one hpos).2 (by linarith)
      exact mul_le_of_le_one_right (sq_nonneg _) hdiv
    have htr : ∑ i, (b i * A i).trace =
        ((∑ p : κ, hS.eigenvalues p / 𝒢         (hS.eigenvalues p + ε) : ℝ) : ℂ) := by
      have htr_one : ∀ M : Matrix κ κ ℂ, M.trace = ∑ p, ⟪e p, 𝒜                     M (e p)⟫_ℂ := matrix_trace_orthonormal e
      simp_rw [htr_one]
      rw [𝒰              ]
      push_cast
      refine 𝒞                rfl fun p _ => ?_
      have hmul : ∀ i, ⟪e p, 𝒜                     (b i * A i) (e p)⟫_ℂ =
          ((𝒢         (hS.eigenvalues p + ε) : ℂ)⁻¹) *
            ((‖𝒜                     (b i)ᴴ (e p)‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        have hba : 𝒜                     (b i * A i) (e p) =
            𝒜                     (b i) (𝒜                     (A i) (e p)) := by
          exact toEuclideanLin_mul _ _ _
        rw [hba, hA_apply, hDinv_e, map_smul, map_smul, inner_smul_right]
        congr 1
        rw [← inner_toEuclideanLin_adj, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      simp_rw [hmul, ← 𝒩             ]
      have hs : (∑ i, ((‖𝒜                     (b i)ᴴ (e p)‖ ^ 2 : ℝ) : ℂ)) =
          (hS.eigenvalues p : ℂ) := by exact_mod_cast hsum_b p
      rw [hs, div_eq_inv_mul]
    have hb := hcol A hA_col
    rw [htr, 𝒻                ] at hb
    exact (𝔅                 _).trans hb
  -- Pass to limit ε → 0⁺
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have htend : Tendsto (fun ε : ℝ => ∑ p : κ, hS.eigenvalues p / 𝒢         (hS.eigenvalues p + ε))
      (𝓝[>] 0) (𝓝 (∑ p : κ, 𝒢         (hS.eigenvalues p))) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    by_cases hp : hS.eigenvalues p = 0
    · simp [hp]
    · have hp_pos : 0 < hS.eigenvalues p := lt_of_le_of_ne (hev p) (Ne.symm hp)
      have hlim : Tendsto (fun ε : ℝ => hS.eigenvalues p / 𝒢         (hS.eigenvalues p + ε))
          (𝓝 0) (𝓝 (hS.eigenvalues p / 𝒢         (hS.eigenvalues p + 0))) :=
        Tendsto.div tendsto_const_nhds
          ((tendsto_const_nhds.add tendsto_id).sqrt) (by positivity)
      rw [add_zero, 𝔶            ] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
  have hev_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑ p : κ, hS.eigenvalues p / 𝒢         (hS.eigenvalues p + ε)) ≤ 1 :=
    eventually_nhdsWithin_of_forall fun ε hε => h_eps ε hε
  exact lt_of_le_of_lt (le_of_tendsto htend hev_le) (by linarith)

/-- Three-lines factorization inequality for finite matrices (Pisier 1995, Lemma 1.2). -/
lemma three_lines_factor {m : ℕ} (b : Fin m → Matrix κ κ ℂ) (δ : ℝ) (hδ : 0 < δ)
    (er ec : OrthonormalBasis κ ℂ (Euc κ)) (σ τ : κ → ℝ)
    (hσ : ∀ p, 0 ≤ σ p) (hτ : ∀ q, 0 ≤ τ q)
    (hσ_sum : ∑ p, 𝒢         (σ p) ≤ 1) (hτ_sum : ∑ q, 𝒢         (τ q) ≤ 1)
    (hσ_eq : ∀ p, ∑ i, ∑ q, ‖⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2 = σ p)
    (hτ_eq : ∀ q, ∑ i, ∑ p, ‖⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2 = τ q) :
    let lam : κ → ℝ := fun p => (𝒢         (σ p) + δ) ^ ((1 : ℝ) / 4)
    let mu : κ → ℝ := fun q => (𝒢         (τ q) + δ) ^ ((1 : ℝ) / 4)
    (∑ i, ∑ p, ∑ q, ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) *
      ⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2) ≤ 1 := by
  intro lam mu
  have hlam_pos : ∀ p, 0 < lam p := fun p => 𝓓                    (by positivity) _
  have hmu_pos : ∀ q, 0 < mu q := fun q => 𝓓                    (by positivity) _
  let β : Fin m → κ → κ → ℂ := fun i p q => ⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ
  have hdual : ∀ w : Fin m → κ → κ → ℂ,
      (∑ i, ∑ p, ∑ q, ‖w i p q‖ ^ 2) ≤ 1 →
      ‖∑ i, ∑ p, ∑ q, ((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q * star (w i p q)‖ ≤ 1 := by
    intro w hw
    let expTerm (p q : κ) (z : ℂ) : ℂ :=
      𝓳           (-2 * (1 - z) * (𝓛        (lam p) : ℂ) - 2 * z * (𝓛        (mu q) : ℂ))
    let f : ℂ → ℂ := fun z =>
      ∑ i, ∑ p, ∑ q, expTerm p q z * β i p q * star (w i p q)
    have hnorm_exp : ∀ p q (z : ℂ),
        ‖expTerm p q z‖ = (lam p) ^ (-2 * (1 - z.re)) * (mu q) ^ (-2 * z.re) := by
      intro p q z
      simp only [expTerm, 𝔞               ]
      have hre : (-2 * (1 - z) * (𝓛        (lam p) : ℂ) - 2 * z * (𝓛        (mu q) : ℂ)).re =
          (-2 * (1 - z.re)) * 𝓛        (lam p) + (-2 * z.re) * 𝓛        (mu q) := by
        simp only [𝔘             , 𝓬             , 𝓐                , 𝔜                , 𝔛             ]; norm_num; ring
      rw [hre, 𝔵           , 𝓸                    (hlam_pos p), 𝓸                    (hmu_pos q)]
      ring_nf
    have hdiff : DiffContOnCl ℂ f (𝓱                                        0 1) := by
      have hent : Differentiable ℂ f := fun z => by
        refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun p _ =>
          DifferentiableAt.fun_sum fun q _ => ?_
        exact ((((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_mul
          (-2 : ℂ)).mul_const _).sub
          ((differentiableAt_id.const_mul (2 : ℂ)).mul_const _)).cexp.mul_const _).mul_const _
      exact hent.diffContOnCl
    have hbdd : BddAbove ((norm ∘ f) '' 𝓲                                              0 1) := by
      let Mterm (i : Fin m) (p q : κ) : ℝ :=
        max 1 ((lam p) ^ (-2 : ℝ)) * max 1 ((mu q) ^ (-2 : ℝ)) * ‖β i p q‖ * ‖w i p q‖
      refine ⟨∑ i, ∑ p, ∑ q, Mterm i p q, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      refine (norm_sum_le _ _).trans (𝒦                 fun i _ =>
        (norm_sum_le _ _).trans (𝒦                 fun p _ =>
          (norm_sum_le _ _).trans (𝒦                 fun q _ => ?_)))
      simp only [norm_mul, norm_star, hnorm_exp, Mterm]
      have h1 : (lam p) ^ (-2 * (1 - z.re)) ≤ max 1 ((lam p) ^ (-2 : ℝ)) := by
        rcases le_total 1 (lam p) with hl | hl
        · refine le_max_of_le_left ?_
          exact 𝓣                                    hl (by linarith)
        · refine le_max_of_le_right ?_
          exact 𝓫                                (hlam_pos p) hl (by linarith)
      have h2 : (mu q) ^ (-2 * z.re) ≤ max 1 ((mu q) ^ (-2 : ℝ)) := by
        rcases le_total 1 (mu q) with hm | hm
        · refine le_max_of_le_left ?_
          exact 𝓣                                    hm (by linarith)
        · refine le_max_of_le_right ?_
          exact 𝓫                                (hmu_pos q) hm (by linarith)
      gcongr
    have hcs3 : ∀ g : Fin m → κ → κ → ℝ, (∀ i p q, 0 ≤ g i p q) →
        (∑ i, ∑ p, ∑ q, g i p q * ‖w i p q‖) ^ 2 ≤
          (∑ i, ∑ p, ∑ q, g i p q ^ 2) * (∑ i, ∑ p, ∑ q, ‖w i p q‖ ^ 2) := by
      intro g hg
      let idx := Fin m × κ × κ
      have h := 𝒪                             (𝒳           : Finset idx)
        (fun t => g t.1 t.2.1 t.2.2) (fun t => ‖w t.1 t.2.1 t.2.2‖)
      have hsq := mul_self_le_mul_self
        (𝒥                 fun t _ => mul_nonneg (hg t.1 t.2.1 t.2.2) (norm_nonneg _)) h
      rw [mul_mul_mul_comm, 𝒯                  (𝒥                 fun _ _ => sq_nonneg _),
        𝒯                  (𝒥                 fun _ _ => sq_nonneg _), ← sq] at hsq
      have hrw : (∑ t : Fin m × κ × κ, ‖w t.1 t.2.1 t.2.2‖ ^ 2) =
          ∑ i, ∑ p, ∑ q, ‖w i p q‖ ^ 2 := by simp_rw [𝒲                    ]
      have hrg : (∑ t : Fin m × κ × κ, g t.1 t.2.1 t.2.2 ^ 2) =
          ∑ i, ∑ p, ∑ q, g i p q ^ 2 := by simp_rw [𝒲                    ]
      have hrl : (∑ t : Fin m × κ × κ, g t.1 t.2.1 t.2.2 * ‖w t.1 t.2.1 t.2.2‖) =
          ∑ i, ∑ p, ∑ q, g i p q * ‖w i p q‖ := by simp_rw [𝒲                    ]
      rwa [hrl, hrg, hrw] at hsq
    have hleft : ∀ y : ℝ, ‖f (Complex.I * y)‖ ≤ 1 := by
      intro y
      have hre : (Complex.I * (y : ℂ)).re = 0 := by simp
      have hstep : ‖f (Complex.I * y)‖ ≤
          ∑ i, ∑ p, ∑ q, ((lam p) ^ (-2 : ℝ) * ‖β i p q‖) * ‖w i p q‖ := by
        refine (norm_sum_le _ _).trans (𝒦                 fun i _ =>
          (norm_sum_le _ _).trans (𝒦                 fun p _ =>
            (norm_sum_le _ _).trans (𝒦                 fun q _ => ?_)))
        simp [hnorm_exp, hre]
      have hsq : (∑ i, ∑ p, ∑ q, ((lam p) ^ (-2 : ℝ) * ‖β i p q‖) * ‖w i p q‖) ^ 2 ≤ 1 := by
        refine (hcs3 _ fun i p q => by positivity).trans ?_
        have hsum1 : ∑ i, ∑ p, ∑ q, ((lam p) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2 ≤ 1 := by
          rw [𝒰              ]
          calc ∑ p, ∑ i, ∑ q, ((lam p) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2
              = ∑ p, ((lam p) ^ (-2 : ℝ)) ^ 2 * (∑ i, ∑ q, ‖β i p q‖ ^ 2) := by
                refine 𝒞                rfl fun p _ => ?_
                simp_rw [mul_pow, ← 𝒩             ]
            _ = ∑ p, (𝒢         (σ p) + δ)⁻¹ * σ p := by
                refine 𝒞                rfl fun p _ => ?_
                rw [hσ_eq p]
                congr 1
                have hpos : 0 < 𝒢         (σ p) + δ := by positivity
                have : ((lam p) ^ (-2 : ℝ)) ^ 2 = (lam p) ^ (-4 : ℝ) := by
                  rw [← 𝓙                 ((lam p) ^ (-2 : ℝ)) 2, ← 𝓒             (hlam_pos p).le]; norm_num
                rw [this]; simp only [lam, ← 𝓒             hpos.le]; norm_num; rw [𝔄                ]
            _ ≤ ∑ p, 𝒢         (σ p) := by
                refine 𝒦                 fun p _ => ?_
                have hpos : 0 < 𝒢         (σ p) + δ := by positivity
                rw [inv_mul_eq_div, div_le_iff₀ hpos]
                have hsqσ : 𝒢         (σ p) * 𝒢         (σ p) = σ p := 𝒯                  (hσ p)
                nlinarith [𝒱                (σ p)]
            _ ≤ 1 := hσ_sum
        nlinarith [𝒥                 fun i (_ : i ∈ 𝒳          ) =>
          𝒥                 fun p (_ : p ∈ 𝒳          ) =>
            𝒥                 fun q (_ : q ∈ 𝒳          ) => sq_nonneg (‖w i p q‖)]
      exact hstep.trans (le_of_sq_le_sq (by simpa using hsq) zero_le_one)
    have hright : ∀ y : ℝ, ‖f (1 + Complex.I * y)‖ ≤ 1 := by
      intro y
      have hre : (1 + Complex.I * (y : ℂ)).re = 1 := by simp
      have hstep : ‖f (1 + Complex.I * y)‖ ≤
          ∑ i, ∑ p, ∑ q, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) * ‖w i p q‖ := by
        refine (norm_sum_le _ _).trans (𝒦                 fun i _ =>
          (norm_sum_le _ _).trans (𝒦                 fun p _ =>
            (norm_sum_le _ _).trans (𝒦                 fun q _ => ?_)))
        simp [hnorm_exp, hre]
      have hsq : (∑ i, ∑ p, ∑ q, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) * ‖w i p q‖) ^ 2 ≤ 1 := by
        refine (hcs3 _ fun i p q => by positivity).trans ?_
        have hsum1 : ∑ i, ∑ p, ∑ q, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2 ≤ 1 := by
          calc ∑ i, ∑ p, ∑ q, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2
              = ∑ q, ∑ i, ∑ p, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2 := by
                calc ∑ i, ∑ p, ∑ q, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2
                    = ∑ i, ∑ q, ∑ p, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2 :=
                      𝒞                rfl fun i _ => 𝒰              
                  _ = ∑ q, ∑ i, ∑ p, ((mu q) ^ (-2 : ℝ) * ‖β i p q‖) ^ 2 := 𝒰              
            _ = ∑ q, (𝒢         (τ q) + δ)⁻¹ * τ q := by
                refine 𝒞                rfl fun q _ => ?_
                simp_rw [mul_pow, ← 𝒩             ]
                rw [hτ_eq q]
                congr 1
                have hpos : 0 < 𝒢         (τ q) + δ := by positivity
                have : ((mu q) ^ (-2 : ℝ)) ^ 2 = (mu q) ^ (-4 : ℝ) := by
                  rw [← 𝓙                 ((mu q) ^ (-2 : ℝ)) 2, ← 𝓒             (hmu_pos q).le]; norm_num
                rw [this]; simp only [mu, ← 𝓒             hpos.le]; norm_num; rw [𝔄                ]
            _ ≤ ∑ q, 𝒢         (τ q) := by
                refine 𝒦                 fun q _ => ?_
                have hpos : 0 < 𝒢         (τ q) + δ := by positivity
                rw [inv_mul_eq_div, div_le_iff₀ hpos]
                have hsqτ : 𝒢         (τ q) * 𝒢         (τ q) = τ q := 𝒯                  (hτ q)
                nlinarith [𝒱                (τ q)]
            _ ≤ 1 := hτ_sum
        nlinarith [𝒥                 fun i (_ : i ∈ 𝒳          ) =>
          𝒥                 fun p (_ : p ∈ 𝒳          ) =>
            𝒥                 fun q (_ : q ∈ 𝒳          ) => sq_nonneg (‖w i p q‖)]
      exact hstep.trans (le_of_sq_le_sq (by simpa using hsq) zero_le_one)
    have hleft' : ∀ z ∈ 𝓵          ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ 1 := fun z hz => by
      have hzeq : z = Complex.I * (z.im : ℂ) := by
        apply 𝔎           <;> simp [show z.re = 0 from hz]
      rw [hzeq]; exact hleft z.im
    have hright' : ∀ z ∈ 𝓵          ⁻¹' {(1 : ℝ)}, ‖f z‖ ≤ 1 := fun z hz => by
      have hzeq : z = 1 + Complex.I * (z.im : ℂ) := by
        apply 𝔎           <;> simp [show z.re = 1 from hz]
      rw [hzeq]; exact hright z.im
    have hmid := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f
      (z := (1 / 2 : ℂ)) (a := 1) (b := 1)
      (by change (0 : ℝ) ≤ (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re ≤ 1; norm_num)
      hdiff hbdd hleft' hright'
    have hfhalf : f (1 / 2 : ℂ) =
        ∑ i, ∑ p, ∑ q, ((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q * star (w i p q) := by
      refine 𝒞                rfl fun i _ => 𝒞                rfl fun p _ =>
        𝒞                rfl fun q _ => ?_
      congr 2
      have hexp : expTerm p q (1 / 2 : ℂ) =
          𝓳           (-(𝓛        (lam p) : ℂ)) * 𝓳           (-(𝓛        (mu q) : ℂ)) := by
        simp only [expTerm, ← 𝔟              ]
        congr 1; ring
      rw [hexp, 𝔃              , 𝔃              , ← 𝓷                 , ← 𝓷                 ,
        𝔑            (hlam_pos p), 𝔑            (hmu_pos q)]; push_cast; rfl
    rw [hfhalf] at hmid
    exact hmid.trans (by simp)
  -- Specialize w to normalized z
  set S := 𝒢         (∑ i, ∑ p, ∑ q,
    ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2)
  by_cases hS0 : S = 0
  · have hsum0 : (∑ i, ∑ p, ∑ q, ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2) = 0 := by
      have hnn : 0 ≤ ∑ i, ∑ p, ∑ q, ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2 :=
        𝒥                 fun _ _ => 𝒥                 fun _ _ =>
          𝒥                 fun _ _ => sq_nonneg _
      exact (𝔳                 hnn).1 hS0
    linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne (𝒱                _) (Ne.symm hS0)
    let w : Fin m → κ → κ → ℂ := fun i p q =>
      ((S : ℂ)⁻¹) * (((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q)
    have hw : (∑ i, ∑ p, ∑ q, ‖w i p q‖ ^ 2) ≤ 1 := by
      have hpt : ∀ i p q, ‖w i p q‖ ^ 2 =
          S⁻¹ ^ 2 * ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2 := fun i p q => by
        simp only [w, norm_mul, norm_inv, 𝒻                , 𝒿                   hS_pos.le, mul_pow]
      simp_rw [hpt, ← 𝒩             ]
      have hS2 : S ^ 2 = ∑ i, ∑ p, ∑ q, ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2 :=
        𝒾            (𝒥                 fun _ _ => 𝒥                 fun _ _ =>
          𝒥                 fun _ _ => sq_nonneg _)
      rw [← hS2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hS_pos.ne')]
    have hd := hdual w hw
    have hval : (∑ i, ∑ p, ∑ q, ((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q * star (w i p q)) =
        (S : ℂ) := by
      have hterm : ∀ c : ℂ, c * star ((S : ℂ)⁻¹ * c) = (S : ℂ)⁻¹ * ((‖c‖ ^ 2 : ℝ) : ℂ) := fun c => by
        rw [star_mul, star_inv₀, ← starRingEnd_apply (S : ℂ), 𝓔                  ,
          show c * (star c * (S : ℂ)⁻¹) = (S : ℂ)⁻¹ * (c * starRingEnd ℂ c) by
            rw [starRingEnd_apply]; ring, 𝓦                , 𝓁                 ]
      simp only [w, hterm]
      simp_rw [← 𝒩             ]
      have hS2_re : ∑ i, ∑ p, ∑ q, ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2 = S ^ 2 :=
        (𝒾            (𝒥                 fun _ _ => 𝒥                 fun _ _ =>
          𝒥                 fun _ _ => sq_nonneg _)).symm
      have hS2 : (∑ i, ∑ p, ∑ q, ((‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2 : ℝ) : ℂ)) =
          ((S ^ 2 : ℝ) : ℂ) := by
        rw [← hS2_re]; simp only [𝓍                 ]
      rw [hS2, 𝓁                 , sq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hS_pos.ne')]
    rw [hval, 𝒻                , 𝒿                   hS_pos.le] at hd
    have hS2 : S ^ 2 = ∑ i, ∑ p, ∑ q, ‖((lam p)⁻¹ * (mu q)⁻¹ : ℂ) * β i p q‖ ^ 2 :=
      𝒾            (𝒥                 fun _ _ => 𝒥                 fun _ _ =>
        𝒥                 fun _ _ => sq_nonneg _)
    nlinarith

/-- Matrix built from an orthonormal basis `e` and real eigenvalues `c`. -/
noncomputable def spectralDiagMat (e : OrthonormalBasis κ ℂ (Euc κ)) (c : κ → ℝ) :
    Matrix κ κ ℂ :=
  fun r s => ∑ p, (c p : ℂ) * (e p).ofLp r * star ((e p).ofLp s)

lemma spectralDiagMat_apply_basis (e : OrthonormalBasis κ ℂ (Euc κ)) (c : κ → ℝ) (q : κ) :
    𝒜                     (spectralDiagMat e c) (e q) = (c q : ℂ) • e q := by
  have hor : ∀ a b, ∑ s, star ((e a).ofLp s) * (e b).ofLp s = if a = b then 1 else 0 := by
    intro a b
    have h := orthonormal_iff_ite.mp e.orthonormal a b
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      mul_comm] using h
  ext r
  simp only [𝒜                    , 𝒶                   , WithLp.ofLp_toLp, 𝓑            ,
    dotProduct, spectralDiagMat, PiLp.smul_apply, smul_eq_mul, 𝓂             ]
  rw [𝒰              ]
  have h1 : ∀ p, (∑ s, (c p : ℂ) * (e p).ofLp r * star ((e p).ofLp s) * (e q).ofLp s) =
      ((c p : ℂ) * (e p).ofLp r) * (if p = q then 1 else 0) := fun p => by
    rw [← hor p q, 𝒩             ]
    exact 𝒞                rfl fun s _ => by ring
  simp_rw [h1]
  simp

lemma hsNormSq_spectralDiagMat (e : OrthonormalBasis κ ℂ (Euc κ)) (c : κ → ℝ) :
    hsNormSq (spectralDiagMat e c) = ∑ q, c q ^ 2 := by
  set M := spectralDiagMat e c
  have htr : ((hsNormSq M : ℝ) : ℂ) = (Mᴴ * M).trace := by
    simp only [𝔍           , 𝔫          , 𝓨               , 𝓃                         ,
      hsNormSq, 𝓍                 ]
    rw [𝒰              ]
    refine 𝒞                rfl fun r _ => 𝒞                rfl fun s _ => ?_
    rw [𝓁                 , ← starRingEnd_apply, 𝓗                ]
  have hcpx : ((hsNormSq M : ℝ) : ℂ) = ∑ q, ((c q ^ 2 : ℝ) : ℂ) := by
    rw [htr, matrix_trace_orthonormal e (Mᴴ * M)]
    refine 𝒞                rfl fun q _ => ?_
    rw [toEuclideanLin_mul, ← inner_toEuclideanLin_adj Mᴴ (e q) (𝒜                     M (e q)),
      𝒵                                 ,
      spectralDiagMat_apply_basis, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal q q, if_pos rfl, mul_one,
      𝓔                  , ← 𝓎                 , sq]
  exact_mod_cast hcpx

lemma pisier_hs_pairing {m : ℕ} (Y : Fin m → Matrix κ κ ℂ)
    (er ec : OrthonormalBasis κ ℂ (Euc κ)) (a d : κ → ℝ) :
    ∑ i, ∑ p, ∑ q, a p * d q * ‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 ≤
      𝒢         (∑ q, d q ^ 2) *
        𝒢         (hsNormSq (∑ i, Y i * spectralDiagMat er a * (Y i)ᴴ)) := by
  let α2 := spectralDiagMat er a
  let β2 := spectralDiagMat ec d
  let W : Matrix κ κ ℂ := ∑ i, Y i * α2 * (Y i)ᴴ
  have hquad : ∀ v : Euc κ, ⟪v, 𝒜                     α2 v⟫_ℂ =
      ∑ p, (a p : ℂ) * ((‖⟪er p, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have hαv : 𝒜                     α2 v =
        ∑ p, ⟪er p, v⟫_ℂ • ((a p : ℂ) • er p) := by
      conv_lhs => rw [← er.sum_repr' v]
      rw [map_sum]
      exact 𝒞                rfl fun p _ => by rw [map_smul, spectralDiagMat_apply_basis]
    rw [hαv, inner_sum]
    refine 𝒞                rfl fun p _ => ?_
    rw [inner_smul_right, inner_smul_right, ← inner_conj_symm v (er p),
      𝓁                 , ← 𝓦                ]
    ring
  have hid : ((∑ i, ∑ p, ∑ q, a p * d q *
      ‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = (β2ᴴ * W).trace := by
    rw [matrix_trace_orthonormal ec (β2ᴴ * W)]
    have hq_eq : ∀ q, ⟪ec q, 𝒜                     (β2ᴴ * W) (ec q)⟫_ℂ =
        ∑ i, ∑ p, (a p : ℂ) * (d q : ℂ) *
          ((‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro q
      rw [toEuclideanLin_mul, ← inner_toEuclideanLin_adj β2ᴴ (ec q),
        𝒵                                 ,
        spectralDiagMat_apply_basis, inner_smul_left, 𝓔                  ]
      simp only [W, map_sum, LinearMap.sum_apply, inner_sum, 𝒩             ]
      refine 𝒞                rfl fun i _ => ?_
      rw [𝔨               , toEuclideanLin_mul, toEuclideanLin_mul,
        ← inner_toEuclideanLin_adj (Y i), hquad, 𝒩             ]
      refine 𝒞                rfl fun p _ => ?_
      have hn : ‖⟪er p, 𝒜                     (Y i)ᴴ (ec q)⟫_ℂ‖ =
          ‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ := by
        rw [← RCLike.norm_conj, inner_conj_symm, inner_toEuclideanLin_adj]
      rw [hn]; ring
    simp_rw [hq_eq]
    symm
    rw [𝒰              ]
    simp only [𝓍                 , 𝓎                 ]
    exact 𝒞                rfl fun i _ => 𝒰              
  have h1 : ∑ i, ∑ p, ∑ q, a p * d q *
      ‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 ≤ ‖(β2ᴴ * W).trace‖ := by
    rw [← hid, 𝒻                ]; exact 𝔅                 _
  have h2 : ‖(β2ᴴ * W).trace‖ ≤ 𝒢         (hsNormSq β2) * 𝒢         (hsNormSq W) := by
    have htr : (β2ᴴ * W).trace = ∑ x : κ × κ, star (β2 x.1 x.2) * W x.1 x.2 := by
      rw [𝒲                    , 𝒰              ]
      rfl
    rw [htr]
    have hle1 : ‖∑ x : κ × κ, star (β2 x.1 x.2) * W x.1 x.2‖ ≤
        ∑ x : κ × κ, ‖β2 x.1 x.2‖ * ‖W x.1 x.2‖ :=
      (norm_sum_le _ _).trans (𝒦                 fun x _ => by rw [norm_mul, norm_star])
    have hle2 := 𝒪                             (𝒳           : Finset (κ × κ))
      (fun x => ‖β2 x.1 x.2‖) (fun x => ‖W x.1 x.2‖)
    have hb2 : (∑ x : κ × κ, ‖β2 x.1 x.2‖ ^ 2) = hsNormSq β2 := 𝒲                     _
    have hw2 : (∑ x : κ × κ, ‖W x.1 x.2‖ ^ 2) = hsNormSq W := 𝒲                     _
    rw [hb2, hw2] at hle2
    exact hle1.trans hle2
  rw [← hsNormSq_spectralDiagMat ec d]
  exact h1.trans h2

lemma pisier_dual_trace_bound {m : ℕ} {R : ℝ} (hR : 0 < R)
    (b Y : Fin m → Matrix κ κ ℂ)
    (hb_col : ∀ A : Fin m → Matrix κ κ ℂ, ColBound A 1 → ‖∑ i, (b i * A i).trace‖ ≤ 1)
    (hb_row : ∀ A : Fin m → Matrix κ κ ℂ, ColBound A 1 → ‖∑ i, ((b i)ᴴ * A i).trace‖ ≤ 1)
    (hHS : ∀ K : Matrix κ κ ℂ,
      hsNormSq (∑ i, Y i * K * (Y i)ᴴ) ≤ (R ^ 2) ^ 2 * hsNormSq K) :
    (∑ i, (b i * Y i).trace).re ≤ R := by
  obtain ⟨hσ, hσ_sum⟩ := trace_sqrt_le_one_of_col_dual b hb_col
  obtain ⟨hτ, hτ_sum⟩ := trace_sqrt_le_one_of_col_dual (fun i => (b i)ᴴ) hb_row
  let hSr : (∑ i, b i * (b i)ᴴ).IsHermitian :=
    isHermitian_finset_sum 𝒳           _ fun i _ => 𝓋                                         (b i)
  let hSc : (∑ i, (b i)ᴴ * (b i)ᴴᴴ).IsHermitian :=
    isHermitian_finset_sum 𝒳           _ fun i _ => 𝓋                                         (b i)ᴴ
  let er := hSr.eigenvectorBasis
  let ec := hSc.eigenvectorBasis
  have hσ_eq : ∀ p, ∑ i, ∑ q, ‖⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2 =
      hSr.eigenvalues p := by
    intro p
    have hparseval : ∀ i, ∑ q, ‖⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2 =
        ‖𝒜                     (b i)ᴴ (er p)‖ ^ 2 := by
      intro i
      have hadj : ∀ q, ‖⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ =
          ‖⟪ec q, 𝒜                     (b i)ᴴ (er p)⟫_ℂ‖ := fun q => by
        rw [← RCLike.norm_conj, inner_conj_symm, ← inner_toEuclideanLin_adj,
          𝒵                                 ]
      simp_rw [hadj]
      exact ec.sum_sq_norm_inner_right _
    simp_rw [hparseval]
    have h2 : (∑ i, ((‖𝒜                     (b i)ᴴ (er p)‖ ^ 2 : ℝ) : ℂ)) =
        ⟪er p, 𝒜                     (∑ i, b i * (b i)ᴴ) (er p)⟫_ℂ := by
      rw [map_sum, LinearMap.sum_apply, inner_sum]
      refine 𝒞                rfl fun i _ => ?_
      rw [toEuclideanLin_mul, ← inner_toEuclideanLin_adj, inner_self_eq_norm_sq_to_K]
      exact 𝓁                  _ 2
    rw [isHermitian_toEuclideanLin_eigenvector hSr p, inner_smul_right,
      orthonormal_iff_ite.mp er.orthonormal p p, if_pos rfl, mul_one] at h2
    exact_mod_cast h2
  have hτ_eq : ∀ q, ∑ i, ∑ p, ‖⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2 =
      hSc.eigenvalues q := by
    intro q
    simp_rw [er.sum_sq_norm_inner_right]
    have h2 : (∑ i, ((‖𝒜                     (b i) (ec q)‖ ^ 2 : ℝ) : ℂ)) =
        ⟪ec q, 𝒜                     (∑ i, (b i)ᴴ * (b i)ᴴᴴ) (ec q)⟫_ℂ := by
      rw [map_sum, LinearMap.sum_apply, inner_sum]
      refine 𝒞                rfl fun i _ => ?_
      have h := inner_toEuclideanLin_adj (b i)ᴴ (ec q) (𝒜                     (b i) (ec q))
      rw [𝒵                                 ] at h
      rw [toEuclideanLin_mul, 𝒵                                 , ← h,
        inner_self_eq_norm_sq_to_K]
      exact 𝓁                  _ 2
    rw [isHermitian_toEuclideanLin_eigenvector hSc q, inner_smul_right,
      orthonormal_iff_ite.mp ec.orthonormal q q, if_pos rfl, mul_one] at h2
    exact_mod_cast h2
  have hbound : ∀ δ : ℝ, 0 < δ →
      ‖∑ i, (b i * Y i).trace‖ ^ 2 ≤ R ^ 2 * (1 + δ * 𝒹            κ) := by
    intro δ hδ
    let lam : κ → ℝ := fun p => (𝒢         (hSr.eigenvalues p) + δ) ^ ((1 : ℝ) / 4)
    let mu : κ → ℝ := fun q => (𝒢         (hSc.eigenvalues q) + δ) ^ ((1 : ℝ) / 4)
    have hlam_pos : ∀ p, 0 < lam p := fun p => 𝓓                    (by positivity) _
    have hmu_pos : ∀ q, 0 < mu q := fun q => 𝓓                    (by positivity) _
    have htl := three_lines_factor b δ hδ er ec hSr.eigenvalues hSc.eigenvalues
      hσ hτ hσ_sum hτ_sum hσ_eq hτ_eq
    let idx := Fin m × κ × κ
    let u1 : idx → ℂ := fun t => ((lam t.2.1 : ℂ)⁻¹ * (mu t.2.2 : ℂ)⁻¹) *
      ⟪er t.2.1, 𝒜                     (b t.1) (ec t.2.2)⟫_ℂ
    let u2 : idx → ℂ := fun t => ((lam t.2.1 : ℂ) * (mu t.2.2 : ℂ)) *
      ⟪ec t.2.2, 𝒜                     (Y t.1) (er t.2.1)⟫_ℂ
    have hexpand : ∑ i, (b i * Y i).trace = ∑ t : idx, u1 t * u2 t := by
      dsimp only [idx]; simp_rw [𝒲                    ]
      refine 𝒞                rfl fun i _ => ?_
      rw [matrix_trace_orthonormal er (b i * Y i)]
      refine 𝒞                rfl fun p _ => ?_
      have hYi : 𝒜                     (Y i) (er p) =
          ∑ q, ⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ • ec q :=
        (ec.sum_repr' _).symm
      conv_lhs => rw [toEuclideanLin_mul, hYi, map_sum, inner_sum]
      refine 𝒞                rfl fun q _ => ?_
      rw [map_smul, inner_smul_right]
      have hl0 : (lam p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam_pos p).ne'
      have hm0 : (mu q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmu_pos q).ne'
      change ⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ *
          ⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ =
        (((lam p : ℂ)⁻¹ * (mu q : ℂ)⁻¹) * ⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ) *
          (((lam p : ℂ) * (mu q : ℂ)) * ⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ)
      field_simp [hl0, hm0]
    have hcs : ‖∑ i, (b i * Y i).trace‖ ^ 2 ≤
        ∑ i, ∑ p, ∑ q, (lam p) ^ 2 * (mu q) ^ 2 *
          ‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 := by
      rw [hexpand]
      have h1 : ‖∑ t : idx, u1 t * u2 t‖ ≤ ∑ t : idx, ‖u1 t‖ * ‖u2 t‖ :=
        (norm_sum_le _ _).trans (𝒦                 fun t _ => by rw [norm_mul])
      have h2 := 𝒪                             (𝒳           : Finset idx)
        (fun t => ‖u1 t‖) (fun t => ‖u2 t‖)
      have h3 := mul_self_le_mul_self (norm_nonneg _) (h1.trans h2)
      rw [mul_mul_mul_comm, 𝒯                  (𝒥                 fun _ _ => sq_nonneg _),
        𝒯                  (𝒥                 fun _ _ => sq_nonneg _), ← sq] at h3
      have hu1 : (∑ t : idx, ‖u1 t‖ ^ 2) ≤ 1 := by
        have hs1 : (∑ t : idx, ‖u1 t‖ ^ 2) = ∑ i, ∑ p, ∑ q,
            ‖(((lam p)⁻¹ : ℝ) : ℂ) * (((mu q)⁻¹ : ℝ) : ℂ) *
              ⟪er p, 𝒜                     (b i) (ec q)⟫_ℂ‖ ^ 2 := by
          dsimp only [idx]; simp_rw [𝒲                    ]
          refine 𝒞                rfl fun i _ => 𝒞                rfl fun p _ =>
            𝒞                rfl fun q _ => ?_
          rw [𝓶                 , 𝓶                 ]
        rw [hs1]; exact htl
      have hu2 : (∑ t : idx, ‖u2 t‖ ^ 2) =
          ∑ i, ∑ p, ∑ q, (lam p) ^ 2 * (mu q) ^ 2 *
            ‖⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 := by
        dsimp only [idx]; simp_rw [𝒲                    ]
        refine 𝒞                rfl fun i _ => 𝒞                rfl fun p _ =>
          𝒞                rfl fun q _ => ?_
        change ‖((lam p : ℂ) * (mu q : ℂ)) *
            ⟪ec q, 𝒜                     (Y i) (er p)⟫_ℂ‖ ^ 2 = _
        simp only [norm_mul, 𝒻                ,
          𝒿                   (hlam_pos p).le, 𝒿                   (hmu_pos q).le, mul_pow]
      exact h3.trans ((mul_le_mul_of_nonneg_right hu1
        (𝒥                 fun _ _ => sq_nonneg _)).trans_eq (by rw [one_mul, hu2]))
    have hlam4 : (∑ p, (lam p ^ 2) ^ 2) ≤ 1 + δ * 𝒹            κ := by
      have heq : (∑ p, (lam p ^ 2) ^ 2) = ∑ p, (𝒢         (hSr.eigenvalues p) + δ) := by
        refine 𝒞                rfl fun p _ => ?_
        have hpos : 0 < 𝒢         (hSr.eigenvalues p) + δ := by positivity
        simp only [lam, ← 𝓙                , ← 𝓒             hpos.le]
        norm_num
      rw [heq, 𝓀                     , 𝓩               , 𝓪               , nsmul_eq_mul,
        mul_comm (𝒹            κ : ℝ) δ]
      linarith
    have hmu4 : (∑ q, (mu q ^ 2) ^ 2) ≤ 1 + δ * 𝒹            κ := by
      have heq : (∑ q, (mu q ^ 2) ^ 2) = ∑ q, (𝒢         (hSc.eigenvalues q) + δ) := by
        refine 𝒞                rfl fun q _ => ?_
        have hpos : 0 < 𝒢         (hSc.eigenvalues q) + δ := by positivity
        simp only [mu, ← 𝓙                , ← 𝓒             hpos.le]
        norm_num
      rw [heq, 𝓀                     , 𝓩               , 𝓪               , nsmul_eq_mul,
        mul_comm (𝒹            κ : ℝ) δ]
      linarith
    let α2 := spectralDiagMat er (fun p => lam p ^ 2)
    have hpair := pisier_hs_pairing Y er ec (fun p => lam p ^ 2) (fun q => mu q ^ 2)
    have hW_le : 𝒢         (hsNormSq (∑ i, Y i * α2 * (Y i)ᴴ)) ≤
        R ^ 2 * 𝒢         (1 + δ * 𝒹            κ) := by
      rw [← 𝒸            (sq_nonneg R), ← 𝓥             (sq_nonneg (R ^ 2))]
      refine 𝒬                 ((hHS α2).trans ?_)
      rw [hsNormSq_spectralDiagMat er (fun p => lam p ^ 2)]
      exact mul_le_mul_of_nonneg_left hlam4 (sq_nonneg (R ^ 2))
    have hnn : 0 ≤ 1 + δ * 𝒹            κ := by positivity
    calc ‖∑ i, (b i * Y i).trace‖ ^ 2
        ≤ 𝒢         (∑ q, (mu q ^ 2) ^ 2) *
            𝒢         (hsNormSq (∑ i, Y i * α2 * (Y i)ᴴ)) := hcs.trans hpair
      _ ≤ 𝒢         (1 + δ * 𝒹            κ) *
            (R ^ 2 * 𝒢         (1 + δ * 𝒹            κ)) :=
          mul_le_mul (𝒬                 hmu4) hW_le (𝒱                _) (by positivity)
      _ = R ^ 2 * (𝒢         (1 + δ * 𝒹            κ) *
            𝒢         (1 + δ * 𝒹            κ)) := by ring
      _ = R ^ 2 * (1 + δ * 𝒹            κ) := by rw [𝒯                  hnn]
  have hle_R2 : ‖∑ i, (b i * Y i).trace‖ ^ 2 ≤ R ^ 2 := by
    have htend : Tendsto (fun δ : ℝ => R ^ 2 * (1 + δ * 𝒹            κ))
        (𝓝[>] 0) (𝓝 (R ^ 2 * (1 + 0 * 𝒹            κ))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_id.mul tendsto_const_nhds))).mono_left nhdsWithin_le_nhds
    simp only [zero_mul, add_zero, mul_one] at htend
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)
  exact (𝔙                  _).trans (le_of_sq_le_sq hle_R2 hR.le)

lemma pisier_sep_col {m : ℕ} {R : ℝ} (hR : 0 < R) (b : Fin m → Matrix κ κ ℂ)
    (hle_pisier : ∀ Z : Fin m → Matrix κ κ ℂ, Z ∈ pisierSet κ m R →
      (∑ i, (b i * Z i).trace).re ≤ R)
    (A : Fin m → Matrix κ κ ℂ) (hA : ColBound A 1) :
    ‖∑ i, (b i * A i).trace‖ ≤ 1 := by
  set z := ∑ i, (b i * A i).trace
  by_cases hz : z = 0
  · simp [hz]
  · let c : ℂ := star z / (‖z‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by simp [c, div_self (norm_ne_zero_iff.2 hz)]
    let A' : Fin m → Matrix κ κ ℂ := fun i => (R : ℂ) • (c • A i)
    have hA'_mem : A' ∈ pisierSet κ m R := by
      refine ⟨A', 0, R, 0, hR.le, le_rfl, by linarith, fun _ => by simp, ?_, fun _ => by simp⟩
      intro v
      have h1 : ∀ i, ‖𝒜                     (A' i) v‖ ^ 2 =
          R ^ 2 * ‖𝒜                     (A i) v‖ ^ 2 := fun i => by
        have hAv : 𝒜                     (A' i) v =
            (R : ℂ) • (c • 𝒜                     (A i) v) := by
          change (𝒜                     ((R : ℂ) • (c • A i))) v = _
          rw [map_smul, map_smul]; rfl
        rw [hAv, norm_smul, norm_smul, hc_norm, one_mul, 𝒻                ,
          𝒿                   hR.le, mul_pow]
      simp_rw [h1, ← 𝒩             ]
      have hv := hA v
      simp only [one_pow, one_mul] at hv
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg R)
    have hle := hle_pisier A' hA'_mem
    have hsum : ∑ i, (b i * A' i).trace = (R : ℂ) * (c * z) := by
      simp [A', z, 𝓧                , 𝒩             ]
    have hcz : c * z = (‖z‖ : ℂ) := by
      simp only [c, div_mul_eq_mul_div]
      rw [← starRingEnd_apply, 𝓗                , sq, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
    rw [hsum, hcz, ← 𝓎                 , 𝓐                ] at hle
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hR

lemma pisier_sep_row {m : ℕ} {R : ℝ} (hR : 0 < R) (b : Fin m → Matrix κ κ ℂ)
    (hle_pisier : ∀ Z : Fin m → Matrix κ κ ℂ, Z ∈ pisierSet κ m R →
      (∑ i, (b i * Z i).trace).re ≤ R)
    (A : Fin m → Matrix κ κ ℂ) (hA : ColBound A 1) :
    ‖∑ i, ((b i)ᴴ * A i).trace‖ ≤ 1 := by
  set z := ∑ i, ((b i)ᴴ * A i).trace
  by_cases hz : z = 0
  · simp [hz]
  · let c : ℂ := z / (‖z‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by simp [c, div_self (norm_ne_zero_iff.2 hz)]
    let B' : Fin m → Matrix κ κ ℂ := fun i => (R : ℂ) • (c • (A i)ᴴ)
    have hB'_mem : B' ∈ pisierSet κ m R := by
      refine ⟨0, B', 0, R, le_rfl, hR.le, by linarith, fun _ => by simp, fun _ => by simp, ?_⟩
      intro v
      have h1 : ∀ i, ‖𝒜                     (B' i)ᴴ v‖ ^ 2 =
          R ^ 2 * ‖𝒜                     (A i) v‖ ^ 2 := fun i => by
        have hBv : 𝒜                     (B' i)ᴴ v =
            star (R : ℂ) • (star c • 𝒜                     (A i) v) := by
          have hBi : (B' i)ᴴ = star (R : ℂ) • (star c • A i) := by
            simp [B', 𝓭                        ]
          rw [hBi, map_smul, map_smul]; rfl
        rw [hBv, norm_smul, norm_smul, norm_star, norm_star, hc_norm,
          one_mul, 𝒻                , 𝒿                   hR.le, mul_pow]
      simp_rw [h1, ← 𝒩             ]
      have hv := hA v
      simp only [one_pow, one_mul] at hv
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg R)
    have hle := hle_pisier B' hB'_mem
    have htr_conj : ∑ i, (b i * (A i)ᴴ).trace = star z := by
      simp only [z, star_sum]
      refine 𝒞                rfl fun i _ => ?_
      rw [← 𝔣                         , 𝔬                       ,
        𝒵                                 , 𝔢                    ]
    have hsum : ∑ i, (b i * B' i).trace = (R : ℂ) * (c * star z) := by
      simp [B', 𝓧                , ← 𝒩             , htr_conj]
    have hcz : c * star z = (‖z‖ : ℂ) := by
      simp only [c, div_mul_eq_mul_div]
      rw [← starRingEnd_apply, 𝓦                , sq, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
    rw [hsum, hcz, ← 𝓎                 , 𝓐                ] at hle
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hR

/-- Finite-dimensional Pisier Lemma 1.2. -/
theorem pisier_fin_decomp {m : ℕ} {R : ℝ} (hR : 0 < R) (Y : Fin m → Matrix κ κ ℂ)
    (hHS : ∀ K : Matrix κ κ ℂ,
      hsNormSq (∑ i, Y i * K * (Y i)ᴴ) ≤ (R ^ 2) ^ 2 * hsNormSq K) :
    Y ∈ pisierSet κ m R := by
  by_contra hnot
  let sPi : Set (Fin m → κ → κ → ℂ) := pisierSet κ m R
  let yPi : Fin m → κ → κ → ℂ := Y
  have hsC : Convex ℝ sPi := convex_pisierSet m R
  have hsK : IsCompact sPi := isCompact_pisierSet m hR.le
  obtain ⟨φ, u, _, hφK, hvu, hvY⟩ :=
    geometric_hahn_banach_compact_closed hsC hsK
      (convex_singleton yPi) (isClosed_singleton (x := yPi))
      (Set.disjoint_singleton_right.2 hnot)
  have huY : u < φ yPi := hvu.trans (hvY yPi rfl)
  have hu_pos : 0 < u := by simpa using hφK 0 (zero_mem_pisierSet m hR.le)
  obtain ⟨B₀, hB₀⟩ := dual_trace_repr φ
  let b : Fin m → Matrix κ κ ℂ := fun i => ((R / u : ℝ) : ℂ) • B₀ i
  have hb_re : ∀ Z : Fin m → Matrix κ κ ℂ,
      (∑ i, (b i * Z i).trace).re = (R / u) * φ (Z : Fin m → κ → κ → ℂ) := fun Z => by
    have hZ : φ (Z : Fin m → κ → κ → ℂ) = (∑ i, (B₀ i * Z i).trace).re := hB₀ Z
    rw [hZ]
    simp [b, 𝓧                , 𝓖             , 𝒩             , 𝓬             ]
  have hbY : R < (∑ i, (b i * Y i).trace).re := by
    rw [hb_re Y]
    have hru : R / u * u = R := div_mul_cancel₀ R hu_pos.ne'
    have hlt : R / u * u < R / u * φ yPi := mul_lt_mul_of_pos_left huY (div_pos hR hu_pos)
    rwa [hru] at hlt
  have hle_pisier : ∀ Z : Fin m → Matrix κ κ ℂ, Z ∈ pisierSet κ m R →
      (∑ i, (b i * Z i).trace).re ≤ R := fun Z hZ => by
    rw [hb_re Z]
    calc R / u * φ (Z : Fin m → κ → κ → ℂ)
        ≤ R / u * u := mul_le_mul_of_nonneg_left (hφK Z hZ).le (div_nonneg hR.le hu_pos.le)
      _ = R := div_mul_cancel₀ R hu_pos.ne'
  exact not_le_of_gt hbY
    (pisier_dual_trace_bound hR b Y (pisier_sep_col hR b hle_pisier)
      (pisier_sep_row hR b hle_pisier) hHS)

end FinPisier

-- Section 2: Non-existence of a cb projection onto L(F_2)

abbrev FG := FreeGroup (Fin 2)
abbrev H0 := lp (fun _ : FG => ℂ) 2

lemma lp2_summable {α : Type*} (v : lp (fun _ : α => ℂ) 2) :
    Summable (fun a => ‖v a‖ ^ 2) := by
  simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

lemma lp2_norm_sq {α : Type*} (v : lp (fun _ : α => ℂ) 2) :
    ‖v‖ ^ 2 = ∑' a : α, ‖v a‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v

lemma memℓp2_of_summable {α : Type*} {f : α → ℂ} (hf : Summable (fun a => ‖f a‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa using hf

noncomputable def e0 (g : FG) : H0 := lp.single 2 g 1

lemma norm_e0 (g : FG) : ‖e0 g‖ = 1 := by simp [e0]

lemma inner_e0_left (g : FG) (v : H0) : ⟪e0 g, v⟫_ℂ = v g := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single g]
  · simp [e0]
  · intro h hh; simp [e0, lp.single_apply, hh]

lemma lp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → lp (fun _ : α => ℂ) 2) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using 𝓢                   with
  | empty => rfl
  | @insert i s hi ih => rw [𝓘                 hi, lp.coeFn_add, Pi.add_apply, ih, 𝓘                 hi]

/-- Build a bounded operator on `lp (fun _ : α => ℂ) 2` from a permutation of `α`. -/
noncomputable def permOp {α : Type*} (σ : Equiv.Perm α) :
    lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2 :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun v => ⟨fun a => v (σ.symm a),
        memℓp2_of_summable ((Equiv.summable_iff σ.symm).2 (lp2_summable v))⟩
      map_add' := fun u v => by ext a; rfl
      map_smul' := fun c v => by ext a; rfl
      norm_map' := fun v => by
        have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
        congr 1
        exact Equiv.tsum_eq σ.symm (fun a => ‖v a‖ ^ (2 : ENNReal).toReal) }

lemma permOp_apply {α : Type*} (σ : Equiv.Perm α) (v : lp (fun _ : α => ℂ) 2) (a : α) :
    permOp σ v a = v (σ.symm a) := rfl

lemma permOp_adjoint {α : Type*} (σ : Equiv.Perm α) :
    ContinuousLinearMap.adjoint (permOp σ) = permOp σ.symm := by
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simpa only [permOp_apply, Equiv.apply_symm_apply, Equiv.symm_symm] using
    Equiv.tsum_eq σ.symm (fun b => ⟪u b, v (σ b)⟫_ℂ)

noncomputable def lamG (g : FG) : H0 →L[ℂ] H0 := permOp (Equiv.mulLeft g)
noncomputable def rhoG (g : FG) : H0 →L[ℂ] H0 := permOp (Equiv.mulRight g⁻¹)

lemma lamG_apply (g : FG) (v : H0) (x : FG) : lamG g v x = v (g⁻¹ * x) := rfl
lemma rhoG_apply (g : FG) (v : H0) (x : FG) : rhoG g v x = v (x * g) := by
  simp [rhoG, permOp_apply, Equiv.mulRight]

lemma lamG_comm_rhoG (g h : FG) : (lamG g).comp (rhoG h) = (rhoG h).comp (lamG g) := by
  ext v x; simp [lamG_apply, rhoG_apply, mul_assoc]

lemma rhoG_adjoint (g : FG) : ContinuousLinearMap.adjoint (rhoG g) = rhoG g⁻¹ := by
  rw [rhoG, permOp_adjoint]; congr 1; ext x; simp

lemma lamG_e0_one (g : FG) : lamG g (e0 1) = e0 g := by
  ext x; simp only [lamG_apply, e0, lp.single_apply, Pi.single_apply]; by_cases h : x = g
  · subst h; simp
  · have : g⁻¹ * x ≠ 1 := fun h1 => h (inv_mul_eq_one.1 h1).symm; simp [h, this]

lemma rhoG_e0_one (g : FG) : rhoG g (e0 1) = e0 g⁻¹ := by
  ext x; simp only [rhoG_apply, e0, lp.single_apply, Pi.single_apply]; by_cases h : x = g⁻¹
  · subst h; simp
  · have : x * g ≠ 1 := fun h1 => h (mul_eq_one_iff_eq_inv.1 h1); simp [h, this]

def inLF2 (T : H0 →L[ℂ] H0) : Prop :=
  ∀ g : FG, T.comp (rhoG g) = (rhoG g).comp T

lemma lamG_inLF2 (g : FG) : inLF2 (lamG g) := fun h => lamG_comm_rhoG g h

lemma tracial_norm_eq {T : H0 →L[ℂ] H0} (hT : inLF2 T) :
    ‖T (e0 1)‖ ^ 2 = ‖ContinuousLinearMap.adjoint T (e0 1)‖ ^ 2 := by
  have hnorm : ∀ v : H0, ‖v‖ ^ 2 = ∑' g : FG, ‖v g‖ ^ 2 := by
    intro v
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
    simpa using h
  rw [hnorm, hnorm]
  have hentry : ∀ g : FG, ‖T (e0 1) g‖ = ‖ContinuousLinearMap.adjoint T (e0 1) g⁻¹‖ := by
    intro g
    rw [← inner_e0_left g (T (e0 1)), ← inner_e0_left g⁻¹]
    have he : e0 g = rhoG g⁻¹ (e0 1) := by simp [rhoG_e0_one]
    have hcomm : rhoG g (T (e0 1)) = T (rhoG g (e0 1)) :=
      (DFunLike.congr_fun (hT g) (e0 1)).symm
    calc ‖⟪e0 g, T (e0 1)⟫_ℂ‖
        = ‖⟪rhoG g⁻¹ (e0 1), T (e0 1)⟫_ℂ‖ := by rw [he]
      _ = ‖⟪e0 1, ContinuousLinearMap.adjoint (rhoG g⁻¹) (T (e0 1))⟫_ℂ‖ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ‖⟪e0 1, T (e0 g⁻¹)⟫_ℂ‖ := by rw [rhoG_adjoint, inv_inv, hcomm, rhoG_e0_one]
      _ = ‖⟪ContinuousLinearMap.adjoint T (e0 1), e0 g⁻¹⟫_ℂ‖ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ‖⟪e0 g⁻¹, ContinuousLinearMap.adjoint T (e0 1)⟫_ℂ‖ := by
          rw [← inner_conj_symm, RCLike.norm_conj]
  simp_rw [hentry]
  exact Equiv.tsum_eq (Equiv.inv FG) fun g => ‖ContinuousLinearMap.adjoint T (e0 1) g‖ ^ 2

/-- Reconstruct a bounded operator on `H0` from bounded quadratic forms on finite supports. -/
lemma op_of_matrix_entries (M : FG → FG → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hfin : ∀ (S : Finset FG) (u v : FG → ℂ),
      ‖∑ g ∈ S, ∑ h ∈ S, star (u g) * M g h * v h‖ ≤
        R * 𝒢         (∑ g ∈ S, ‖u g‖ ^ 2) * 𝒢         (∑ h ∈ S, ‖v h‖ ^ 2)) :
    ∃ T : H0 →L[ℂ] H0, (∀ g h, ⟪e0 g, T (e0 h)⟫_ℂ = M g h) ∧
      ∀ (S : Finset FG) (v : H0), (∀ h ∉ S, v h = 0) →
        ∀ g, (T v) g = ∑ h ∈ S, M g h * v h := by
  have hcol : ∀ (S : Finset FG) (v : H0), (∀ h ∉ S, v h = 0) →
      ∀ (F : Finset FG), ∑ g ∈ F, ‖∑ h ∈ S, M g h * v h‖ ^ 2 ≤ R ^ 2 * ‖v‖ ^ 2 := by
    intro S v hv F
    let U := S ∪ F
    let w : FG → ℂ := fun g => if g ∈ F then ∑ h ∈ S, M g h * v h else 0
    let v' : FG → ℂ := fun h => if h ∈ S then v h else 0
    set Nw := 𝒢         (∑ g ∈ F, ‖∑ h ∈ S, M g h * v h‖ ^ 2)
    have hsum_eq : ∑ g ∈ U, ∑ h ∈ U, star (w g) * M g h * v' h =
        ((Nw ^ 2 : ℝ) : ℂ) := by
      have h1 : ∑ g ∈ U, ∑ h ∈ U, star (w g) * M g h * v' h =
          ∑ g ∈ F, star (∑ h ∈ S, M g h * v h) * (∑ h ∈ S, M g h * v h) := by
        rw [← 𝒴                 𝓅                        ]
        · refine 𝒞                rfl fun g hg => ?_
          simp only [w, hg, ↓reduceIte, 𝒩             , mul_assoc]
          rw [← 𝒴                 𝓈                       ]
          · refine 𝒞                rfl fun h hh => by simp [v', hh]
          · intro h _ hh; simp [v', hh]
        · intro g _ hg; simp [w, hg]
      rw [h1]
      have hc : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [← starRingEnd_apply, 𝓗                ]; push_cast; rfl
      simp_rw [hc, ← 𝓍                 ]
      congr 1
      exact (𝒾            (𝒥                 fun _ _ => sq_nonneg _)).symm
    have hbd := hfin U w v'
    rw [hsum_eq, 𝒻                , 𝒿                   (sq_nonneg Nw)] at hbd
    have hwU : 𝒢         (∑ g ∈ U, ‖w g‖ ^ 2) = Nw := by
      congr 1
      rw [← 𝒴                 𝓅                        ]
      · exact 𝒞                rfl fun g hg => by simp [w, hg]
      · intro g _ hg; simp [w, hg]
    have hvU : 𝒢         (∑ h ∈ U, ‖v' h‖ ^ 2) ≤ ‖v‖ := by
      rw [← 𝒸            (norm_nonneg v)]
      refine 𝒬                 ?_
      have hsumv : ‖v‖ ^ 2 = ∑' h : FG, ‖v h‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
      rw [hsumv]
      refine (𝒦                 fun h _ => ?_).trans
        ((lp2_summable v) |>.sum_le_tsum U (fun _ _ => sq_nonneg _))
      by_cases hh : h ∈ S <;> simp [v', hh]
    rw [hwU] at hbd
    by_cases hNw : Nw = 0
    · have : Nw ^ 2 = 0 := by simp [hNw]
      rw [← 𝒾            (𝒥                 fun _ _ => sq_nonneg _)]
      change Nw ^ 2 ≤ _
      rw [this]; positivity
    · have hNw_pos : 0 < Nw := lt_of_le_of_ne (𝒱                _) (Ne.symm hNw)
      have hle : Nw ≤ R * ‖v‖ := by
        have h2 : Nw ^ 2 ≤ Nw * (R * ‖v‖) := by
          calc Nw ^ 2 ≤ R * Nw * 𝒢         (∑ h ∈ U, ‖v' h‖ ^ 2) := hbd
            _ ≤ R * Nw * ‖v‖ := mul_le_mul_of_nonneg_left hvU (by positivity)
            _ = Nw * (R * ‖v‖) := by ring
        exact le_of_mul_le_mul_left (by simpa [sq] using h2) hNw_pos
      calc ∑ g ∈ F, ‖∑ h ∈ S, M g h * v h‖ ^ 2 = Nw ^ 2 :=
            (𝒾            (𝒥                 fun _ _ => sq_nonneg _)).symm
        _ ≤ (R * ‖v‖) ^ 2 := sq_le_sq' (by linarith [mul_nonneg hR (norm_nonneg v)]) hle
        _ = R ^ 2 * ‖v‖ ^ 2 := by ring
  -- Truncate v to finite sets and pass to Cauchy limit via lp.iSup
  let trunc (S : Finset FG) (v : H0) : H0 :=
    ⟨fun g => if g ∈ S then v g else 0, by
      refine memℓp2_of_summable ?_
      refine ((lp2_summable v)).of_nonneg_of_le
        (fun _ => by positivity) fun g => ?_
      by_cases hg : g ∈ S <;> simp [hg]⟩
  let Tfin (S : Finset FG) (v : H0) : H0 :=
    ⟨fun g => ∑ h ∈ S, M g h * v h, by
      refine memℓp2_of_summable ?_
      refine summable_of_sum_le (c := R ^ 2 * ‖v‖ ^ 2) (fun _ => by positivity) fun F => ?_
      have htv : ‖trunc S v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [lp2_norm_sq (trunc S v), lp2_norm_sq v]
        exact (lp2_summable (trunc S v)).tsum_le_tsum
          (fun h => by by_cases hh : h ∈ S <;> simp [trunc, hh]) (lp2_summable v)
      have hc := (hcol S (trunc S v) (fun h hh => by simp [trunc, hh]) F).trans
        (mul_le_mul_of_nonneg_left htv (sq_nonneg R))
      refine (𝒞                rfl fun a _ => ?_).le.trans hc
      congr 2; exact 𝒞                rfl fun h hh => by simp [trunc, hh]⟩
  have hTfin_norm : ∀ S v, (∀ h ∉ S, v h = 0) → ‖Tfin S v‖ ≤ R * ‖v‖ := by
    intro S v hv
    have hn : ‖Tfin S v‖ ^ 2 = ∑' g, ‖(Tfin S v) g‖ ^ 2 := by
      exact lp2_norm_sq (Tfin S v)
    have hle : ‖Tfin S v‖ ^ 2 ≤ (R * ‖v‖) ^ 2 := by
      rw [hn, mul_pow]
      exact ((lp2_summable (Tfin S v))).tsum_le_of_sum_le fun F =>
        hcol S v hv F
    exact le_of_sq_le_sq hle (by positivity)
  have hTfin_sub : ∀ (S₁ S₂ : Finset FG) (v : H0),
      Tfin S₁ v - Tfin S₂ v = Tfin (S₁ ∪ S₂) (trunc S₁ v - trunc S₂ v) := by
    intro S₁ S₂ v; ext g
    simp only [lp.coeFn_sub, Pi.sub_apply, Tfin, trunc]
    have h1 : ∑ h ∈ S₁, M g h * v h = ∑ h ∈ S₁ ∪ S₂, M g h * (if h ∈ S₁ then v h else 0) := by
      rw [← 𝒴                 𝓈                       ]
      · exact 𝒞                rfl fun h hh => by simp [hh]
      · intro h _ hh; simp [hh]
    have h2 : ∑ h ∈ S₂, M g h * v h = ∑ h ∈ S₁ ∪ S₂, M g h * (if h ∈ S₂ then v h else 0) := by
      rw [← 𝒴                 𝓅                        ]
      · exact 𝒞                rfl fun h hh => by simp [hh]
      · intro h _ hh; simp [hh]
    rw [h1, h2, ← 𝔮                     ]
    exact 𝒞                rfl fun h _ => by ring
  have htrunc_tend : ∀ v : H0, Tendsto (fun S : Finset FG => trunc S v) atTop (𝓝 v) := by
    intro v
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum : Summable (fun g : FG => ‖v g‖ ^ 2) := (lp2_summable v)
    have ht : Tendsto (fun S : Finset FG => (∑' g, ‖v g‖ ^ 2) - ∑ g ∈ S, ‖v g‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun S : Finset FG => (∑' g, ‖v g‖ ^ 2) - ∑ g ∈ S, ‖v g‖ ^ 2)
          atTop (𝓝 ((∑' g, ‖v g‖ ^ 2) - ∑' g, ‖v g‖ ^ 2)) :=
        Filter.Tendsto.sub tendsto_const_nhds hsum.hasSum
      rwa [sub_self] at hsub
    have heq : ∀ S : Finset FG, ‖trunc S v - v‖ =
        𝒢         ((∑' g, ‖v g‖ ^ 2) - ∑ g ∈ S, ‖v g‖ ^ 2) := by
      intro S
      rw [← 𝒸            (norm_nonneg _)]
      congr 1
      have hn : ‖trunc S v - v‖ ^ 2 = ∑' g, ‖(trunc S v - v) g‖ ^ 2 := by
        exact lp2_norm_sq (trunc S v - v)
      have hpt : ∀ g : FG, ‖(trunc S v - v) g‖ ^ 2 = if g ∈ S then 0 else ‖v g‖ ^ 2 := by
        intro g; change ‖(if g ∈ S then v g else 0) - v g‖ ^ 2 = _
        by_cases hg : g ∈ S <;> simp [hg]
      have hadd : ∀ g : FG, (if g ∈ S then ‖v g‖ ^ 2 else 0) + ‖(trunc S v - v) g‖ ^ 2 = ‖v g‖ ^ 2 := by
        intro g; rw [hpt g]; by_cases hg : g ∈ S <;> simp [hg]
      have hs1 : Summable (fun g : FG => if g ∈ S then ‖v g‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := S) fun g hg => if_neg hg
      have hs2 : Summable (fun g : FG => ‖(trunc S v - v) g‖ ^ 2) := lp2_summable (trunc S v - v)
      have hts := (hs1.tsum_add hs2).symm
      simp_rw [hadd] at hts
      have hs1_val : (∑' g : FG, if g ∈ S then ‖v g‖ ^ 2 else 0) = ∑ g ∈ S, ‖v g‖ ^ 2 := by
        rw [tsum_eq_sum (s := S) fun g hg => if_neg hg]
        exact 𝒞                rfl fun g hg => if_pos hg
      rw [hn]; linarith
    simp_rw [heq]
    simpa using ht.sqrt
  have hcauchy : ∀ v : H0, CauchySeq (fun S : Finset FG => Tfin S v) := by
    intro v
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 (htrunc_tend v) (ε / (2 * (R + 1))) (by positivity)
    refine ⟨S₀, fun S₁ hS₁ S₂ hS₂ => ?_⟩
    rw [dist_eq_norm, hTfin_sub]
    have hsupp : ∀ h ∉ S₁ ∪ S₂, (trunc S₁ v - trunc S₂ v) h = 0 := by
      intro h hh
      simp only [𝔰               , not_or] at hh
      change (if h ∈ S₁ then v h else 0) - (if h ∈ S₂ then v h else 0) = 0; simp [hh.1, hh.2]
    calc ‖Tfin (S₁ ∪ S₂) (trunc S₁ v - trunc S₂ v)‖
        ≤ R * ‖trunc S₁ v - trunc S₂ v‖ := hTfin_norm _ _ hsupp
      _ ≤ (R + 1) * (dist (trunc S₁ v) v + dist (trunc S₂ v) v) := by
          gcongr
          · linarith
          · simpa [dist_eq_norm] using dist_triangle_right (trunc S₁ v) (trunc S₂ v) v
      _ < (R + 1) * (ε / (2 * (R + 1)) + ε / (2 * (R + 1))) :=
          mul_lt_mul_of_pos_left (add_lt_add (hS₀ S₁ hS₁) (hS₀ S₂ hS₂)) (by linarith)
      _ = ε := by field_simp; ring
  choose Tfun hTfun using fun v => cauchySeq_tendsto_of_complete (hcauchy v)
  have hT_fin : ∀ (S : Finset FG) (v : H0), (∀ h ∉ S, v h = 0) → Tfun v = Tfin S v := by
    intro S v hv
    have hev : ∀ᶠ S' : Finset FG in atTop, Tfin S' v = Tfin S v := by
      filter_upwards [𝓌                          S] with S' hSS'
      ext g
      exact (𝒴                 hSS' fun h _ hh => by simp [hv h hh]).symm
    exact tendsto_nhds_unique (hTfun v) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hT_norm : ∀ v, ‖Tfun v‖ ≤ R * ‖v‖ := by
    intro v
    have hle : ∀ S : Finset FG, ‖Tfin S v‖ ≤ R * ‖v‖ := by
      intro S
      have heq : Tfin S v = Tfin S (trunc S v) := by
        ext g; exact 𝒞                rfl fun h hh => by simp [trunc, hh]
      rw [heq]
      refine (hTfin_norm S (trunc S v) fun h hh => by simp [trunc, hh]).trans
        (mul_le_mul_of_nonneg_left ?_ hR)
      rw [← 𝒸            (norm_nonneg _), ← 𝒸            (norm_nonneg v)]
      refine 𝒬                 ?_
      have hn : ∀ u : H0, ‖u‖ ^ 2 = ∑' h, ‖u h‖ ^ 2 := fun u => by
        exact lp2_norm_sq u
      rw [hn, hn]
      exact ((lp2_summable (trunc S v))).tsum_le_tsum
        (fun h => by by_cases hh : h ∈ S <;> simp [trunc, hh])
        ((lp2_summable v))
    exact le_of_tendsto (hTfun v).norm (Eventually.of_forall hle)
  let Tlin : H0 →ₗ[ℂ] H0 :=
    { toFun := Tfun
      map_add' := fun u v => tendsto_nhds_unique (hTfun (u + v)) <| by
        have h : (fun S => Tfin S (u + v)) = fun S => Tfin S u + Tfin S v := by
          ext S g; change ∑ h ∈ S, M g h * (u h + v h) = (∑ h ∈ S, M g h * u h) + ∑ h ∈ S, M g h * v h; simp [mul_add, 𝓀                     ]
        rw [h]; exact (hTfun u).add (hTfun v)
      map_smul' := fun c v => tendsto_nhds_unique (hTfun (c • v)) <| by
        have h : (fun S => Tfin S (c • v)) = fun S => c • Tfin S v := by
          ext S g; change ∑ h ∈ S, M g h * (c * v h) = c * ∑ h ∈ S, M g h * v h; simp [𝒩             , mul_left_comm]
        rw [h]; exact (hTfun v).const_smul c }
  refine ⟨Tlin.mkContinuous R hT_norm, ?_, ?_⟩
  · intro g h
    rw [inner_e0_left]
    change (Tfun (e0 h)) g = M g h
    rw [hT_fin {h} (e0 h) fun x hx => by
      simp only [𝔱                   ] at hx; simp [e0, lp.single_apply, hx]]
    simp [Tfin, e0]
  · intro S v hv g
    change (Tfun v) g = _
    rw [hT_fin S v hv]

/-- Infinite-dimensional Pisier row-column decomposition on `H0 = ℓ²(F₂)` via ultrafilter. -/
theorem pisier_H0_decomp {m : ℕ} {R : ℝ} (hR : 0 < R) (X : Fin m → (H0 →L[ℂ] H0))
    (hHS : ∀ (F : Finset FG) (K : Matrix F F ℂ),
      hsNormSq (∑ i, (𝓚         fun p q : F => ⟪e0 p.1, X i (e0 q.1)⟫_ℂ) * K *
        (𝓚         fun p q : F => ⟪e0 p.1, X i (e0 q.1)⟫_ℂ)ᴴ) ≤
        (R ^ 2) ^ 2 * hsNormSq K) :
    ∃ (A B : Fin m → (H0 →L[ℂ] H0)) (r₁ r₂ : ℝ),
      0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ + r₂ ≤ R ∧ (∀ i, A i + B i = X i) ∧
      (∀ v : H0, ∑ i, ‖A i v‖ ^ 2 ≤ r₁ ^ 2 * ‖v‖ ^ 2) ∧
      (∀ v : H0, ∑ i, ‖ContinuousLinearMap.adjoint (B i) v‖ ^ 2 ≤ r₂ ^ 2 * ‖v‖ ^ 2) := by
  let YF (F : Finset FG) : Fin m → Matrix F F ℂ :=
    fun i => 𝓚         fun p q : F => ⟪e0 p.1, X i (e0 q.1)⟫_ℂ
  choose AF BF r1F r2F hr1F hr2F hrF hYF hAF hBF using
    fun F : Finset FG => pisier_fin_decomp hR (YF F) (hHS F)
  let AFext (F : Finset FG) (i : Fin m) (g h : FG) : ℂ :=
    if hg : g ∈ F then if hh : h ∈ F then AF F i ⟨g, hg⟩ ⟨h, hh⟩ else 0 else 0
  let BFext (F : Finset FG) (i : Fin m) (g h : FG) : ℂ :=
    if hg : g ∈ F then if hh : h ∈ F then BF F i ⟨g, hg⟩ ⟨h, hh⟩ else 0 else 0
  let U : Ultrafilter (Finset FG) := Ultrafilter.of atTop
  have hU_le : (U : Filter (Finset FG)) ≤ atTop := Ultrafilter.of_le atTop
  have hcI : IsCompact (Set.Icc (0 : ℝ) R) := isCompact_Icc
  obtain ⟨r₁, hr₁_mem, hr₁_lim0⟩ := hcI.ultrafilter_le_nhds' (U.map r1F)
    (Ultrafilter.mem_coe.1 (𝓠.2              (Eventually.of_forall fun F =>
      ⟨hr1F F, by linarith [hr2F F, hrF F]⟩)))
  obtain ⟨r₂, hr₂_mem, hr₂_lim0⟩ := hcI.ultrafilter_le_nhds' (U.map r2F)
    (Ultrafilter.mem_coe.1 (𝓠.2              (Eventually.of_forall fun F =>
      ⟨hr2F F, by linarith [hr1F F, hrF F]⟩)))
  have hr₁_lim : Tendsto r1F U (𝓝 r₁) := hr₁_lim0
  have hr₂_lim : Tendsto r2F U (𝓝 r₂) := hr₂_lim0
  have hr12 : r₁ + r₂ ≤ R :=
    le_of_tendsto (hr₁_lim.add hr₂_lim) (Eventually.of_forall hrF)
  have hcB : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hAF_ball : ∀ i g h F, AFext F i g h ∈ Metric.closedBall (0 : ℂ) R := by
    intro i g h F
    simp only [Metric.mem_closedBall, dist_zero_right, AFext]
    split_ifs with hg hh
    · exact (entry_norm_le_of_colBound (hr1F F) (hAF F) i ⟨g, hg⟩ ⟨h, hh⟩).trans
        (by linarith [hr2F F, hrF F])
    · simpa using hR.le
    · simpa using hR.le
  have hBF_ball : ∀ i g h F, BFext F i g h ∈ Metric.closedBall (0 : ℂ) R := by
    intro i g h F
    simp only [Metric.mem_closedBall, dist_zero_right, BFext]
    split_ifs with hg hh
    · exact (entry_norm_le_of_rowBound (hr2F F) (hBF F) i ⟨g, hg⟩ ⟨h, hh⟩).trans
        (by linarith [hr1F F, hrF F])
    · simpa using hR.le
    · simpa using hR.le
  choose MA _ hMA_lim0 using fun i g h =>
    hcB.ultrafilter_le_nhds' (U.map (fun F => AFext F i g h))
      (Ultrafilter.mem_coe.1 (𝓠.2              (Eventually.of_forall (hAF_ball i g h))))
  choose MB _ hMB_lim0 using fun i g h =>
    hcB.ultrafilter_le_nhds' (U.map (fun F => BFext F i g h))
      (Ultrafilter.mem_coe.1 (𝓠.2              (Eventually.of_forall (hBF_ball i g h))))
  have hMA_lim : ∀ i g h, Tendsto (fun F => AFext F i g h) U (𝓝 (MA i g h)) := hMA_lim0
  have hMB_lim : ∀ i g h, Tendsto (fun F => BFext F i g h) U (𝓝 (MB i g h)) := hMB_lim0
  have hMAB : ∀ i g h, MA i g h + MB i g h = ⟪e0 g, X i (e0 h)⟫_ℂ := by
    intro i g h
    have hev : ∀ᶠ F : Finset FG in (U : Filter (Finset FG)),
        AFext F i g h + BFext F i g h = ⟪e0 g, X i (e0 h)⟫_ℂ := by
      refine hU_le ?_
      filter_upwards [𝓌                          ({g, h} : Finset FG)] with F hF
      have hg : g ∈ F := hF (by simp)
      have hh : h ∈ F := hF (by simp)
      simp only [AFext, BFext, hg, hh, ↓reduceDIte]
      have := congr_fun (congr_fun (hYF F i) ⟨g, hg⟩) ⟨h, hh⟩
      simpa [YF] using this
    exact tendsto_nhds_unique ((hMA_lim i g h).add (hMB_lim i g h))
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  -- Finite-support column inequality for MA
  have hMA_col_fin : ∀ (S Gset : Finset FG) (v : FG → ℂ),
      ∑ i, ∑ g ∈ Gset, ‖∑ h ∈ S, MA i g h * v h‖ ^ 2 ≤ r₁ ^ 2 * ∑ h ∈ S, ‖v h‖ ^ 2 := by
    intro S Gset v
    have htend_lhs : Tendsto (fun F : Finset FG =>
        ∑ i, ∑ g ∈ Gset, ‖∑ h ∈ S, AFext F i g h * v h‖ ^ 2) U
        (𝓝 (∑ i, ∑ g ∈ Gset, ‖∑ h ∈ S, MA i g h * v h‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun g _ =>
        ((tendsto_finsetSum _ fun h _ => (hMA_lim i g h).mul tendsto_const_nhds).norm.pow 2)
    have htend_rhs : Tendsto (fun F : Finset FG => (r1F F) ^ 2 * ∑ h ∈ S, ‖v h‖ ^ 2) U
        (𝓝 (r₁ ^ 2 * ∑ h ∈ S, ‖v h‖ ^ 2)) :=
      (hr₁_lim.pow 2).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (hU_le ?_)
    filter_upwards [𝓌                          (S ∪ Gset)] with F hF
    let vF : Euc F := WithLp.toLp 2 (fun q : F => if q.1 ∈ S then v q.1 else 0)
    have hvF : ‖vF‖ ^ 2 = ∑ h ∈ S, ‖v h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : S ⊆ F := 𝓈.trans                        hF
      calc ∑ q : F, ‖if q.1 ∈ S then v q.1 else 0‖ ^ 2
          = ∑ q ∈ F, ‖if q ∈ S then v q else 0‖ ^ 2 :=
            𝒽                   F (fun x => ‖if x ∈ S then v x else 0‖ ^ 2)
        _ = ∑ h ∈ S, ‖v h‖ ^ 2 := by
            rw [← 𝒴                 hsub]
            · exact 𝒞                rfl fun h hh => by simp [hh]
            · intro h _ hh; simp [hh]
    refine (𝒦                 fun i _ => ?_).trans (by rw [← hvF]; exact hAF F vF)
    rw [EuclideanSpace.norm_sq_eq]
    have hsubG : Gset ⊆ F := 𝓅.trans                         hF
    have hsubS : S ⊆ F := 𝓈.trans                        hF
    have hterm : ∀ g ∈ Gset, (hg : g ∈ F) →
        ∑ h ∈ S, AFext F i g h * v h =
          (𝒜                     (AF F i) vF).ofLp ⟨g, hg⟩ := by
      intro g _ hg
      simp only [𝒜                    , 𝒶                   , WithLp.ofLp_toLp, 𝓑            , dotProduct, vF]
      calc ∑ h ∈ S, AFext F i g h * v h
          = ∑ q : F, AF F i ⟨g, hg⟩ q * (if q.1 ∈ S then v q.1 else 0) := by
            symm
            have hcs : (∑ q : F, AF F i ⟨g, hg⟩ q * (if q.1 ∈ S then v q.1 else 0)) =
                ∑ x ∈ F, (if hx : x ∈ F then AF F i ⟨g, hg⟩ ⟨x, hx⟩ *
                  (if x ∈ S then v x else 0) else 0) := by
              rw [← 𝒽                   F (fun x =>
                if hx : x ∈ F then AF F i ⟨g, hg⟩ ⟨x, hx⟩ * (if x ∈ S then v x else 0) else 0)]
              exact 𝒞                rfl fun ⟨x, hx⟩ _ => by simp [hx]
            rw [hcs, ← 𝒴                 hsubS]
            · refine 𝒞                rfl fun h hh => ?_
              have hhF : h ∈ F := hsubS hh
              simp [AFext, hg, hhF, hh]
            · intro h _ _hh; split_ifs; simp
        _ = _ := rfl
    calc ∑ g ∈ Gset, ‖∑ h ∈ S, AFext F i g h * v h‖ ^ 2
        = ∑ g ∈ F, if g ∈ Gset then ‖∑ h ∈ S, AFext F i g h * v h‖ ^ 2 else 0 := by
          rw [← 𝒴                 hsubG]
          · exact 𝒞                rfl fun g hg => by simp [hg]
          · intro g _ hg; simp [hg]
      _ = ∑ p : F, if p.1 ∈ Gset then ‖∑ h ∈ S, AFext F i p.1 h * v h‖ ^ 2 else 0 :=
          (𝒽                   F _).symm
      _ ≤ ∑ p : F, ‖(𝒜                     (AF F i) vF).ofLp p‖ ^ 2 := by
          refine 𝒦                 fun p _ => ?_
          split_ifs with hp
          · rw [hterm p.1 hp p.2]
          · exact sq_nonneg _
  -- Symmetric finite-support column inequality for conj-transposed MB
  have hMB_row_fin : ∀ (S Gset : Finset FG) (v : FG → ℂ),
      ∑ i, ∑ h ∈ Gset, ‖∑ g ∈ S, star (MB i g h) * v g‖ ^ 2 ≤ r₂ ^ 2 * ∑ g ∈ S, ‖v g‖ ^ 2 := by
    intro S Gset v
    have htend_lhs : Tendsto (fun F : Finset FG =>
        ∑ i, ∑ h ∈ Gset, ‖∑ g ∈ S, star (BFext F i g h) * v g‖ ^ 2) U
        (𝓝 (∑ i, ∑ h ∈ Gset, ‖∑ g ∈ S, star (MB i g h) * v g‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun h _ =>
        ((tendsto_finsetSum _ fun g _ =>
          (hMB_lim i g h).star.mul tendsto_const_nhds).norm.pow 2)
    have htend_rhs : Tendsto (fun F : Finset FG => (r2F F) ^ 2 * ∑ g ∈ S, ‖v g‖ ^ 2) U
        (𝓝 (r₂ ^ 2 * ∑ g ∈ S, ‖v g‖ ^ 2)) :=
      (hr₂_lim.pow 2).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (hU_le ?_)
    filter_upwards [𝓌                          (S ∪ Gset)] with F hF
    let vF : Euc F := WithLp.toLp 2 (fun q : F => if q.1 ∈ S then v q.1 else 0)
    have hsubG : Gset ⊆ F := 𝓅.trans                         hF
    have hsubS : S ⊆ F := 𝓈.trans                        hF
    have hvF : ‖vF‖ ^ 2 = ∑ g ∈ S, ‖v g‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ q : F, ‖if q.1 ∈ S then v q.1 else 0‖ ^ 2
          = ∑ q ∈ F, ‖if q ∈ S then v q else 0‖ ^ 2 :=
            𝒽                   F (fun x => ‖if x ∈ S then v x else 0‖ ^ 2)
        _ = ∑ g ∈ S, ‖v g‖ ^ 2 := by
            rw [← 𝒴                 hsubS]
            · exact 𝒞                rfl fun g hg => by simp [hg]
            · intro g _ hg; simp [hg]
    refine (𝒦                 fun i _ => ?_).trans (by rw [← hvF]; exact hBF F vF)
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ h ∈ Gset, ‖∑ g ∈ S, star (BFext F i g h) * v g‖ ^ 2
        = ∑ p : F, if p.1 ∈ Gset then ‖∑ g ∈ S, star (BFext F i g p.1) * v g‖ ^ 2 else 0 := by
          rw [𝒽                   F (fun x =>
            if x ∈ Gset then ‖∑ g ∈ S, star (BFext F i g x) * v g‖ ^ 2 else 0), ← 𝒴                 hsubG]
          · exact 𝒞                rfl fun h hh => by simp [hh]
          · intro h _ hh; simp [hh]
      _ ≤ ∑ p : F, ‖(𝒜                     (BF F i)ᴴ vF).ofLp p‖ ^ 2 := by
          refine 𝒦                 fun p _ => ?_
          split_ifs with hp
          · refine le_of_eq ?_
            congr 2
            simp only [𝒜                    , 𝒶                   , WithLp.ofLp_toLp, 𝓑            , dotProduct,
              𝓃                         , vF]
            change (∑ g ∈ S, star (BFext F i g p.1) * v g) =
              ∑ g : F, star (BF F i g p) * (if g.1 ∈ S then v g.1 else 0)
            symm
            have hcs : (∑ g : F, star (BF F i g p) * (if g.1 ∈ S then v g.1 else 0)) =
                ∑ g ∈ F, (if hg : g ∈ F then star (BF F i ⟨g, hg⟩ p) *
                  (if g ∈ S then v g else 0) else 0) := by
              rw [← 𝒽                   F (fun g =>
                if hg : g ∈ F then star (BF F i ⟨g, hg⟩ p) * (if g ∈ S then v g else 0) else 0)]
              exact 𝒞                rfl fun ⟨g, hg⟩ _ => by simp [hg]
            rw [hcs, ← 𝒴                 hsubS]
            · refine 𝒞                rfl fun g hg => ?_
              have hgF : g ∈ F := hsubS hg
              simp [BFext, hgF, hg]
            · intro g _ _hg; split_ifs; simp
          · exact sq_nonneg _
  -- Build operators A i and B i
  have hMA_qform : ∀ i (S : Finset FG) (u v : FG → ℂ),
      ‖∑ g ∈ S, ∑ h ∈ S, star (u g) * MA i g h * v h‖ ≤
        r₁ * 𝒢         (∑ g ∈ S, ‖u g‖ ^ 2) * 𝒢         (∑ h ∈ S, ‖v h‖ ^ 2) := by
    intro i S u v
    have h1 : ‖∑ g ∈ S, ∑ h ∈ S, star (u g) * MA i g h * v h‖ ≤
        ∑ g ∈ S, ‖u g‖ * ‖∑ h ∈ S, MA i g h * v h‖ := by
      have heq : ∑ g ∈ S, ∑ h ∈ S, star (u g) * MA i g h * v h =
          ∑ g ∈ S, star (u g) * (∑ h ∈ S, MA i g h * v h) :=
        𝒞                rfl fun g _ => by simp [𝒩             , mul_assoc]
      rw [heq]
      exact (norm_sum_le _ _).trans (𝒦                 fun g _ => by simp)
    have h2 := 𝒪                             S (fun g => ‖u g‖)
      (fun g => ‖∑ h ∈ S, MA i g h * v h‖)
    have h3 : ∑ g ∈ S, ‖∑ h ∈ S, MA i g h * v h‖ ^ 2 ≤ r₁ ^ 2 * ∑ h ∈ S, ‖v h‖ ^ 2 :=
      (𝓇                    (fun _ _ => 𝒥                 fun _ _ => sq_nonneg _)
        (𝓆               i)).trans (hMA_col_fin S S v)
    have h4 : 𝒢         (∑ g ∈ S, ‖∑ h ∈ S, MA i g h * v h‖ ^ 2) ≤
        r₁ * 𝒢         (∑ h ∈ S, ‖v h‖ ^ 2) := by
      rw [← 𝒸            hr₁_mem.1, ← 𝓥             (sq_nonneg r₁)]
      exact 𝒬                 h3
    calc _ ≤ 𝒢         (∑ g ∈ S, ‖u g‖ ^ 2) * (r₁ * 𝒢         (∑ h ∈ S, ‖v h‖ ^ 2)) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left h4 (𝒱                _))
      _ = _ := by ring
  have hMB_qform : ∀ i (S : Finset FG) (u v : FG → ℂ),
      ‖∑ g ∈ S, ∑ h ∈ S, star (u g) * MB i g h * v h‖ ≤
        r₂ * 𝒢         (∑ g ∈ S, ‖u g‖ ^ 2) * 𝒢         (∑ h ∈ S, ‖v h‖ ^ 2) := by
    intro i S u v
    have h1 : ‖∑ g ∈ S, ∑ h ∈ S, star (u g) * MB i g h * v h‖ ≤
        ∑ h ∈ S, ‖v h‖ * ‖∑ g ∈ S, star (MB i g h) * u g‖ := by
      rw [𝒰              ]
      have heq : ∑ h ∈ S, ∑ g ∈ S, star (u g) * MB i g h * v h =
          ∑ h ∈ S, v h * star (∑ g ∈ S, star (MB i g h) * u g) :=
        𝒞                rfl fun h _ => by
          simp [𝒩             ]; refine 𝒞                rfl fun g _ => by ring
      rw [heq]
      refine (norm_sum_le _ _).trans (𝒦                 fun h _ => ?_)
      rw [norm_mul, norm_star]
    have h2 := 𝒪                             S (fun h => ‖v h‖)
      (fun h => ‖∑ g ∈ S, star (MB i g h) * u g‖)
    have h3 : ∑ h ∈ S, ‖∑ g ∈ S, star (MB i g h) * u g‖ ^ 2 ≤ r₂ ^ 2 * ∑ g ∈ S, ‖u g‖ ^ 2 :=
      (𝓇                    (fun _ _ => 𝒥                 fun _ _ => sq_nonneg _)
        (𝓆               i)).trans (hMB_row_fin S S u)
    have h4 : 𝒢         (∑ h ∈ S, ‖∑ g ∈ S, star (MB i g h) * u g‖ ^ 2) ≤
        r₂ * 𝒢         (∑ g ∈ S, ‖u g‖ ^ 2) := by
      rw [← 𝒸            hr₂_mem.1, ← 𝓥             (sq_nonneg r₂)]
      exact 𝒬                 h3
    calc _ ≤ 𝒢         (∑ h ∈ S, ‖v h‖ ^ 2) * (r₂ * 𝒢         (∑ g ∈ S, ‖u g‖ ^ 2)) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left h4 (𝒱                _))
      _ = _ := by ring
  choose A hA_ent hA_fin using fun i => op_of_matrix_entries (MA i) r₁ hr₁_mem.1 (hMA_qform i)
  choose B hB_ent hB_fin using fun i => op_of_matrix_entries (MB i) r₂ hr₂_mem.1 (hMB_qform i)
  have hdense : ∀ (T₁ T₂ : H0 →L[ℂ] H0),
      (∀ g h, ⟪e0 g, T₁ (e0 h)⟫_ℂ = ⟪e0 g, T₂ (e0 h)⟫_ℂ) → T₁ = T₂ := by
    intro T₁ T₂ heq
    have hsingle : ∀ h, T₁ (e0 h) = T₂ (e0 h) := by
      intro h; ext g; simpa [inner_e0_left] using heq g h
    have hspan : ∀ v ∈ Submodule.span ℂ (𝓜         e0), T₁ v = T₂ v := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [hx]) hv
      rintro _ ⟨h, rfl⟩; exact hsingle h
    apply ContinuousLinearMap.ext; intro v
    have hcl : v ∈ (Submodule.span ℂ (𝓜         e0)).topologicalClosure := by
      have := lp.hasSum_single (E := fun _ : FG => ℂ) (by norm_num : (2 : ENNReal) ≠ ⊤) v
      refine mem_closure_of_tendsto this (Eventually.of_forall fun S => ?_)
      refine Submodule.sum_mem _ fun g _ => ?_
      have : lp.single 2 g (v g) = (v g) • e0 g := by
        ext x; simp only [e0, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]; split_ifs <;> simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    have hclosed : IsClosed {w : H0 | T₁ w = T₂ w} := isClosed_eq T₁.continuous T₂.continuous
    have hsub : (Submodule.span ℂ (𝓜         e0) : Set H0) ⊆ {w : H0 | T₁ w = T₂ w} := hspan
    exact closure_minimal hsub hclosed hcl
  refine ⟨A, B, r₁, r₂, hr₁_mem.1, hr₂_mem.1, hr12, ?_, ?_, ?_⟩
  · intro i
    refine hdense (A i + B i) (X i) fun g h => ?_
    simp [hA_ent, hB_ent, hMAB]
  · intro v
    have hfin_v : ∀ (S : Finset FG) (w : H0), (∀ h ∉ S, w h = 0) →
        ∑ i, ‖A i w‖ ^ 2 ≤ r₁ ^ 2 * ‖w‖ ^ 2 := by
      intro S w hw
      have hG : ∀ Gset : Finset FG, ∑ i, ∑ g ∈ Gset, ‖(A i w) g‖ ^ 2 ≤ r₁ ^ 2 * ‖w‖ ^ 2 := by
        intro Gset
        simp_rw [hA_fin _ S w hw]
        refine (hMA_col_fin S Gset (fun h => w h)).trans
          (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r₁))
        have hn : ‖w‖ ^ 2 = ∑' h, ‖w h‖ ^ 2 := by
          exact lp2_norm_sq w
        rw [hn]
        exact ((lp2_summable w)).sum_le_tsum S (fun _ _ => sq_nonneg _)
      have hsum_i : ∀ i, Summable (fun g => ‖(A i w) g‖ ^ 2) :=
        fun i => (lp2_summable (A i w))
      have hn_i : ∀ i, ‖A i w‖ ^ 2 = ∑' g, ‖(A i w) g‖ ^ 2 := fun i => by
        exact lp2_norm_sq (A i w)
      simp_rw [hn_i]
      rw [← Summable.tsum_finsetSum fun i _ => hsum_i i]
      refine (summable_sum fun i _ => hsum_i i).tsum_le_of_sum_le fun Gset => ?_
      rw [𝒰              ]; exact hG Gset
    have hhas := (lp.hasSum_single (E := fun _ : FG => ℂ) (by norm_num : (2 : ENNReal) ≠ ⊤) v)
    refine le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ fun i _ => (((A i).continuous.tendsto v).comp hhas).norm.pow 2)
      ((hhas.norm.pow 2).const_mul (r₁ ^ 2))
      (Eventually.of_forall fun S => hfin_v S _ fun h hh => by
        rw [lp_finset_sum_apply]
        exact 𝓊                  fun x hx => by
          have hne : h ≠ x := fun he => hh (he ▸ hx)
          simp [lp.single_apply, hne])
  · intro v
    have hadj_fin : ∀ i (S : Finset FG) (w : H0), (∀ g ∉ S, w g = 0) →
        ∀ h, (ContinuousLinearMap.adjoint (B i) w) h = ∑ g ∈ S, star (MB i g h) * w g := by
      intro i S w hw h
      rw [← inner_e0_left, ContinuousLinearMap.adjoint_inner_right]
      have hw_sum : w = ∑ g ∈ S, (w g) • e0 g := by
        ext x
        rw [lp_finset_sum_apply]
        simp only [lp.coeFn_smul, Pi.smul_apply, e0, lp.single_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hx : x ∈ S <;> simp [hx, hw]
      conv_lhs => rw [hw_sum]
      rw [inner_sum]
      refine 𝒞                rfl fun g _ => ?_
      rw [inner_smul_right, ← inner_conj_symm, hB_ent, starRingEnd_apply]; ring
    have hfin_v : ∀ (S : Finset FG) (w : H0), (∀ g ∉ S, w g = 0) →
        ∑ i, ‖ContinuousLinearMap.adjoint (B i) w‖ ^ 2 ≤ r₂ ^ 2 * ‖w‖ ^ 2 := by
      intro S w hw
      have hsum_i : ∀ i, Summable (fun h => ‖(ContinuousLinearMap.adjoint (B i) w) h‖ ^ 2) :=
        fun i => (lp2_summable _)
      have hn_i : ∀ i, ‖ContinuousLinearMap.adjoint (B i) w‖ ^ 2 =
          ∑' h, ‖(ContinuousLinearMap.adjoint (B i) w) h‖ ^ 2 := fun i => by
        exact lp2_norm_sq _
      simp_rw [hn_i]
      rw [← Summable.tsum_finsetSum fun i _ => hsum_i i]
      refine (summable_sum fun i _ => hsum_i i).tsum_le_of_sum_le fun Gset => ?_
      rw [𝒰              ]
      simp_rw [hadj_fin _ S w hw]
      refine (hMB_row_fin S Gset (fun g => w g)).trans
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r₂))
      have hn : ‖w‖ ^ 2 = ∑' g, ‖w g‖ ^ 2 := by
        exact lp2_norm_sq w
      rw [hn]
      exact ((lp2_summable w)).sum_le_tsum S (fun _ _ => sq_nonneg _)
    have hhas := (lp.hasSum_single (E := fun _ : FG => ℂ) (by norm_num : (2 : ENNReal) ≠ ⊤) v)
    refine le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ fun i _ =>
        (((ContinuousLinearMap.adjoint (B i)).continuous.tendsto v).comp hhas).norm.pow 2)
      ((hhas.norm.pow 2).const_mul (r₂ ^ 2))
      (Eventually.of_forall fun S => hfin_v S _ fun g hg => by
        rw [lp_finset_sum_apply]
        exact 𝓊                  fun x hx => by
          have hne : g ≠ x := fun he => hg (he ▸ hx)
          simp [lp.single_apply, hne])

-- Kesten spectral bound on F_2

def genPair : Fin 4 → Fin 2 × Bool
  | 0 => (0, true)
  | 1 => (0, false)
  | 2 => (1, true)
  | 3 => (1, false)

def gen4 (s : Fin 4) : FG :=
  FreeGroup.mk [genPair s]

def invFin4 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

lemma gen4_inv (s : Fin 4) : (gen4 s)⁻¹ = gen4 (invFin4 s) := by
  fin_cases s <;> rfl

lemma toWord_gen4_mul (s : Fin 4) (g : FG) :
    (gen4 s * g).toWord.length =
      if g.toWord.head? = some ((genPair s).1, !(genPair s).2)
      then g.toWord.length - 1
      else g.toWord.length + 1 := by
  have hmk : gen4 s * g = FreeGroup.mk (genPair s :: g.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
    rfl
  rw [hmk]
  cases hw : g.toWord with
  | nil =>
    have h1 : FreeGroup.IsReduced [genPair s] := 𝔹                      _
    rw [FreeGroup.toWord_mk, h1.reduce_eq]; simp
  | cons a L =>
    have hred : FreeGroup.IsReduced (a :: L) := hw ▸ FreeGroup.isReduced_toWord (x := g)
    rcases a with ⟨a1, a2⟩
    by_cases h : ((genPair s).1, !(genPair s).2) = (a1, a2)
    · have hgp : genPair s = (a1, !a2) := by
        have h1 : (genPair s).1 = a1 := congr_arg Prod.fst h
        have h2 : (!(genPair s).2) = a2 := congr_arg Prod.snd h
        refine Prod.ext h1 ?_
        change (genPair s).2 = !a2
        rw [← h2, Bool.not_not]
      have hcancel : FreeGroup.mk (genPair s :: (a1, a2) :: L) = FreeGroup.mk L := by
        rw [hgp]
        have hst : FreeGroup.Red.Step ((a1, !a2) :: (a1, a2) :: L) L :=
          FreeGroup.Red.Step.not_rev (L₁ := []) (L₂ := L) (x := a1) (b := a2)
        exact Quot.sound hst
      have hLred : FreeGroup.IsReduced L := by
        cases L with
        | nil => exact 𝔾               
        | cons b L' => exact (𝓴.1                      hred).2
      rw [hcancel, FreeGroup.toWord_mk, hLred.reduce_eq]; simp [h.symm]
    · have hcons : FreeGroup.IsReduced (genPair s :: (a1, a2) :: L) := by
        refine 𝓴.2                      ⟨?_, hred⟩
        intro hf; by_contra hb; apply h; refine Prod.ext hf ?_
        cases a2 <;> cases h2 : (genPair s).2 <;> simp_all
      rw [FreeGroup.toWord_mk, hcons.reduce_eq]; simp [Ne.symm h]

noncomputable def kestenWt (g : FG) : ℝ :=
  (𝒢         3) ^ (-(g.toWord.length : ℤ))

lemma kestenWt_pos (g : FG) : 0 < kestenWt g :=
  zpow_pos (𝓯.2             (by norm_num)) _

lemma kestenWt_sum (g : FG) :
    ∑ s : Fin 4, kestenWt ((gen4 s)⁻¹ * g) ≤ 2 * 𝒢         3 * kestenWt g := by
  have hbij : ∑ s : Fin 4, kestenWt ((gen4 s)⁻¹ * g) = ∑ s : Fin 4, kestenWt (gen4 s * g) := by
    simp_rw [gen4_inv]
    exact 𝓺                
      { toFun := invFin4, invFun := invFin4,
        left_inv := fun s => by fin_cases s <;> rfl,
        right_inv := fun s => by fin_cases s <;> rfl } _ _ fun _ => rfl
  rw [hbij]
  have hs3 : (0 : ℝ) < 𝒢         3 := 𝓯.2             (by norm_num)
  have hsq : 𝒢         3 * 𝒢         3 = 3 := 𝒯                  (by norm_num)
  cases hw : g.toWord with
  | nil =>
    have hlen : ∀ s, (gen4 s * g).toWord.length = 1 := fun s => by
      rw [toWord_gen4_mul, hw]; simp
    simp only [kestenWt, hlen, hw, 𝔷              , CharP.cast_eq_zero, neg_zero, zpow_zero,
      mul_one, Nat.cast_one, zpow_neg_one, 𝓩               , 𝓪               , 𝔗               ,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_le_mul_iff_left₀ hs3]
    calc 4 * (𝒢         3)⁻¹ * 𝒢         3 = 4 := by field_simp [hs3.ne']
      _ ≤ 6 := by norm_num
      _ = 2 * 𝒢         3 * 𝒢         3 := by nlinarith [hsq]
  | cons a L =>
    have hpos : 1 ≤ g.toWord.length := by simp [hw]
    have hterm : ∀ s : Fin 4, kestenWt (gen4 s * g) =
        (if ((genPair s).1, !(genPair s).2) = a then 𝒢         3 else (𝒢         3)⁻¹) *
          kestenWt g := by
      intro s
      simp only [kestenWt, toWord_gen4_mul, hw, 𝕀              , Option.some.injEq,
        𝔸               ]
      split_ifs with h1 h2 h2
      · rw [Nat.add_sub_cancel, ← zpow_one_add₀ hs3.ne']; congr 1; push_cast; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [← zpow_neg_one, ← zpow_add₀ hs3.ne']; congr 1; push_cast; ring
    simp_rw [hterm, ← 𝓂             ]
    refine mul_le_mul_of_nonneg_right ?_ (kestenWt_pos g).le
    have hsum : (∑ s : Fin 4,
        if ((genPair s).1, !(genPair s).2) = a then 𝒢         3 else (𝒢         3)⁻¹) =
        𝒢         3 + 3 * (𝒢         3)⁻¹ := by
      rcases a with ⟨a1, a2⟩
      fin_cases a1 <;> cases a2 <;>
        (simp only [Fin.sum_univ_four, genPair]; norm_num; ring)
    rw [hsum, ← mul_le_mul_iff_left₀ hs3]
    have : (𝒢         3 + 3 * (𝒢         3)⁻¹) * 𝒢         3 = 6 := by
      rw [add_mul, hsq]; field_simp [hs3.ne']; norm_num
    have h2 : 2 * 𝒢         3 * 𝒢         3 = 6 := by nlinarith [hsq]
    linarith

lemma kesten_step_l2 (f : FG → ℂ) (hf : Summable (fun g => ‖f g‖ ^ 2)) :
    Summable (fun g => ‖∑ s : Fin 4, f ((gen4 s)⁻¹ * g)‖ ^ 2) ∧
    (∑' g, ‖∑ s : Fin 4, f ((gen4 s)⁻¹ * g)‖ ^ 2) ≤ 12 * ∑' g, ‖f g‖ ^ 2 := by
  have hpt : ∀ g, ‖∑ s : Fin 4, f ((gen4 s)⁻¹ * g)‖ ^ 2 ≤
      2 * 𝒢         3 * ∑ s : Fin 4,
        (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) * ‖f ((gen4 s)⁻¹ * g)‖ ^ 2 := by
    intro g
    have h1 : ‖∑ s : Fin 4, f ((gen4 s)⁻¹ * g)‖ ≤
        ∑ s : Fin 4, 𝒢         (kestenWt ((gen4 s)⁻¹ * g) / kestenWt g) *
          (𝒢         (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) * ‖f ((gen4 s)⁻¹ * g)‖) := by
      refine (norm_sum_le _ _).trans (𝒦                 fun s _ => ?_)
      rw [← mul_assoc, ← 𝓥             (div_nonneg (kestenWt_pos _).le (kestenWt_pos _).le),
        div_mul_div_cancel₀ (kestenWt_pos _).ne', div_self (kestenWt_pos _).ne',
        𝔐            , one_mul]
    have h2 := 𝒪                             𝒳          
      (fun s : Fin 4 => 𝒢         (kestenWt ((gen4 s)⁻¹ * g) / kestenWt g))
      (fun s : Fin 4 => 𝒢         (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) *
        ‖f ((gen4 s)⁻¹ * g)‖)
    have h3 := mul_self_le_mul_self (norm_nonneg _) (h1.trans h2)
    rw [mul_mul_mul_comm, 𝒯                  (𝒥                 fun _ _ => sq_nonneg _),
      𝒯                  (𝒥                 fun _ _ => sq_nonneg _), ← sq] at h3
    simp_rw [mul_pow, 𝒾            (div_nonneg (kestenWt_pos _).le (kestenWt_pos _).le)] at h3
    have hw1 : ∑ s : Fin 4, kestenWt ((gen4 s)⁻¹ * g) / kestenWt g ≤ 2 * 𝒢         3 := by
      simp_rw [div_eq_mul_inv, ← 𝓂             ]
      rw [← div_eq_mul_inv, div_le_iff₀ (kestenWt_pos g)]
      exact kestenWt_sum g
    exact h3.trans (mul_le_mul_of_nonneg_right hw1
      (𝒥                 fun s _ => mul_nonneg (div_nonneg (kestenWt_pos _).le (kestenWt_pos _).le) (sq_nonneg _)))
  have hsum_s : ∀ s : Fin 4,
      Summable (fun g => (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) * ‖f ((gen4 s)⁻¹ * g)‖ ^ 2) := by
    intro s
    refine (Equiv.summable_iff (Equiv.mulLeft (gen4 s))).1 ?_
    refine (hf.mul_left (𝒢         3)).of_nonneg_of_le
      (fun h => mul_nonneg (div_nonneg (kestenWt_pos _).le (kestenWt_pos _).le) (sq_nonneg _)) fun h => ?_
    change (kestenWt (gen4 s * h) / kestenWt ((gen4 s)⁻¹ * (gen4 s * h))) *
      ‖f ((gen4 s)⁻¹ * (gen4 s * h))‖ ^ 2 ≤ 𝒢         3 * ‖f h‖ ^ 2
    rw [inv_mul_cancel_left]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ (kestenWt_pos h)]
    have hle : (gen4 s * h).toWord.length + 1 ≥ h.toWord.length := by
      rw [toWord_gen4_mul]; split_ifs <;> omega
    simp only [kestenWt]
    rw [← zpow_one_add₀ (𝓯.2             (by norm_num)).ne']
    exact zpow_le_zpow_right₀ (by
      rw [← 𝔐            ]; exact 𝒬                 (by norm_num)) (by omega)
  have hsum_rhs : Summable (fun g => 2 * 𝒢         3 * ∑ s : Fin 4,
      (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) * ‖f ((gen4 s)⁻¹ * g)‖ ^ 2) :=
    (summable_sum fun s _ => hsum_s s).mul_left _
  have hsum_lhs := hsum_rhs.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hsum_lhs, (hsum_lhs.tsum_le_tsum hpt hsum_rhs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun s _ => hsum_s s)]
  have hswap : ∑ s : Fin 4, ∑' g, (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) *
      ‖f ((gen4 s)⁻¹ * g)‖ ^ 2 =
      ∑' h, (∑ s : Fin 4, kestenWt ((gen4 s)⁻¹ * h) / kestenWt h) * ‖f h‖ ^ 2 := by
    have hreindex : ∀ s : Fin 4,
        ∑' g, (kestenWt g / kestenWt ((gen4 s)⁻¹ * g)) * ‖f ((gen4 s)⁻¹ * g)‖ ^ 2 =
        ∑' h, (kestenWt (gen4 s * h) / kestenWt h) * ‖f h‖ ^ 2 := by
      intro s
      rw [← Equiv.tsum_eq (Equiv.mulLeft (gen4 s))]
      refine tsum_congr fun h => ?_
      change (kestenWt (gen4 s * h) / kestenWt ((gen4 s)⁻¹ * (gen4 s * h))) *
        ‖f ((gen4 s)⁻¹ * (gen4 s * h))‖ ^ 2 = _
      rw [inv_mul_cancel_left]
    simp_rw [hreindex]
    let eInv : Fin 4 ≃ Fin 4 :=
      { toFun := invFin4, invFun := invFin4,
        left_inv := fun s => by fin_cases s <;> rfl,
        right_inv := fun s => by fin_cases s <;> rfl }
    have hbij : ∑ s : Fin 4, ∑' h, (kestenWt (gen4 s * h) / kestenWt h) * ‖f h‖ ^ 2 =
        ∑ s : Fin 4, ∑' h, (kestenWt ((gen4 s)⁻¹ * h) / kestenWt h) * ‖f h‖ ^ 2 := by
      let phi : Fin 4 → ℝ := fun s => ∑' h, (kestenWt (gen4 s * h) / kestenWt h) * ‖f h‖ ^ 2
      have heq := 𝓺                 eInv phi (fun s => phi (invFin4 s))
        (fun s => congr_arg phi (eInv.left_inv s).symm)
      refine heq.trans (𝒞                rfl fun s _ => ?_)
      simp only [phi, gen4_inv]
    have hsum_inv : ∀ s : Fin 4,
        Summable (fun h => (kestenWt ((gen4 s)⁻¹ * h) / kestenWt h) * ‖f h‖ ^ 2) := fun s => by
      have hs := (Equiv.summable_iff (Equiv.mulLeft (gen4 (invFin4 s)))).2 (hsum_s (invFin4 s))
      refine hs.congr fun h => ?_
      change (kestenWt (gen4 (invFin4 s) * h) /
          kestenWt ((gen4 (invFin4 s))⁻¹ * (gen4 (invFin4 s) * h))) *
        ‖f ((gen4 (invFin4 s))⁻¹ * (gen4 (invFin4 s) * h))‖ ^ 2 = _
      rw [inv_mul_cancel_left, ← gen4_inv s]
    rw [hbij, ← Summable.tsum_finsetSum (fun s _ => hsum_inv s)]
    exact tsum_congr fun h => (𝓂              𝒳          
      (fun s : Fin 4 => kestenWt ((gen4 s)⁻¹ * h) / kestenWt h) (‖f h‖ ^ 2)).symm
  rw [hswap]
  have hle2 : ∑' h, (∑ s : Fin 4, kestenWt ((gen4 s)⁻¹ * h) / kestenWt h) * ‖f h‖ ^ 2 ≤
      2 * 𝒢         3 * ∑' h, ‖f h‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun h => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) ?_
      (hf.mul_left _)
    · simp_rw [div_eq_mul_inv, ← 𝓂             , ← div_eq_mul_inv,
        div_le_iff₀ (kestenWt_pos h)]
      exact kestenWt_sum h
    · refine (hf.mul_left (2 * 𝒢         3)).of_nonneg_of_le (fun h => mul_nonneg (𝒥                 fun _ _ => div_nonneg (kestenWt_pos _).le (kestenWt_pos _).le) (sq_nonneg _)) fun h =>
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp_rw [div_eq_mul_inv, ← 𝓂             , ← div_eq_mul_inv,
        div_le_iff₀ (kestenWt_pos h)]
      exact kestenWt_sum h
  calc 2 * 𝒢         3 * _ ≤ 2 * 𝒢         3 * (2 * 𝒢         3 * ∑' h, ‖f h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle2 (mul_nonneg (by norm_num) (𝒱                3))
    _ = 4 * (𝒢         3 * 𝒢         3) * ∑' h, ‖f h‖ ^ 2 := by ring
    _ = 12 * ∑' h, ‖f h‖ ^ 2 := by rw [𝒯                  (by norm_num : (0 : ℝ) ≤ 3)]; ring

lemma tsum_finsetSum_real {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' a : α, f i a) = ∑' a : α, ∑ i ∈ s, f i a :=
  (Summable.tsum_finsetSum hf).symm

lemma summable_tsum_fst {α β : Type*} {f : α × β → ℝ} (hnn : ∀ p, 0 ≤ f p) (hf : Summable f) :
    Summable (fun a => ∑' b, f (a, b)) :=
  ((summable_prod_of_nonneg hnn).1 hf).2

lemma summable_slice_fst {α β : Type*} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : α × β → E} (hf : Summable f) (a : α) : Summable (fun b => f (a, b)) :=
  hf.comp_injective (fun _ _ h => (Prod.mk.inj h).2)

lemma summable_slice_snd {α β : Type*} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : α × β → E} (hf : Summable f) (b : β) : Summable (fun a => f (a, b)) :=
  hf.comp_injective (fun _ _ h => (Prod.mk.inj h).1)

lemma tsum_prod_real {α β : Type*} {f : α × β → ℝ} (hnn : ∀ p, 0 ≤ f p) (hf : Summable f) :
    (∑' p : α × β, f p) = ∑' a : α, ∑' b : β, f (a, b) :=
  Summable.tsum_prod' hf (fun a => ((summable_prod_of_nonneg hnn).1 hf).1 a)

lemma tsum_prod_cpx {α β : Type*} {f : α × β → ℂ} (hf : Summable f) :
    (∑' p : α × β, f p) = ∑' a : α, ∑' b : β, f (a, b) :=
  Summable.tsum_prod' hf (fun a => summable_slice_fst hf a)

lemma tsum_comm_cpx {α β : Type*} {f : α → β → ℂ} (hf : Summable (Function.uncurry f)) :
    (∑' a : α, ∑' b : β, f a b) = ∑' b : β, ∑' a : α, f a b :=
  (Summable.tsum_comm' (f := f) hf
    (fun a => summable_slice_fst hf a) (fun b => summable_slice_snd hf b)).symm

lemma tsum_le_tsum_real {α : Type*} {f g : α → ℝ} (hle : ∀ a, f a ≤ g a)
    (hf : Summable f) (hg : Summable g) :
    (∑' a : α, f a) ≤ ∑' a : α, g a :=
  Summable.tsum_le_tsum hle hf hg

lemma tsum_mul_left_real {α : Type*} (c : ℝ) (f : α → ℝ) :
    (∑' a : α, c * f a) = c * ∑' a : α, f a :=
  tsum_mul_left

lemma tsum_mul_right_real {α : Type*} (f : α → ℝ) (c : ℝ) :
    (∑' a : α, f a * c) = (∑' a : α, f a) * c :=
  tsum_mul_right

lemma tsum_mul_left_cpx {α : Type*} (c : ℂ) (f : α → ℂ) :
    (∑' a : α, c * f a) = c * ∑' a : α, f a :=
  tsum_mul_left

lemma tsum_mul_right_cpx {α : Type*} (f : α → ℂ) (c : ℂ) :
    (∑' a : α, f a * c) = (∑' a : α, f a) * c :=
  tsum_mul_right

lemma tsum_congr_real {α : Type*} {f g : α → ℝ} (h : ∀ a, f a = g a) :
    (∑' a : α, f a) = ∑' a : α, g a :=
  tsum_congr h

lemma tsum_congr_cpx {α : Type*} {f g : α → ℂ} (h : ∀ a, f a = g a) :
    (∑' a : α, f a) = ∑' a : α, g a :=
  tsum_congr h

lemma tsum_nonneg_real {α : Type*} {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ ∑' a : α, f a :=
  tsum_nonneg h

lemma summable_of_le_real {α : Type*} {f g : α → ℝ} (hg : Summable g)
    (hnn : ∀ a, 0 ≤ f a) (hle : ∀ a, f a ≤ g a) : Summable f :=
  hg.of_nonneg_of_le hnn hle

lemma summable_of_norm_le_cpx {α : Type*} {f : α → ℂ} {g : α → ℝ}
    (hg : Summable g) (hle : ∀ a, ‖f a‖ ≤ g a) : Summable f :=
  Summable.of_norm_bounded hg hle

lemma equiv_tsum_real {α β : Type*} (e : α ≃ β) (f : β → ℝ) :
    (∑' a : α, f (e a)) = ∑' b : β, f b :=
  Equiv.tsum_eq e f

lemma equiv_tsum_cpx {α β : Type*} (e : α ≃ β) (f : β → ℂ) :
    (∑' a : α, f (e a)) = ∑' b : β, f b :=
  Equiv.tsum_eq e f

lemma equiv_summable_real {α β : Type*} (e : α ≃ β) {f : β → ℝ} :
    Summable (fun a => f (e a)) ↔ Summable f :=
  Equiv.summable_iff e

lemma equiv_summable_cpx {α β : Type*} (e : α ≃ β) {f : β → ℂ} :
    Summable (fun a => f (e a)) ↔ Summable f :=
  Equiv.summable_iff e

lemma fubini_bound_real {α β : Type*} {f g : α × β → ℝ} {C : ℝ}
    (hf_nn : ∀ p, 0 ≤ f p) (hg_nn : ∀ p, 0 ≤ g p) (hg : Summable g)
    (hslice_sum : ∀ a, Summable (fun b => f (a, b)))
    (hslice_le : ∀ a, (∑' b, f (a, b)) ≤ C * ∑' b, g (a, b)) :
    Summable f ∧ (∑' p, f p) ≤ C * ∑' p, g p := by
  have hg_a : Summable (fun a => ∑' b, g (a, b)) := summable_tsum_fst hg_nn hg
  have hf_a : Summable (fun a => ∑' b, f (a, b)) :=
    summable_of_le_real (hg_a.mul_left C) (fun _ => tsum_nonneg_real fun b => hf_nn (_, b))
      hslice_le
  have hf : Summable f := (summable_prod_of_nonneg hf_nn).2 ⟨hslice_sum, hf_a⟩
  refine ⟨hf, ?_⟩
  rw [tsum_prod_real hf_nn hf, tsum_prod_real hg_nn hg, ← tsum_mul_left_real]
  exact tsum_le_tsum_real hslice_le hf_a (hg_a.mul_left C)

def diagShearEquiv : FG × FG ≃ FG × FG where
  toFun cg := (cg.2, cg.2 * cg.1)
  invFun gh := (gh.1⁻¹ * gh.2, gh.1)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

lemma kesten_step_prod (K' : FG × FG → ℂ) (hsum_k : Summable (fun p => ‖K' p‖ ^ 2)) :
    Summable (fun p : FG × FG => ‖∑ s : Fin 4, K' ((gen4 s)⁻¹ * p.1, (gen4 s)⁻¹ * p.2)‖ ^ 2) ∧
    (∑' p : FG × FG, ‖∑ s : Fin 4, K' ((gen4 s)⁻¹ * p.1, (gen4 s)⁻¹ * p.2)‖ ^ 2) ≤
      12 * ∑' p : FG × FG, ‖K' p‖ ^ 2 := by
  have hK'_cg : Summable (fun cg : FG × FG => ‖K' (diagShearEquiv cg)‖ ^ 2) :=
    (equiv_summable_real diagShearEquiv).2 hsum_k
  let Fp : FG × FG → ℝ := fun p => ‖∑ s : Fin 4, K' ((gen4 s)⁻¹ * p.1, (gen4 s)⁻¹ * p.2)‖ ^ 2
  have hFcg : ∀ c g : FG, Fp (diagShearEquiv (c, g)) =
      ‖∑ s : Fin 4, K' ((gen4 s)⁻¹ * g, ((gen4 s)⁻¹ * g) * c)‖ ^ 2 :=
    fun c g => by simp only [Fp, diagShearEquiv, Equiv.coe_fn_mk, mul_assoc]
  obtain ⟨hf, hle⟩ := fubini_bound_real
    (f := fun cg => Fp (diagShearEquiv cg))
    (g := fun cg => ‖K' (diagShearEquiv cg)‖ ^ 2) (C := 12)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hK'_cg
    (fun c => (kesten_step_l2 (fun g => K' (g, g * c))
      (summable_slice_fst hK'_cg c)).1.congr fun g => (hFcg c g).symm)
    (fun c => by
      simp_rw [hFcg c]
      exact (kesten_step_l2 (fun g => K' (g, g * c)) (summable_slice_fst hK'_cg c)).2)
  rw [equiv_tsum_real diagShearEquiv Fp,
    equiv_tsum_real diagShearEquiv (fun p => ‖K' p‖ ^ 2)] at hle
  exact ⟨(equiv_summable_real diagShearEquiv).1 hf, hle⟩

def wordProd : ∀ k : ℕ, (Fin k → Fin 4) → FG
  | 0, _ => 1
  | k + 1, α => gen4 (α (Fin.last k)) * wordProd k (Fin.init α)

lemma kesten_iter_prod (k : ℕ) (K : FG × FG → ℂ)
    (hK : Summable (fun p => ‖K p‖ ^ 2)) :
    Summable (fun p : FG × FG => ‖∑ α : Fin k → Fin 4,
      K ((wordProd k α)⁻¹ * p.1, (wordProd k α)⁻¹ * p.2)‖ ^ 2) ∧
    (∑' p : FG × FG, ‖∑ α : Fin k → Fin 4,
      K ((wordProd k α)⁻¹ * p.1, (wordProd k α)⁻¹ * p.2)‖ ^ 2) ≤
      (12 : ℝ) ^ k * ∑' p : FG × FG, ‖K p‖ ^ 2 := by
  induction k with
  | zero =>
    have h1 : ∀ p : FG × FG,
        (∑ α : Fin 0 → Fin 4, K ((wordProd 0 α)⁻¹ * p.1, (wordProd 0 α)⁻¹ * p.2)) = K p :=
      fun p => by simp [wordProd]
    simp_rw [h1, pow_zero, one_mul]
    exact ⟨hK, le_rfl⟩
  | succ k ih =>
    obtain ⟨hsum_k, hle_k⟩ := ih
    let K' : FG × FG → ℂ := fun p =>
      ∑ α : Fin k → Fin 4, K ((wordProd k α)⁻¹ * p.1, (wordProd k α)⁻¹ * p.2)
    have hsplit : ∀ p : FG × FG,
        (∑ α : Fin (k + 1) → Fin 4,
          K ((wordProd (k + 1) α)⁻¹ * p.1, (wordProd (k + 1) α)⁻¹ * p.2)) =
        ∑ s : Fin 4, K' ((gen4 s)⁻¹ * p.1, (gen4 s)⁻¹ * p.2) := fun p => by
      rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin 4)).sum_comp, 𝒲                    ]
      refine 𝒞                rfl fun s _ => 𝒞                rfl fun β _ => ?_
      simp [wordProd, Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last, mul_inv_rev, mul_assoc]
    simp_rw [hsplit]
    obtain ⟨hsum1, hle1⟩ := kesten_step_prod K' hsum_k
    refine ⟨hsum1, hle1.trans ?_⟩
    calc 12 * ∑' p, ‖K' p‖ ^ 2
        ≤ 12 * ((12 : ℝ) ^ k * ∑' p, ‖K p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle_k (by norm_num)
      _ = (12 : ℝ) ^ (k + 1) * ∑' p, ‖K p‖ ^ 2 := by ring

/-- No linear projection `B(ℓ²(F₂)) → L(F₂)` satisfies uniform cb amplification bounds. -/
theorem no_cb_proj_LF2 (P : (H0 →L[ℂ] H0) →ₗ[ℂ] (H0 →L[ℂ] H0))
    (C : ℝ) (hC : 0 ≤ C)
    (hcb : ∀ (n : ℕ) (a : Fin n → Fin n → (H0 →L[ℂ] H0)) (r : ℝ), 0 ≤ r →
      AmplificationBound a r → AmplificationBound (fun i j => P (a i j)) (C * r))
    (hrange : ∀ x, inLF2 (P x))
    (hproj : ∀ g : FG, P (lamG g) = lamG g) : False := by
  have hstep : ∀ k : ℕ, (4 : ℝ) ^ k ≤ C ^ 2 * (𝒢         12) ^ k := by
    intro k
    let m := 4 ^ k
    have hm_pos : 0 < m := by positivity
    let eIdx : Fin m ≃ (Fin k → Fin 4) :=
      (𝔖                        (by simp [m])).symm
    let X : Fin m → (H0 →L[ℂ] H0) := fun i => lamG (wordProd k (eIdx i))
    let R : ℝ := (𝒢         (𝒢         12)) ^ k
    have hR : 0 < R := by positivity
    have hR2 : R ^ 2 = (𝒢         12) ^ k := by
      change (𝒢         (𝒢         12) ^ k) ^ 2 = _
      rw [← pow_mul, mul_comm k 2, pow_mul, 𝒾            (𝒱                _)]
    have hR4 : (R ^ 2) ^ 2 = (12 : ℝ) ^ k := by
      rw [hR2, ← pow_mul, mul_comm k 2, pow_mul, 𝒾            (by norm_num)]
    have hHS : ∀ (F : Finset FG) (K : Matrix F F ℂ),
        hsNormSq (∑ i, (𝓚         fun p q : F => ⟪e0 p.1, X i (e0 q.1)⟫_ℂ) * K *
          (𝓚         fun p q : F => ⟪e0 p.1, X i (e0 q.1)⟫_ℂ)ᴴ) ≤
          (R ^ 2) ^ 2 * hsNormSq K := by
      intro F K
      let Kext : FG × FG → ℂ := fun ⟨g, h⟩ =>
        if hg : g ∈ F then if hh : h ∈ F then K ⟨g, hg⟩ ⟨h, hh⟩ else 0 else 0
      have hK_fin : Summable (fun p => ‖Kext p‖ ^ 2) := by
        refine summable_of_ne_finset_zero (s := F ×ˢ F) fun ⟨g, h⟩ hgh => ?_
        simp only [𝓼                 , not_and] at hgh
        by_cases hg : g ∈ F
        · simp [Kext, hg, hgh hg]
        · simp [Kext, hg]
      have hK_norm : ∑' p, ‖Kext p‖ ^ 2 = hsNormSq K := by
        rw [tsum_eq_sum (s := F ×ˢ F)]
        · rw [𝓻                 , hsNormSq]
          rw [← 𝔀                 F]
          refine 𝒞                rfl fun p _ => ?_
          rw [← 𝔀                 F]
          refine 𝒞                rfl fun q _ => ?_
          simp [Kext, p.2, q.2]
        · rintro ⟨g, h⟩ hgh
          simp only [𝓼                 , not_and] at hgh
          by_cases hg : g ∈ F <;> simp [Kext, hg, hgh]
      obtain ⟨hsum_iter, hle_iter⟩ := kesten_iter_prod k Kext hK_fin
      rw [hR4, ← hK_norm]
      refine le_trans ?_ hle_iter
      have hentry : ∀ p q : F,
          (∑ i, (𝓚         fun a b : F => ⟪e0 a.1, X i (e0 b.1)⟫_ℂ) * K *
            (𝓚         fun a b : F => ⟪e0 a.1, X i (e0 b.1)⟫_ℂ)ᴴ) p q =
          ∑ α : Fin k → Fin 4, Kext ((wordProd k α)⁻¹ * p.1, (wordProd k α)⁻¹ * q.1) := by
        intro p q
        simp only [𝔁               ]
        rw [← eIdx.symm.sum_comp]
        refine 𝒞                rfl fun α _ => ?_
        set w := wordProd k α
        have hmat : ∀ a b : F, ⟪e0 a.1, lamG w (e0 b.1)⟫_ℂ =
            if w⁻¹ * a.1 = b.1 then 1 else 0 := by
          intro a b
          rw [inner_e0_left, lamG_apply]
          simp only [e0, lp.single_apply, Pi.single_apply]
        have hXα : X (eIdx.symm α) = lamG w := by simp [X, w]
        simp only [hXα, 𝓨               , 𝔇              , 𝓃                         , hmat,
          apply_ite star, star_one, star_zero, 𝓂             ]
        by_cases hq : w⁻¹ * q.1 ∈ F
        · rw [𝒷                    (⟨w⁻¹ * q.1, hq⟩ : F)]
          · by_cases hp : w⁻¹ * p.1 ∈ F
            · rw [𝒷                    (⟨w⁻¹ * p.1, hp⟩ : F)]
              · simp [Kext, hp, hq]
              · intro a _ ha; have : w⁻¹ * p.1 ≠ a.1 := fun h => ha (Subtype.ext h.symm); simp [this]
              · simp
            · rw [𝓊                 ]
              · simp [Kext, hp]
              · intro a _; have : w⁻¹ * p.1 ≠ a.1 := fun h => hp (h ▸ a.2); simp [this]
          · intro b _ hb; refine 𝓊                  fun a _ => ?_
            have : w⁻¹ * q.1 ≠ b.1 := fun h => hb (Subtype.ext h.symm); simp [this]
          · simp
        · rw [𝓊                 ]
          · simp [Kext, hq]
          · intro b _; refine 𝓊                  fun a _ => ?_
            have : w⁻¹ * q.1 ≠ b.1 := fun h => hq (h ▸ b.2); simp [this]
      calc hsNormSq _
          = ∑ p : F, ∑ q : F,
              ‖∑ α, Kext ((wordProd k α)⁻¹ * p.1, (wordProd k α)⁻¹ * q.1)‖ ^ 2 := by
            simp only [hsNormSq, hentry]
        _ = ∑ x ∈ F ×ˢ F,
              ‖∑ α, Kext ((wordProd k α)⁻¹ * x.1, (wordProd k α)⁻¹ * x.2)‖ ^ 2 := by
            rw [𝓻                 , 𝒽                   F (fun x => ∑ q : F,
              ‖∑ α, Kext ((wordProd k α)⁻¹ * x, (wordProd k α)⁻¹ * q.1)‖ ^ 2)]
            exact 𝒞                rfl fun p _ => 𝒽                   F
              (fun y => ‖∑ α, Kext ((wordProd k α)⁻¹ * p, (wordProd k α)⁻¹ * y)‖ ^ 2)
        _ ≤ _ := hsum_iter.sum_le_tsum (F ×ˢ F) fun _ _ => sq_nonneg _
    obtain ⟨A, B, r₁, r₂, hr₁, hr₂, hr, hAB, hA, hB⟩ := pisier_H0_decomp hR X hHS
    let i0 : Fin m := ⟨0, hm_pos⟩
    -- Column cb bound on A
    have hPA : 𝒢         (∑ i, ‖P (A i) (e0 1)‖ ^ 2) ≤ C * r₁ := by
      let Amat : Fin m → Fin m → (H0 →L[ℂ] H0) := fun i j => if j = i0 then A i else 0
      have hamp : AmplificationBound Amat r₁ := by
        intro v
        have hsi : ∀ i, (∑ j, Amat i j (v j)) = A i (v i0) := fun i => by
          rw [𝒷                    i0]; · simp [Amat]
          · intro j _ hj; simp [Amat, hj]
          · simp
        simp_rw [hsi]
        exact (hA (v i0)).trans (mul_le_mul_of_nonneg_left
          (𝓇                    (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (𝓆               i0)) (sq_nonneg r₁))
      have hPamp := hcb m Amat r₁ hr₁ hamp (fun j => if j = i0 then e0 1 else 0)
      have hlhs : ∑ i, ‖∑ j, P (Amat i j) (if j = i0 then e0 1 else 0)‖ ^ 2 =
          ∑ i, ‖P (A i) (e0 1)‖ ^ 2 :=
        𝒞                rfl fun i _ => by
          rw [𝒷                    i0]; · simp [Amat]
          · intro j _ hj; simp [hj]
          · simp
      have hrhs : ∑ j : Fin m, ‖(if j = i0 then e0 1 else 0 : H0)‖ ^ 2 = 1 := by
        rw [𝒷                    i0]; · simp [norm_e0]
        · intro j _ hj; simp [hj]
        · simp
      rw [hlhs, hrhs, mul_one] at hPamp
      rw [← 𝒸            (by positivity : 0 ≤ C * r₁)]
      exact 𝒬                 hPamp
    -- Row cb bound on B (using traciality of e0 1 on LF2)
    have hPB : 𝒢         (∑ j, ‖P (B j) (e0 1)‖ ^ 2) ≤ C * r₂ := by
      let Bmat : Fin m → Fin m → (H0 →L[ℂ] H0) := fun i j => if i = i0 then B j else 0
      have hamp : AmplificationBound Bmat r₂ := by
        intro v
        have hsum_i : ∑ i : Fin m, ‖∑ j, Bmat i j (v j)‖ ^ 2 = ‖∑ j, B j (v j)‖ ^ 2 := by
          rw [𝒷                    i0]
          · simp [Bmat]
          · intro i _ hi; simp [Bmat, hi]
          · simp
        rw [hsum_i]
        set w := ∑ j, B j (v j)
        by_cases hw : ‖w‖ = 0
        · rw [hw, zero_pow (by norm_num : 2 ≠ 0)]
          exact mul_nonneg (sq_nonneg r₂) (𝒥                 fun _ _ => sq_nonneg _)
        · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
          have h1 : ‖w‖ ^ 2 ≤ ∑ j, ‖ContinuousLinearMap.adjoint (B j) w‖ * ‖v j‖ := by
            have heq : ((‖w‖ ^ 2 : ℝ) : ℂ) =
                ∑ j, ⟪ContinuousLinearMap.adjoint (B j) w, v j⟫_ℂ := by
              have hnw : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
              rw [← hnw]
              conv_lhs => rw [show w = ∑ j, B j (v j) from rfl]
              rw [inner_sum]
              exact 𝒞                rfl fun j _ =>
                (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
            calc ‖w‖ ^ 2 ≤ ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ := by simp
              _ = ‖∑ j, ⟪ContinuousLinearMap.adjoint (B j) w, v j⟫_ℂ‖ := by rw [heq]
              _ ≤ ∑ j, ‖ContinuousLinearMap.adjoint (B j) w‖ * ‖v j‖ :=
                  (norm_sum_le _ _).trans (𝒦                 fun j _ =>
                    norm_inner_le_norm _ _)
          have h2 := 𝒪                             𝒳          
            (fun j => ‖ContinuousLinearMap.adjoint (B j) w‖) (fun j => ‖v j‖)
          have h3 : 𝒢         (∑ j, ‖ContinuousLinearMap.adjoint (B j) w‖ ^ 2) ≤ r₂ * ‖w‖ := by
            rw [← 𝒸            (by positivity : 0 ≤ r₂ * ‖w‖)]
            exact 𝒬                 (by rw [mul_pow]; exact hB w)
          have h4 : ‖w‖ ^ 2 ≤ ‖w‖ * (r₂ * 𝒢         (∑ j, ‖v j‖ ^ 2)) := by
            calc ‖w‖ ^ 2 ≤ (r₂ * ‖w‖) * 𝒢         (∑ j, ‖v j‖ ^ 2) :=
                  (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (𝒱                _))
              _ = _ := by ring
          have h5 : ‖w‖ ≤ r₂ * 𝒢         (∑ j, ‖v j‖ ^ 2) :=
            le_of_mul_le_mul_left (by simpa [sq] using h4) hw_pos
          calc ‖w‖ ^ 2 ≤ (r₂ * 𝒢         (∑ j, ‖v j‖ ^ 2)) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg w]) h5
            _ = r₂ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
                rw [mul_pow, 𝒾            (𝒥                 fun _ _ => sq_nonneg _)]
      let vj : Fin m → H0 := fun j => ContinuousLinearMap.adjoint (P (B j)) (e0 1)
      have hPamp := hcb m Bmat r₂ hr₂ hamp vj
      have hlhs : ‖∑ j, P (B j) (vj j)‖ ^ 2 ≤
          ∑ i : Fin m, ‖∑ j, P (Bmat i j) (vj j)‖ ^ 2 := by
        refine le_trans ?_ (𝓇                    (fun _ _ => sq_nonneg _) (𝓆               i0))
        simp [Bmat]
      set S := ∑ j, ‖vj j‖ ^ 2
      have hS_le : S ^ 2 ≤ ‖∑ j, P (B j) (vj j)‖ ^ 2 := by
        have hid : ((S : ℝ) : ℂ) = ⟪e0 1, ∑ j, P (B j) (vj j)⟫_ℂ := by
          simp only [S, inner_sum, 𝓍                 ]
          refine 𝒞                rfl fun j _ => ?_
          rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have h1 : S ≤ ‖∑ j, P (B j) (vj j)‖ := by
          calc S ≤ ‖((S : ℝ) : ℂ)‖ := by rw [𝒻                , 𝔴               ]; exact le_abs_self S
            _ = ‖⟪e0 1, ∑ j, P (B j) (vj j)⟫_ℂ‖ := by rw [hid]
            _ ≤ ‖e0 1‖ * ‖∑ j, P (B j) (vj j)‖ := norm_inner_le_norm _ _
            _ = ‖∑ j, P (B j) (vj j)‖ := by rw [norm_e0, one_mul]
        exact sq_le_sq' (by linarith [show 0 ≤ S from 𝒥                 fun _ _ => sq_nonneg _]) h1
      have hS2 : S ^ 2 ≤ (C * r₂) ^ 2 * S := hS_le.trans (hlhs.trans hPamp)
      have hS_bd : S ≤ (C * r₂) ^ 2 := by
        by_cases hS0 : S = 0
        · rw [hS0]; positivity
        · have hSp : 0 < S := lt_of_le_of_ne (𝒥                 fun _ _ => sq_nonneg _) (Ne.symm hS0)
          exact le_of_mul_le_mul_right (by simpa [sq, mul_comm] using hS2) hSp
      have htr : ∑ j, ‖P (B j) (e0 1)‖ ^ 2 = S :=
        𝒞                rfl fun j _ => tracial_norm_eq (hrange (B j))
      rw [htr, ← 𝒸            (by positivity : 0 ≤ C * r₂)]
      exact 𝒬                 hS_bd
    -- Triangle inequality in ℓ²(Fin m)
    have hPX_eq : ∑ i, ‖P (X i) (e0 1)‖ ^ 2 = (4 : ℝ) ^ k := by
      have h1 : ∀ i, ‖P (X i) (e0 1)‖ ^ 2 = 1 := by
        intro i; simp [X, hproj, lamG_e0_one, norm_e0]
      simp [h1, m]
    have htri : 𝒢         (∑ i, ‖P (X i) (e0 1)‖ ^ 2) ≤
        𝒢         (∑ i, ‖P (A i) (e0 1)‖ ^ 2) + 𝒢         (∑ i, ‖P (B i) (e0 1)‖ ^ 2) := by
      have hsq : ∑ i, ‖P (X i) (e0 1)‖ ^ 2 ≤
          (𝒢         (∑ i, ‖P (A i) (e0 1)‖ ^ 2) + 𝒢         (∑ i, ‖P (B i) (e0 1)‖ ^ 2)) ^ 2 := by
        have hpt : ∀ i, ‖P (X i) (e0 1)‖ ^ 2 ≤
            (‖P (A i) (e0 1)‖ + ‖P (B i) (e0 1)‖) ^ 2 := fun i => by
          rw [← hAB i, map_add, add_apply]
          gcongr; exact norm_add_le _ _
        calc ∑ i, ‖P (X i) (e0 1)‖ ^ 2
            ≤ ∑ i, (‖P (A i) (e0 1)‖ + ‖P (B i) (e0 1)‖) ^ 2 :=
              𝒦                 fun i _ => hpt i
          _ = (∑ i, ‖P (A i) (e0 1)‖ ^ 2) + (∑ i, ‖P (B i) (e0 1)‖ ^ 2) +
              2 * ∑ i, ‖P (A i) (e0 1)‖ * ‖P (B i) (e0 1)‖ := by
              simp_rw [add_sq, 𝓀                     , 𝒩             ]; ring
          _ ≤ _ := by
              rw [add_sq, 𝒾            (𝒥                 fun _ _ => sq_nonneg _),
                𝒾            (𝒥                 fun _ _ => sq_nonneg _)]
              have := 𝒪                             𝒳          
                (fun i => ‖P (A i) (e0 1)‖) (fun i => ‖P (B i) (e0 1)‖)
              linarith
      rw [← 𝒸            (add_nonneg (𝒱                _) (𝒱                _))]
      exact 𝒬                 hsq
    have hCR : 𝒢         ((4 : ℝ) ^ k) ≤ C * R := by
      rw [← hPX_eq]
      calc _ ≤ C * r₁ + C * r₂ := htri.trans (add_le_add hPA hPB)
        _ = C * (r₁ + r₂) := by ring
        _ ≤ C * R := mul_le_mul_of_nonneg_left hr hC
    have hsq := mul_self_le_mul_self (𝒱                _) hCR
    rw [𝒯                  (by positivity), mul_mul_mul_comm, ← sq, ← sq, hR2] at hsq
    exact hsq
  -- Square and let k → ∞
  have hratio : ∀ k : ℕ, ((4 : ℝ) / 3) ^ k ≤ C ^ 4 := by
    intro k
    have hk := hstep k
    have hsq := mul_self_le_mul_self (by positivity) hk
    have h1 : (4 : ℝ) ^ k * (4 : ℝ) ^ k = (16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (C ^ 2 * (𝒢         12) ^ k) * (C ^ 2 * (𝒢         12) ^ k) =
        C ^ 4 * (12 : ℝ) ^ k := by
      have hs : (𝒢         12) ^ k * (𝒢         12) ^ k = (12 : ℝ) ^ k := by
        rw [← mul_pow, 𝒯                  (by norm_num)]
      calc _ = (C ^ 2 * C ^ 2) * ((𝒢         12) ^ k * (𝒢         12) ^ k) := by ring
        _ = C ^ 4 * (12 : ℝ) ^ k := by rw [hs]; ring
    rw [h1, h2] at hsq
    have h12 : (0 : ℝ) < (12 : ℝ) ^ k := by positivity
    rw [div_pow, show ((4 : ℝ) ^ k / (3 : ℝ) ^ k) = (16 : ℝ) ^ k / (12 : ℝ) ^ k by
      rw [← div_pow, ← div_pow]; norm_num, div_le_iff₀ h12]
    exact hsq
  have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨k, hk⟩ := (𝔲.1                    htend (C ^ 4 + 1)).exists
  linarith [hratio k]

/-! #### Section 3: Graded Hopf von Neumann algebra counterexample -/

abbrev QPos := {q : ℚ // 0 < q}

instance : Add QPos := ⟨fun q r => ⟨q.1 + r.1, add_pos q.2 r.2⟩⟩

abbrev Idx := QPos × FG
abbrev Htot := lp (fun _ : Idx => ℂ) 2
abbrev Hsq := lp (fun _ : Idx × Idx => ℂ) 2

/-- Unitary identification of `Square Htot = Completion (Htot ⊗[ℂ] Htot)` with `ℓ²(Idx × Idx)`. -/
noncomputable def tensorToHsqAux (x y : Htot) : Hsq :=
  ⟨fun p => x p.1 * y p.2, by
    refine memℓp2_of_summable ?_
    have hx : Summable (fun a => ‖x a‖ ^ 2) := (lp2_summable x)
    have hy : Summable (fun b => ‖y b‖ ^ 2) := (lp2_summable y)
    simpa [norm_mul, mul_pow] using hx.mul_of_nonneg hy
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)⟩

noncomputable def tensorToHsqLin : Htot ⊗[ℂ] Htot →ₗ[ℂ] Hsq :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => tensorToHsqAux x y
          map_add' := fun y₁ y₂ => by ext p; change x p.1 * (y₁ p.2 + y₂ p.2) = x p.1 * y₁ p.2 + x p.1 * y₂ p.2; ring
          map_smul' := fun c y => by ext p; simp [tensorToHsqAux, mul_left_comm] }
      map_add' := fun x₁ x₂ => by ext y p; change (x₁ p.1 + x₂ p.1) * y p.2 = x₁ p.1 * y p.2 + x₂ p.1 * y p.2; ring
      map_smul' := fun c x => by ext y p; simp [tensorToHsqAux, mul_assoc] }

lemma inner_tensorToHsqLin (t₁ t₂ : Htot ⊗[ℂ] Htot) :
    ⟪tensorToHsqLin t₁, tensorToHsqLin t₂⟫_ℂ = ⟪t₁, t₂⟫_ℂ := by
  refine TensorProduct.induction_on t₁ (by simp) ?_
    (fun a b ha hb => by simp [map_add, inner_add_left, ha, hb])
  intro x₁ y₁
  refine TensorProduct.induction_on t₂ (by simp) ?_
    (fun a b ha hb => by simp [map_add, inner_add_right, ha, hb])
  intro x₂ y₂
  simp only [tensorToHsqLin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.inner_tmul, lp.inner_eq_tsum, tensorToHsqAux]
  have hx : Summable (fun a : Idx => ⟪x₁ a, x₂ a⟫_ℂ) := lp.summable_inner x₁ x₂
  have hy : Summable (fun b : Idx => ⟪y₁ b, y₂ b⟫_ℂ) := lp.summable_inner y₁ y₂
  have hterm : ∀ p : Idx × Idx, ⟪x₁ p.1 * y₁ p.2, x₂ p.1 * y₂ p.2⟫_ℂ =
      ⟪x₁ p.1, x₂ p.1⟫_ℂ * ⟪y₁ p.2, y₂ p.2⟫_ℂ := fun p => by
    simp; ring
  simp_rw [hterm]
  exact (tsum_mul_tsum_of_summable_norm hx.norm hy.norm).symm

noncomputable def tensorToHsqIsom : Htot ⊗[ℂ] Htot →ₗᵢ[ℂ] Hsq :=
  { tensorToHsqLin with
    norm_map' := fun t => by
      refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
      have h := congr_arg RCLike.re (inner_tensorToHsqLin t t)
      have h1 : RCLike.re ⟪tensorToHsqLin t, tensorToHsqLin t⟫_ℂ = ‖tensorToHsqLin t‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) (tensorToHsqLin t)
      have h2 : RCLike.re ⟪t, t⟫_ℂ = ‖t‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) t
      rw [h1, h2] at h; exact h }

noncomputable def squareEquiv : Square Htot ≃ₗᵢ[ℂ] Hsq := by
  let f : Square Htot →L[ℂ] Hsq :=
    (UniformSpace.Completion.toComplL.comp tensorToHsqIsom.toContinuousLinearMap) |> fun _ =>
      { toLinearMap :=
          { toFun := UniformSpace.Completion.extension tensorToHsqIsom.toContinuousLinearMap
            map_add' := fun a b => by
              refine UniformSpace.Completion.induction_on₂ a b
                (isClosed_eq (UniformSpace.Completion.continuous_extension.comp continuous_add)
                  ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
                    (UniformSpace.Completion.continuous_extension.comp continuous_snd)))
                fun x y => by
                  rw [← UniformSpace.Completion.coe_add,
                    UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous,
                    UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous,
                    UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous,
                    map_add]
            map_smul' := fun c a => by
              refine UniformSpace.Completion.induction_on a
                (isClosed_eq
                  (UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c))
                  ((continuous_const_smul c).comp UniformSpace.Completion.continuous_extension))
                fun x => by
                  rw [← UniformSpace.Completion.coe_smul,
                    UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous,
                    UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous,
                    map_smul]; rfl }
        cont := UniformSpace.Completion.continuous_extension }
  have hnorm : ∀ z : Square Htot, ‖f z‖ = ‖z‖ := fun z =>
    UniformSpace.Completion.induction_on z
      (isClosed_eq f.continuous.norm continuous_norm) fun t => by
        change ‖UniformSpace.Completion.extension _ (t : Square Htot)‖ = _
        rw [UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous,
          UniformSpace.Completion.norm_coe, LinearIsometry.coe_toContinuousLinearMap,
          tensorToHsqIsom.norm_map]
  let fi : Square Htot →ₗᵢ[ℂ] Hsq := { f.toLinearMap with norm_map' := hnorm }
  have hsurj : Function.Surjective fi := by
    intro w
    have hclosed : IsClosed (𝓜         fi) :=
      fi.isometry.isUniformInducing.isComplete_range.isClosed
    have hsingle : ∀ p : Idx × Idx, ∀ c : ℂ, lp.single 2 p c ∈ 𝓜         fi := by
      rintro ⟨a, b⟩ c
      refine ⟨tensorVector (lp.single 2 a c) (lp.single 2 b 1), ?_⟩
      change UniformSpace.Completion.extension _ _ = _
      rw [tensorVector,
        UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous]
      ext ⟨a', b'⟩
      simp only [LinearIsometry.coe_toContinuousLinearMap, tensorToHsqIsom,
        LinearIsometry.coe_mk, tensorToHsqLin, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, tensorToHsqAux, lp.single_apply]
      by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
    have hspan : ∀ S : Finset (Idx × Idx),
        (∑ p ∈ S, lp.single 2 p (w p)) ∈ 𝓜         fi := fun S => by
      change _ ∈ (fi.toLinearMap.range : Set Hsq)
      exact Submodule.sum_mem _ fun p _ => hsingle p (w p)
    exact hclosed.mem_of_tendsto
      (lp.hasSum_single (E := fun _ : Idx × Idx => ℂ) (by norm_num) w)
      (Eventually.of_forall hspan)
  exact LinearIsometryEquiv.ofSurjective fi hsurj

lemma squareEquiv_tensorVector (x y : Htot) (p : Idx × Idx) :
    squareEquiv (tensorVector x y) p = x p.1 * y p.2 := by
  change (UniformSpace.Completion.extension tensorToHsqIsom.toContinuousLinearMap
    ((x ⊗ₜ[ℂ] y : Htot ⊗[ℂ] Htot) : Square Htot)) p = _
  rw [UniformSpace.Completion.extension_coe tensorToHsqIsom.toContinuousLinearMap.uniformContinuous]
  rfl

/-! Block operators on `Htot = ℓ²(QPos × FG)` -/

noncomputable def sliceQ (q : QPos) (v : Htot) : H0 :=
  ⟨fun g => v (q, g), by
    refine memℓp2_of_summable ?_
    exact ((lp2_summable v)).comp_injective (fun _ _ h => (Prod.mk.inj h).2)⟩

lemma summable_sliceQ_sq (v : Htot) : Summable (fun q : QPos => ‖sliceQ q v‖ ^ 2) :=
  (summable_tsum_fst (fun _ => sq_nonneg _) (lp2_summable v)).congr fun q =>
    (lp2_norm_sq (sliceQ q v)).symm

lemma norm_sq_eq_tsum_sliceQ (v : Htot) : ‖v‖ ^ 2 = ∑' q : QPos, ‖sliceQ q v‖ ^ 2 := by
  rw [lp2_norm_sq v, (lp2_summable v).tsum_prod]
  exact tsum_congr fun q => (lp2_norm_sq (sliceQ q v)).symm

lemma inner_eq_tsum_sliceQ (u v : Htot) :
    ⟪u, v⟫_ℂ = ∑' q : QPos, ⟪sliceQ q u, sliceQ q v⟫_ℂ := by
  have hs : Summable (fun p : QPos × FG => ⟪u p, v p⟫_ℂ) := lp.summable_inner u v
  rw [lp.inner_eq_tsum, Summable.tsum_prod' hs (fun q => summable_slice_fst hs q)]
  exact tsum_congr fun q => (lp.inner_eq_tsum (sliceQ q u) (sliceQ q v)).symm

lemma embedQ_memℓp (q : QPos) (w : H0) :
    Memℓp (fun p : Idx => if p.1 = q then w p.2 else 0) 2 := by
  refine memℓp2_of_summable ?_
  let f : Idx → ℝ := fun p => ‖(if p.1 = q then w p.2 else 0 : ℂ)‖ ^ 2
  have hsupp : ∀ p ∉ 𝓜         (fun g : FG => ((q, g) : Idx)), f p = 0 := by
    rintro ⟨r, g⟩ hrg
    have hne : r ≠ q := fun h => hrg ⟨g, Prod.ext h.symm rfl⟩
    simp [f, hne]
  exact (Function.Injective.summable_iff (f := f)
    (fun _ _ h => (Prod.mk.inj h).2) hsupp).1
    ((lp2_summable w).congr fun g => by simp [f])

noncomputable def embedQIsom (q : QPos) : H0 →ₗᵢ[ℂ] Htot where
  toFun w := ⟨fun p => if p.1 = q then w p.2 else 0, embedQ_memℓp q w⟩
  map_add' u v := by
    ext p; change (if p.1 = q then (u + v) p.2 else 0) =
      (if p.1 = q then u p.2 else 0) + (if p.1 = q then v p.2 else 0)
    split_ifs <;> simp
  map_smul' c v := by
    ext p; change (if p.1 = q then (c • v) p.2 else 0) = c • (if p.1 = q then v p.2 else 0)
    split_ifs <;> simp
  norm_map' w := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    rw [norm_sq_eq_tsum_sliceQ, tsum_eq_single q]
    · congr 1; apply congr_arg norm; ext g; simp [sliceQ]
    · intro r hr
      have hz : sliceQ r ⟨fun p : Idx => if p.1 = q then w p.2 else 0,
          embedQ_memℓp q w⟩ = 0 := by ext g; simp [sliceQ, hr]
      simp [hz]

noncomputable def embedQ (q : QPos) : H0 →L[ℂ] Htot := (embedQIsom q).toContinuousLinearMap

lemma embedQ_apply (q : QPos) (w : H0) (p : Idx) :
    embedQ q w p = if p.1 = q then w p.2 else 0 := rfl

lemma norm_embedQ (q : QPos) (w : H0) : ‖embedQ q w‖ = ‖w‖ := (embedQIsom q).norm_map w

noncomputable def sliceQL (q : QPos) : Htot →L[ℂ] H0 :=
  LinearMap.mkContinuous
    { toFun := sliceQ q
      map_add' := fun _ _ => by ext g; rfl
      map_smul' := fun _ _ => by ext g; rfl }
    1 fun v => by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
      rw [norm_sq_eq_tsum_sliceQ]
      exact Summable.le_tsum (summable_sliceQ_sq v) q fun _ _ => sq_nonneg _

lemma norm_sliceQ_le (q : QPos) (v : Htot) : ‖sliceQ q v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [norm_sq_eq_tsum_sliceQ]
  exact Summable.le_tsum (summable_sliceQ_sq v) q fun _ _ => sq_nonneg _

lemma sliceQ_embedQ_self (q : QPos) (w : H0) : sliceQ q (embedQ q w) = w := by
  ext g; simp [sliceQ, embedQ_apply]

lemma sliceQ_embedQ_ne {q r : QPos} (h : r ≠ q) (w : H0) : sliceQ r (embedQ q w) = 0 := by
  ext g; simp [sliceQ, embedQ_apply, h]

/-- Direct-sum operator `⊕_q fam q` on `Htot`. -/
lemma diagOp_memℓp (fam : QPos → (H0 →L[ℂ] H0)) (B : ℝ) (hB : 0 ≤ B)
    (hbdd : ∀ q, ‖fam q‖ ≤ B) (v : Htot) :
    Memℓp (fun p : Idx => fam p.1 (sliceQ p.1 v) p.2) 2 := by
  refine memℓp2_of_summable ((summable_prod_of_nonneg fun _ => sq_nonneg _).2 ?_)
  refine ⟨fun q => lp2_summable (fam q (sliceQ q v)),
    ((summable_sliceQ_sq v).mul_left (B ^ 2)).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => sq_nonneg _) fun q => ?_⟩
  have hnn : 0 ≤ B * ‖sliceQ q v‖ := mul_nonneg hB (norm_nonneg _)
  change (∑' g : FG, ‖fam q (sliceQ q v) g‖ ^ 2) ≤ B ^ 2 * ‖sliceQ q v‖ ^ 2
  rw [← lp2_norm_sq]
  calc ‖fam q (sliceQ q v)‖ ^ 2 ≤ (B * ‖sliceQ q v‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (fam q (sliceQ q v))])
          (((fam q).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hbdd q) (norm_nonneg _)))
    _ = B ^ 2 * ‖sliceQ q v‖ ^ 2 := mul_pow _ _ _

noncomputable def diagOp (fam : QPos → (H0 →L[ℂ] H0)) (B : ℝ) (hB : 0 ≤ B)
    (hbdd : ∀ q, ‖fam q‖ ≤ B) : Htot →L[ℂ] Htot :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun p => fam p.1 (sliceQ p.1 v) p.2, diagOp_memℓp fam B hB hbdd v⟩
      map_add' := fun u v => by
        ext p
        change fam p.1 (sliceQ p.1 u + sliceQ p.1 v) p.2 =
          fam p.1 (sliceQ p.1 u) p.2 + fam p.1 (sliceQ p.1 v) p.2
        rw [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext p
        change fam p.1 (c • sliceQ p.1 v) p.2 = c • fam p.1 (sliceQ p.1 v) p.2
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply] }
    B fun v => by
      refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg v))
      rw [mul_pow, norm_sq_eq_tsum_sliceQ, norm_sq_eq_tsum_sliceQ, ← tsum_mul_left]
      have hs := summable_sliceQ_sq v
      have hpt : ∀ q, ‖fam q (sliceQ q v)‖ ^ 2 ≤ B ^ 2 * ‖sliceQ q v‖ ^ 2 := fun q => by
        have hnn : 0 ≤ B * ‖sliceQ q v‖ := mul_nonneg hB (norm_nonneg _)
        calc ‖fam q (sliceQ q v)‖ ^ 2 ≤ (B * ‖sliceQ q v‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (fam q (sliceQ q v))])
                (((fam q).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hbdd q) (norm_nonneg _)))
          _ = B ^ 2 * ‖sliceQ q v‖ ^ 2 := mul_pow _ _ _
      have hpt' : ∀ q, ‖sliceQ q ⟨fun p : Idx => fam p.1 (sliceQ p.1 v) p.2,
          diagOp_memℓp fam B hB hbdd v⟩‖ ^ 2 ≤ B ^ 2 * ‖sliceQ q v‖ ^ 2 := fun q => by
        have hq : sliceQ q ⟨fun p : Idx => fam p.1 (sliceQ p.1 v) p.2,
            diagOp_memℓp fam B hB hbdd v⟩ = fam q (sliceQ q v) := by ext g; rfl
        rw [hq]; exact hpt q
      exact Summable.tsum_le_tsum hpt'
        ((hs.mul_left (B ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hpt') (hs.mul_left (B ^ 2))

lemma sliceQ_diagOp (fam : QPos → (H0 →L[ℂ] H0)) (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q, ‖fam q‖ ≤ B)
    (q : QPos) (v : Htot) : sliceQ q (diagOp fam B hB hbdd v) = fam q (sliceQ q v) := by
  ext g; rfl

lemma diagOp_adjoint (fam : QPos → (H0 →L[ℂ] H0)) (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q, ‖fam q‖ ≤ B) :
    ContinuousLinearMap.adjoint (diagOp fam B hB hbdd) =
      diagOp (fun q => ContinuousLinearMap.adjoint (fam q)) B hB
        (fun q => by simpa using hbdd q) := by
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_tsum_sliceQ, inner_eq_tsum_sliceQ]
  refine tsum_congr fun q => ?_
  simp [sliceQ_diagOp, ContinuousLinearMap.adjoint_inner_right]

noncomputable def blockSingle (q : QPos) (T : H0 →L[ℂ] H0) : Htot →L[ℂ] Htot :=
  (embedQ q).comp (T.comp (sliceQL q))

lemma sliceQ_blockSingle_self (q : QPos) (T : H0 →L[ℂ] H0) (v : Htot) :
    sliceQ q (blockSingle q T v) = T (sliceQ q v) := by
  simp [blockSingle, sliceQ_embedQ_self, sliceQL]

lemma sliceQ_blockSingle_ne {q r : QPos} (h : r ≠ q) (T : H0 →L[ℂ] H0) (v : Htot) :
    sliceQ r (blockSingle q T v) = 0 := by
  simp [blockSingle, sliceQ_embedQ_ne h]

lemma blockSingle_adjoint (q : QPos) (T : H0 →L[ℂ] H0) :
    ContinuousLinearMap.adjoint (blockSingle q T) =
      blockSingle q (ContinuousLinearMap.adjoint T) := by
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_tsum_sliceQ, inner_eq_tsum_sliceQ,
    tsum_eq_single q, tsum_eq_single q]
  · simp [sliceQ_blockSingle_self, ContinuousLinearMap.adjoint_inner_right]
  · intro r hr; simp [sliceQ_blockSingle_ne hr]
  · intro r hr; simp [sliceQ_blockSingle_ne hr]

noncomputable def projQ (q : QPos) : Htot →L[ℂ] Htot := blockSingle q 1

/-- Commutant generating set for `M = (∏_{q < 1} B(H0)) × (∏_{q ≥ 1} L(F₂))`. -/
def commGen : Set (Htot →L[ℂ] Htot) :=
  {S | (∃ q : QPos, S = projQ q) ∨ (∃ (q : QPos) (g : FG), (1 : ℚ) ≤ q.1 ∧ S = blockSingle q (rhoG g))}

lemma star_commGen : ∀ S ∈ commGen, star S ∈ commGen := by
  rintro S (⟨q, rfl⟩ | ⟨q, g, hq, rfl⟩)
  · left; refine ⟨q, ?_⟩
    change ContinuousLinearMap.adjoint (blockSingle q 1) = blockSingle q 1
    rw [blockSingle_adjoint, show ContinuousLinearMap.adjoint (1 : H0 →L[ℂ] H0) = 1 from ContinuousLinearMap.adjoint_id]
  · right; refine ⟨q, g⁻¹, hq, ?_⟩
    change ContinuousLinearMap.adjoint (blockSingle q (rhoG g)) = _
    rw [blockSingle_adjoint, rhoG_adjoint]

noncomputable def MvN : VonNeumannAlgebra Htot where
  carrier := Set.centralizer commGen
  mul_mem' := Set.mul_mem_centralizer
  one_mem' := Set.one_mem_centralizer
  add_mem' := Set.add_mem_centralizer
  zero_mem' := Set.zero_mem_centralizer
  algebraMap_mem' c s _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {x} hx s hs := by
    have h := congr_arg star (hx (star s) (star_commGen s hs))
    simpa [star_mul] using h.symm
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer commGen

noncomputable def blockOf (x : Htot →L[ℂ] Htot) (q : QPos) : H0 →L[ℂ] H0 :=
  (sliceQL q).comp (x.comp (embedQ q))

lemma norm_blockOf_le (x : Htot →L[ℂ] Htot) (q : QPos) : ‖blockOf x q‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun w => ?_
  calc ‖sliceQL q (x (embedQ q w))‖
      ≤ ‖x (embedQ q w)‖ := norm_sliceQ_le q _
    _ ≤ ‖x‖ * ‖embedQ q w‖ := x.le_opNorm _
    _ = ‖x‖ * ‖w‖ := by rw [norm_embedQ]

lemma mem_MvN_slice (x : MvN.toStarSubalgebra) (q : QPos) (v : Htot) :
    sliceQ q (x.val v) = blockOf x.val q (sliceQ q v) := by
  have hcomm : projQ q * x.val = x.val * projQ q := x.2 (projQ q) (Or.inl ⟨q, rfl⟩)
  have h1 := congr_arg (sliceQ q) (DFunLike.congr_fun hcomm v)
  simpa [projQ, blockSingle, blockOf, sliceQL, sliceQ_embedQ_self] using h1

lemma mem_MvN_inLF2 (x : MvN.toStarSubalgebra) {q : QPos} (hq : (1 : ℚ) ≤ q.1) :
    inLF2 (blockOf x.val q) := by
  intro g
  apply ContinuousLinearMap.ext; intro w
  have hcomm : blockSingle q (rhoG g) * x.val = x.val * blockSingle q (rhoG g) :=
    x.2 _ (Or.inr ⟨q, g, hq, rfl⟩)
  have h1 := congr_arg (sliceQ q) (DFunLike.congr_fun hcomm (embedQ q w))
  simp only [mul_apply_eq_comp, sliceQ_blockSingle_self, mem_MvN_slice, sliceQ_embedQ_self] at h1
  exact h1.symm

lemma diagOp_mem_MvN (fam : QPos → (H0 →L[ℂ] H0)) (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q, ‖fam q‖ ≤ B)
    (hlf : ∀ q : QPos, (1 : ℚ) ≤ q.1 → inLF2 (fam q)) :
    diagOp fam B hB hbdd ∈ MvN.toStarSubalgebra := by
  rintro S (⟨q, rfl⟩ | ⟨q, g, hq, rfl⟩)
  · ext v ⟨r, h⟩
    change sliceQ r (projQ q (diagOp fam B hB hbdd v)) h = sliceQ r (diagOp fam B hB hbdd (projQ q v)) h
    by_cases hr : r = q
    · subst hr; simp [projQ, sliceQ_diagOp, sliceQ_blockSingle_self]
    · simp [projQ, sliceQ_blockSingle_ne hr, sliceQ_diagOp]
  · ext v ⟨r, h⟩
    by_cases hr : r = q
    · subst hr
      have hc := DFunLike.congr_fun (hlf r hq g) (sliceQ r v)
      change sliceQ r (blockSingle r (rhoG g) (diagOp fam B hB hbdd v)) h =
        sliceQ r (diagOp fam B hB hbdd (blockSingle r (rhoG g) v)) h
      rw [sliceQ_blockSingle_self, sliceQ_diagOp, sliceQ_diagOp, sliceQ_blockSingle_self]
      exact congr_arg (fun w : H0 => w h) hc.symm
    · change sliceQ r (blockSingle q (rhoG g) (diagOp fam B hB hbdd v)) h =
        sliceQ r (diagOp fam B hB hbdd (blockSingle q (rhoG g) v)) h
      simp [sliceQ_blockSingle_ne hr, sliceQ_diagOp]

lemma blockSingle_mem_MvN (q : QPos) (T : H0 →L[ℂ] H0) (hT : (1 : ℚ) ≤ q.1 → inLF2 T) :
    blockSingle q T ∈ MvN.toStarSubalgebra := by
  have hbdd0 : ∀ r : QPos, ‖(if r = q then T else 0 : H0 →L[ℂ] H0)‖ ≤ ‖T‖ :=
    fun r => by split_ifs <;> simp [norm_nonneg T]
  have heq : blockSingle q T = diagOp (fun r => if r = q then T else 0) ‖T‖ (norm_nonneg T)
      hbdd0 := by
    ext v ⟨r, g⟩
    change sliceQ r (blockSingle q T v) g =
      sliceQ r (diagOp (fun r => if r = q then T else 0) ‖T‖ (norm_nonneg T) hbdd0 v) g
    rw [sliceQ_diagOp]
    by_cases hr : r = q
    · subst hr; simp [sliceQ_blockSingle_self]
    · simp [hr, sliceQ_blockSingle_ne hr]
  rw [heq]
  exact diagOp_mem_MvN _ _ _ _ fun r hr => by
    split_ifs with h
    · subst h; exact hT hr
    · intro g; simp

/-! Block operators `⊕_{q, r} (fam q r ⊗ 1)` on `Square Htot` and membership in `spatial MvN` -/

noncomputable def sliceQR (q : QPos) (r : QPos) (h : FG) (z : Hsq) : H0 :=
  ⟨fun g => z ((q, g), (r, h)), by
    refine memℓp2_of_summable ?_
    exact ((lp2_summable z)).comp_injective
      fun g₁ g₂ heq => by injection heq with h1 _; injection h1⟩

def hsqRearr : (QPos × QPos × FG) × FG ≃ Idx × Idx where
  toFun := fun ⟨⟨q, r, h⟩, g⟩ => ((q, g), (r, h))
  invFun := fun ⟨⟨q, g⟩, ⟨r, h⟩⟩ => ((q, r, h), g)
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

lemma summable_sliceQR_sq (z : Hsq) :
    Summable (fun p : QPos × QPos × FG => ‖sliceQR p.1 p.2.1 p.2.2 z‖ ^ 2) :=
  (summable_tsum_fst (fun _ => sq_nonneg _)
    ((Equiv.summable_iff hsqRearr).2 (lp2_summable z))).congr
    fun ⟨q, r, h⟩ => (lp2_norm_sq (sliceQR q r h z)).symm

lemma norm_sq_Hsq (z : Hsq) :
    ‖z‖ ^ 2 = ∑' p : QPos × QPos × FG, ‖sliceQR p.1 p.2.1 p.2.2 z‖ ^ 2 := by
  have hz : Summable (fun x : (QPos × QPos × FG) × FG => ‖z (hsqRearr x)‖ ^ 2) :=
    (Equiv.summable_iff hsqRearr).2 (lp2_summable z)
  rw [lp2_norm_sq z, ← Equiv.tsum_eq hsqRearr, hz.tsum_prod]
  exact tsum_congr fun ⟨q, r, h⟩ => (lp2_norm_sq (sliceQR q r h z)).symm

lemma norm_sq_squareEquiv (z : Square Htot) :
    ‖z‖ ^ 2 = ∑' p : QPos × QPos × FG, ‖sliceQR p.1 p.2.1 p.2.2 (squareEquiv z)‖ ^ 2 := by
  rw [← squareEquiv.norm_map, norm_sq_Hsq]

lemma inner_Hsq_sliceQR (w z : Hsq) :
    ⟪w, z⟫_ℂ = ∑' p : QPos × QPos × FG, ⟪sliceQR p.1 p.2.1 p.2.2 w, sliceQR p.1 p.2.1 p.2.2 z⟫_ℂ := by
  have hs : Summable (fun x : (QPos × QPos × FG) × FG => ⟪w (hsqRearr x), z (hsqRearr x)⟫_ℂ) :=
    (Equiv.summable_iff hsqRearr).2 (lp.summable_inner w z)
  rw [lp.inner_eq_tsum, ← Equiv.tsum_eq hsqRearr,
    Summable.tsum_prod' hs (fun p => summable_slice_fst hs p)]
  exact tsum_congr fun ⟨q, r, h⟩ => (lp.inner_eq_tsum (sliceQR q r h w) (sliceQR q r h z)).symm

noncomputable def blockTensorHsq (fam : QPos → QPos → (H0 →L[ℂ] H0))
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q r, ‖fam q r‖ ≤ B) : Hsq →L[ℂ] Hsq :=
  have hpt : ∀ (z : Hsq) (q r : QPos) (h : FG),
      ‖fam q r (sliceQR q r h z)‖ ^ 2 ≤ B ^ 2 * ‖sliceQR q r h z‖ ^ 2 := fun z q r h => by
    have hnn : 0 ≤ B * ‖sliceQR q r h z‖ := mul_nonneg hB (norm_nonneg _)
    calc ‖fam q r (sliceQR q r h z)‖ ^ 2 ≤ (B * ‖sliceQR q r h z‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (fam q r (sliceQR q r h z))])
            (((fam q r).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hbdd q r) (norm_nonneg _)))
      _ = B ^ 2 * ‖sliceQR q r h z‖ ^ 2 := mul_pow _ _ _
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun p => fam p.1.1 p.2.1 (sliceQR p.1.1 p.2.1 p.2.2 z) p.1.2, by
        refine memℓp2_of_summable ((Equiv.summable_iff hsqRearr).1 ?_)
        refine (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun ⟨q, r, h⟩ => lp2_summable (fam q r (sliceQR q r h z)),
          ((summable_sliceQR_sq z).mul_left (B ^ 2)).of_nonneg_of_le
            (fun _ => tsum_nonneg fun _ => sq_nonneg _) fun ⟨q, r, h⟩ => ?_⟩
        change (∑' g, ‖fam q r (sliceQR q r h z) g‖ ^ 2) ≤ B ^ 2 * ‖sliceQR q r h z‖ ^ 2
        rw [← lp2_norm_sq]; exact hpt z q r h⟩
      map_add' := fun w z => by
        ext p
        change fam p.1.1 p.2.1 (sliceQR p.1.1 p.2.1 p.2.2 w + sliceQR p.1.1 p.2.1 p.2.2 z) p.1.2 =
          fam p.1.1 p.2.1 (sliceQR p.1.1 p.2.1 p.2.2 w) p.1.2 +
            fam p.1.1 p.2.1 (sliceQR p.1.1 p.2.1 p.2.2 z) p.1.2
        rw [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c z => by
        ext p; change fam p.1.1 p.2.1 (c • sliceQR _ _ _ z) p.1.2 = _; simp }
    B fun z => by
      refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg z))
      rw [mul_pow, norm_sq_Hsq, norm_sq_Hsq, ← tsum_mul_left]
      have hs := summable_sliceQR_sq z
      have hpt' : ∀ t : QPos × QPos × FG,
          ‖fam t.1 t.2.1 (sliceQR t.1 t.2.1 t.2.2 z)‖ ^ 2 ≤
            B ^ 2 * ‖sliceQR t.1 t.2.1 t.2.2 z‖ ^ 2 := fun ⟨q, r, h⟩ => hpt z q r h
      exact Summable.tsum_le_tsum hpt'
        ((hs.mul_left (B ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hpt') (hs.mul_left (B ^ 2))

lemma blockTensorHsq_apply (fam : QPos → QPos → (H0 →L[ℂ] H0))
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q r, ‖fam q r‖ ≤ B) (z : Hsq) (q r : QPos) (g h : FG) :
    blockTensorHsq fam B hB hbdd z ((q, g), (r, h)) = fam q r (sliceQR q r h z) g := rfl

lemma sliceQR_blockTensorHsq (fam : QPos → QPos → (H0 →L[ℂ] H0))
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q r, ‖fam q r‖ ≤ B) (z : Hsq) (q r : QPos) (h : FG) :
    sliceQR q r h (blockTensorHsq fam B hB hbdd z) = fam q r (sliceQR q r h z) := by
  ext g; rfl

noncomputable def conjSq (L : Hsq →L[ℂ] Hsq) : Op (Square Htot) :=
  squareEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp
    (L.comp squareEquiv.toLinearIsometry.toContinuousLinearMap)

lemma conjSq_apply (L : Hsq →L[ℂ] Hsq) (z : Square Htot) :
    conjSq L z = squareEquiv.symm (L (squareEquiv z)) := rfl

lemma squareEquiv_conjSq (L : Hsq →L[ℂ] Hsq) (z : Square Htot) :
    squareEquiv (conjSq L z) = L (squareEquiv z) := squareEquiv.apply_symm_apply _

lemma conjSq_mul (L₁ L₂ : Hsq →L[ℂ] Hsq) : conjSq (L₁ * L₂) = conjSq L₁ * conjSq L₂ := by
  ext z; simp [conjSq_apply, mul_apply_eq_comp]

lemma conjSq_adjoint (L : Hsq →L[ℂ] Hsq) :
    star (conjSq L) = conjSq (ContinuousLinearMap.adjoint L) := by
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_left ℂ; intro u
  change ⟪u, ContinuousLinearMap.adjoint (conjSq L) v⟫_ℂ = ⟪u, conjSq _ v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, conjSq_apply, conjSq_apply,
    ← squareEquiv.inner_map_map, squareEquiv.apply_symm_apply,
    ← ContinuousLinearMap.adjoint_inner_right,
    ← squareEquiv.inner_map_map, squareEquiv.apply_symm_apply]

lemma blockTensor_mem_spatial (fam : QPos → QPos → (H0 →L[ℂ] H0))
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ q r, ‖fam q r‖ ≤ B)
    (hlf : ∀ q r : QPos, (1 : ℚ) ≤ q.1 → inLF2 (fam q r)) :
    conjSq (blockTensorHsq fam B hB hbdd) ∈ spatial MvN := by
  intro S hS
  have helem : ∀ (q r : QPos) (T : H0 →L[ℂ] H0), ((1 : ℚ) ≤ q.1 → inLF2 T) →
      conjSq (blockTensorHsq (fun q' r' => if q' = q ∧ r' = r then T else 0)
        ‖T‖ (norm_nonneg T) (fun _ _ => by split_ifs <;> simp [norm_nonneg T])) ∈
        elementary MvN := by
    intro q r T hT
    refine ⟨⟨blockSingle q T, blockSingle_mem_MvN q T hT⟩,
      ⟨projQ r, blockSingle_mem_MvN r 1 fun _ _ => by ext w; rfl⟩, fun x y => ?_⟩
    apply squareEquiv.injective
    ext ⟨⟨q', g⟩, ⟨r', h⟩⟩
    simp only [conjSq, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, squareEquiv_tensorVector]
    change (if q' = q ∧ r' = r then T else 0) (sliceQR q' r' h (squareEquiv (tensorVector x y))) g =
      sliceQ q' (blockSingle q T x) g * sliceQ r' (projQ r y) h
    by_cases hq : q' = q <;> by_cases hr : r' = r
    · subst hq hr
      have hsl : sliceQR q' r' h (squareEquiv (tensorVector x y)) = (y (r', h)) • sliceQ q' x := by
        ext g'; simp [sliceQR, squareEquiv_tensorVector, sliceQ, mul_comm]
      have h1 : sliceQ q' (blockSingle q' T x) g = T (sliceQ q' x) g := by
        rw [sliceQ_blockSingle_self]
      have h2 : sliceQ r' (projQ r' y) h = y (r', h) := by
        rw [projQ, sliceQ_blockSingle_self, one_apply_eq_self]; rfl
      rw [if_pos ⟨rfl, rfl⟩, hsl, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h1, h2]
      ring
    · simp [hq, hr, projQ, sliceQ_blockSingle_ne hr]
    · simp [hq, hr, sliceQ_blockSingle_ne hq]
    · simp [hq, hr, sliceQ_blockSingle_ne hq]
  -- Check S * conjSq D = conjSq D * S via projection onto each (q, r)-block
  ext z
  apply squareEquiv.injective
  ext ⟨⟨q, g⟩, ⟨r, h⟩⟩
  let Pqr := conjSq (blockTensorHsq (fun q' r' => if q' = q ∧ r' = r then 1 else 0)
    (‖(1 : H0 →L[ℂ] H0)‖) (norm_nonneg _) (fun _ _ => by split_ifs <;> simp [norm_nonneg _]))
  let Eqr := conjSq (blockTensorHsq (fun q' r' => if q' = q ∧ r' = r then fam q r else 0)
    ‖fam q r‖ (norm_nonneg _) (fun _ _ => by split_ifs <;> simp [norm_nonneg _]))
  let Dfull := conjSq (blockTensorHsq fam B hB hbdd)
  have hS_cent : S ∈ StarSubalgebra.centralizer ℂ (elementary MvN) := by
    rcases hS with hS | hS
    · exact hS
    · rw [Set.mem_star] at hS
      have h1 := (StarSubalgebra.centralizer ℂ (elementary MvN)).star_mem' hS
      rwa [star_star] at h1
  have hmem_c : ∀ E ∈ elementary MvN, E * S = S * E := fun E hE =>
    Set.mem_centralizer_iff.1 hS_cent E (Set.mem_union_left _ hE)
  have hSP : Pqr * S = S * Pqr := hmem_c Pqr (helem q r 1 fun _ _ => by ext w; rfl)
  have hSE : Eqr * S = S * Eqr := hmem_c Eqr (helem q r (fam q r) (hlf q r))
  have hPD : Pqr * Dfull = Eqr := by
    simp only [Pqr, Dfull, Eqr, ← conjSq_mul]; congr 1; ext w ⟨⟨q', g'⟩, ⟨r', h'⟩⟩
    simp only [mul_apply_eq_comp, blockTensorHsq_apply,
      sliceQR_blockTensorHsq]
    by_cases hqr : q' = q ∧ r' = r
    · rcases hqr with ⟨rfl, rfl⟩; simp
    · simp [hqr]
  have hcalc : Pqr * (S * Dfull) = Pqr * (Dfull * S) := by
    calc Pqr * (S * Dfull) = (Pqr * S) * Dfull := (mul_assoc _ _ _).symm
      _ = S * (Pqr * Dfull) := by rw [hSP, mul_assoc]
      _ = S * Eqr := by rw [hPD]
      _ = Eqr * S := hSE.symm
      _ = Pqr * (Dfull * S) := by rw [← hPD, mul_assoc]
  have hP_eval : ∀ u : Square Htot, (squareEquiv (Pqr u)) ((q, g), (r, h)) =
      (squareEquiv u) ((q, g), (r, h)) := by
    intro u
    simp only [Pqr, conjSq, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    change (if q = q ∧ r = r then (1 : H0 →L[ℂ] H0) else 0) (sliceQR q r h (squareEquiv u)) g = _
    simp [sliceQR]
  have hz := congr_arg (fun T : Op (Square Htot) => (squareEquiv (T z)) ((q, g), (r, h))) hcalc
  simpa [mul_apply_eq_comp, hP_eval] using hz

/-- The comultiplication `D : MvN →ₗ[ℂ] spatial MvN` with `(D x)_{q,r} = x_{q+r} ⊗ 1`. -/
noncomputable def comultOp (x : MvN.toStarSubalgebra) : Op (Square Htot) :=
  conjSq (blockTensorHsq (fun q r => blockOf x.val (q + r)) ‖x.val‖ (norm_nonneg _)
    (fun q r => norm_blockOf_le x.val (q + r)))

lemma comultOp_mem (x : MvN.toStarSubalgebra) : comultOp x ∈ spatial MvN :=
  blockTensor_mem_spatial _ _ _ _ fun q r hq =>
    mem_MvN_inLF2 x (by change (1 : ℚ) ≤ q.1 + r.1; linarith [r.2])

noncomputable def comult : MvN.toStarSubalgebra →ₗ[ℂ] spatial MvN where
  toFun x := ⟨comultOp x, comultOp_mem x⟩
  map_add' x y := by
    ext z; apply squareEquiv.injective; ext ⟨⟨q, g⟩, ⟨r, h⟩⟩
    simp only [AddMemClass.coe_add, add_apply, map_add, comultOp, conjSq, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    change blockOf (x.val + y.val) (q + r) _ g =
      blockOf x.val (q + r) _ g + blockOf y.val (q + r) _ g
    simp [blockOf]
  map_smul' c x := by
    ext z; apply squareEquiv.injective; ext ⟨⟨q, g⟩, ⟨r, h⟩⟩
    simp only [RingHom.id_apply, SetLike.val_smul, smul_apply, map_smul,
      lp.coeFn_smul, Pi.smul_apply, comultOp, conjSq, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    change blockOf (c • x.val) (q + r) _ g = c • blockOf x.val (q + r) _ g
    simp [blockOf]

lemma blockOf_mul (x y : MvN.toStarSubalgebra) (q : QPos) :
    blockOf (x.val * y.val) q = blockOf x.val q * blockOf y.val q := by
  ext w g
  change sliceQ q (x.val (y.val (embedQ q w))) g =
    blockOf x.val q (blockOf y.val q w) g
  rw [mem_MvN_slice x, mem_MvN_slice y, sliceQ_embedQ_self]

lemma blockOf_star (x : MvN.toStarSubalgebra) (q : QPos) :
    blockOf (star x.val) q = ContinuousLinearMap.adjoint (blockOf x.val q) := by
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪embedQ q u, (ContinuousLinearMap.adjoint x.val) (embedQ q v)⟫_ℂ =
      ⟪u, blockOf (star x.val) q v⟫_ℂ := by
    rw [inner_eq_tsum_sliceQ, tsum_eq_single q]
    · simp [sliceQ_embedQ_self, blockOf, sliceQL]; rfl
    · intro r hr; simp [sliceQ_embedQ_ne hr]
  have h2 : ⟪x.val (embedQ q u), embedQ q v⟫_ℂ = ⟪blockOf x.val q u, v⟫_ℂ := by
    rw [inner_eq_tsum_sliceQ, tsum_eq_single q]
    · simp [mem_MvN_slice, sliceQ_embedQ_self]
    · intro r hr; simp [sliceQ_embedQ_ne hr]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, h2]

lemma comult_mul (x y : MvN.toStarSubalgebra) : comult (x * y) = comult x * comult y := by
  apply Subtype.ext
  change comultOp (x * y) = comultOp x * comultOp y
  simp only [comultOp, ← conjSq_mul]
  congr 1; ext z ⟨⟨q, g⟩, ⟨r, h⟩⟩
  simp only [mul_apply_eq_comp, blockTensorHsq_apply,
    sliceQR_blockTensorHsq, MulMemClass.coe_mul, blockOf_mul]

lemma comult_star (x : MvN.toStarSubalgebra) : comult (star x) = star (comult x) := by
  apply Subtype.ext
  change comultOp (star x) = star (comultOp x)
  simp only [comultOp, conjSq_adjoint]
  congr 1
  apply ContinuousLinearMap.ext; intro z; apply ext_inner_left ℂ; intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_Hsq_sliceQR, inner_Hsq_sliceQR]
  refine tsum_congr fun ⟨q, r, h⟩ => ?_
  simp only [sliceQR_blockTensorHsq, StarMemClass.coe_star, blockOf_star,
    ContinuousLinearMap.adjoint_inner_right]

lemma comult_injective : Function.Injective comult := by
  intro x y hxy
  have h0 : (comult (x - y)).val = 0 := by
    have hc : comult (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    exact congr_arg Subtype.val hc
  suffices hsub : (x - y).val = 0 from sub_eq_zero.1 (Subtype.ext hsub)
  ext v ⟨s, g⟩
  change sliceQ s ((x - y).val v) g = 0
  rw [mem_MvN_slice]
  let half : QPos := ⟨s.1 / 2, half_pos s.2⟩
  have hhalf : half + half = s := Subtype.ext (add_halves s.1)
  let z0 := tensorVector (embedQ half (sliceQ s v)) (embedQ half (e0 1))
  have heval : (squareEquiv ((comult (x - y)).val z0)) ((half, g), (half, 1)) = 0 := by
    rw [h0]; simp
  have hsl : sliceQR half half 1 (squareEquiv z0) = sliceQ s v := by
    ext g'; simp [z0, sliceQR, squareEquiv_tensorVector, embedQ_apply, e0, lp.single_apply]
  rw [show (comult (x - y)).val = comultOp (x - y) from rfl, comultOp,
    squareEquiv_conjSq, blockTensorHsq_apply, hsl, hhalf] at heval
  exact heval

noncomputable def normalReindex : ℕ ≃ ℕ × QPos × QPos × FG :=
  Classical.choice (Cardinal.eq.1 (by
    rw [Cardinal.mk_nat]
    exact (le_antisymm Cardinal.mk_le_aleph0
      (Cardinal.aleph0_le_mk (ℕ × QPos × QPos × FG))).symm))

noncomputable def normalVec (w : ℕ → Square Htot) (k : ℕ) : Htot :=
  let t := normalReindex k
  embedQ (t.2.1 + t.2.2.1) (sliceQR t.2.1 t.2.2.1 t.2.2.2 (squareEquiv (w t.1)))

lemma normalVec_squareSummable {w : ℕ → Square Htot} (hw : squareSummable w) :
    squareSummable (normalVec w) := by
  let g : ℕ × QPos × QPos × FG → ℝ := fun t =>
    ‖sliceQR t.2.1 t.2.2.1 t.2.2.2 (squareEquiv (w t.1))‖ ^ 2
  have hg : Summable g := by
    refine (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ?_
    refine ⟨fun n => summable_sliceQR_sq (squareEquiv (w n)), hw.congr fun n => ?_⟩
    exact norm_sq_squareEquiv (w n)
  exact ((equiv_summable_real normalReindex).2 hg).congr fun k => by
    simp only [normalVec, g, norm_embedQ]

lemma inner_normalVec (u v : ℕ → Square Htot) (x : MvN.toStarSubalgebra) (k : ℕ) :
    ⟪normalVec u k, x.val (normalVec v k)⟫_ℂ =
      let t := normalReindex k
      ⟪sliceQR t.2.1 t.2.2.1 t.2.2.2 (squareEquiv (u t.1)),
        blockOf x.val (t.2.1 + t.2.2.1)
          (sliceQR t.2.1 t.2.2.1 t.2.2.2 (squareEquiv (v t.1)))⟫_ℂ := by
  simp only [normalVec]
  set t := normalReindex k
  rw [inner_eq_tsum_sliceQ, tsum_eq_single (t.2.1 + t.2.2.1)]
  · rw [sliceQ_embedQ_self, mem_MvN_slice, sliceQ_embedQ_self]
  · intro s hs; simp [sliceQ_embedQ_ne hs]

lemma tsum_reindex_prod_cpx {α β : Type*} (e : ℕ ≃ α × β) (f : ℕ → ℂ) (g : α × β → ℂ)
    (hf : Summable f) (hfg : ∀ k, f k = g (e k)) :
    (∑' k : ℕ, f k) = ∑' a : α, ∑' b : β, g (a, b) := by
  have hg : Summable g := (equiv_summable_cpx e).1 (hf.congr hfg)
  rw [tsum_congr_cpx hfg, equiv_tsum_cpx e g, tsum_prod_cpx hg]

lemma normalVec_inner_summable {u v : ℕ → Square Htot}
    (hu : squareSummable u) (hv : squareSummable v) (x : MvN.toStarSubalgebra) :
    Summable (fun k => ⟪normalVec u k, x.val (normalVec v k)⟫_ℂ) := by
  have hu' := normalVec_squareSummable hu
  have hv' := normalVec_squareSummable hv
  refine summable_of_norm_le_cpx ((hu'.add hv').mul_left ‖x.val‖) fun k => ?_
  calc ‖⟪normalVec u k, x.val (normalVec v k)⟫_ℂ‖
      ≤ ‖normalVec u k‖ * (‖x.val‖ * ‖normalVec v k‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (x.val.le_opNorm _) (norm_nonneg _))
    _ = ‖x.val‖ * (‖normalVec u k‖ * ‖normalVec v k‖) := by ring
    _ ≤ ‖x.val‖ * (‖normalVec u k‖ ^ 2 + ‖normalVec v k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (‖normalVec u k‖ - ‖normalVec v k‖)]) (norm_nonneg _)

lemma inner_comult_eq_tsum_sliceQR (x : MvN.toStarSubalgebra) (a b : Square Htot) :
    ⟪a, (comult x).val b⟫_ℂ =
      ∑' p : QPos × QPos × FG,
        ⟪sliceQR p.1 p.2.1 p.2.2 (squareEquiv a),
          blockOf x.val (p.1 + p.2.1) (sliceQR p.1 p.2.1 p.2.2 (squareEquiv b))⟫_ℂ := by
  rw [← squareEquiv.inner_map_map a ((comult x).val b),
    show (comult x).val = comultOp x from rfl, comultOp, squareEquiv_conjSq, inner_Hsq_sliceQR]
  exact tsum_congr_cpx fun ⟨q, r, h⟩ => by rw [sliceQR_blockTensorHsq]

lemma comult_normal_eq {u v : ℕ → Square Htot}
    (hu : squareSummable u) (hv : squareSummable v) (x : MvN.toStarSubalgebra) :
    (∑' k, ⟪normalVec u k, x.val (normalVec v k)⟫_ℂ) =
      ∑' n, ⟪u n, (comult x).val (v n)⟫_ℂ :=
  (tsum_reindex_prod_cpx normalReindex
    (fun k => ⟪normalVec u k, x.val (normalVec v k)⟫_ℂ)
    (fun t => ⟪sliceQR t.2.1 t.2.2.1 t.2.2.2 (squareEquiv (u t.1)),
      blockOf x.val (t.2.1 + t.2.2.1)
        (sliceQR t.2.1 t.2.2.1 t.2.2.2 (squareEquiv (v t.1)))⟫_ℂ)
    (normalVec_inner_summable hu hv x) (inner_normalVec u v x)).trans
    (tsum_congr_cpx fun n => (inner_comult_eq_tsum_sliceQR x (u n) (v n)).symm)

lemma comult_normal : IsNormal comult := fun _ ⟨u, v, hu, hv, hf⟩ =>
  ⟨normalVec u, normalVec v, normalVec_squareSummable hu, normalVec_squareSummable hv,
    fun x => (hf (comult x)).trans (comult_normal_eq hu hv x).symm⟩

lemma inner_comult_tensorVector (x : MvN.toStarSubalgebra) (u c v d : Htot) :
    ⟪tensorVector u c, (comult x).val (tensorVector v d)⟫_ℂ =
      ∑' q : QPos, ∑' r : QPos,
        ⟪sliceQ q u, blockOf x.val (q + r) (sliceQ q v)⟫_ℂ * ⟪sliceQ r c, sliceQ r d⟫_ℂ := by
  have hsumm : ∀ (a b : Htot), Summable (fun q : QPos => ‖sliceQ q a‖ * ‖sliceQ q b‖) :=
    fun a b => ((summable_sliceQ_sq a).add (summable_sliceQ_sq b)).of_nonneg_of_le
      (fun _ => by positivity) fun q => by nlinarith [sq_nonneg (‖sliceQ q a‖ - ‖sliceQ q b‖)]
  have hprod_sum : Summable (fun qr : QPos × QPos =>
      ⟪sliceQ qr.1 u, blockOf x.val (qr.1 + qr.2) (sliceQ qr.1 v)⟫_ℂ *
        ⟪sliceQ qr.2 c, sliceQ qr.2 d⟫_ℂ) := by
    refine Summable.of_norm_bounded
      (((hsumm u v).mul_left ‖x.val‖).mul_of_nonneg (hsumm c d)
        (fun _ => by positivity) (fun _ => by positivity)) fun ⟨q, r⟩ => ?_
    rw [norm_mul]
    refine mul_le_mul ?_ (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    calc ‖⟪sliceQ q u, blockOf x.val (q + r) (sliceQ q v)⟫_ℂ‖
        ≤ ‖sliceQ q u‖ * (‖blockOf x.val (q + r)‖ * ‖sliceQ q v‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((blockOf x.val (q + r)).le_opNorm _) (norm_nonneg _))
      _ ≤ ‖sliceQ q u‖ * (‖x.val‖ * ‖sliceQ q v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_blockOf_le x.val _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖x.val‖ * (‖sliceQ q u‖ * ‖sliceQ q v‖) := by ring
  rw [← squareEquiv.inner_map_map]
  simp only [comult, LinearMap.coe_mk, AddHom.coe_mk, comultOp, conjSq,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  rw [inner_Hsq_sliceQR]
  have hsl : ∀ (a b : Htot) (q r : QPos) (h : FG),
      sliceQR q r h (squareEquiv (tensorVector a b)) = (b (r, h)) • sliceQ q a := by
    intro a b q r h; ext g; simp [sliceQR, squareEquiv_tensorVector, sliceQ, mul_comm]
  have hterm : ∀ p : QPos × QPos × FG,
      ⟪sliceQR p.1 p.2.1 p.2.2 (squareEquiv (tensorVector u c)),
        blockOf x.val (p.1 + p.2.1)
          (sliceQR p.1 p.2.1 p.2.2 (squareEquiv (tensorVector v d)))⟫_ℂ =
      ⟪sliceQ p.1 u, blockOf x.val (p.1 + p.2.1) (sliceQ p.1 v)⟫_ℂ *
        ⟪c (p.2.1, p.2.2), d (p.2.1, p.2.2)⟫_ℂ := by
    rintro ⟨q, r, h⟩
    rw [hsl u c q r h, hsl v d q r h, map_smul, inner_smul_left, inner_smul_right]
    simp; ring
  have hsum3 : Summable (fun p : QPos × QPos × FG =>
      ⟪sliceQ p.1 u, blockOf x.val (p.1 + p.2.1) (sliceQ p.1 v)⟫_ℂ *
        ⟪c (p.2.1, p.2.2), d (p.2.1, p.2.2)⟫_ℂ) := by
    have hcd : Summable (fun rh : QPos × FG => ‖c rh‖ * ‖d rh‖) :=
      ((lp2_summable c).add (lp2_summable d)).of_nonneg_of_le (fun _ => by positivity)
        fun rh => by nlinarith [sq_nonneg (‖c rh‖ - ‖d rh‖)]
    refine Summable.of_norm_bounded
      (((hsumm u v).mul_left ‖x.val‖).mul_of_nonneg hcd
        (fun _ => by positivity) (fun _ => by positivity)) fun ⟨q, r, h⟩ => ?_
    rw [norm_mul]
    refine mul_le_mul ?_ (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    calc ‖⟪sliceQ q u, blockOf x.val (q + r) (sliceQ q v)⟫_ℂ‖
        ≤ ‖sliceQ q u‖ * (‖x.val‖ * ‖sliceQ q v‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (((blockOf x.val _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_blockOf_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ = ‖x.val‖ * (‖sliceQ q u‖ * ‖sliceQ q v‖) := by ring
  change ∑' p : QPos × QPos × FG,
    ⟪sliceQR p.1 p.2.1 p.2.2 (squareEquiv (tensorVector u c)),
      blockOf x.val (p.1 + p.2.1)
        (sliceQR p.1 p.2.1 p.2.2 (squareEquiv (tensorVector v d)))⟫_ℂ = _
  simp_rw [hterm]
  rw [Summable.tsum_prod' hsum3 (fun q => summable_slice_fst hsum3 q)]
  refine tsum_congr fun q => ?_
  have hsq := summable_slice_fst hsum3 q
  rw [Summable.tsum_prod' hsq (fun r => summable_slice_fst hsq r)]
  refine tsum_congr fun r => ?_
  change (∑' h : FG, ⟪sliceQ q u, blockOf x.val (q + r) (sliceQ q v)⟫_ℂ *
    ⟪c (r, h), d (r, h)⟫_ℂ) = _
  rw [tsum_mul_left, lp.inner_eq_tsum (sliceQ r c) (sliceQ r d)]; rfl

lemma summable_sliceQ_mul (w₁ w₂ : Htot) :
    Summable (fun q : QPos => ‖sliceQ q w₁‖ * ‖sliceQ q w₂‖) :=
  ((summable_sliceQ_sq w₁).add (summable_sliceQ_sq w₂)).of_nonneg_of_le
    (fun _ => by positivity) fun q => by nlinarith [sq_nonneg (‖sliceQ q w₁‖ - ‖sliceQ q w₂‖)]

lemma norm_inner_blockOf_le (x : MvN.toStarSubalgebra) (u v : Htot) (q s : QPos) :
    ‖⟪sliceQ q u, blockOf x.val s (sliceQ q v)⟫_ℂ‖ ≤
      ‖x.val‖ * (‖sliceQ q u‖ * ‖sliceQ q v‖) := by
  calc ‖⟪sliceQ q u, blockOf x.val s (sliceQ q v)⟫_ℂ‖
      ≤ ‖sliceQ q u‖ * (‖blockOf x.val s‖ * ‖sliceQ q v‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((blockOf x.val s).le_opNorm _) (norm_nonneg _))
    _ ≤ ‖sliceQ q u‖ * (‖x.val‖ * ‖sliceQ q v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_blockOf_le x.val s) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖x.val‖ * (‖sliceQ q u‖ * ‖sliceQ q v‖) := by ring

lemma inner_tsum_clm_apply {T : QPos → (H0 →L[ℂ] H0)} (hT : Summable T) (u v : H0) :
    ⟪u, (∑' r, T r) v⟫_ℂ = ∑' r, ⟪u, T r v⟫_ℂ := by
  have h1 : HasSum (fun r => T r v) ((∑' r, T r) v) :=
    hT.hasSum.map (ContinuousLinearMap.apply ℂ H0 v) (ContinuousLinearMap.apply ℂ H0 v).continuous
  exact (h1.map (innerSL ℂ u) (innerSL ℂ u).continuous).tsum_eq.symm

lemma clm_tsum_apply_eq {T : QPos → (H0 →L[ℂ] H0)} (hT : Summable T) (w : H0) :
    (∑' r, T r) w = ∑' r, T r w :=
  ((hT.hasSum.map (ContinuousLinearMap.apply ℂ H0 w)
    (ContinuousLinearMap.apply ℂ H0 w).continuous).tsum_eq).symm

lemma clm_map_tsum_eq (S : H0 →L[ℂ] H0) {f : QPos → H0} (hf : Summable f) :
    S (∑' r, f r) = ∑' r, S (f r) :=
  ((hf.hasSum.map S S.continuous).tsum_eq).symm

lemma norm_coassocLeftTerm_le (x : MvN.toStarSubalgebra) (c d : Htot) (s r : QPos) :
    ‖⟪sliceQ r c, sliceQ r d⟫_ℂ • blockOf x.val (s + r)‖ ≤
      (‖sliceQ r c‖ * ‖sliceQ r d‖) * ‖x.val‖ := by
  rw [norm_smul]
  exact mul_le_mul (norm_inner_le_norm _ _) (norm_blockOf_le _ _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma coassocLeftTerm_norm_summable (x : MvN.toStarSubalgebra) (c d : Htot) (s : QPos) :
    Summable (fun r : QPos => ‖⟪sliceQ r c, sliceQ r d⟫_ℂ • blockOf x.val (s + r)‖) :=
  summable_of_le_real ((summable_sliceQ_mul c d).mul_right ‖x.val‖)
    (fun _ => norm_nonneg _) (norm_coassocLeftTerm_le x c d s)

lemma coassocLeftTerm_summable (x : MvN.toStarSubalgebra) (c d : Htot) (s : QPos) :
    Summable (fun r : QPos => ⟪sliceQ r c, sliceQ r d⟫_ℂ • blockOf x.val (s + r)) :=
  (coassocLeftTerm_norm_summable x c d s).of_norm

noncomputable def coassocLeftFam (x : MvN.toStarSubalgebra) (c d : Htot) (s : QPos) :
    H0 →L[ℂ] H0 :=
  ∑' r : QPos, ⟪sliceQ r c, sliceQ r d⟫_ℂ • blockOf x.val (s + r)

lemma norm_coassocLeftFam_le (x : MvN.toStarSubalgebra) (c d : Htot) (s : QPos) :
    ‖coassocLeftFam x c d s‖ ≤ (∑' r : QPos, ‖sliceQ r c‖ * ‖sliceQ r d‖) * ‖x.val‖ := by
  refine (norm_tsum_le_tsum_norm (coassocLeftTerm_norm_summable x c d s)).trans ?_
  rw [← tsum_mul_right_real]
  exact tsum_le_tsum_real (norm_coassocLeftTerm_le x c d s)
    (coassocLeftTerm_norm_summable x c d s) ((summable_sliceQ_mul c d).mul_right ‖x.val‖)

lemma coassocLeftFam_inLF2 (x : MvN.toStarSubalgebra) (c d : Htot)
    (s : QPos) (hs : (1 : ℚ) ≤ s.1) : inLF2 (coassocLeftFam x c d s) := by
  intro g; apply ContinuousLinearMap.ext; intro w
  simp only [ContinuousLinearMap.comp_apply, coassocLeftFam]
  have hsum := coassocLeftTerm_summable x c d s
  have hsum_w : Summable (fun r : QPos =>
      (⟪sliceQ r c, sliceQ r d⟫_ℂ • blockOf x.val (s + r)) w) :=
    (hsum.hasSum.map (ContinuousLinearMap.apply ℂ H0 w)
      (ContinuousLinearMap.apply ℂ H0 w).continuous).summable
  rw [clm_tsum_apply_eq hsum (rhoG g w), clm_tsum_apply_eq hsum w,
    clm_map_tsum_eq (rhoG g) hsum_w]
  refine tsum_congr fun r => ?_
  rw [smul_apply, smul_apply, map_smul]
  congr 1
  have hsr : (1 : ℚ) ≤ (s + r).1 := by change (1 : ℚ) ≤ s.1 + r.1; linarith [hs, r.2]
  exact DFunLike.congr_fun (mem_MvN_inLF2 x hsr g) w

lemma inner_coassocLeftFam (x : MvN.toStarSubalgebra) (c d : Htot) (s : QPos) (u v : H0) :
    ⟪u, coassocLeftFam x c d s v⟫_ℂ =
      ∑' r : QPos, ⟪sliceQ r c, sliceQ r d⟫_ℂ * ⟪u, blockOf x.val (s + r) v⟫_ℂ := by
  rw [coassocLeftFam, inner_tsum_clm_apply (coassocLeftTerm_summable x c d s) u v]
  exact tsum_congr_cpx fun r => by rw [smul_apply, inner_smul_right]

noncomputable def coassocLeftElem (x : MvN.toStarSubalgebra) (c d : Htot) :
    MvN.toStarSubalgebra :=
  ⟨diagOp (coassocLeftFam x c d)
      ((∑' r : QPos, ‖sliceQ r c‖ * ‖sliceQ r d‖) * ‖x.val‖)
      (mul_nonneg (tsum_nonneg_real fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _))
      (norm_coassocLeftFam_le x c d),
    diagOp_mem_MvN _ _ _ _ (coassocLeftFam_inLF2 x c d)⟩

lemma coassocLeftElem_inner (x : MvN.toStarSubalgebra) (c d l r' : Htot) :
    ⟪l, (coassocLeftElem x c d).val r'⟫_ℂ =
      ⟪tensorVector l c, (comult x).val (tensorVector r' d)⟫_ℂ := by
  refine (inner_eq_tsum_sliceQ l ((coassocLeftElem x c d).val r')).trans ?_
  refine Eq.trans ?_ (inner_comult_tensorVector x l c r' d).symm
  refine tsum_congr_cpx fun s => ?_
  have hsl : sliceQ s ((coassocLeftElem x c d).val r') = coassocLeftFam x c d s (sliceQ s r') := by
    rw [coassocLeftElem, sliceQ_diagOp]
  rw [hsl, inner_coassocLeftFam]
  exact tsum_congr_cpx fun r => mul_comm _ _

lemma coassocLeftElem_block (x : MvN.toStarSubalgebra) (c d : Htot) (s : QPos) (u v : H0) :
    ⟪u, blockOf (coassocLeftElem x c d).val s v⟫_ℂ =
      ∑' r : QPos, ⟪sliceQ r c, sliceQ r d⟫_ℂ * ⟪u, blockOf x.val (s + r) v⟫_ℂ := by
  have hby : blockOf (coassocLeftElem x c d).val s v = coassocLeftFam x c d s v := by
    change sliceQ s ((coassocLeftElem x c d).val (embedQ s v)) = _
    rw [coassocLeftElem, sliceQ_diagOp, sliceQ_embedQ_self]
  rw [hby, inner_coassocLeftFam]

lemma coassocRight_summable (x : MvN.toStarSubalgebra) (u v : Htot) (t : QPos) :
    Summable (fun q : QPos => ⟪sliceQ q u, blockOf x.val (q + t) (sliceQ q v)⟫_ℂ) :=
  summable_of_norm_le_cpx ((summable_sliceQ_mul u v).mul_left ‖x.val‖)
    (fun q => norm_inner_blockOf_le x u v q (q + t))

noncomputable def coassocRightFam (x : MvN.toStarSubalgebra) (u v : Htot) (t : QPos) :
    H0 →L[ℂ] H0 :=
  (∑' q : QPos, ⟪sliceQ q u, blockOf x.val (q + t) (sliceQ q v)⟫_ℂ) • (1 : H0 →L[ℂ] H0)

lemma norm_coassocRightFam_le (x : MvN.toStarSubalgebra) (u v : Htot) (t : QPos) :
    ‖coassocRightFam x u v t‖ ≤ ‖x.val‖ * ∑' q : QPos, ‖sliceQ q u‖ * ‖sliceQ q v‖ := by
  rw [coassocRightFam, norm_smul]
  have h1 : ‖∑' q : QPos, ⟪sliceQ q u, blockOf x.val (q + t) (sliceQ q v)⟫_ℂ‖ *
      ‖(1 : H0 →L[ℂ] H0)‖ ≤
      ‖∑' q : QPos, ⟪sliceQ q u, blockOf x.val (q + t) (sliceQ q v)⟫_ℂ‖ * 1 :=
    mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
  rw [mul_one] at h1
  refine h1.trans ((norm_tsum_le_tsum_norm (coassocRight_summable x u v t).norm).trans ?_)
  rw [← tsum_mul_left_real]
  exact tsum_le_tsum_real (fun q => norm_inner_blockOf_le x u v q (q + t))
    (coassocRight_summable x u v t).norm ((summable_sliceQ_mul u v).mul_left ‖x.val‖)

noncomputable def coassocRightElem (x : MvN.toStarSubalgebra) (u v : Htot) :
    MvN.toStarSubalgebra :=
  ⟨diagOp (coassocRightFam x u v)
      (‖x.val‖ * ∑' q : QPos, ‖sliceQ q u‖ * ‖sliceQ q v‖)
      (mul_nonneg (norm_nonneg _)
        (tsum_nonneg_real fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (norm_coassocRightFam_le x u v),
    diagOp_mem_MvN _ _ _ _ fun _ _ g => by
      apply ContinuousLinearMap.ext; intro w; simp [coassocRightFam]⟩

lemma coassocRightElem_inner (x : MvN.toStarSubalgebra) (u v l r' : Htot) :
    ⟪l, (coassocRightElem x u v).val r'⟫_ℂ =
      ⟪tensorVector u l, (comult x).val (tensorVector v r')⟫_ℂ := by
  let fqt : QPos → QPos → ℂ := fun q t =>
    ⟪sliceQ q u, blockOf x.val (q + t) (sliceQ q v)⟫_ℂ * ⟪sliceQ t l, sliceQ t r'⟫_ℂ
  have hprod : Summable (Function.uncurry fqt) := by
    refine summable_of_norm_le_cpx
      (((summable_sliceQ_mul u v).mul_left ‖x.val‖).mul_of_nonneg (summable_sliceQ_mul l r')
        (fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) fun ⟨q, t⟩ => ?_
    change ‖fqt q t‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (norm_inner_blockOf_le x u v q (q + t)) (norm_inner_le_norm _ _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hmid : (∑' t : QPos, ⟪sliceQ t l, sliceQ t ((coassocRightElem x u v).val r')⟫_ℂ) =
      ∑' t : QPos, ∑' q : QPos, fqt q t := by
    refine tsum_congr_cpx fun t => ?_
    have hsl : sliceQ t ((coassocRightElem x u v).val r') =
        coassocRightFam x u v t (sliceQ t r') := by rw [coassocRightElem, sliceQ_diagOp]
    rw [hsl, coassocRightFam, smul_apply, one_apply_eq_self, inner_smul_right,
      ← tsum_mul_right_cpx]
  exact (inner_eq_tsum_sliceQ l ((coassocRightElem x u v).val r')).trans
    ((hmid.trans (tsum_comm_cpx hprod).symm).trans (inner_comult_tensorVector x u l v r').symm)

lemma coassocRightElem_block (x : MvN.toStarSubalgebra) (u v : Htot) (t : QPos) (a b : H0) :
    ⟪a, blockOf (coassocRightElem x u v).val t b⟫_ℂ =
      (∑' q : QPos, ⟪sliceQ q u, blockOf x.val (q + t) (sliceQ q v)⟫_ℂ) * ⟪a, b⟫_ℂ := by
  have hbz : blockOf (coassocRightElem x u v).val t b = coassocRightFam x u v t b := by
    change sliceQ t ((coassocRightElem x u v).val (embedQ t b)) = _
    rw [coassocRightElem, sliceQ_diagOp, sliceQ_embedQ_self]
  rw [hbz, coassocRightFam, smul_apply, one_apply_eq_self, inner_smul_right]

def tripleCycleEquiv : QPos × QPos × QPos ≃ QPos × QPos × QPos where
  toFun prq := (prq.2.2, prq.1, prq.2.1)
  invFun qpr := (qpr.2.1, qpr.2.2, qpr.1)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

noncomputable def coassocTriple (x : MvN.toStarSubalgebra) (u v a b c d : Htot)
    (qpr : QPos × QPos × QPos) : ℂ :=
  ⟪sliceQ qpr.1 u, blockOf x.val (qpr.1 + qpr.2.1 + qpr.2.2) (sliceQ qpr.1 v)⟫_ℂ *
    ⟪sliceQ qpr.2.1 a, sliceQ qpr.2.1 b⟫_ℂ *
    ⟪sliceQ qpr.2.2 c, sliceQ qpr.2.2 d⟫_ℂ

lemma coassocTriple_summable (x : MvN.toStarSubalgebra) (u v a b c d : Htot) :
    Summable (coassocTriple x u v a b c d) := by
  refine summable_of_norm_le_cpx
    (((summable_sliceQ_mul u v).mul_left ‖x.val‖).mul_of_nonneg
      ((summable_sliceQ_mul a b).mul_of_nonneg (summable_sliceQ_mul c d)
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) fun ⟨q, p, r⟩ => ?_
  simp only [coassocTriple, norm_mul]
  rw [mul_assoc]
  exact mul_le_mul (norm_inner_blockOf_le x u v q (q + p + r))
    (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma coassocTriple_lhs (x : MvN.toStarSubalgebra) (u v a b c d : Htot) :
    ⟪tensorVector u a, (comult (coassocLeftElem x c d)).val (tensorVector v b)⟫_ℂ =
      ∑' t, coassocTriple x u v a b c d t := by
  refine (inner_comult_tensorVector (coassocLeftElem x c d) u a v b).trans ?_
  have htr := coassocTriple_summable x u v a b c d
  rw [tsum_prod_cpx htr]
  refine tsum_congr_cpx fun q => ?_
  rw [tsum_prod_cpx (summable_slice_fst htr q)]
  refine tsum_congr_cpx fun p => ?_
  rw [coassocLeftElem_block x c d (q + p), ← tsum_mul_right_cpx]
  exact tsum_congr_cpx fun r => by simp only [coassocTriple]; ring

lemma coassocTriple_rhs (x : MvN.toStarSubalgebra) (u v a b c d : Htot) :
    ⟪tensorVector a c, (comult (coassocRightElem x u v)).val (tensorVector b d)⟫_ℂ =
      ∑' t, coassocTriple x u v a b c d t := by
  refine (inner_comult_tensorVector (coassocRightElem x u v) a c b d).trans ?_
  have htr := coassocTriple_summable x u v a b c d
  have htr3 : Summable (fun prq => coassocTriple x u v a b c d (tripleCycleEquiv prq)) :=
    (equiv_summable_cpx tripleCycleEquiv).2 htr
  rw [← equiv_tsum_cpx tripleCycleEquiv (coassocTriple x u v a b c d), tsum_prod_cpx htr3]
  refine tsum_congr_cpx fun p => ?_
  rw [tsum_prod_cpx (summable_slice_fst htr3 p)]
  refine tsum_congr_cpx fun r => ?_
  rw [coassocRightElem_block x u v (p + r), ← tsum_mul_right_cpx, ← tsum_mul_right_cpx]
  refine tsum_congr_cpx fun q => ?_
  have hassoc : q + (p + r) = q + p + r := Subtype.ext (add_assoc q.1 p.1 r.1).symm
  simp only [coassocTriple, tripleCycleEquiv, Equiv.coe_fn_mk, hassoc]

lemma comult_coassoc : IsCoassociative MvN comult := fun x u v a b c d =>
  ⟨coassocLeftElem x c d, coassocRightElem x u v,
    coassocLeftElem_inner x c d, coassocRightElem_inner x u v,
    (coassocTriple_lhs x u v a b c d).trans (coassocTriple_rhs x u v a b c d).symm⟩

/-- Embedding `J : B(H0) →ₗ[ℂ] spatial MvN` placed on the antidiagonal `q + r = 1`. -/
noncomputable def antiDiagOp (w : H0 →L[ℂ] H0) : Op (Square Htot) :=
  conjSq (blockTensorHsq (fun q r => if q.1 + r.1 = 1 then w else 0)
    ‖w‖ (norm_nonneg w) (fun _ _ => by split_ifs <;> simp [norm_nonneg w]))

lemma antiDiagOp_mem (w : H0 →L[ℂ] H0) : antiDiagOp w ∈ spatial MvN :=
  blockTensor_mem_spatial _ _ _ _ fun q r hq => by
    have hne : q.1 + r.1 ≠ 1 := by linarith [r.2]
    simp [hne]; intro g; simp

noncomputable def antiDiag : (H0 →L[ℂ] H0) →ₗ[ℂ] spatial MvN where
  toFun w := ⟨antiDiagOp w, antiDiagOp_mem w⟩
  map_add' w₁ w₂ := by
    apply Subtype.ext; ext z; apply squareEquiv.injective; ext ⟨⟨q, g⟩, ⟨r, h⟩⟩
    simp only [AddMemClass.coe_add, add_apply, map_add, antiDiagOp, conjSq, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    change (if q.1 + r.1 = 1 then w₁ + w₂ else 0) _ g =
      (if q.1 + r.1 = 1 then w₁ else 0) _ g + (if q.1 + r.1 = 1 then w₂ else 0) _ g
    split_ifs <;> simp
  map_smul' c w := by
    apply Subtype.ext; ext z; apply squareEquiv.injective; ext ⟨⟨q, g⟩, ⟨r, h⟩⟩
    simp only [RingHom.id_apply, SetLike.val_smul, smul_apply, map_smul,
      lp.coeFn_smul, Pi.smul_apply, antiDiagOp, conjSq, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    change (if q.1 + r.1 = 1 then c • w else 0) _ g =
      c • (if q.1 + r.1 = 1 then w else 0) _ g
    split_ifs <;> simp

lemma antiDiag_sliceQR_sum {n : ℕ} (a : Fin n → Fin n → (H0 →L[ℂ] H0))
    (v : Fin n → Square Htot) (i : Fin n) (q r' : QPos) (h : FG) :
    sliceQR q r' h (squareEquiv (∑ j, (antiDiag (a i j)).val (v j))) =
      if q.1 + r'.1 = 1 then ∑ j, a i j (sliceQR q r' h (squareEquiv (v j))) else 0 := by
  ext g
  rw [map_sum]
  change (∑ j, squareEquiv (antiDiagOp (a i j) (v j))) ((q, g), (r', h)) = _
  rw [lp_finset_sum_apply]
  simp only [antiDiagOp, squareEquiv_conjSq, blockTensorHsq_apply]
  by_cases h1 : q.1 + r'.1 = 1
  · simp only [h1, ↓reduceIte]; rw [lp_finset_sum_apply]
  · simp [h1]

lemma finsetSum_norm_sq_squareEquiv {n : ℕ} (w : Fin n → Square Htot) :
    (∑ i, ‖w i‖ ^ 2) =
      ∑' p : QPos × QPos × FG, ∑ i, ‖sliceQR p.1 p.2.1 p.2.2 (squareEquiv (w i))‖ ^ 2 := by
  simp_rw [norm_sq_squareEquiv]
  exact tsum_finsetSum_real 𝒳           _ fun i _ => summable_sliceQR_sq (squareEquiv (w i))

lemma summable_finsetSum_sliceQR_sq {n : ℕ} (w : Fin n → Square Htot) :
    Summable (fun p : QPos × QPos × FG =>
      ∑ i, ‖sliceQR p.1 p.2.1 p.2.2 (squareEquiv (w i))‖ ^ 2) :=
  summable_sum fun i _ => summable_sliceQR_sq (squareEquiv (w i))

lemma antiDiag_pointwise_le {n : ℕ} (a : Fin n → Fin n → (H0 →L[ℂ] H0)) (r : ℝ)
    (hamp : AmplificationBound a r) (v : Fin n → Square Htot) (p : QPos × QPos × FG) :
    (∑ i, ‖sliceQR p.1 p.2.1 p.2.2 (squareEquiv (∑ j, (antiDiag (a i j)).val (v j)))‖ ^ 2) ≤
      r ^ 2 * ∑ j, ‖sliceQR p.1 p.2.1 p.2.2 (squareEquiv (v j))‖ ^ 2 := by
  simp_rw [antiDiag_sliceQR_sum a v _ p.1 p.2.1 p.2.2]
  by_cases h1 : p.1.1 + p.2.1.1 = 1
  · simp only [h1, ↓reduceIte]; exact hamp _
  · have hz : (∑ _i : Fin n, ‖(0 : H0)‖ ^ 2) = 0 := by simp
    simp only [h1, ↓reduceIte, hz]
    exact mul_nonneg (sq_nonneg r) (𝒥                 fun _ _ => sq_nonneg _)

lemma antiDiag_amp {n : ℕ} (a : Fin n → Fin n → (H0 →L[ℂ] H0)) (r : ℝ) (_hr : 0 ≤ r)
    (hamp : AmplificationBound a r) :
    AmplificationBound (fun i j => (antiDiag (a i j)).val) r := fun v =>
  (finsetSum_norm_sq_squareEquiv (fun i => ∑ j, (antiDiag (a i j)).val (v j))).trans_le
    ((tsum_le_tsum_real (antiDiag_pointwise_le a r hamp v)
      (summable_finsetSum_sliceQR_sq _)
      ((summable_finsetSum_sliceQR_sq v).mul_left (r ^ 2))).trans_eq
      ((tsum_mul_left_real (r ^ 2) _).trans
        (congr_arg ((r ^ 2) * ·) (finsetSum_norm_sq_squareEquiv v).symm)))

def qOne : QPos := ⟨1, by norm_num⟩

lemma antiDiag_eq_comult {w : H0 →L[ℂ] H0} (hw : inLF2 w) :
    antiDiag w = comult ⟨blockSingle qOne w, blockSingle_mem_MvN qOne w fun _ => hw⟩ := by
  apply Subtype.ext; ext z; apply squareEquiv.injective; ext ⟨⟨q, g⟩, ⟨r, h⟩⟩
  change (squareEquiv (antiDiagOp w z)) ((q, g), (r, h)) =
    (squareEquiv (comultOp ⟨blockSingle qOne w, _⟩ z)) ((q, g), (r, h))
  simp only [antiDiagOp, comultOp, squareEquiv_conjSq, blockTensorHsq_apply]
  by_cases h1 : q.1 + r.1 = 1
  · have heq : q + r = qOne := Subtype.ext h1
    simp [h1, heq, blockOf, sliceQL, sliceQ_blockSingle_self, sliceQ_embedQ_self]
  · have hne : q + r ≠ qOne := fun h => h1 (congr_arg Subtype.val h)
    simp [h1, blockOf, sliceQL, sliceQ_blockSingle_ne hne]

noncomputable def evalOne : MvN.toStarSubalgebra →ₗ[ℂ] (H0 →L[ℂ] H0) where
  toFun x := blockOf x.val qOne
  map_add' x y := by ext w; simp [blockOf]
  map_smul' c x := by ext w; simp [blockOf]

lemma evalOne_amp {n : ℕ} (a : Fin n → Fin n → MvN.toStarSubalgebra) (r : ℝ)
    (hamp : AmplificationBound (fun i j => (a i j).val) r) :
    AmplificationBound (fun i j => evalOne (a i j)) r := by
  intro v
  have h := hamp (fun j => embedQ qOne (v j))
  have hrhs : ∑ j, ‖embedQ qOne (v j)‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
    𝒞                rfl fun j _ => by rw [norm_embedQ]
  rw [hrhs] at h
  refine (𝒦                 fun i _ => ?_).trans h
  set wi := ∑ j, (a i j).val (embedQ qOne (v j))
  have hsl : sliceQ qOne wi = ∑ j, evalOne (a i j) (v j) := by
    change sliceQL qOne wi = _
    rw [map_sum]; exact 𝒞                rfl fun j _ => rfl
  rw [← hsl]
  exact sq_le_sq' (by linarith [norm_nonneg (sliceQ qOne wi), norm_nonneg wi])
    (norm_sliceQ_le qOne wi)

/-- Main refutation of `AlwaysSplits false`. -/
theorem not_alwaysSplits_false : ¬ AlwaysSplits false := by
  intro h
  obtain ⟨T, ⟨C, hC, hTcb⟩, hleft, _⟩ := h Htot inferInstance inferInstance inferInstance
    MvN comult comult_mul comult_star comult_injective comult_normal comult_coassoc
  let P : (H0 →L[ℂ] H0) →ₗ[ℂ] (H0 →L[ℂ] H0) := evalOne.comp (T.comp antiDiag)
  refine no_cb_proj_LF2 P C hC ?_ ?_ ?_
  · intro n a r hr hamp
    exact evalOne_amp (fun i j => T (antiDiag (a i j))) (C * r)
      (hTcb n (fun i j => antiDiag (a i j)) r hr (antiDiag_amp a r hr hamp))
  · intro w
    exact mem_MvN_inLF2 (T (antiDiag w)) le_rfl
  · intro g
    simp only [P, LinearMap.comp_apply]
    rw [antiDiag_eq_comult (lamG_inLF2 g), hleft]
    ext w
    simp [evalOne, blockOf, sliceQL, sliceQ_blockSingle_self, sliceQ_embedQ_self]

end

end MO80864Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80864.main) :=
  MO80864Disproof.not_alwaysSplits_false
