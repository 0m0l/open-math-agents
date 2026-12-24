import OMAStatements.S_mo_123940
open Finset renaming mem_univ → 𝒜,sum_congr → 𝒞,mem_filter → 𝒢,univ → 𝒥,sum_eq_single → 𝒪,sum_filter → 𝒬,sum_mul → 𝒰,mul_sum → 𝒱,sum_sub_distrib → 𝒲,single_le_sum → 𝒴,sum_comm → 𝒵,sum_add_distrib → 𝒶,sum_eq_zero → 𝒷,sum_le_sum → 𝒸,sum_div → 𝒹,sum_const → 𝒽,sum_nonneg → 𝒾,sum_const_zero → 𝒿,mem_image → 𝓀,sum_neg_distrib → 𝓁,mem_union_right → 𝓃,card_bij → 𝓆,sum_subset → 𝓇,card_le_card → 𝓈,exists_ne_zero_of_sum_ne_zero → 𝓉,subset_univ → 𝓋,exists_max_image → 𝓌,sum_ite → 𝓍,sum_bij → 𝓎,mem_union_left → 𝓑,card_union_le → 𝓒,mem_product → 𝓚,card_eq_sum_card_fiberwise → 𝓛,sum_fiberwise_of_maps_to → 𝓜,card_univ → 𝓠,card_image_of_injective → 𝓢,card_pos → 𝓣,card_le_card_of_injOn → 𝓥,card_product → 𝓫,mem_biUnion → 𝓬,sum_apply → 𝓱,mem_sigma → 𝓲,sum_sigma' → 𝓺,sum_lt_sum → 𝓻,sum_le_sum_of_subset_of_nonneg → 𝓼,sum_image → 𝓽,sum_eq_zero_iff_of_nonneg → 𝓾,mem_erase → 𝓿,mem_coe → 𝔀,filter_union_filter_not_eq → 𝔁,filter_subset → 𝔂,exists_mem_notMem_of_card_lt_card → 𝔃,erase_subset → 𝔄,erase_eq_of_notMem → 𝔅,disjoint_left → 𝔇,disjoint_filter → 𝔈,card_union_of_disjoint → 𝔉,card_le_univ → 𝔊,card_filter → 𝔍,card_erase_add_one → 𝔎,card_biUnion_le → 𝔏,card_biUnion → 𝔐
open Fintype renaming sum_prod_type → 𝒦,sum_prod_type_right → 𝒻,card → 𝓂,card_fun → 𝓭,card_fin → 𝓮,card_prod → 𝓸
open Function renaming comp_apply → 𝒳,Injective → 𝓪,Bijective → 𝓷
open Nat renaming cast_nonneg → 𝓓,cast_ne_zero → 𝓘,cast_pos → 𝓙,cast_le → 𝓦,mul_le_mul_left → 𝓯,add_le_add_left → 𝓰
open Real renaming negMulLog → 𝒩,log → 𝒯,log_div → 𝓅,negMulLog_zero → 𝓊,log_mul → 𝓏,exp_log → 𝓐,log_pow → 𝓔,exp → 𝓖,log_le_sub_one_of_pos → 𝓗,log_le_log → 𝓧,exp_le_exp → 𝓨,continuous_negMulLog → 𝓩,log_inv → 𝓳,exp_neg → 𝓴,negMulLog_nonneg → 𝔑,negMulLog_mul → 𝔒,log_lt_sub_one_of_pos → 𝔓,exp_sub → 𝔔,exp_pos → 𝔖


-- === MO123940/FiniteEntropy.lean ===

namespace MO123940

open scoped BigOperators

/-- A probability distribution on a finite type. -/
structure Dist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace Dist

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

lemma ext {μ ν : Dist Ω} (h : ∀ ω, μ.p ω = ν.p ω) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

lemma le_one (μ : Dist Ω) (ω : Ω) : μ.p ω ≤ 1 := by
  have hle : μ.p ω ≤ ∑ ω', μ.p ω' :=
    𝒴                    (f := μ.p) (fun ω' _ => μ.nonneg ω') (𝒜               ω)
  linarith [μ.sum_eq_one]

/-- Pushforward of a finite distribution along a function. -/
noncomputable def map [DecidableEq α] (μ : Dist Ω) (f : Ω → α) : Dist α where
  p a := ∑ ω ∈ 𝒥.filter           (fun ω => f ω = a), μ.p ω
  nonneg a := 𝒾                 fun ω _ => μ.nonneg ω
  sum_eq_one := by
    have h := 𝓜                               (s := 𝒥          ) (t := 𝒥          )
      (g := f) (fun _ _ => 𝒜               _) (f := μ.p)
    simpa [μ.sum_eq_one] using h

lemma map_apply [DecidableEq α] (μ : Dist Ω) (f : Ω → α) (a : α) :
    (μ.map f).p a = ∑ ω ∈ 𝒥.filter           (fun ω => f ω = a), μ.p ω := rfl

lemma map_id [DecidableEq Ω] (μ : Dist Ω) : μ.map id = μ := by
  refine ext fun ω => ?_
  rw [map_apply, 𝒬                ]
  simp

lemma map_comp [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (f : Ω → α) (g : α → β) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  refine ext fun b => ?_
  simp only [map_apply, 𝒳                  ]
  rw [𝓺                ]
  refine 𝓎              (fun x _ => x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [𝓲               , 𝒢                , 𝒜              , true_and] at hx ⊢
    rw [hx.2, hx.1]
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [𝓲               , 𝒢                , 𝒜              , true_and] at hx₁ hx₂
    cases x₁; cases x₂
    simp only at h
    subst h
    have : _ = _ := hx₁.2.symm.trans hx₂.2
    subst this
    rfl
  · intro ω hω
    simp only [𝒢                , 𝒜              , true_and] at hω
    refine ⟨⟨f ω, ω⟩, ?_, rfl⟩
    simp [hω]
  · intro _ _
    rfl

lemma map_fst_apply [DecidableEq α] (μ : Dist (α × β)) (a : α) :
    (μ.map Prod.fst).p a = ∑ b : β, μ.p (a, b) := by
  rw [map_apply, 𝒬                , 𝒦                    ]
  rw [𝒪                    a]
  · simp
  · intro a' _ hne; simp [hne]
  · intro h; exact (h (𝒜               a)).elim

lemma map_snd_apply [DecidableEq β] (μ : Dist (α × β)) (b : β) :
    (μ.map Prod.snd).p b = ∑ a : α, μ.p (a, b) := by
  rw [map_apply, 𝒬                , 𝒻                          ]
  rw [𝒪                    b]
  · simp
  · intro b' _ hne; simp [hne]
  · intro h; exact (h (𝒜               b)).elim

lemma sum_map_pair_fst [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b : β, (μ.map fun ω => (X ω, Y ω)).p (a, b) = (μ.map X).p a := by
  rw [← map_fst_apply, map_comp]
  rfl

lemma sum_map_pair_snd [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a : α, (μ.map fun ω => (X ω, Y ω)).p (a, b) = (μ.map Y).p b := by
  rw [← map_snd_apply, map_comp]
  rfl

/-- Independent product of two finite distributions. -/
def prod (μ : Dist α) (ν : Dist β) : Dist (α × β) where
  p x := μ.p x.1 * ν.p x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  sum_eq_one := by
    rw [𝒦                    ]
    simp_rw [← 𝒱             , ν.sum_eq_one, mul_one]
    exact μ.sum_eq_one

lemma prod_apply (μ : Dist α) (ν : Dist β) (a : α) (b : β) :
    (μ.prod ν).p (a, b) = μ.p a * ν.p b := rfl

lemma map_fst_prod [DecidableEq α] (μ : Dist α) (ν : Dist β) :
    (μ.prod ν).map Prod.fst = μ := by
  refine ext fun a => ?_
  rw [map_fst_apply]
  simp [prod_apply, ← 𝒱             , ν.sum_eq_one]

lemma map_snd_prod [DecidableEq β] (μ : Dist α) (ν : Dist β) :
    (μ.prod ν).map Prod.snd = ν := by
  refine ext fun b => ?_
  rw [map_snd_apply]
  simp [prod_apply, ← 𝒰             , μ.sum_eq_one]

/-- Uniform distribution on a nonempty finset. -/
noncomputable def uniform [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) : Dist Ω where
  p ω := if ω ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg ω := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    rw [𝓍             , 𝒿                    , add_zero]
    have hcard : (𝒥.filter           (fun ω => ω ∈ S)) = S := by ext ω; simp
    rw [hcard, 𝒽               , nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := 𝓘.mpr                hS.card_pos.ne'
    exact mul_inv_cancel₀ hpos

/-- Conditional distribution of `μ` given `Y ω = y` (when `map μ Y y > 0`). -/
noncomputable def cond [DecidableEq β] (μ : Dist Ω) (Y : Ω → β) (y : β)
    (hy : 0 < (μ.map Y).p y) : Dist Ω where
  p ω := if Y ω = y then μ.p ω / (μ.map Y).p y else 0
  nonneg ω := by
    split_ifs
    · exact div_nonneg (μ.nonneg ω) hy.le
    · exact le_rfl
  sum_eq_one := by
    rw [𝓍             , 𝒿                    , add_zero, ← 𝒹             ]
    exact div_self hy.ne'

/-- Conditionally independent coupling of `μ : Dist (α × γ)` and `ν : Dist (β × γ)` sharing the
same `γ`-marginal `π = μ.map Prod.snd = ν.map Prod.snd`. -/
noncomputable def condIndep [DecidableEq γ] (μ : Dist (α × γ)) (ν : Dist (β × γ))
    (hmar : μ.map Prod.snd = ν.map Prod.snd) : Dist (α × β × γ) where
  p x := if (μ.map Prod.snd).p x.2.2 = 0 then 0 else
    μ.p (x.1, x.2.2) * ν.p (x.2.1, x.2.2) / (μ.map Prod.snd).p x.2.2
  nonneg x := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (μ.nonneg _) (ν.nonneg _)) ((μ.map Prod.snd).nonneg _)
  sum_eq_one := by
    rw [𝒦                    ]
    simp_rw [𝒦                    ]
    have hswap : ∀ c : γ, ∑ a : α, ∑ b : β,
        (if (μ.map Prod.snd).p c = 0 then 0 else
          μ.p (a, c) * ν.p (b, c) / (μ.map Prod.snd).p c) =
        (μ.map Prod.snd).p c := by
      intro c
      by_cases hc : (μ.map Prod.snd).p c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        have hsum1 : ∑ a : α, μ.p (a, c) = (μ.map Prod.snd).p c := (map_snd_apply μ c).symm
        have hsum2 : ∑ b : β, ν.p (b, c) = (μ.map Prod.snd).p c := by
          rw [hmar]; exact (map_snd_apply ν c).symm
        simp_rw [← 𝒹             , ← 𝒱             , hsum2, ← 𝒰             , hsum1]
        exact mul_div_cancel_right₀ _ hc
    have hcomm : (∑ a : α, ∑ b : β, ∑ c : γ,
        (if (μ.map Prod.snd).p c = 0 then 0 else
          μ.p (a, c) * ν.p (b, c) / (μ.map Prod.snd).p c)) =
        ∑ c : γ, ∑ a : α, ∑ b : β,
        (if (μ.map Prod.snd).p c = 0 then 0 else
          μ.p (a, c) * ν.p (b, c) / (μ.map Prod.snd).p c) := by
      calc
        _ = ∑ a : α, ∑ c : γ, ∑ b : β,
            (if (μ.map Prod.snd).p c = 0 then 0 else
              μ.p (a, c) * ν.p (b, c) / (μ.map Prod.snd).p c) :=
          𝒞                rfl fun _ _ => 𝒵              
        _ = _ := 𝒵              
    rw [hcomm]
    calc
      ∑ c : γ, ∑ a : α, ∑ b : β,
          (if (μ.map Prod.snd).p c = 0 then 0 else
            μ.p (a, c) * ν.p (b, c) / (μ.map Prod.snd).p c)
        = ∑ c : γ, (μ.map Prod.snd).p c := 𝒞                rfl fun c _ => hswap c
      _ = 1 := (μ.map Prod.snd).sum_eq_one

lemma condIndep_map_ac [DecidableEq α] [DecidableEq γ]
    (μ : Dist (α × γ)) (ν : Dist (β × γ)) (hmar : μ.map Prod.snd = ν.map Prod.snd) :
    (condIndep μ ν hmar).map (fun x => (x.1, x.2.2)) = μ := by
  refine ext fun ⟨a, c⟩ => ?_
  rw [map_apply, 𝒬                , 𝒦                    ]
  simp_rw [𝒦                    ]
  have hred : (∑ a' : α, ∑ b' : β, ∑ c' : γ,
      if (a', c') = (a, c) then (condIndep μ ν hmar).p (a', b', c') else 0) =
      ∑ b' : β, (condIndep μ ν hmar).p (a, b', c) := by
    rw [𝒪                    a]
    · refine 𝒞                rfl fun b' _ => ?_
      rw [𝒪                    c]
      · simp
      · intro c' _ hc; simp [hc]
      · intro h; exact (h (𝒜               c)).elim
    · intro a' _ ha; simp [ha]
    · intro h; exact (h (𝒜               a)).elim
  rw [hred]
  dsimp only [condIndep]
  by_cases hc : (μ.map Prod.snd).p c = 0
  · simp only [hc, ↓reduceIte, 𝒿                    ]
    have hle : μ.p (a, c) ≤ (μ.map Prod.snd).p c := by
      rw [map_snd_apply]
      exact 𝒴                    (f := fun a' => μ.p (a', c)) (fun _ _ => μ.nonneg _) (𝒜               a)
    linarith [μ.nonneg (a, c)]
  · simp only [hc, ↓reduceIte]
    have hsum2 : ∑ b : β, ν.p (b, c) = (μ.map Prod.snd).p c := by
      rw [hmar]; exact (map_snd_apply ν c).symm
    rw [← 𝒹             , ← 𝒱             , hsum2, mul_div_cancel_right₀ _ hc]

lemma condIndep_map_bc [DecidableEq β] [DecidableEq γ]
    (μ : Dist (α × γ)) (ν : Dist (β × γ)) (hmar : μ.map Prod.snd = ν.map Prod.snd) :
    (condIndep μ ν hmar).map (fun x => (x.2.1, x.2.2)) = ν := by
  refine ext fun ⟨b, c⟩ => ?_
  rw [map_apply, 𝒬                , 𝒦                    ]
  simp_rw [𝒦                    ]
  have hred : (∑ a' : α, ∑ b' : β, ∑ c' : γ,
      if (b', c') = (b, c) then (condIndep μ ν hmar).p (a', b', c') else 0) =
      ∑ a' : α, (condIndep μ ν hmar).p (a', b, c) := by
    refine 𝒞                rfl fun a' _ => ?_
    rw [𝒪                    b]
    · rw [𝒪                    c]
      · simp
      · intro c' _ hc; simp [hc]
      · intro h; exact (h (𝒜               c)).elim
    · intro b' _ hb; simp [hb]
    · intro h; exact (h (𝒜               b)).elim
  rw [hred]
  dsimp only [condIndep]
  by_cases hc : (μ.map Prod.snd).p c = 0
  · simp only [hc, ↓reduceIte, 𝒿                    ]
    have hle : ν.p (b, c) ≤ (ν.map Prod.snd).p c := by
      rw [map_snd_apply]
      exact 𝒴                    (f := fun b' => ν.p (b', c)) (fun _ _ => ν.nonneg _) (𝒜               b)
    rw [← hmar, hc] at hle
    linarith [ν.nonneg (b, c)]
  · simp only [hc, ↓reduceIte]
    have hsum1 : ∑ a : α, μ.p (a, c) = (μ.map Prod.snd).p c := (map_snd_apply μ c).symm
    rw [← 𝒹             , ← 𝒰             , hsum1, mul_div_cancel_left₀ _ hc]

end Dist

section Entropy

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- Natural-log Shannon entropy of a finite probability distribution. -/
noncomputable def H (μ : Dist Ω) : ℝ :=
  ∑ ω, 𝒩              (μ.p ω)

/-- Entropy of a random variable `X : Ω → α` under `μ`. -/
noncomputable def Hvar [DecidableEq α] (μ : Dist Ω) (X : Ω → α) : ℝ :=
  H (μ.map X)

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def Hcond [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  Hvar μ (fun ω => (X ω, Y ω)) - Hvar μ Y

/-- Mutual information `I(X ; Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def Iinfo [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  Hvar μ X + Hvar μ Y - Hvar μ (fun ω => (X ω, Y ω))

/-- Conditional mutual information `I(X ; Y | Z)`. -/
noncomputable def Icond [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  Hvar μ (fun ω => (X ω, Z ω)) + Hvar μ (fun ω => (Y ω, Z ω)) -
    Hvar μ (fun ω => (X ω, Y ω, Z ω)) - Hvar μ Z

lemma H_nonneg (μ : Dist Ω) : 0 ≤ H μ :=
  𝒾                 fun ω _ => 𝔑                     (μ.nonneg ω) (μ.le_one ω)

lemma H_uniform [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty) :
    H (Dist.uniform S hS) = 𝒯        (S.card : ℝ) := by
  unfold H Dist.uniform
  have hterm : ∀ ω : Ω, 𝒩              (if ω ∈ S then (S.card : ℝ)⁻¹ else 0) =
      if ω ∈ S then 𝒩              (S.card : ℝ)⁻¹ else 0 := by
    intro ω
    split_ifs <;> simp
  simp_rw [hterm, 𝓍             , 𝒿                    , add_zero]
  have hfilt : (𝒥.filter           fun ω => ω ∈ S) = S := by ext ω; simp
  rw [hfilt, 𝒽               , nsmul_eq_mul, 𝒩             , 𝓳           ]
  have hpos : (S.card : ℝ) ≠ 0 := 𝓘.mpr                hS.card_pos.ne'
  field_simp

lemma H_le_log_card (μ : Dist Ω) {S : Finset Ω} (hS : S.Nonempty)
    (hsupp : ∀ ω, μ.p ω ≠ 0 → ω ∈ S) :
    H μ ≤ 𝒯        (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < S.card := 𝓙.mpr            hS.card_pos
  have hdiff : H μ - 𝒯        (S.card : ℝ) ≤ 0 := by
    have hlog : 𝒯        (S.card : ℝ) = ∑ ω, μ.p ω * 𝒯        (S.card : ℝ) := by
      rw [← 𝒰             , μ.sum_eq_one, one_mul]
    rw [H, hlog, ← 𝒲                     ]
    calc
      ∑ ω, (𝒩              (μ.p ω) - μ.p ω * 𝒯        (S.card : ℝ))
        ≤ ∑ ω ∈ S, ((S.card : ℝ)⁻¹ - μ.p ω) := by
          have hzero : ∀ ω ∉ S, 𝒩              (μ.p ω) - μ.p ω * 𝒯        (S.card : ℝ) = 0 := by
            intro ω hω
            have h0 : μ.p ω = 0 := by
              by_contra hne
              exact hω (hsupp ω hne)
            simp [h0]
          rw [← 𝓇                 (𝓋                  S) (fun ω _ hω => hzero ω hω)]
          refine 𝒸                 fun ω _ => ?_
          by_cases hp : μ.p ω = 0
          · rw [hp, 𝓊                  , zero_mul, sub_zero, sub_zero]
            exact inv_nonneg.mpr hSpos.le
          · have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
            have hrat : 0 < (S.card : ℝ)⁻¹ / μ.p ω := div_pos (inv_pos.mpr hSpos) hpos
            have hle := 𝓗                          hrat
            have hmul := mul_le_mul_of_nonneg_left hle hpos.le
            have h1 : μ.p ω * 𝒯        ((S.card : ℝ)⁻¹ / μ.p ω) =
                𝒩              (μ.p ω) - μ.p ω * 𝒯        (S.card : ℝ) := by
              rw [𝓅            (inv_pos.mpr hSpos).ne' hpos.ne', 𝓳           , 𝒩             ]
              ring
            have h2 : μ.p ω * ((S.card : ℝ)⁻¹ / μ.p ω - 1) = (S.card : ℝ)⁻¹ - μ.p ω := by
              rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one]
            linarith
      _ = 0 := by
          rw [𝒲                     , 𝒽               , nsmul_eq_mul, mul_inv_cancel₀ hSpos.ne']
          have hsumS : ∑ ω ∈ S, μ.p ω = 1 := by
            rw [← μ.sum_eq_one]
            exact 𝓇                 (𝓋                  S) fun ω _ hω => by
              by_contra hne
              exact hω (hsupp ω hne)
          linarith
  linarith

lemma H_prod (μ : Dist α) (ν : Dist β) : H (μ.prod ν) = H μ + H ν := by
  unfold H
  rw [𝒦                    ]
  simp_rw [Dist.prod_apply, 𝔒                 , 𝒶                     ]
  congr 1
  · refine 𝒞                rfl fun a _ => ?_
    rw [← 𝒰             , ν.sum_eq_one, one_mul]
  · rw [𝒵              ]
    refine 𝒞                rfl fun b _ => ?_
    rw [← 𝒰             , μ.sum_eq_one, one_mul]

/-- Entropy is unchanged by composing with an injection (on the full codomain or on support). -/
lemma Hvar_comp_inj [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (f : α → β)
    (hf : ∀ a₁ a₂, (μ.map X).p a₁ ≠ 0 → (μ.map X).p a₂ ≠ 0 → f a₁ = f a₂ → a₁ = a₂) :
    Hvar μ (f ∘ X) = Hvar μ X := by
  unfold Hvar
  rw [← Dist.map_comp]
  set ν := μ.map X
  unfold H
  have h1 : ∑ b : β, 𝒩              ((ν.map f).p b) =
      ∑ b ∈ (𝒥.filter           fun a => ν.p a ≠ 0).image f, 𝒩              ((ν.map f).p b) := by
    symm
    refine 𝓇                 (𝓋                  _) fun b _ hb => ?_
    have hz : (ν.map f).p b = 0 := by
      rw [Dist.map_apply]
      refine 𝒷                  fun a ha => ?_
      simp only [𝒢                , 𝒜              , true_and] at ha
      by_contra hne
      exact hb (𝓀.mpr                ⟨a, by simp [hne], ha⟩)
    rw [hz, 𝓊                  ]
  have h2 : ∑ a : α, 𝒩              (ν.p a) =
      ∑ a ∈ 𝒥.filter           (fun a => ν.p a ≠ 0), 𝒩              (ν.p a) := by
    symm
    refine 𝓇                 (𝓋                  _) fun a _ ha => ?_
    simp only [𝒢                , 𝒜              , true_and, not_not] at ha
    rw [ha, 𝓊                  ]
  rw [h1, h2, 𝓽               ]
  · refine 𝒞                rfl fun a ha => ?_
    simp only [𝒢                , 𝒜              , true_and] at ha
    have hval : (ν.map f).p (f a) = ν.p a := by
      rw [Dist.map_apply]
      rw [𝒪                    a]
      · intro a' ha' hne
        simp only [𝒢                , 𝒜              , true_and] at ha'
        by_contra h0
        exact hne (hf a' a h0 ha ha')
      · intro hna
        exact (hna (𝒢.mpr                 ⟨𝒜               a, rfl⟩)).elim
    rw [hval]
  · intro a₁ ha₁ a₂ ha₂ hfeq
    simp only [𝔀             , 𝒢                , 𝒜              , true_and] at ha₁ ha₂
    exact hf a₁ a₂ ha₁ ha₂ hfeq

lemma Hvar_comp_equiv [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (e : α ≃ β) :
    Hvar μ (e ∘ X) = Hvar μ X :=
  Hvar_comp_inj μ X e (fun _ _ _ _ h => e.injective h)

/-- Data processing inequality: `H(f(X)) ≤ H(X)`. -/
lemma Hvar_comp_le [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (f : α → β) :
    Hvar μ (f ∘ X) ≤ Hvar μ X := by
  unfold Hvar
  rw [← Dist.map_comp]
  set ν := μ.map X
  unfold H
  have hfib := 𝓜                               (s := 𝒥          ) (t := 𝒥          )
    (g := f) (fun _ _ => 𝒜               _) (f := fun a => 𝒩              (ν.p a))
  rw [← hfib]
  refine 𝒸                 fun b _ => ?_
  rw [Dist.map_apply]
  have hsub : ∀ s : Finset α, (∀ a ∈ s, 0 ≤ ν.p a) →
      𝒩              (∑ a ∈ s, ν.p a) ≤ ∑ a ∈ s, 𝒩              (ν.p a) := by
    intro s hs
    by_cases hsum0 : ∑ a ∈ s, ν.p a = 0
    · rw [hsum0, 𝓊                  ]
      refine 𝒾                 fun a ha => ?_
      have hle : ν.p a ≤ 0 := by
        have := 𝒴                    (f := ν.p) hs ha
        linarith
      have h0 : ν.p a = 0 := le_antisymm hle (hs a ha)
      rw [h0, 𝓊                  ]
    · have hsum_pos : 0 < ∑ a ∈ s, ν.p a :=
        lt_of_le_of_ne (𝒾                 hs) (Ne.symm hsum0)
      unfold 𝒩             
      have hlhs : (-∑ a ∈ s, ν.p a) * 𝒯        (∑ a ∈ s, ν.p a) =
          ∑ a ∈ s, -ν.p a * 𝒯        (∑ x ∈ s, ν.p x) := by
        rw [← 𝒰             , 𝓁                     ]
      rw [hlhs]
      refine 𝒸                 fun a ha => ?_
      by_cases ha0 : ν.p a = 0
      · simp [ha0]
      · have hapos : 0 < ν.p a := lt_of_le_of_ne (hs a ha) (Ne.symm ha0)
        have hle : ν.p a ≤ ∑ x ∈ s, ν.p x := 𝒴                    (f := ν.p) hs ha
        have hlog : 𝒯        (ν.p a) ≤ 𝒯        (∑ x ∈ s, ν.p x) :=
          𝓧               hapos hle
        nlinarith
  exact hsub _ (fun a _ => ν.nonneg a)

/-- Conditional entropy as a weighted average of conditional entropies. -/
lemma Hcond_eq_sum [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    Hcond μ X Y = ∑ y : β, if hy : 0 < (μ.map Y).p y then
      (μ.map Y).p y * Hvar (μ.cond Y y hy) X else 0 := by
  unfold Hcond Hvar H
  have hpair : ∑ xy : α × β, 𝒩              ((μ.map fun ω => (X ω, Y ω)).p xy) =
      ∑ y : β, ∑ x : α, 𝒩              ((μ.map fun ω => (X ω, Y ω)).p (x, y)) := by
    rw [𝒻                          ]
  rw [hpair, ← 𝒲                     ]
  refine 𝒞                rfl fun y _ => ?_
  have hmarg : ∑ x : α, (μ.map fun ω => (X ω, Y ω)).p (x, y) = (μ.map Y).p y :=
    Dist.sum_map_pair_snd μ X Y y
  by_cases hy : 0 < (μ.map Y).p y
  · rw [dif_pos hy]
    have hcond_p : ∀ x : α, ((μ.cond Y y hy).map X).p x =
        (μ.map fun ω => (X ω, Y ω)).p (x, y) / (μ.map Y).p y := by
      intro x
      simp only [Dist.map_apply, Dist.cond]
      rw [𝓍             , 𝒿                    , add_zero, ← 𝒹             ]
      congr 1
      refine 𝒞                ?_ (fun _ _ => rfl)
      ext ω
      simp [Prod.mk.injEq]
    simp_rw [hcond_p]
    have hterm : ∀ x : α, (μ.map Y).p y *
        𝒩              ((μ.map fun ω => (X ω, Y ω)).p (x, y) / (μ.map Y).p y) =
        𝒩              ((μ.map fun ω => (X ω, Y ω)).p (x, y)) +
          (μ.map fun ω => (X ω, Y ω)).p (x, y) * 𝒯        ((μ.map Y).p y) := by
      intro x
      set pxy := (μ.map fun ω => (X ω, Y ω)).p (x, y)
      by_cases hpxy : pxy = 0
      · simp [hpxy]
      · have hpos : 0 < pxy := lt_of_le_of_ne ((μ.map _).nonneg _) (Ne.symm hpxy)
        unfold 𝒩             
        rw [𝓅            hpos.ne' hy.ne']
        field_simp [hy.ne']
        ring
    rw [𝒱             ]
    simp_rw [hterm, 𝒶                     , ← 𝒰             , hmarg]
    unfold 𝒩             
    ring
  · rw [dif_neg hy]
    have hy0 : (μ.map Y).p y = 0 := le_antisymm (not_lt.mp hy) ((μ.map Y).nonneg y)
    have hpxy0 : ∀ x : α, (μ.map fun ω => (X ω, Y ω)).p (x, y) = 0 := by
      intro x
      have hle : (μ.map fun ω => (X ω, Y ω)).p (x, y) ≤ (μ.map Y).p y := by
        rw [← hmarg]
        exact 𝒴                    (f := fun x' => (μ.map fun ω => (X ω, Y ω)).p (x', y))
          (fun _ _ => (μ.map _).nonneg _) (𝒜               x)
      linarith [(μ.map fun ω => (X ω, Y ω)).nonneg (x, y)]
    simp [hy0, hpxy0]

lemma Hcond_nonneg [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ Hcond μ X Y := by
  rw [Hcond_eq_sum]
  refine 𝒾                 fun y _ => ?_
  split_ifs with hy
  · exact mul_nonneg hy.le (H_nonneg _)
  · exact le_rfl

/-- Nonnegativity of mutual information. -/
lemma Iinfo_nonneg [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ Iinfo μ X Y := by
  set pXY := μ.map (fun ω => (X ω, Y ω))
  set pX := μ.map X
  set pY := μ.map Y
  have hmargX : ∀ x : α, ∑ y : β, pXY.p (x, y) = pX.p x := Dist.sum_map_pair_fst μ X Y
  have hmargY : ∀ y : β, ∑ x : α, pXY.p (x, y) = pY.p y := Dist.sum_map_pair_snd μ X Y
  have hneg : - Iinfo μ X Y ≤ 0 := by
    have hX : ∑ x : α, 𝒩              (pX.p x) =
        ∑ xy : α × β, -(pXY.p xy * 𝒯        (pX.p xy.1)) := by
      rw [𝒦                    ]
      refine 𝒞                rfl fun x _ => ?_
      simp_rw [𝓁                     , ← 𝒰             , hmargX x, 𝒩             , neg_mul]
    have hY : ∑ y : β, 𝒩              (pY.p y) =
        ∑ xy : α × β, -(pXY.p xy * 𝒯        (pY.p xy.2)) := by
      rw [𝒻                          ]
      refine 𝒞                rfl fun y _ => ?_
      simp_rw [𝓁                     , ← 𝒰             , hmargY y, 𝒩             , neg_mul]
    have hI : - Iinfo μ X Y =
        ∑ xy : α × β, (pXY.p xy * 𝒯        (pX.p xy.1) + pXY.p xy * 𝒯        (pY.p xy.2) -
          pXY.p xy * 𝒯        (pXY.p xy)) := by
      unfold Iinfo Hvar H
      change -(∑ x, 𝒩              (pX.p x) + ∑ y, 𝒩              (pY.p y) -
        ∑ xy, 𝒩              (pXY.p xy)) = _
      rw [hX, hY]
      simp_rw [𝒩             , ← 𝒶                     , ← 𝒲                     ,
        ← 𝓁                     ]
      refine 𝒞                rfl fun xy _ => by ring
    rw [hI]
    calc
      ∑ xy : α × β, (pXY.p xy * 𝒯        (pX.p xy.1) + pXY.p xy * 𝒯        (pY.p xy.2) -
          pXY.p xy * 𝒯        (pXY.p xy))
        ≤ ∑ xy : α × β, (pX.p xy.1 * pY.p xy.2 - pXY.p xy) := by
          refine 𝒸                 fun xy _ => ?_
          rcases xy with ⟨x, y⟩
          by_cases h0 : pXY.p (x, y) = 0
          · simp [h0]
            exact mul_nonneg (pX.nonneg _) (pY.nonneg _)
          · have hpos : 0 < pXY.p (x, y) := lt_of_le_of_ne (pXY.nonneg (x, y)) (Ne.symm h0)
            have hxpos : 0 < pX.p x := by
              have hle : pXY.p (x, y) ≤ pX.p x := by
                rw [← hmargX x]
                exact 𝒴                    (f := fun b => pXY.p (x, b))
                  (fun _ _ => pXY.nonneg _) (𝒜               y)
              linarith
            have hypos : 0 < pY.p y := by
              have hle : pXY.p (x, y) ≤ pY.p y := by
                rw [← hmargY y]
                exact 𝒴                    (f := fun a => pXY.p (a, y))
                  (fun _ _ => pXY.nonneg _) (𝒜               x)
              linarith
            have hrat : 0 < pX.p x * pY.p y / pXY.p (x, y) :=
              div_pos (mul_pos hxpos hypos) hpos
            have hle := 𝓗                          hrat
            have hmul := mul_le_mul_of_nonneg_left hle hpos.le
            have hlhs : pXY.p (x, y) * 𝒯        (pX.p x * pY.p y / pXY.p (x, y)) =
                pXY.p (x, y) * 𝒯        (pX.p x) + pXY.p (x, y) * 𝒯        (pY.p y) -
                  pXY.p (x, y) * 𝒯        (pXY.p (x, y)) := by
              rw [𝓅            (mul_pos hxpos hypos).ne' hpos.ne',
                𝓏            hxpos.ne' hypos.ne']
              ring
            have hrhs : pXY.p (x, y) * (pX.p x * pY.p y / pXY.p (x, y) - 1) =
                pX.p x * pY.p y - pXY.p (x, y) := by
              field_simp [hpos.ne']
            linarith
      _ = 0 := by
          rw [𝒲                     , pXY.sum_eq_one, 𝒦                    ]
          simp_rw [← 𝒱             , pY.sum_eq_one, mul_one, pX.sum_eq_one, sub_self]
  linarith

/-- If `I(X ; Y) = 0`, then `X` and `Y` are independent. -/
lemma eq_mul_of_Iinfo_eq_zero [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β)
    (hI0 : Iinfo μ X Y = 0) (x : α) (y : β) :
    (μ.map fun ω => (X ω, Y ω)).p (x, y) = (μ.map X).p x * (μ.map Y).p y := by
  set pXY := μ.map (fun ω => (X ω, Y ω))
  set pX := μ.map X
  set pY := μ.map Y
  have hmargX : ∀ a : α, ∑ b : β, pXY.p (a, b) = pX.p a := Dist.sum_map_pair_fst μ X Y
  have hmargY : ∀ b : β, ∑ a : α, pXY.p (a, b) = pY.p b := Dist.sum_map_pair_snd μ X Y
  let g : α × β → ℝ := fun xy =>
    (pX.p xy.1 * pY.p xy.2 - pXY.p xy) -
      (pXY.p xy * 𝒯        (pX.p xy.1) + pXY.p xy * 𝒯        (pY.p xy.2) -
        pXY.p xy * 𝒯        (pXY.p xy))
  have hg_nonneg : ∀ xy : α × β, 0 ≤ g xy := by
    intro ⟨a, b⟩
    dsimp only [g]
    by_cases h0 : pXY.p (a, b) = 0
    · simp [h0]
      exact mul_nonneg (pX.nonneg _) (pY.nonneg _)
    · have hpos : 0 < pXY.p (a, b) := lt_of_le_of_ne (pXY.nonneg (a, b)) (Ne.symm h0)
      have hxpos : 0 < pX.p a := by
        have hle : pXY.p (a, b) ≤ pX.p a := by
          rw [← hmargX a]
          exact 𝒴                    (f := fun b' => pXY.p (a, b'))
            (fun _ _ => pXY.nonneg _) (𝒜               b)
        linarith
      have hypos : 0 < pY.p b := by
        have hle : pXY.p (a, b) ≤ pY.p b := by
          rw [← hmargY b]
          exact 𝒴                    (f := fun a' => pXY.p (a', b))
            (fun _ _ => pXY.nonneg _) (𝒜               a)
        linarith
      have hrat : 0 < pX.p a * pY.p b / pXY.p (a, b) :=
        div_pos (mul_pos hxpos hypos) hpos
      have hle := 𝓗                          hrat
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      have hlhs : pXY.p (a, b) * 𝒯        (pX.p a * pY.p b / pXY.p (a, b)) =
          pXY.p (a, b) * 𝒯        (pX.p a) + pXY.p (a, b) * 𝒯        (pY.p b) -
            pXY.p (a, b) * 𝒯        (pXY.p (a, b)) := by
        rw [𝓅            (mul_pos hxpos hypos).ne' hpos.ne',
          𝓏            hxpos.ne' hypos.ne']
        ring
      have hrhs : pXY.p (a, b) * (pX.p a * pY.p b / pXY.p (a, b) - 1) =
          pX.p a * pY.p b - pXY.p (a, b) := by
        field_simp [hpos.ne']
      linarith
  have hg_sum : ∑ xy : α × β, g xy = 0 := by
    dsimp only [g]
    rw [𝒲                     ]
    have hsum1 : ∑ xy : α × β, (pX.p xy.1 * pY.p xy.2 - pXY.p xy) = 0 := by
      rw [𝒲                     , pXY.sum_eq_one, 𝒦                    ]
      simp_rw [← 𝒱             , pY.sum_eq_one, mul_one, pX.sum_eq_one, sub_self]
    have hX : ∑ a : α, 𝒩              (pX.p a) =
        ∑ xy : α × β, -(pXY.p xy * 𝒯        (pX.p xy.1)) := by
      rw [𝒦                    ]
      refine 𝒞                rfl fun a _ => ?_
      simp_rw [𝓁                     , ← 𝒰             , hmargX a, 𝒩             , neg_mul]
    have hY : ∑ b : β, 𝒩              (pY.p b) =
        ∑ xy : α × β, -(pXY.p xy * 𝒯        (pY.p xy.2)) := by
      rw [𝒻                          ]
      refine 𝒞                rfl fun b _ => ?_
      simp_rw [𝓁                     , ← 𝒰             , hmargY b, 𝒩             , neg_mul]
    have hsum2 : ∑ xy : α × β, (pXY.p xy * 𝒯        (pX.p xy.1) +
        pXY.p xy * 𝒯        (pY.p xy.2) - pXY.p xy * 𝒯        (pXY.p xy)) = - Iinfo μ X Y := by
      unfold Iinfo Hvar H
      change _ = -(∑ a, 𝒩              (pX.p a) + ∑ b, 𝒩              (pY.p b) -
        ∑ xy, 𝒩              (pXY.p xy))
      rw [hX, hY]
      simp_rw [𝒩             , ← 𝒶                     , ← 𝒲                     ,
        ← 𝓁                     ]
      refine 𝒞                rfl fun xy _ => by ring
    rw [hsum1, hsum2, hI0, neg_zero, sub_self]
  have hxy0 : g (x, y) = 0 :=
    (𝓾                                fun xy _ => hg_nonneg xy).mp hg_sum (x, y) (𝒜               _)
  dsimp only [g] at hxy0
  by_cases h0 : pXY.p (x, y) = 0
  · have hprod0 : pX.p x * pY.p y = 0 := by
      rw [h0] at hxy0
      linarith
    exact h0.trans hprod0.symm
  · have hpos : 0 < pXY.p (x, y) := lt_of_le_of_ne (pXY.nonneg (x, y)) (Ne.symm h0)
    have hxpos : 0 < pX.p x := by
      have hle : pXY.p (x, y) ≤ pX.p x := by
        rw [← hmargX x]
        exact 𝒴                    (f := fun b => pXY.p (x, b))
          (fun _ _ => pXY.nonneg _) (𝒜               y)
      linarith
    have hypos : 0 < pY.p y := by
      have hle : pXY.p (x, y) ≤ pY.p y := by
        rw [← hmargY y]
        exact 𝒴                    (f := fun a => pXY.p (a, y))
          (fun _ _ => pXY.nonneg _) (𝒜               x)
      linarith
    set r := pX.p x * pY.p y / pXY.p (x, y)
    have hrpos : 0 < r := div_pos (mul_pos hxpos hypos) hpos
    have hlog_eq : 𝒯        r = r - 1 := by
      have hlhs : pXY.p (x, y) * 𝒯        r =
          pXY.p (x, y) * 𝒯        (pX.p x) + pXY.p (x, y) * 𝒯        (pY.p y) -
            pXY.p (x, y) * 𝒯        (pXY.p (x, y)) := by
        dsimp only [r]
        rw [𝓅            (mul_pos hxpos hypos).ne' hpos.ne', 𝓏            hxpos.ne' hypos.ne']
        ring
      have hrhs : pXY.p (x, y) * (r - 1) = pX.p x * pY.p y - pXY.p (x, y) := by
        dsimp only [r]; field_simp [hpos.ne']
      have : pXY.p (x, y) * (𝒯        r - (r - 1)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hpos.ne'
      linarith
    have hr1 : r = 1 := by
      by_contra hne
      have hlt := 𝔓                          hrpos hne
      linarith
    dsimp only [r] at hr1
    exact ((div_eq_one_iff_eq hpos.ne').mp hr1).symm

/-- Submodularity: conditional mutual information `I(X ; Y | Z) ≥ 0`. -/
lemma Icond_nonneg [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ Icond μ X Y Z := by
  have heq : Icond μ X Y Z =
      Hcond μ X Z + Hcond μ Y Z - Hcond μ (fun ω => (X ω, Y ω)) Z := by
    unfold Icond Hcond
    have h3 : Hvar μ (fun ω => ((X ω, Y ω), Z ω)) = Hvar μ (fun ω => (X ω, Y ω, Z ω)) :=
      Hvar_comp_equiv μ (fun ω => (X ω, Y ω, Z ω)) (Equiv.prodAssoc α β γ).symm
    linarith
  rw [heq, Hcond_eq_sum, Hcond_eq_sum, Hcond_eq_sum, ← 𝒶                     , ← 𝒲                     ]
  refine 𝒾                 fun z _ => ?_
  split_ifs with hz
  · have hstep : (μ.map Z).p z * Hvar (μ.cond Z z hz) X + (μ.map Z).p z * Hvar (μ.cond Z z hz) Y -
        (μ.map Z).p z * Hvar (μ.cond Z z hz) (fun ω => (X ω, Y ω)) =
        (μ.map Z).p z * Iinfo (μ.cond Z z hz) X Y := by
      unfold Iinfo; ring
    rw [hstep]
    exact mul_nonneg hz.le (Iinfo_nonneg _ _ _)
  · simp

lemma Hvar_le_pair_left [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    Hvar μ X ≤ Hvar μ (fun ω => (X ω, Y ω)) :=
  Hvar_comp_le μ (fun ω => (X ω, Y ω)) Prod.fst

lemma Hvar_le_pair_right [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    Hvar μ Y ≤ Hvar μ (fun ω => (X ω, Y ω)) :=
  Hvar_comp_le μ (fun ω => (X ω, Y ω)) Prod.snd

lemma Hvar_pair_le_add [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    Hvar μ (fun ω => (X ω, Y ω)) ≤ Hvar μ X + Hvar μ Y := by
  have := Iinfo_nonneg μ X Y
  unfold Iinfo at this
  linarith

lemma Hvar_pair_comm [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    Hvar μ (fun ω => (X ω, Y ω)) = Hvar μ (fun ω => (Y ω, X ω)) :=
  Hvar_comp_equiv μ (fun ω => (Y ω, X ω)) (Equiv.prodComm β α)

lemma Hvar_pair_of_func [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (X : Ω → α) (f : α → β) :
    Hvar μ (fun ω => (X ω, f (X ω))) = Hvar μ X :=
  Hvar_comp_inj μ X (fun a => (a, f a)) (fun _ _ _ _ h => (Prod.mk.inj h).1)

lemma Hvar_prod_fst_snd [DecidableEq α] [DecidableEq β] (μ : Dist α) (ν : Dist β) :
    Hvar (μ.prod ν) (fun p => (p.1, p.2)) = H μ + H ν := by
  unfold Hvar
  have h : (fun p : α × β => (p.1, p.2)) = id := rfl
  rw [h, Dist.map_id, H_prod]

lemma Hvar_prod_fst [DecidableEq α] (μ : Dist α) (ν : Dist β) :
    Hvar (μ.prod ν) Prod.fst = H μ := by
  unfold Hvar
  rw [Dist.map_fst_prod]

lemma Hvar_prod_snd [DecidableEq β] (μ : Dist α) (ν : Dist β) :
    Hvar (μ.prod ν) Prod.snd = H ν := by
  unfold Hvar
  rw [Dist.map_snd_prod]

lemma Hvar_map [DecidableEq α] [DecidableEq β] (μ : Dist Ω) (f : Ω → α) (g : α → β) :
    Hvar (μ.map f) g = Hvar μ (g ∘ f) := by
  unfold Hvar
  rw [Dist.map_comp]

/-- Conditional independence coupling has zero conditional mutual information. -/
lemma H_condIndep [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Dist (α × γ)) (ν : Dist (β × γ)) (hmar : μ.map Prod.snd = ν.map Prod.snd) :
    H (Dist.condIndep μ ν hmar) = H μ + H ν - H (μ.map Prod.snd) := by
  set π := μ.map Prod.snd
  have h1 : H (Dist.condIndep μ ν hmar) =
      ∑ c : γ, if hc : 0 < π.p c then
        (∑ a : α, ∑ b : β, 𝒩              (μ.p (a, c) * ν.p (b, c) / π.p c))
      else 0 := by
    unfold H Dist.condIndep
    rw [𝒦                    ]
    simp_rw [𝒦                    ]
    have hcomm : (∑ a : α, ∑ b : β, ∑ c : γ,
        𝒩              (if π.p c = 0 then 0 else μ.p (a, c) * ν.p (b, c) / π.p c)) =
        ∑ c : γ, ∑ a : α, ∑ b : β,
        𝒩              (if π.p c = 0 then 0 else μ.p (a, c) * ν.p (b, c) / π.p c) := by
      calc
        _ = ∑ a : α, ∑ c : γ, ∑ b : β,
            𝒩              (if π.p c = 0 then 0 else μ.p (a, c) * ν.p (b, c) / π.p c) :=
          𝒞                rfl fun _ _ => 𝒵              
        _ = _ := 𝒵              
    rw [hcomm]
    refine 𝒞                rfl fun c _ => ?_
    by_cases hc : 0 < π.p c
    · rw [dif_pos hc]
      simp [hc.ne']
    · rw [dif_neg hc]
      have hc0 : π.p c = 0 := le_antisymm (not_lt.mp hc) (π.nonneg c)
      simp [hc0]
  rw [h1]
  have hμ : H μ = ∑ c : γ, ∑ a : α, 𝒩              (μ.p (a, c)) := by
    unfold H; rw [𝒻                          ]
  have hν : H ν = ∑ c : γ, ∑ b : β, 𝒩              (ν.p (b, c)) := by
    unfold H; rw [𝒻                          ]
  have hπ : H π = ∑ c : γ, 𝒩              (π.p c) := rfl
  rw [hμ, hν, hπ, ← 𝒶                     , ← 𝒲                     ]
  refine 𝒞                rfl fun c _ => ?_
  have hsum1 : ∑ a : α, μ.p (a, c) = π.p c := (Dist.map_snd_apply μ c).symm
  have hsum2 : ∑ b : β, ν.p (b, c) = π.p c := by
    have h := (Dist.map_snd_apply ν c).symm
    have hmar' : ν.map Prod.snd = π := hmar.symm
    rw [hmar'] at h
    exact h
  by_cases hc : 0 < π.p c
  · rw [dif_pos hc]
    have hterm : ∀ a : α, ∀ b : β,
        𝒩              (μ.p (a, c) * ν.p (b, c) / π.p c) =
          (ν.p (b, c) / π.p c) * 𝒩              (μ.p (a, c)) +
          (μ.p (a, c) / π.p c) * 𝒩              (ν.p (b, c)) +
          (μ.p (a, c) * ν.p (b, c) / π.p c) * 𝒯        (π.p c) := by
      intro a b
      by_cases ha : μ.p (a, c) = 0
      · simp [ha]
      · by_cases hb : ν.p (b, c) = 0
        · simp [hb]
        · have hapos : 0 < μ.p (a, c) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm ha)
          have hbpos : 0 < ν.p (b, c) := lt_of_le_of_ne (ν.nonneg _) (Ne.symm hb)
          unfold 𝒩             
          rw [𝓅            (mul_pos hapos hbpos).ne' hc.ne', 𝓏            hapos.ne' hbpos.ne']
          field_simp [hc.ne']
          ring
    simp_rw [hterm, 𝒶                     ]
    have t1 : ∑ a : α, ∑ b : β, (ν.p (b, c) / π.p c) * 𝒩              (μ.p (a, c)) =
        ∑ a : α, 𝒩              (μ.p (a, c)) := by
      refine 𝒞                rfl fun a _ => ?_
      rw [← 𝒰             , ← 𝒹             , hsum2, div_self hc.ne', one_mul]
    have t2 : ∑ a : α, ∑ b : β, (μ.p (a, c) / π.p c) * 𝒩              (ν.p (b, c)) =
        ∑ b : β, 𝒩              (ν.p (b, c)) := by
      rw [𝒵              ]
      refine 𝒞                rfl fun b _ => ?_
      rw [← 𝒰             , ← 𝒹             , hsum1, div_self hc.ne', one_mul]
    have t3 : ∑ a : α, ∑ b : β, (μ.p (a, c) * ν.p (b, c) / π.p c) * 𝒯        (π.p c) =
        - 𝒩              (π.p c) := by
      simp_rw [← 𝒰             , ← 𝒹             , ← 𝒱             , hsum2, ← 𝒰             ,
        hsum1, mul_div_cancel_right₀ _ hc.ne', 𝒩             ]
      ring
    rw [t1, t2, t3]
    ring
  · rw [dif_neg hc]
    have hc0 : π.p c = 0 := le_antisymm (not_lt.mp hc) (π.nonneg c)
    have hμ0 : ∀ a : α, μ.p (a, c) = 0 := by
      intro a
      have hle : μ.p (a, c) ≤ π.p c := by
        rw [← hsum1]
        exact 𝒴                    (f := fun a' => μ.p (a', c))
          (fun _ _ => μ.nonneg _) (𝒜               a)
      linarith [μ.nonneg (a, c)]
    have hν0 : ∀ b : β, ν.p (b, c) = 0 := by
      intro b
      have hle : ν.p (b, c) ≤ π.p c := by
        rw [← hsum2]
        exact 𝒴                    (f := fun b' => ν.p (b', c))
          (fun _ _ => ν.nonneg _) (𝒜               b)
      linarith [ν.nonneg (b, c)]
    simp [hc0, hμ0, hν0]

/-- Continuity of the raw entropy functional on `Ω → ℝ`. -/
lemma continuous_H_raw : Continuous (fun p : Ω → ℝ => ∑ ω, 𝒩              (p ω)) :=
  continuous_finsetSum 𝒥           fun ω _ =>
    𝓩.comp                         (continuous_apply ω)

end Entropy

end MO123940

-- === MO123940/EntropicRuzsa.lean ===

namespace MO123940

open scoped BigOperators

section ElemAb2

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

lemma add_self_zero (x : G) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h : (2 : ZMod 2) • x = 0 := by rw [h2, zero_smul]
  simpa [two_smul] using h

lemma neg_eq_self_z2 (x : G) : -x = x := by
  have h := add_self_zero x
  exact eq_neg_of_add_eq_zero_left h |>.symm

lemma add_add_cancel_left_z2 (x y : G) : x + (x + y) = y := by
  rw [← add_assoc, add_self_zero, zero_add]

lemma add_add_cancel_right_z2 (x y : G) : (x + y) + y = x := by
  rw [add_assoc, add_self_zero, add_zero]

lemma add_left_eq_iff_z2 (x y z : G) : x + y = z ↔ y = x + z := by
  constructor
  · intro h; rw [← h, add_add_cancel_left_z2]
  · intro h; rw [h, add_add_cancel_left_z2]

end ElemAb2

section RuzsaCore

variable {Ω Ω₁ Ω₂ α β G : Type*}
  [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β]
  [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G]

/-- Convolution (sum of independent random variables) on `G`. -/
noncomputable def Dist.conv (μ ν : Dist G) : Dist G :=
  (μ.prod ν).map (fun p => p.1 + p.2)

lemma Dist.conv_apply (μ ν : Dist G) (z : G) :
    (μ.conv ν).p z = ∑ x : G, μ.p x * ν.p (z + x) := by
  rw [Dist.conv, Dist.map_apply, 𝒬                , 𝒦                    ]
  refine 𝒞                rfl fun x _ => ?_
  rw [𝒪                    (z + x)]
  · have h : x + (z + x) = z := by rw [add_comm z x, add_add_cancel_left_z2]
    simp [h, Dist.prod_apply]
  · intro y _ hne
    have h : x + y ≠ z := by
      intro heq
      apply hne
      rw [← heq, add_comm x y, add_add_cancel_right_z2]
    simp [h]
  · intro h; exact (h (𝒜               _)).elim

lemma Dist.conv_comm (μ ν : Dist G) : μ.conv ν = ν.conv μ := by
  refine Dist.ext fun z => ?_
  rw [Dist.conv_apply, Dist.conv_apply]
  refine 𝓎              (fun x _ => z + x) (fun _ _ => 𝒜               _) ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    have := congrArg (z + ·) h
    simpa [add_add_cancel_left_z2] using this
  · intro y _
    exact ⟨z + y, 𝒜               _, add_add_cancel_left_z2 z y⟩
  · intro x _
    rw [add_add_cancel_left_z2, mul_comm]

lemma Dist.conv_assoc (μ ν ρ : Dist G) : (μ.conv ν).conv ρ = μ.conv (ν.conv ρ) := by
  refine Dist.ext fun z => ?_
  simp only [Dist.conv_apply, 𝒰             , 𝒱             ]
  rw [𝒵              ]
  refine 𝒞                rfl fun x _ => ?_
  refine 𝓎              (fun u _ => u + x) (fun _ _ => 𝒜               _) ?_ ?_ ?_
  · intro u₁ _ u₂ _ h
    have := congrArg (· + x) h
    simpa [add_add_cancel_right_z2] using this
  · intro y _
    exact ⟨y + x, 𝒜               _, add_add_cancel_right_z2 y x⟩
  · intro u _
    have h1 : z + x + (u + x) = z + u := by
      calc
        z + x + (u + x) = z + u + (x + x) := by abel
        _ = z + u := by rw [add_self_zero, add_zero]
    rw [h1, mul_assoc]

/-- Entropic Ruzsa distance `d[μ ; ν] = H(μ + ν) - (1/2) H(μ) - (1/2) H(ν)`. -/
noncomputable def ruzsaDist (μ ν : Dist G) : ℝ :=
  H (μ.conv ν) - (1 / 2) * H μ - (1 / 2) * H ν

lemma ruzsaDist_comm (μ ν : Dist G) : ruzsaDist μ ν = ruzsaDist ν μ := by
  unfold ruzsaDist
  rw [Dist.conv_comm]
  ring

lemma H_le_H_conv_left (μ ν : Dist G) : H μ ≤ H (μ.conv ν) := by
  have h1 : Hvar (μ.prod ν) (fun p => (p.1 + p.2, p.2)) = H μ + H ν := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 + p.2, p.2)
        left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_right_z2]
        right_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_right_z2] }
    have := Hvar_comp_equiv (μ.prod ν) id e
    unfold Hvar at this
    rw [Dist.map_id, H_prod] at this
    exact this
  have h2 : Hvar (μ.prod ν) (fun p => (p.1 + p.2, p.2)) ≤
      Hvar (μ.prod ν) (fun p => p.1 + p.2) + Hvar (μ.prod ν) Prod.snd :=
    Hvar_pair_le_add (μ.prod ν) (fun p => p.1 + p.2) Prod.snd
  rw [h1, Hvar_prod_snd] at h2
  change H μ + H ν ≤ H (μ.conv ν) + H ν at h2
  linarith

lemma H_le_H_conv_right (μ ν : Dist G) : H ν ≤ H (μ.conv ν) := by
  rw [Dist.conv_comm]
  exact H_le_H_conv_left ν μ

lemma ruzsaDist_nonneg (μ ν : Dist G) : 0 ≤ ruzsaDist μ ν := by
  unfold ruzsaDist
  linarith [H_le_H_conv_left μ ν, H_le_H_conv_right μ ν]

lemma abs_H_sub_le_two_ruzsaDist (μ ν : Dist G) : |H μ - H ν| ≤ 2 * ruzsaDist μ ν := by
  unfold ruzsaDist
  rw [abs_le]
  constructor <;> linarith [H_le_H_conv_left μ ν, H_le_H_conv_right μ ν]

/-- Three-variable submodularity inequality: `H(A + B + C) + H(B) ≤ H(A + B) + H(B + C)`. -/
lemma H_conv_three_add_le (A B C : Dist G) :
    H ((A.conv B).conv C) + H B ≤ H (A.conv B) + H (B.conv C) := by
  set Ω3 := (A.prod B).prod C
  have hsub := Icond_nonneg Ω3 (fun p => p.1.1) (fun p => p.2)
    (fun p => p.1.1 + p.1.2 + p.2)
  unfold Icond at hsub
  have h1 : Hvar Ω3 (fun p => (p.1.1, p.1.1 + p.1.2 + p.2)) = H A + H (B.conv C) := by
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1, q.1 + q.2)
        invFun := fun q => (q.1, q.1 + q.2)
        left_inv := fun ⟨a, bc⟩ => by simp [add_add_cancel_left_z2]
        right_inv := fun ⟨a, bc⟩ => by simp [add_add_cancel_left_z2] }
    have hcomp : (fun p : (G × G) × G => (p.1.1, p.1.1 + p.1.2 + p.2)) =
        e ∘ (fun p => (p.1.1, p.1.2 + p.2)) := by
      funext ⟨⟨a, b⟩, c⟩; simp [e, add_assoc]
    rw [hcomp, Hvar_comp_equiv]
    have hmap : Ω3.map (fun p : (G × G) × G => (p.1.1, p.1.2 + p.2)) = A.prod (B.conv C) := by
      refine Dist.ext fun ⟨a, s⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    ]
      rw [𝒪                    a]
      · dsimp only [Ω3, Dist.prod_apply]
        rw [Dist.conv_apply]
        have hred : (∑ b : G, ∑ c : G, if (a, b + c) = (a, s) then A.p a * B.p b * C.p c else 0) =
            ∑ b : G, A.p a * B.p b * C.p (s + b) := by
          refine 𝒞                rfl fun b _ => ?_
          rw [𝒪                    (s + b)]
          · have hb : b + (s + b) = s := by rw [add_comm s b, add_add_cancel_left_z2]
            simp [hb]
          · intro c _ hc
            have hne : b + c ≠ s := fun h => hc (by rw [← h, add_comm b c, add_add_cancel_right_z2])
            simp [hne]
          · intro h; exact (h (𝒜               _)).elim
        rw [hred, 𝒱             ]
        refine 𝒞                rfl fun b _ => by ring
      · intro a' _ ha; simp [ha]
      · intro h; exact (h (𝒜               _)).elim
    unfold Hvar
    rw [hmap, H_prod]
  have h2 : Hvar Ω3 (fun p => (p.2, p.1.1 + p.1.2 + p.2)) = H C + H (A.conv B) := by
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1, q.2 + q.1)
        invFun := fun q => (q.1, q.2 + q.1)
        left_inv := fun ⟨c, ab⟩ => by simp [add_add_cancel_right_z2]
        right_inv := fun ⟨c, ab⟩ => by simp [add_add_cancel_right_z2] }
    have hcomp : (fun p : (G × G) × G => (p.2, p.1.1 + p.1.2 + p.2)) =
        e ∘ (fun p => (p.2, p.1.1 + p.1.2)) := rfl
    rw [hcomp, Hvar_comp_equiv]
    have hmap : Ω3.map (fun p : (G × G) × G => (p.2, p.1.1 + p.1.2)) = C.prod (A.conv B) := by
      refine Dist.ext fun ⟨c, s⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    ]
      have hcomm : (∑ a : G, ∑ b : G, ∑ c' : G,
          if (c', a + b) = (c, s) then Ω3.p ((a, b), c') else 0) =
          ∑ a : G, ∑ b : G, if a + b = s then A.p a * B.p b * C.p c else 0 := by
        refine 𝒞                rfl fun a _ => 𝒞                rfl fun b _ => ?_
        rw [𝒪                    c]
        · simp [Ω3, Dist.prod_apply]
        · intro c' _ hc; simp [hc]
        · intro h; exact (h (𝒜               _)).elim
      rw [hcomm, Dist.prod_apply, Dist.conv_apply, 𝒱             ]
      refine 𝒞                rfl fun a _ => ?_
      rw [𝒪                    (s + a)]
      · have ha : a + (s + a) = s := by rw [add_comm s a, add_add_cancel_left_z2]
        simp [ha]; ring
      · intro b _ hb
        have hne : a + b ≠ s := fun h => hb (by rw [← h, add_comm a b, add_add_cancel_right_z2])
        simp [hne]
      · intro h; exact (h (𝒜               _)).elim
    unfold Hvar
    rw [hmap, H_prod]
  have h3 : Hvar Ω3 (fun p => (p.1.1, p.2, p.1.1 + p.1.2 + p.2)) = H A + H B + H C := by
    let e : (G × G) × G ≃ G × G × G :=
      { toFun := fun p => (p.1.1, p.2, p.1.1 + p.1.2 + p.2)
        invFun := fun q => ((q.1, q.1 + q.2.1 + q.2.2), q.2.1)
        left_inv := fun ⟨⟨a, b⟩, c⟩ => by
          ext <;> simp
          calc a + c + (a + b + c) = b + (a + a) + (c + c) := by abel
               _ = b := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        right_inv := fun ⟨a, c, s⟩ => by
          ext <;> simp
          calc a + (a + c + s) + c = s + (a + a) + (c + c) := by abel
               _ = s := by rw [add_self_zero, add_self_zero, add_zero, add_zero] }
    have := Hvar_comp_equiv Ω3 id e
    unfold Hvar at this
    rw [Dist.map_id] at this
    have hΩ3 : H Ω3 = H A + H B + H C := by simp [Ω3, H_prod]
    rw [hΩ3] at this
    exact this
  have h4 : Hvar Ω3 (fun p => p.1.1 + p.1.2 + p.2) = H ((A.conv B).conv C) := by
    unfold Hvar
    congr 1
    refine Dist.ext fun z => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    ]
    simp_rw [𝒦                    , Dist.conv_apply, 𝒰             ]
    have hinner : ∀ a b : G, (∑ c : G, if a + b + c = z then Ω3.p ((a, b), c) else 0) =
        A.p a * B.p b * C.p (z + (a + b)) := by
      intro a b
      rw [𝒪                    (z + (a + b))]
      · have h : a + b + (z + (a + b)) = z := by
          rw [add_comm z (a + b), add_add_cancel_left_z2]
        simp [h, Ω3, Dist.prod_apply]
      · intro c _ hc
        have hne : a + b + c ≠ z := fun h =>
          hc (by rw [← h, add_comm (a + b) c, add_add_cancel_right_z2])
        simp [hne]
      · intro h; exact (h (𝒜               _)).elim
    calc
      (∑ a : G, ∑ b : G, ∑ c : G, if a + b + c = z then Ω3.p ((a, b), c) else 0)
        = ∑ a : G, ∑ b : G, A.p a * B.p b * C.p (z + (a + b)) := by
          refine 𝒞                rfl fun a _ => 𝒞                rfl fun b _ => hinner a b
      _ = ∑ a : G, ∑ s : G, A.p a * B.p (s + a) * C.p (z + s) := by
          refine 𝒞                rfl fun a _ => ?_
          refine 𝓎              (fun b _ => a + b) (fun _ _ => 𝒜               _) ?_ ?_ ?_
          · intro b₁ _ b₂ _ h
            have := congrArg (a + ·) h; simpa [add_add_cancel_left_z2] using this
          · intro s _
            exact ⟨a + s, 𝒜               _, add_add_cancel_left_z2 a s⟩
          · intro b _
            rw [add_comm a b, add_add_cancel_right_z2, add_comm b a]
      _ = ∑ s : G, ∑ a : G, A.p a * B.p (s + a) * C.p (z + s) := 𝒵              
  linarith

/-- Entropic Ruzsa triangle inequality: `d[A ; C] ≤ d[A ; B] + d[B ; C]`. -/
lemma ruzsaDist_triangle (A B C : Dist G) :
    ruzsaDist A C ≤ ruzsaDist A B + ruzsaDist B C := by
  set Ω3 := (A.prod B).prod C
  have hsub := Icond_nonneg Ω3 (fun p => p.1.1) (fun p => p.1.1 + p.1.2)
    (fun p => p.1.1 + p.2)
  unfold Icond at hsub
  have h1 : Hvar Ω3 (fun p => (p.1.1, p.1.1 + p.2)) = H A + H C := by
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1, q.1 + q.2)
        invFun := fun q => (q.1, q.1 + q.2)
        left_inv := fun ⟨a, c⟩ => by simp [add_add_cancel_left_z2]
        right_inv := fun ⟨a, c⟩ => by simp [add_add_cancel_left_z2] }
    have hcomp : (fun p : (G × G) × G => (p.1.1, p.1.1 + p.2)) =
        e ∘ (fun p => (p.1.1, p.2)) := rfl
    rw [hcomp, Hvar_comp_equiv]
    have hmap : Ω3.map (fun p : (G × G) × G => (p.1.1, p.2)) = A.prod C := by
      refine Dist.ext fun ⟨a, c⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    ]
      rw [𝒪                    a]
      · have hinner : ∀ b : G, (∑ c' : G, if (a, c') = (a, c) then Ω3.p ((a, b), c') else 0) =
            A.p a * B.p b * C.p c := by
          intro b
          rw [𝒪                    c]
          · simp [Ω3, Dist.prod_apply]
          · intro c' _ hc; simp [hc]
          · intro h; exact (h (𝒜               _)).elim
        simp_rw [hinner, ← 𝒰             , ← 𝒱             , B.sum_eq_one, mul_one, Dist.prod_apply]
      · intro a' _ ha; simp [ha]
      · intro h; exact (h (𝒜               _)).elim
    unfold Hvar; rw [hmap, H_prod]
  have h2 : Hvar Ω3 (fun p => (p.1.1 + p.1.2, p.1.1 + p.2)) ≤ H (A.conv B) + H (B.conv C) := by
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1, q.1 + q.2)
        invFun := fun q => (q.1, q.1 + q.2)
        left_inv := fun ⟨u, v⟩ => by simp [add_add_cancel_left_z2]
        right_inv := fun ⟨u, v⟩ => by simp [add_add_cancel_left_z2] }
    have hcomp : (fun p : (G × G) × G => (p.1.1 + p.1.2, p.1.1 + p.2)) =
        e ∘ (fun p => (p.1.1 + p.1.2, p.1.2 + p.2)) := by
      funext ⟨⟨a, b⟩, c⟩
      refine Prod.ext rfl ?_
      dsimp only [𝒳                  , e]
      symm
      calc a + b + (b + c) = a + c + (b + b) := by abel
           _ = a + c := by rw [add_self_zero, add_zero]
    rw [hcomp, Hvar_comp_equiv]
    have hle := Hvar_pair_le_add Ω3 (fun p => p.1.1 + p.1.2) (fun p => p.1.2 + p.2)
    have hAB : Hvar Ω3 (fun p => p.1.1 + p.1.2) = H (A.conv B) := by
      have : (fun p : (G × G) × G => p.1.1 + p.1.2) = (fun q : G × G => q.1 + q.2) ∘ Prod.fst := rfl
      rw [this, ← Hvar_map, Dist.map_fst_prod]; rfl
    have hBC : Hvar Ω3 (fun p => p.1.2 + p.2) = H (B.conv C) := by
      unfold Hvar; congr 1
      refine Dist.ext fun s => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    , Dist.conv_apply]
      have hinner : ∀ a b : G, (∑ c : G, if b + c = s then Ω3.p ((a, b), c) else 0) =
          A.p a * (B.p b * C.p (s + b)) := by
        intro a b
        rw [𝒪                    (s + b)]
        · have hb : b + (s + b) = s := by rw [add_comm s b, add_add_cancel_left_z2]
          simp [hb, Ω3, Dist.prod_apply, mul_assoc]
        · intro c _ hc
          have hne : b + c ≠ s := fun h => hc (by rw [← h, add_comm b c, add_add_cancel_right_z2])
          simp [hne]
        · intro h; exact (h (𝒜               _)).elim
      simp_rw [hinner, ← 𝒱             , ← 𝒰             , A.sum_eq_one, one_mul]
    linarith
  have h3 : Hvar Ω3 (fun p => (p.1.1, p.1.1 + p.1.2, p.1.1 + p.2)) = H A + H B + H C := by
    let e : (G × G) × G ≃ G × G × G :=
      { toFun := fun p => (p.1.1, p.1.1 + p.1.2, p.1.1 + p.2)
        invFun := fun q => ((q.1, q.1 + q.2.1), q.1 + q.2.2)
        left_inv := fun ⟨⟨a, b⟩, c⟩ => by simp [add_add_cancel_left_z2]
        right_inv := fun ⟨a, u, v⟩ => by simp [add_add_cancel_left_z2] }
    have := Hvar_comp_equiv Ω3 id e
    unfold Hvar at this
    rw [Dist.map_id] at this
    have hΩ3 : H Ω3 = H A + H B + H C := by simp [Ω3, H_prod]
    rw [hΩ3] at this
    exact this
  have h4 : Hvar Ω3 (fun p => p.1.1 + p.2) = H (A.conv C) := by
    unfold Hvar; congr 1
    refine Dist.ext fun s => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    ]
    simp_rw [𝒦                    , Dist.conv_apply]
    refine 𝒞                rfl fun a _ => ?_
    have hinner : ∀ b : G, (∑ c : G, if a + c = s then Ω3.p ((a, b), c) else 0) =
        B.p b * (A.p a * C.p (s + a)) := by
      intro b
      rw [𝒪                    (s + a)]
      · have ha : a + (s + a) = s := by rw [add_comm s a, add_add_cancel_left_z2]
        simp [ha, Ω3, Dist.prod_apply]; ring
      · intro c _ hc
        have hne : a + c ≠ s := fun h => hc (by rw [← h, add_comm a c, add_add_cancel_right_z2])
        simp [hne]
      · intro h; exact (h (𝒜               _)).elim
    simp_rw [hinner, ← 𝒰             , B.sum_eq_one, one_mul]
  unfold ruzsaDist
  linarith

lemma ruzsaDist_conv_left_le (A B : Dist G) :
    ruzsaDist A (A.conv B) ≤ (3 / 2) * ruzsaDist A B + (1 / 4) * (H A - H B) := by
  have h3 := H_conv_three_add_le A B A
  have hcomm : (A.conv B).conv A = A.conv (A.conv B) := Dist.conv_comm _ _
  have hba : B.conv A = A.conv B := Dist.conv_comm _ _
  rw [hcomm, hba] at h3
  unfold ruzsaDist
  linarith

lemma ruzsaDist_conv_right_le (A B : Dist G) :
    ruzsaDist B (A.conv B) ≤ (3 / 2) * ruzsaDist A B + (1 / 4) * (H B - H A) := by
  rw [Dist.conv_comm]
  simpa [ruzsaDist_comm] using ruzsaDist_conv_left_le B A

/-- One-sided conditional Ruzsa distance `d[μ ; Y | W]`. -/
noncomputable def ruzsaDistCondR [DecidableEq β] (μ : Dist G) (ν : Dist Ω)
    (Y : Ω → G) (W : Ω → β) : ℝ :=
  ∑ w : β, if hw : 0 < (ν.map W).p w then
    (ν.map W).p w * ruzsaDist μ ((ν.cond W w hw).map Y) else 0

lemma ruzsaDistCondR_eq [DecidableEq β] (μ : Dist G) (ν : Dist Ω) (Y : Ω → G) (W : Ω → β) :
    ruzsaDistCondR μ ν Y W =
      Hcond (μ.prod ν) (fun p => p.1 + Y p.2) (fun p => W p.2) -
        (1 / 2) * H μ - (1 / 2) * Hcond ν Y W := by
  have hW : ((μ.prod ν).map fun p : G × Ω => W p.2) = ν.map W := by
    refine Dist.ext fun w => ?_
    rw [Dist.map_apply, Dist.map_apply, 𝒬                , 𝒬                , 𝒦                    ]
    have hpull : ∀ x : G, (∑ ω : Ω, if W ω = w then (μ.prod ν).p (x, ω) else 0) =
        μ.p x * (∑ ω : Ω, if W ω = w then ν.p ω else 0) := by
      intro x
      rw [𝒱             ]
      refine 𝒞                rfl fun ω _ => by split_ifs <;> simp [Dist.prod_apply]
    simp_rw [hpull, ← 𝒰             , μ.sum_eq_one, one_mul]
  have hcond_conv : ∀ (w : β) (hw : 0 < (ν.map W).p w)
      (hw' : 0 < ((μ.prod ν).map fun p : G × Ω => W p.2).p w),
      ((μ.prod ν).cond (fun p => W p.2) w hw').map (fun p => p.1 + Y p.2) =
        μ.conv ((ν.cond W w hw).map Y) := by
    intro w hw hw'
    refine Dist.ext fun z => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    , Dist.conv_apply]
    refine 𝒞                rfl fun x _ => ?_
    simp only [Dist.cond, Dist.prod_apply, Dist.map_apply, 𝒬                , hW]
    rw [𝒱             ]
    refine 𝒞                rfl fun ω _ => ?_
    by_cases hYw : Y ω = z + x
    · have hx : x + Y ω = z := by rw [hYw, add_comm z x, add_add_cancel_left_z2]
      by_cases hWω : W ω = w
      · rw [if_pos hx, if_pos hWω, if_pos hYw, if_pos hWω]; ring
      · rw [if_pos hx, if_neg hWω, if_pos hYw, if_neg hWω]; ring
    · have hx : x + Y ω ≠ z := fun h => hYw (by rw [← h, add_comm x (Y ω), add_add_cancel_right_z2])
      rw [if_neg hx, if_neg hYw]; ring
  rw [Hcond_eq_sum, Hcond_eq_sum]
  unfold ruzsaDistCondR ruzsaDist
  have hμsum : (1 / 2) * H μ = ∑ w : β, if 0 < (ν.map W).p w then
      (ν.map W).p w * ((1 / 2) * H μ) else 0 := by
    have h1 : (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) = 1 := by
      rw [← (ν.map W).sum_eq_one]
      refine 𝒞                rfl fun w _ => ?_
      split_ifs with hw
      · rfl
      · exact (le_antisymm (not_lt.mp hw) ((ν.map W).nonneg w)).symm
    calc
      (1 / 2) * H μ = 1 * ((1 / 2) * H μ) := (one_mul _).symm
      _ = (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) * ((1 / 2) * H μ) := by rw [h1]
      _ = _ := by
        rw [𝒰             ]
        refine 𝒞                rfl fun w _ => by split_ifs <;> ring
  have h1 : (∑ w : β, if hw' : 0 < ((μ.prod ν).map fun p => W p.2).p w then
      ((μ.prod ν).map fun p => W p.2).p w *
        Hvar ((μ.prod ν).cond (fun p => W p.2) w hw') (fun p => p.1 + Y p.2) else 0) =
      ∑ w : β, if hw : 0 < (ν.map W).p w then
      (ν.map W).p w * H (μ.conv ((ν.cond W w hw).map Y)) else 0 := by
    refine 𝒞                rfl fun w _ => ?_
    by_cases hw : 0 < (ν.map W).p w
    · have hw' : 0 < ((μ.prod ν).map fun p => W p.2).p w := by rw [hW]; exact hw
      rw [dif_pos hw', dif_pos hw, hW]
      unfold Hvar
      rw [hcond_conv w hw hw']
    · have hw' : ¬ 0 < ((μ.prod ν).map fun p => W p.2).p w := by rw [hW]; exact hw
      rw [dif_neg hw', dif_neg hw]
  rw [h1]
  conv_rhs => rw [hμsum]
  rw [𝒱             , ← 𝒲                     , ← 𝒲                     ]
  refine 𝒞                rfl fun w _ => ?_
  by_cases hw : 0 < (ν.map W).p w
  · simp only [dif_pos hw, if_pos hw]
    unfold Hvar; ring
  · simp only [dif_neg hw, if_neg hw]; ring

lemma ruzsaDistCondR_le [DecidableEq β] (μ : Dist G) (ν : Dist Ω) (Y : Ω → G) (W : Ω → β) :
    ruzsaDistCondR μ ν Y W ≤
      ruzsaDist μ (ν.map Y) + (1 / 2) * (Hvar ν Y - Hcond ν Y W) := by
  rw [ruzsaDistCondR_eq]
  have hle : Hcond (μ.prod ν) (fun p => p.1 + Y p.2) (fun p => W p.2) ≤
      H (μ.conv (ν.map Y)) := by
    have h1 := Iinfo_nonneg (μ.prod ν) (fun p => p.1 + Y p.2) (fun p => W p.2)
    unfold Iinfo at h1
    unfold Hcond
    have hmap : Hvar (μ.prod ν) (fun p => p.1 + Y p.2) = H (μ.conv (ν.map Y)) := by
      unfold Hvar Dist.conv
      congr 1
      refine Dist.ext fun z => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      have hconv := Dist.conv_apply μ (ν.map Y) z
      rw [Dist.conv] at hconv
      rw [hconv]
      refine 𝒞                rfl fun x _ => ?_
      simp only [Dist.prod_apply, Dist.map_apply, 𝒬                , 𝒱             ]
      refine 𝒞                rfl fun ω _ => ?_
      by_cases h : Y ω = z + x
      · have h' : x + Y ω = z := by rw [h, add_comm z x, add_add_cancel_left_z2]
        rw [if_pos h', if_pos h]
      · have h' : x + Y ω ≠ z := fun heq => h (by rw [← heq, add_comm x (Y ω), add_add_cancel_right_z2])
        rw [if_neg h', if_neg h, mul_zero]
    linarith
  unfold ruzsaDist Hvar
  linarith

/-- Two-sided independent conditional Ruzsa distance `d[X | Z ; Y | W]`. -/
noncomputable def ruzsaDistCondIndep [DecidableEq α] [DecidableEq β]
    (μ : Dist Ω₁) (X : Ω₁ → G) (Z : Ω₁ → α)
    (ν : Dist Ω₂) (Y : Ω₂ → G) (W : Ω₂ → β) : ℝ :=
  ∑ z : α, ∑ w : β,
    if hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then
      (μ.map Z).p z * (ν.map W).p w *
        ruzsaDist ((μ.cond Z z hzw.1).map X) ((ν.cond W w hzw.2).map Y)
    else 0

lemma ruzsaDistCondIndep_eq [DecidableEq α] [DecidableEq β]
    (μ : Dist Ω₁) (X : Ω₁ → G) (Z : Ω₁ → α)
    (ν : Dist Ω₂) (Y : Ω₂ → G) (W : Ω₂ → β) :
    ruzsaDistCondIndep μ X Z ν Y W =
      Hcond (μ.prod ν) (fun p => X p.1 + Y p.2) (fun p => (Z p.1, W p.2)) -
        (1 / 2) * Hcond μ X Z - (1 / 2) * Hcond ν Y W := by
  have hZW : ((μ.prod ν).map fun p : Ω₁ × Ω₂ => (Z p.1, W p.2)) = (μ.map Z).prod (ν.map W) := by
    refine Dist.ext fun ⟨z, w⟩ => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    , Dist.prod_apply,
      Dist.map_apply, Dist.map_apply, 𝒬                , 𝒬                , 𝒰             ]
    refine 𝒞                rfl fun ω₁ _ => ?_
    rw [𝒱             ]
    refine 𝒞                rfl fun ω₂ _ => ?_
    by_cases h1 : Z ω₁ = z <;> by_cases h2 : W ω₂ = w <;> simp [h1, h2, Dist.prod_apply]
  have hcond_conv : ∀ (z : α) (w : β) (hz : 0 < (μ.map Z).p z) (hw : 0 < (ν.map W).p w)
      (hzw : 0 < ((μ.prod ν).map fun p : Ω₁ × Ω₂ => (Z p.1, W p.2)).p (z, w)),
      ((μ.prod ν).cond (fun p => (Z p.1, W p.2)) (z, w) hzw).map (fun p => X p.1 + Y p.2) =
        ((μ.cond Z z hz).map X).conv ((ν.cond W w hw).map Y) := by
    intro z w hz hw hzw
    refine Dist.ext fun g => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    , Dist.conv_apply]
    have hsum_x : (∑ x : G, ((μ.cond Z z hz).map X).p x * ((ν.cond W w hw).map Y).p (g + x)) =
        ∑ ω₁ : Ω₁, ∑ ω₂ : Ω₂,
          if (Z ω₁, W ω₂) = (z, w) then
            if X ω₁ + Y ω₂ = g then (μ.p ω₁ / (μ.map Z).p z) * (ν.p ω₂ / (ν.map W).p w) else 0
          else 0 := by
      have hX : ∀ x : G, ((μ.cond Z z hz).map X).p x =
          ∑ ω₁ : Ω₁, if X ω₁ = x then if Z ω₁ = z then μ.p ω₁ / (μ.map Z).p z else 0 else 0 := by
        intro x; rw [Dist.map_apply, 𝒬                ]; rfl
      have hY : ∀ y : G, ((ν.cond W w hw).map Y).p y =
          ∑ ω₂ : Ω₂, if Y ω₂ = y then if W ω₂ = w then ν.p ω₂ / (ν.map W).p w else 0 else 0 := by
        intro y; rw [Dist.map_apply, 𝒬                ]; rfl
      simp_rw [hX, hY, 𝒰             , 𝒱             ]
      rw [𝒵              ]
      refine 𝒞                rfl fun ω₁ _ => ?_
      rw [𝒵              ]
      refine 𝒞                rfl fun ω₂ _ => ?_
      rw [𝒪                    (X ω₁)]
      · by_cases hZ : Z ω₁ = z
        · by_cases hW : W ω₂ = w
          · by_cases hXY : X ω₁ + Y ω₂ = g
            · have hY' : Y ω₂ = g + X ω₁ := by rw [← hXY, add_comm (X ω₁) (Y ω₂), add_add_cancel_right_z2]
              rw [if_pos rfl, if_pos hZ, if_pos hY', if_pos hW, if_pos (Prod.ext hZ hW), if_pos hXY]
            · have hY' : Y ω₂ ≠ g + X ω₁ := fun h => hXY (by rw [h, add_comm g (X ω₁), add_add_cancel_left_z2])
              rw [if_pos rfl, if_pos hZ, if_neg hY', mul_zero, if_pos (Prod.ext hZ hW), if_neg hXY]
          · simp [hZ, hW]
        · simp [hZ]
      · intro x _ hne; simp [hne.symm]
      · intro h; exact (h (𝒜               _)).elim
    rw [hsum_x]
    refine 𝒞                rfl fun ω₁ _ => 𝒞                rfl fun ω₂ _ => ?_
    simp only [Dist.cond, Dist.prod_apply, hZW]
    by_cases h1 : X ω₁ + Y ω₂ = g <;> by_cases h2 : (Z ω₁, W ω₂) = (z, w)
    · rw [if_pos h1, if_pos h2, if_pos h2, if_pos h1]; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Hcond_eq_sum, Hcond_eq_sum, Hcond_eq_sum]
  rw [𝒦                    ]
  have hsumZ : (∑ z : α, if hz : 0 < (μ.map Z).p z then (μ.map Z).p z * Hvar (μ.cond Z z hz) X else 0) =
      ∑ z : α, ∑ w : β, if hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then
        (μ.map Z).p z * (ν.map W).p w * Hvar (μ.cond Z z hzw.1) X else 0 := by
    refine 𝒞                rfl fun z _ => ?_
    by_cases hz : 0 < (μ.map Z).p z
    · rw [dif_pos hz]
      have h1 : (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) = 1 := by
        rw [← (ν.map W).sum_eq_one]
        refine 𝒞                rfl fun w _ => ?_
        split_ifs with hw
        · rfl
        · exact (le_antisymm (not_lt.mp hw) ((ν.map W).nonneg w)).symm
      calc
        (μ.map Z).p z * Hvar (μ.cond Z z hz) X =
            (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) *
              ((μ.map Z).p z * Hvar (μ.cond Z z hz) X) := by rw [h1, one_mul]
        _ = _ := by
          rw [𝒰             ]
          refine 𝒞                rfl fun w _ => ?_
          by_cases hw : 0 < (ν.map W).p w
          · rw [if_pos hw, dif_pos ⟨hz, hw⟩]; ring
          · rw [if_neg hw, dif_neg (fun h => hw h.2)]; ring
    · rw [dif_neg hz]
      symm
      refine 𝒷                  fun w _ => by rw [dif_neg (fun h => hz h.1)]
  have hsumW : (∑ w : β, if hw : 0 < (ν.map W).p w then (ν.map W).p w * Hvar (ν.cond W w hw) Y else 0) =
      ∑ z : α, ∑ w : β, if hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then
        (μ.map Z).p z * (ν.map W).p w * Hvar (ν.cond W w hzw.2) Y else 0 := by
    rw [𝒵              ]
    refine 𝒞                rfl fun w _ => ?_
    by_cases hw : 0 < (ν.map W).p w
    · rw [dif_pos hw]
      have h1 : (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) = 1 := by
        rw [← (μ.map Z).sum_eq_one]
        refine 𝒞                rfl fun z _ => ?_
        split_ifs with hz
        · rfl
        · exact (le_antisymm (not_lt.mp hz) ((μ.map Z).nonneg z)).symm
      calc
        (ν.map W).p w * Hvar (ν.cond W w hw) Y =
            (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) *
              ((ν.map W).p w * Hvar (ν.cond W w hw) Y) := by rw [h1, one_mul]
        _ = _ := by
          rw [𝒰             ]
          refine 𝒞                rfl fun z _ => ?_
          by_cases hz : 0 < (μ.map Z).p z
          · rw [if_pos hz, dif_pos ⟨hz, hw⟩]; ring
          · rw [if_neg hz, dif_neg (fun h => hz h.1)]; ring
    · rw [dif_neg hw]
      symm
      refine 𝒷                  fun z _ => by rw [dif_neg (fun h => hw h.2)]
  rw [hsumZ, hsumW, 𝒱             , 𝒱             ]
  simp_rw [𝒱             ]
  rw [← 𝒲                     , ← 𝒲                     ]
  unfold ruzsaDistCondIndep ruzsaDist
  refine 𝒞                rfl fun z _ => ?_
  rw [← 𝒲                     , ← 𝒲                     ]
  refine 𝒞                rfl fun w _ => ?_
  by_cases hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w
  · have hpos : 0 < ((μ.prod ν).map fun p : Ω₁ × Ω₂ => (Z p.1, W p.2)).p (z, w) := by
      rw [hZW, Dist.prod_apply]; exact mul_pos hzw.1 hzw.2
    rw [dif_pos hpos]
    simp only [dif_pos hzw, hZW, Dist.prod_apply]
    unfold Hvar
    rw [hcond_conv z w hzw.1 hzw.2 hpos]
    ring
  · have hnpos : ¬ 0 < ((μ.prod ν).map fun p : Ω₁ × Ω₂ => (Z p.1, W p.2)).p (z, w) := by
      rw [hZW, Dist.prod_apply]
      intro hp
      have h1 : 0 < (μ.map Z).p z := by
        by_contra h
        have h0 : (μ.map Z).p z = 0 := le_antisymm (not_lt.mp h) ((μ.map Z).nonneg z)
        rw [h0, zero_mul] at hp; exact lt_irrefl _ hp
      have h2 : 0 < (ν.map W).p w := by
        by_contra h
        have h0 : (ν.map W).p w = 0 := le_antisymm (not_lt.mp h) ((ν.map W).nonneg w)
        rw [h0, mul_zero] at hp; exact lt_irrefl _ hp
      exact hzw ⟨h1, h2⟩
    rw [dif_neg hnpos]
    simp only [dif_neg hzw]; ring

/-- Coupled-on-same-`Z` conditional Ruzsa distance `d[X | Z ; Y | Z]`. -/
noncomputable def ruzsaDistCondSame [DecidableEq α] (μ : Dist Ω) (X Y : Ω → G) (Z : Ω → α) : ℝ :=
  ∑ z : α, if hz : 0 < (μ.map Z).p z then
    (μ.map Z).p z * ruzsaDist ((μ.cond Z z hz).map X) ((μ.cond Z z hz).map Y) else 0

/-- Fibring identity (GGMT): for any additive map `π : E →+ F`,
`d[π(A); π(B)] + d[A | π(A); B | π(B)] + I(A + B ; (π(A), π(B)) | π(A + B)) = d[A ; B]`. -/
lemma fibring_eq {E F : Type*}
    [Fintype E] [DecidableEq E] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F]
    (π : E →+ F) (A B : Dist E) :
    ruzsaDist (A.map π) (B.map π) + ruzsaDistCondIndep A id π B id π +
      Icond (A.prod B) (fun p => p.1 + p.2) (fun p => (π p.1, π p.2))
        (fun p => π (p.1 + p.2)) = ruzsaDist A B := by
  rw [ruzsaDistCondIndep_eq]
  have hH_A : Hcond A id π = H A - Hvar A π := by
    unfold Hcond
    have h := Hvar_pair_of_func A id π
    change Hvar A (fun ω => (id ω, π ω)) = Hvar A id at h
    rw [h]; unfold Hvar; rw [Dist.map_id]
  have hH_B : Hcond B id π = H B - Hvar B π := by
    unfold Hcond
    have h := Hvar_pair_of_func B id π
    change Hvar B (fun ω => (id ω, π ω)) = Hvar B id at h
    rw [h]; unfold Hvar; rw [Dist.map_id]
  have h1 : Hvar (A.prod B) (fun p => (p.1 + p.2, π (p.1 + p.2))) = H (A.conv B) := by
    rw [Hvar_pair_of_func (A.prod B) (fun p => p.1 + p.2) π]
    rfl
  have h2 : Hvar (A.prod B) (fun p => ((π p.1, π p.2), π (p.1 + p.2))) =
      Hvar (A.prod B) (fun p => (π p.1, π p.2)) := by
    have hfun : (fun p : E × E => ((π p.1, π p.2), π (p.1 + p.2))) =
        (fun p => ((π p.1, π p.2), (fun q : F × F => q.1 + q.2) (π p.1, π p.2))) := by
      funext p; simp [map_add]
    rw [hfun]
    exact Hvar_pair_of_func (A.prod B) (fun p => (π p.1, π p.2)) (fun q => q.1 + q.2)
  have h3 : Hvar (A.prod B) (fun p => (p.1 + p.2, (π p.1, π p.2), π (p.1 + p.2))) =
      Hvar (A.prod B) (fun p => (p.1 + p.2, (π p.1, π p.2))) := by
    have hfun : (fun p : E × E => (p.1 + p.2, (π p.1, π p.2), π (p.1 + p.2))) =
        (Equiv.prodAssoc E (F × F) F) ∘
          (fun p => ((p.1 + p.2, (π p.1, π p.2)),
            (fun q : E × (F × F) => π q.1) (p.1 + p.2, (π p.1, π p.2)))) := rfl
    rw [hfun, Hvar_comp_equiv]
    exact Hvar_pair_of_func (A.prod B) (fun p => (p.1 + p.2, (π p.1, π p.2))) (fun q => π q.1)
  have h4 : Hvar (A.prod B) (fun p => π (p.1 + p.2)) = H ((A.map π).conv (B.map π)) := by
    unfold Hvar Dist.conv
    congr 1
    refine Dist.ext fun y => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    ]
    have hconv := Dist.conv_apply (A.map π) (B.map π) y
    rw [Dist.conv] at hconv
    rw [hconv]
    simp only [Dist.prod_apply, Dist.map_apply, 𝒬                , 𝒰             , 𝒱             ]
    symm
    have hcomm : (∑ x : F, ∑ b : E, ∑ a : E,
        (if π a = x then A.p a else 0) * if π b = y + x then B.p b else 0) =
        ∑ a : E, ∑ b : E, ∑ x : F,
        (if π a = x then A.p a else 0) * if π b = y + x then B.p b else 0 := by
      calc
        _ = ∑ b : E, ∑ x : F, ∑ a : E,
            (if π a = x then A.p a else 0) * if π b = y + x then B.p b else 0 := 𝒵              
        _ = ∑ b : E, ∑ a : E, ∑ x : F,
            (if π a = x then A.p a else 0) * if π b = y + x then B.p b else 0 :=
          𝒞                rfl fun _ _ => 𝒵              
        _ = _ := 𝒵              
    rw [hcomm]
    refine 𝒞                rfl fun a _ => 𝒞                rfl fun b _ => ?_
    rw [𝒪                    (π a)]
    · by_cases h : π (a + b) = y
      · have hb : π b = y + π a := by
          rw [← h, map_add, add_comm (π a) (π b), add_add_cancel_right_z2]
        rw [if_pos rfl, if_pos hb, if_pos h]
      · have hb : π b ≠ y + π a := fun heq => h (by
          rw [map_add, heq, add_comm y (π a), add_add_cancel_left_z2])
        rw [if_pos rfl, if_neg hb, mul_zero, if_neg h]
    · intro x _ hne
      rw [if_neg hne.symm, zero_mul]
    · intro h; exact (h (𝒜               _)).elim
  have h0 : Hvar (A.prod B) (fun ω => (id ω.1 + id ω.2, π ω.1, π ω.2)) =
      Hvar (A.prod B) (fun p => (p.1 + p.2, π p.1, π p.2)) := rfl
  unfold ruzsaDist Icond Hcond at *
  rw [hH_A, hH_B, h0, h1, h2, h3, h4]
  unfold Hvar
  ring

/-- Entropic Balog–Szemerédi–Gowers (Tao / GGMT Lemma 2.3):
`d[A | A + B ; B | A + B] ≤ 3 I(A ; B) + 2 H(A + B) - H(A) - H(B)`. -/
lemma entropic_bsg (μ : Dist Ω) (A B : Ω → G) :
    ruzsaDistCondSame μ A B (fun ω => A ω + B ω) ≤
      3 * Iinfo μ A B + 2 * Hvar μ (fun ω => A ω + B ω) - Hvar μ A - Hvar μ B := by
  let pABZ : Dist ((G × G) × G) := μ.map fun ω => ((A ω, B ω), A ω + B ω)
  let ν : Dist ((G × G) × (G × G) × G) := Dist.condIndep pABZ pABZ rfl
  have hmarZ : pABZ.map Prod.snd = μ.map (fun ω => A ω + B ω) := by
    rw [Dist.map_comp]; rfl
  -- Marginals of ν:
  have hν_1 : ν.map (fun x => (x.1, x.2.2)) = pABZ := Dist.condIndep_map_ac pABZ pABZ rfl
  have hν_2 : ν.map (fun x => (x.2.1, x.2.2)) = pABZ := Dist.condIndep_map_bc pABZ pABZ rfl
  -- Support invariant: on support of ν, a1 + b1 = z = a2 + b2, hence a1 + b2 = a2 + b1!
  have hsupp : ∀ x : (G × G) × (G × G) × G, ν.p x ≠ 0 →
      x.1.1 + x.1.2 = x.2.2 ∧ x.2.1.1 + x.2.1.2 = x.2.2 := by
    intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, z⟩ hx
    dsimp only [ν, Dist.condIndep] at hx
    split_ifs at hx with hz
    · exact (hx rfl).elim
    · have h1 : pABZ.p ((a₁, b₁), z) ≠ 0 := by
        intro h0; apply hx; simp [h0]
      have h2 : pABZ.p ((a₂, b₂), z) ≠ 0 := by
        intro h0; apply hx; simp [h0]
      have hmem : ∀ a b, pABZ.p ((a, b), z) ≠ 0 → a + b = z := by
        intro a b hp
        dsimp only [pABZ] at hp
        rw [Dist.map_apply] at hp
        obtain ⟨ω, hω, _⟩ := 𝓉                                    hp
        simp only [𝒢                , 𝒜              , true_and, Prod.mk.injEq] at hω
        rw [← hω.1.1, ← hω.1.2, hω.2]
      exact ⟨hmem a₁ b₁ h1, hmem a₂ b₂ h2⟩
  -- Compute H(ν) = 2 H(A, B) - H(A + B)
  have hH_pABZ : H pABZ = Hvar μ (fun ω => (A ω, B ω)) := by
    unfold Hvar
    have h := Hvar_pair_of_func μ (fun ω => (A ω, B ω)) (fun q : G × G => q.1 + q.2)
    simpa [pABZ, Hvar] using h
  have hH_ν : H ν = 2 * Hvar μ (fun ω => (A ω, B ω)) - Hvar μ (fun ω => A ω + B ω) := by
    rw [H_condIndep pABZ pABZ rfl, hH_pABZ, hmarZ]
    unfold Hvar; ring
  -- Submodularity on (a1, b2) and (a2, b1) given a1 + b2:
  have hsub := Icond_nonneg ν (fun x => (x.1.1, x.2.1.2)) (fun x => (x.2.1.1, x.1.2))
    (fun x => x.1.1 + x.2.1.2)
  unfold Icond at hsub
  have hsub1 : Hvar ν (fun x => ((x.1.1, x.2.1.2), x.1.1 + x.2.1.2)) =
      Hvar ν (fun x => (x.1.1, x.2.1.2)) :=
    Hvar_pair_of_func ν (fun x => (x.1.1, x.2.1.2)) (fun q => q.1 + q.2)
  have hsub2 : Hvar ν (fun x => ((x.2.1.1, x.1.2), x.1.1 + x.2.1.2)) =
      Hvar ν (fun x => (x.2.1.1, x.1.2)) := by
    have hfun : ∀ x, ν.p x ≠ 0 → x.1.1 + x.2.1.2 = x.2.1.1 + x.1.2 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hsupp x hx
      have heq : x.1.1 + x.1.2 = x.2.1.1 + x.2.1.2 := h1.trans h2.symm
      calc
        x.1.1 + x.2.1.2 = (x.1.1 + x.1.2) + (x.1.2 + x.2.1.2) := by
          calc x.1.1 + x.2.1.2 = x.1.1 + x.2.1.2 + (x.1.2 + x.1.2) := by rw [add_self_zero, add_zero]
               _ = _ := by abel
        _ = (x.2.1.1 + x.2.1.2) + (x.1.2 + x.2.1.2) := by rw [heq]
        _ = x.2.1.1 + x.1.2 := by
          calc (x.2.1.1 + x.2.1.2) + (x.1.2 + x.2.1.2) =
                x.2.1.1 + x.1.2 + (x.2.1.2 + x.2.1.2) := by abel
               _ = x.2.1.1 + x.1.2 := by rw [add_self_zero, add_zero]
    have hmap : ν.map (fun x => ((x.2.1.1, x.1.2), x.1.1 + x.2.1.2)) =
        ν.map (fun x => ((x.2.1.1, x.1.2), x.2.1.1 + x.1.2)) := by
      refine Dist.ext fun q => ?_
      rw [Dist.map_apply, Dist.map_apply, 𝒬                , 𝒬                ]
      refine 𝒞                rfl fun x _ => ?_
      by_cases hx : ν.p x = 0
      · simp [hx]
      · rw [hfun x hx]
    unfold Hvar
    rw [hmap]
    exact Hvar_pair_of_func ν (fun x => (x.2.1.1, x.1.2)) (fun q => q.1 + q.2)
  have hsub3 : Hvar ν (fun x => ((x.1.1, x.2.1.2), (x.2.1.1, x.1.2), x.1.1 + x.2.1.2)) = H ν := by
    have := Hvar_comp_inj ν id (fun x : (G × G) × (G × G) × G =>
      ((x.1.1, x.2.1.2), (x.2.1.1, x.1.2), x.1.1 + x.2.1.2)) ?_
    · simpa [Hvar, Dist.map_id] using this
    · intro x₁ x₂ hx₁ hx₂ heq
      rw [Dist.map_id] at hx₁ hx₂
      obtain ⟨h1a, _⟩ := hsupp x₁ hx₁
      obtain ⟨h2a, _⟩ := hsupp x₂ hx₂
      simp only [Prod.mk.injEq] at heq
      rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩, z₁⟩
      rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩, z₂⟩
      simp only at heq h1a h2a
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, _⟩
      have hz : z₁ = z₂ := h1a.symm.trans h2a
      subst hz; rfl
  -- Bound H(a1, b2) ≤ H(A) + H(B) and H(a2, b1) ≤ H(A) + H(B):
  have hA1 : Hvar ν (fun x => x.1.1) = Hvar μ A := by
    have : (fun x : (G × G) × (G × G) × G => x.1.1) =
        (fun p : (G × G) × G => p.1.1) ∘ (fun x => (x.1, x.2.2)) := rfl
    rw [this, ← Hvar_map, hν_1]
    unfold Hvar; rw [Dist.map_comp]; rfl
  have hB1 : Hvar ν (fun x => x.1.2) = Hvar μ B := by
    have : (fun x : (G × G) × (G × G) × G => x.1.2) =
        (fun p : (G × G) × G => p.1.2) ∘ (fun x => (x.1, x.2.2)) := rfl
    rw [this, ← Hvar_map, hν_1]
    unfold Hvar; rw [Dist.map_comp]; rfl
  have hA2 : Hvar ν (fun x => x.2.1.1) = Hvar μ A := by
    have : (fun x : (G × G) × (G × G) × G => x.2.1.1) =
        (fun p : (G × G) × G => p.1.1) ∘ (fun x => (x.2.1, x.2.2)) := rfl
    rw [this, ← Hvar_map, hν_2]
    unfold Hvar; rw [Dist.map_comp]; rfl
  have hB2 : Hvar ν (fun x => x.2.1.2) = Hvar μ B := by
    have : (fun x : (G × G) × (G × G) × G => x.2.1.2) =
        (fun p : (G × G) × G => p.1.2) ∘ (fun x => (x.2.1, x.2.2)) := rfl
    rw [this, ← Hvar_map, hν_2]
    unfold Hvar; rw [Dist.map_comp]; rfl
  have hp1 : Hvar ν (fun x => (x.1.1, x.2.1.2)) ≤ Hvar μ A + Hvar μ B := by
    have := Hvar_pair_le_add ν (fun x => x.1.1) (fun x => x.2.1.2)
    linarith
  have hp2 : Hvar ν (fun x => (x.2.1.1, x.1.2)) ≤ Hvar μ A + Hvar μ B := by
    have := Hvar_pair_le_add ν (fun x => x.2.1.1) (fun x => x.1.2)
    linarith
  have hsum_bound : Hvar ν (fun x => x.1.1 + x.2.1.2) ≤
      2 * Iinfo μ A B + Hvar μ (fun ω => A ω + B ω) := by
    unfold Iinfo; linarith
  -- Connect ruzsaDistCondSame to Hcond ν (x.1.1 + x.2.1.2) (x.2.2):
  have hν_Z : ν.map (fun x => x.2.2) = μ.map (fun ω => A ω + B ω) := by
    have : (fun x : (G × G) × (G × G) × G => x.2.2) =
        Prod.snd ∘ (fun x => (x.1, x.2.2)) := rfl
    rw [this, ← Dist.map_comp, hν_1, hmarZ]
  have hcond_eq : ∀ (z : G) (hz : 0 < (μ.map fun ω => A ω + B ω).p z)
      (hz' : 0 < (ν.map fun x => x.2.2).p z),
      (ν.cond (fun x => x.2.2) z hz').map (fun x => x.1.1 + x.2.1.2) =
        ((μ.cond (fun ω => A ω + B ω) z hz).map A).conv
          ((μ.cond (fun ω => A ω + B ω) z hz).map B) := by
    intro z hz hz'
    refine Dist.ext fun g => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    ]
    simp_rw [𝒦                    ]
    rw [Dist.conv_apply]
    have hZeq : (pABZ.map Prod.snd).p z = (μ.map fun ω => A ω + B ω).p z := by rw [hmarZ]
    have hpA : ∀ a : G, ((μ.cond (fun ω => A ω + B ω) z hz).map A).p a =
        (∑ b : G, pABZ.p ((a, b), z)) / (μ.map fun ω => A ω + B ω).p z := by
      intro a
      rw [Dist.map_apply, 𝒬                , 𝒹             ]
      have h1 : ∀ b : G, pABZ.p ((a, b), z) =
          ∑ ω : Ω, if ((A ω, B ω), A ω + B ω) = ((a, b), z) then μ.p ω else 0 := by
        intro b; rw [Dist.map_apply, 𝒬                ]
      simp_rw [h1, 𝒹             ]
      rw [𝒵              ]
      refine 𝒞                rfl fun ω _ => ?_
      rw [𝒪                    (B ω)]
      · dsimp only [Dist.cond]
        by_cases ha : A ω = a <;> by_cases hz' : A ω + B ω = z
        · rw [if_pos ha, if_pos hz', if_pos (by simp [← ha, hz'])]
        · rw [if_pos ha, if_neg hz', if_neg (fun h => hz' (Prod.mk.inj h).2), zero_div]
        · rw [if_neg ha, if_neg (fun h => ha (Prod.mk.inj (Prod.mk.inj h).1).1), zero_div]
        · rw [if_neg ha, if_neg (fun h => ha (Prod.mk.inj (Prod.mk.inj h).1).1), zero_div]
      · intro b _ hne
        rw [if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).1).2.symm), zero_div]
      · intro h; exact (h (𝒜               _)).elim
    have hpB : ∀ b : G, ((μ.cond (fun ω => A ω + B ω) z hz).map B).p b =
        (∑ a : G, pABZ.p ((a, b), z)) / (μ.map fun ω => A ω + B ω).p z := by
      intro b
      rw [Dist.map_apply, 𝒬                , 𝒹             ]
      have h1 : ∀ a : G, pABZ.p ((a, b), z) =
          ∑ ω : Ω, if ((A ω, B ω), A ω + B ω) = ((a, b), z) then μ.p ω else 0 := by
        intro a; rw [Dist.map_apply, 𝒬                ]
      simp_rw [h1, 𝒹             ]
      rw [𝒵              ]
      refine 𝒞                rfl fun ω _ => ?_
      rw [𝒪                    (A ω)]
      · dsimp only [Dist.cond]
        by_cases hb : B ω = b <;> by_cases hz' : A ω + B ω = z
        · rw [if_pos hb, if_pos hz', if_pos (by simp [← hb, hz'])]
        · rw [if_pos hb, if_neg hz', if_neg (fun h => hz' (Prod.mk.inj h).2), zero_div]
        · rw [if_neg hb, if_neg (fun h => hb (Prod.mk.inj (Prod.mk.inj h).1).2), zero_div]
        · rw [if_neg hb, if_neg (fun h => hb (Prod.mk.inj (Prod.mk.inj h).1).2), zero_div]
      · intro a _ hne
        rw [if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).1).1.symm), zero_div]
      · intro h; exact (h (𝒜               _)).elim
    simp_rw [hpA, hpB]
    -- Simplify LHS sum over z' = z:
    have hred : ∀ q₁ q₂ : G × G,
        (∑ z' : G, if q₁.1 + q₂.2 = g then (ν.cond (fun x => x.2.2) z hz').p (q₁, q₂, z') else 0) =
        if q₁.1 + q₂.2 = g then
          pABZ.p (q₁, z) * pABZ.p (q₂, z) / ((μ.map fun ω => A ω + B ω).p z) ^ 2
        else 0 := by
      intro q₁ q₂
      rw [𝒪                    z]
      · by_cases h : q₁.1 + q₂.2 = g
        · rw [if_pos h, if_pos h]
          dsimp only [Dist.cond]
          rw [if_pos rfl, hν_Z]
          dsimp only [ν, Dist.condIndep]
          rw [hZeq, if_neg hz.ne']
          ring
        · rw [if_neg h, if_neg h]
      · intro z' _ hne
        by_cases h : q₁.1 + q₂.2 = g
        · rw [if_pos h]; dsimp only [Dist.cond]; rw [if_neg hne]
        · rw [if_neg h]
      · intro h; exact (h (𝒜               _)).elim
    have hred_all : (∑ a₁ : G, ∑ b₁ : G, ∑ a₂ : G, ∑ b₂ : G, ∑ z' : G,
        if a₁ + b₂ = g then (ν.cond (fun x => x.2.2) z hz').p ((a₁, b₁), (a₂, b₂), z') else 0) =
        ∑ a₁ : G, ∑ b₁ : G, ∑ a₂ : G, ∑ b₂ : G, if a₁ + b₂ = g then
          pABZ.p ((a₁, b₁), z) * pABZ.p ((a₂, b₂), z) / ((μ.map fun ω => A ω + B ω).p z) ^ 2 else 0 :=
      𝒞                rfl fun a₁ _ => 𝒞                rfl fun b₁ _ =>
        𝒞                rfl fun a₂ _ => 𝒞                rfl fun b₂ _ => hred (a₁, b₁) (a₂, b₂)
    rw [hred_all]
    refine 𝒞                rfl fun a₁ _ => ?_
    have hsum_b1 : (∑ b₁ : G, ∑ a₂ : G, ∑ b₂ : G,
        if a₁ + b₂ = g then pABZ.p ((a₁, b₁), z) * pABZ.p ((a₂, b₂), z) /
          ((μ.map fun ω => A ω + B ω).p z) ^ 2 else 0) =
        (∑ b₁ : G, pABZ.p ((a₁, b₁), z)) / (μ.map fun ω => A ω + B ω).p z *
        ((∑ a₂ : G, pABZ.p ((a₂, g + a₁), z)) / (μ.map fun ω => A ω + B ω).p z) := by
      have hinner : ∀ b₁ a₂ : G, (∑ b₂ : G,
          if a₁ + b₂ = g then pABZ.p ((a₁, b₁), z) * pABZ.p ((a₂, b₂), z) /
            ((μ.map fun ω => A ω + B ω).p z) ^ 2 else 0) =
          pABZ.p ((a₁, b₁), z) * pABZ.p ((a₂, g + a₁), z) /
            ((μ.map fun ω => A ω + B ω).p z) ^ 2 := by
        intro b₁ a₂
        rw [𝒪                    (g + a₁)]
        · have h : a₁ + (g + a₁) = g := by rw [add_comm g a₁, add_add_cancel_left_z2]
          simp [h]
        · intro b₂ _ hne
          have h : a₁ + b₂ ≠ g := fun heq => hne (by rw [← heq, add_comm a₁ b₂, add_add_cancel_right_z2])
          simp [h]
        · intro h; exact (h (𝒜               _)).elim
      simp_rw [hinner, ← 𝒹             , ← 𝒱             , ← 𝒰             ]
      ring
    exact hsum_b1
  have hcond_H : ruzsaDistCondSame μ A B (fun ω => A ω + B ω) =
      Hcond ν (fun x => x.1.1 + x.2.1.2) (fun x => x.2.2) -
        (1 / 2) * Hcond μ A (fun ω => A ω + B ω) -
        (1 / 2) * Hcond μ B (fun ω => A ω + B ω) := by
    rw [Hcond_eq_sum, Hcond_eq_sum, Hcond_eq_sum]
    unfold ruzsaDistCondSame ruzsaDist
    rw [𝒱             , 𝒱             , ← 𝒲                     , ← 𝒲                     ]
    refine 𝒞                rfl fun z _ => ?_
    by_cases hz : 0 < (μ.map fun ω => A ω + B ω).p z
    · have hz' : 0 < (ν.map fun x => x.2.2).p z := by rw [hν_Z]; exact hz
      rw [dif_pos hz']
      simp only [dif_pos hz, hν_Z]
      unfold Hvar
      rw [hcond_eq z hz hz']
      ring
    · have hz' : ¬ 0 < (ν.map fun x => x.2.2).p z := by rw [hν_Z]; exact hz
      simp only [dif_neg hz, dif_neg hz']; ring
  have hHA_Z : Hcond μ A (fun ω => A ω + B ω) =
      Hvar μ (fun ω => (A ω, B ω)) - Hvar μ (fun ω => A ω + B ω) := by
    unfold Hcond
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1, q.1 + q.2)
        invFun := fun q => (q.1, q.1 + q.2)
        left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
        right_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2] }
    have := Hvar_comp_equiv μ (fun ω => (A ω, B ω)) e
    have hfun : (e ∘ fun ω => (A ω, B ω)) = fun ω => (A ω, A ω + B ω) := rfl
    rw [hfun] at this
    linarith
  have hHB_Z : Hcond μ B (fun ω => A ω + B ω) =
      Hvar μ (fun ω => (A ω, B ω)) - Hvar μ (fun ω => A ω + B ω) := by
    unfold Hcond
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.2, q.1 + q.2)
        invFun := fun q => (q.1 + q.2, q.1)
        left_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ rfl
          calc b + (a + b) = a + (b + b) := by abel
               _ = a := by rw [add_self_zero, add_zero]
        right_inv := fun ⟨b, s⟩ => by
          refine Prod.ext rfl ?_
          calc b + s + b = s + (b + b) := by abel
               _ = s := by rw [add_self_zero, add_zero] }
    have := Hvar_comp_equiv μ (fun ω => (A ω, B ω)) e
    have hfun : (e ∘ fun ω => (A ω, B ω)) = fun ω => (B ω, A ω + B ω) := rfl
    rw [hfun] at this
    linarith
  have hcond_le : Hcond ν (fun x => x.1.1 + x.2.1.2) (fun x => x.2.2) ≤
      Hvar ν (fun x => x.1.1 + x.2.1.2) := by
    have := Iinfo_nonneg ν (fun x => x.1.1 + x.2.1.2) (fun x => x.2.2)
    unfold Iinfo Hcond at *
    linarith
  unfold Iinfo at *
  linarith

/-- Conditional version of entropic BSG (averaged over `Z = z`). -/
lemma entropic_bsg_cond [DecidableEq α] (μ : Dist Ω) (A B : Ω → G) (Z : Ω → α) :
    ruzsaDistCondSame μ A B (fun ω => (A ω + B ω, Z ω)) ≤
      3 * Icond μ A B Z + 2 * Hcond μ (fun ω => A ω + B ω) Z - Hcond μ A Z - Hcond μ B Z := by
  have hcond_cond : ∀ (z : α) (hz : 0 < (μ.map Z).p z) (s : G)
      (hs : 0 < ((μ.cond Z z hz).map fun ω => A ω + B ω).p s)
      (hsz : 0 < (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z)),
      (μ.cond Z z hz).cond (fun ω => A ω + B ω) s hs =
        μ.cond (fun ω => (A ω + B ω, Z ω)) (s, z) hsz := by
    intro z hz s hs hsz
    have hprob : ((μ.cond Z z hz).map fun ω => A ω + B ω).p s =
        (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z) / (μ.map Z).p z := by
      simp only [Dist.map_apply, Dist.cond, 𝒬                , 𝒹             ]
      refine 𝒞                rfl fun ω _ => ?_
      by_cases h1 : A ω + B ω = s <;> by_cases h2 : Z ω = z <;> simp [h1, h2]
    refine Dist.ext fun ω => ?_
    change (if A ω + B ω = s then (if Z ω = z then μ.p ω / (μ.map Z).p z else 0) /
        ((μ.cond Z z hz).map fun ω => A ω + B ω).p s else 0) =
      (if (A ω + B ω, Z ω) = (s, z) then μ.p ω / (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z) else 0)
    rw [hprob]
    by_cases h1 : A ω + B ω = s <;> by_cases h2 : Z ω = z
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2)]
      field_simp [hz.ne', hsz.ne']
    · rw [if_pos h1, if_neg h2, zero_div, if_neg (fun h => h2 (Prod.mk.inj h).2)]
    · rw [if_neg h1, if_neg (fun h => h1 (Prod.mk.inj h).1)]
    · rw [if_neg h1, if_neg (fun h => h1 (Prod.mk.inj h).1)]
  have hLHS : ruzsaDistCondSame μ A B (fun ω => (A ω + B ω, Z ω)) =
      ∑ z : α, if hz : 0 < (μ.map Z).p z then
        (μ.map Z).p z * ruzsaDistCondSame (μ.cond Z z hz) A B (fun ω => A ω + B ω) else 0 := by
    unfold ruzsaDistCondSame
    rw [𝒻                          ]
    refine 𝒞                rfl fun z _ => ?_
    by_cases hz : 0 < (μ.map Z).p z
    · rw [dif_pos hz, 𝒱             ]
      refine 𝒞                rfl fun s _ => ?_
      have hprob : ((μ.cond Z z hz).map fun ω => A ω + B ω).p s =
          (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z) / (μ.map Z).p z := by
        simp only [Dist.map_apply, Dist.cond, 𝒬                , 𝒹             ]
        refine 𝒞                rfl fun ω _ => ?_
        by_cases h1 : A ω + B ω = s <;> by_cases h2 : Z ω = z <;> simp [h1, h2]
      by_cases hsz : 0 < (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z)
      · have hs : 0 < ((μ.cond Z z hz).map fun ω => A ω + B ω).p s := by
          rw [hprob]; exact div_pos hsz hz
        rw [dif_pos hsz, dif_pos hs, hcond_cond z hz s hs hsz, hprob]
        rw [← mul_assoc, mul_div_cancel₀ _ hz.ne']
      · have hns : ¬ 0 < ((μ.cond Z z hz).map fun ω => A ω + B ω).p s := by
          rw [hprob]
          intro hpos
          exact hsz (by nlinarith [div_mul_cancel₀ ((μ.map fun ω => (A ω + B ω, Z ω)).p (s, z)) hz.ne'])
        rw [dif_neg hsz, dif_neg hns, mul_zero]
    · rw [dif_neg hz]
      have hz0 : (μ.map Z).p z = 0 := le_antisymm (not_lt.mp hz) ((μ.map Z).nonneg z)
      refine 𝒷                  fun s _ => ?_
      have hsz0 : (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z) = 0 := by
        have hle : (μ.map fun ω => (A ω + B ω, Z ω)).p (s, z) ≤ (μ.map Z).p z := by
          rw [← Dist.sum_map_pair_snd μ (fun ω => A ω + B ω) Z z]
          exact 𝒴                    (f := fun s' => (μ.map fun ω => (A ω + B ω, Z ω)).p (s', z))
            (fun _ _ => (μ.map _).nonneg _) (𝒜               s)
        linarith [(μ.map fun ω => (A ω + B ω, Z ω)).nonneg (s, z)]
      rw [dif_neg (by rw [hsz0]; exact lt_irrefl _)]
  have hRHS : 3 * Icond μ A B Z + 2 * Hcond μ (fun ω => A ω + B ω) Z - Hcond μ A Z - Hcond μ B Z =
      ∑ z : α, if hz : 0 < (μ.map Z).p z then
        (μ.map Z).p z * (3 * Iinfo (μ.cond Z z hz) A B +
          2 * Hvar (μ.cond Z z hz) (fun ω => A ω + B ω) -
          Hvar (μ.cond Z z hz) A - Hvar (μ.cond Z z hz) B) else 0 := by
    have hI : Icond μ A B Z = Hcond μ A Z + Hcond μ B Z - Hcond μ (fun ω => (A ω, B ω)) Z := by
      unfold Icond Hcond
      have h3 : Hvar μ (fun ω => ((A ω, B ω), Z ω)) = Hvar μ (fun ω => (A ω, B ω, Z ω)) :=
        Hvar_comp_equiv μ (fun ω => (A ω, B ω, Z ω)) (Equiv.prodAssoc G G α).symm
      linarith
    rw [hI, Hcond_eq_sum, Hcond_eq_sum, Hcond_eq_sum, Hcond_eq_sum]
    simp only [← 𝒶                     , ← 𝒲                     , 𝒱             ]
    refine 𝒞                rfl fun z _ => ?_
    by_cases hz : 0 < (μ.map Z).p z
    · simp only [dif_pos hz]; unfold Iinfo; ring
    · simp only [dif_neg hz]; ring
  rw [hLHS, hRHS]
  refine 𝒸                 fun z _ => ?_
  by_cases hz : 0 < (μ.map Z).p z
  · rw [dif_pos hz, dif_pos hz]
    exact mul_le_mul_of_nonneg_left (entropic_bsg (μ.cond Z z hz) A B) hz.le
  · rw [dif_neg hz, dif_neg hz]

open Classical in
/-- If `d[μ ; ν] = 0`, then `μ` and `ν` are both at distance `0` from the uniform distribution on
a subgroup `H ≤ G`. -/
lemma exists_subgroup_of_ruzsaDist_eq_zero (μ ν : Dist G) (h0 : ruzsaDist μ ν = 0) :
    ∃ (H : AddSubgroup G) (hH : (𝒥.filter           fun g : G => g ∈ H).Nonempty),
      ruzsaDist μ (Dist.uniform (𝒥.filter           fun g : G => g ∈ H) hH) = 0 ∧
      ruzsaDist ν (Dist.uniform (𝒥.filter           fun g : G => g ∈ H) hH) = 0 := by
  have hL := H_le_H_conv_left μ ν
  have hR := H_le_H_conv_right μ ν
  unfold ruzsaDist at h0
  have hHL : H (μ.conv ν) = H μ := by linarith
  have hHR : H (μ.conv ν) = H ν := by linarith
  -- I(X + Y ; X) = 0 and I(X + Y ; Y) = 0 on μ.prod ν:
  have hI1 : Iinfo (μ.prod ν) (fun p => p.1 + p.2) Prod.fst = 0 := by
    unfold Iinfo
    have hpair : Hvar (μ.prod ν) (fun p => (p.1 + p.2, p.1)) = H μ + H ν := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1 + p.2, p.1)
          invFun := fun p => (p.2, p.1 + p.2)
          left_inv := fun ⟨a, b⟩ => by
            refine Prod.ext rfl ?_
            calc a + b + a = b + (a + a) := by abel
                 _ = b := by rw [add_self_zero, add_zero]
          right_inv := fun ⟨s, a⟩ => by
            refine Prod.ext ?_ rfl
            calc a + (s + a) = s + (a + a) := by abel
                 _ = s := by rw [add_self_zero, add_zero] }
      have := Hvar_comp_equiv (μ.prod ν) id e
      unfold Hvar at this
      rw [Dist.map_id, H_prod] at this
      exact this
    rw [hpair, Hvar_prod_fst]
    change H (μ.conv ν) + H μ - (H μ + H ν) = 0
    linarith
  have hI2 : Iinfo (μ.prod ν) (fun p => p.1 + p.2) Prod.snd = 0 := by
    unfold Iinfo
    have hpair : Hvar (μ.prod ν) (fun p => (p.1 + p.2, p.2)) = H μ + H ν := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 + p.2, p.2)
          left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_right_z2]
          right_inv := fun ⟨s, b⟩ => by simp [add_add_cancel_right_z2] }
      have := Hvar_comp_equiv (μ.prod ν) id e
      unfold Hvar at this
      rw [Dist.map_id, H_prod] at this
      exact this
    rw [hpair, Hvar_prod_snd]
    change H (μ.conv ν) + H ν - (H μ + H ν) = 0
    linarith
  have hind1 : ∀ z x : G, μ.p x * ν.p (z + x) = (μ.conv ν).p z * μ.p x := by
    intro z x
    have heq := eq_mul_of_Iinfo_eq_zero (μ.prod ν) (fun p => p.1 + p.2) Prod.fst hI1 z x
    rw [Dist.map_fst_prod] at heq
    have hlhs : ((μ.prod ν).map fun p => (p.1 + p.2, p.1)).p (z, x) = μ.p x * ν.p (z + x) := by
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      rw [𝒪                    x]
      · rw [𝒪                    (z + x)]
        · have h : x + (z + x) = z := by rw [add_comm z x, add_add_cancel_left_z2]
          simp [h, Dist.prod_apply]
        · intro y _ hne
          have h : x + y ≠ z := fun he => hne (by rw [← he, add_comm x y, add_add_cancel_right_z2])
          simp [h]
        · intro h; exact (h (𝒜               _)).elim
      · intro x' _ hne; simp [hne]
      · intro h; exact (h (𝒜               _)).elim
    rw [hlhs] at heq
    exact heq
  have hind2 : ∀ z y : G, μ.p (z + y) * ν.p y = (μ.conv ν).p z * ν.p y := by
    intro z y
    have heq := eq_mul_of_Iinfo_eq_zero (μ.prod ν) (fun p => p.1 + p.2) Prod.snd hI2 z y
    rw [Dist.map_snd_prod] at heq
    have hlhs : ((μ.prod ν).map fun p => (p.1 + p.2, p.2)).p (z, y) = μ.p (z + y) * ν.p y := by
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      rw [𝒪                    (z + y)]
      · rw [𝒪                    y]
        · have h : z + y + y = z := add_add_cancel_right_z2 z y
          simp [h, Dist.prod_apply]
        · intro y' _ hne; simp [hne]
        · intro h; exact (h (𝒜               _)).elim
      · intro x' _ hne
        refine 𝒷                  fun y' _ => ?_
        by_cases hy' : y' = y
        · subst hy'
          have h : x' + y' ≠ z := fun he => hne (by rw [← he, add_add_cancel_right_z2])
          simp [h]
        · simp [hy']
      · intro h; exact (h (𝒜               _)).elim
    rw [hlhs] at heq
    exact heq
  -- Pick x₀ in supp(μ) and y₀ in supp(ν):
  obtain ⟨x₀, _, hx₀⟩ : ∃ x₀ ∈ (𝒥           : Finset G), μ.p x₀ ≠ 0 :=
    𝓉                                    (by rw [μ.sum_eq_one]; norm_num)
  obtain ⟨y₀, _, hy₀⟩ : ∃ y₀ ∈ (𝒥           : Finset G), ν.p y₀ ≠ 0 :=
    𝓉                                    (by rw [ν.sum_eq_one]; norm_num)
  have hν_eq : ∀ x, μ.p x ≠ 0 → ∀ z, ν.p (z + x) = (μ.conv ν).p z := fun x hx z =>
    mul_left_cancel₀ hx (by rw [hind1 z x, mul_comm])
  have hμ_eq : ∀ y, ν.p y ≠ 0 → ∀ z, μ.p (z + y) = (μ.conv ν).p z := fun y hy z =>
    mul_right_cancel₀ hy (hind2 z y)
  -- Define H = {h | μ.p (x₀ + h) ≠ 0}:
  let Hsub : AddSubgroup G :=
    { carrier := {h | μ.p (x₀ + h) ≠ 0}
      zero_mem' := by simpa using hx₀
      add_mem' := by
        intro h₁ h₂ hh₁ hh₂
        change μ.p (x₀ + h₁) ≠ 0 at hh₁
        change μ.p (x₀ + h₂) ≠ 0 at hh₂
        change μ.p (x₀ + (h₁ + h₂)) ≠ 0
        have hy₁ : ν.p (y₀ + h₁) ≠ 0 := by
          have heq1 : ν.p (y₀ + h₁) = (μ.conv ν).p (y₀ + x₀) := by
            have := hν_eq (x₀ + h₁) hh₁ (y₀ + x₀)
            have hk : y₀ + x₀ + (x₀ + h₁) = y₀ + h₁ := by
              calc y₀ + x₀ + (x₀ + h₁) = y₀ + h₁ + (x₀ + x₀) := by abel
                   _ = y₀ + h₁ := by rw [add_self_zero, add_zero]
            rwa [hk] at this
          have heq0 : ν.p y₀ = (μ.conv ν).p (y₀ + x₀) := by
            have := hν_eq x₀ hx₀ (y₀ + x₀)
            rwa [add_add_cancel_right_z2] at this
          rw [heq1, ← heq0]; exact hy₀
        have hμ1 : μ.p (x₀ + (h₁ + h₂)) = (μ.conv ν).p (x₀ + h₂ + y₀) := by
          have := hμ_eq (y₀ + h₁) hy₁ (x₀ + h₂ + y₀)
          have hk : x₀ + h₂ + y₀ + (y₀ + h₁) = x₀ + (h₁ + h₂) := by
            calc x₀ + h₂ + y₀ + (y₀ + h₁) = x₀ + (h₁ + h₂) + (y₀ + y₀) := by abel
                 _ = x₀ + (h₁ + h₂) := by rw [add_self_zero, add_zero]
          rwa [hk] at this
        have hμ0 : μ.p (x₀ + h₂) = (μ.conv ν).p (x₀ + h₂ + y₀) := by
          have := hμ_eq y₀ hy₀ (x₀ + h₂ + y₀)
          rwa [add_add_cancel_right_z2] at this
        rw [hμ1, ← hμ0]; exact hh₂
      neg_mem' := by
        intro h hh
        rwa [neg_eq_self_z2] }
  let S : Finset G := 𝒥.filter           fun g => g ∈ Hsub
  have hS : S.Nonempty := ⟨0, 𝒢.mpr                 ⟨𝒜               0, Hsub.zero_mem⟩⟩
  -- Show μ is uniform on x₀ + Hsub:
  have hμ_const : ∀ h ∈ Hsub, μ.p (x₀ + h) = μ.p x₀ := by
    intro h hh
    change μ.p (x₀ + h) ≠ 0 at hh
    have hyh : ν.p (y₀ + h) ≠ 0 := by
      have heq1 : ν.p (y₀ + h) = (μ.conv ν).p (y₀ + x₀) := by
        have := hν_eq (x₀ + h) hh (y₀ + x₀)
        have hk : y₀ + x₀ + (x₀ + h) = y₀ + h := by
          calc y₀ + x₀ + (x₀ + h) = y₀ + h + (x₀ + x₀) := by abel
               _ = y₀ + h := by rw [add_self_zero, add_zero]
        rwa [hk] at this
      have heq0 : ν.p y₀ = (μ.conv ν).p (y₀ + x₀) := by
        have := hν_eq x₀ hx₀ (y₀ + x₀)
        rwa [add_add_cancel_right_z2] at this
      rw [heq1, ← heq0]; exact hy₀
    have h1 := hμ_eq (y₀ + h) hyh (x₀ + y₀)
    have hk : x₀ + y₀ + (y₀ + h) = x₀ + h := by
      calc x₀ + y₀ + (y₀ + h) = x₀ + h + (y₀ + y₀) := by abel
           _ = x₀ + h := by rw [add_self_zero, add_zero]
    rw [hk] at h1
    have h2 := hμ_eq y₀ hy₀ (x₀ + y₀)
    rw [add_add_cancel_right_z2] at h2
    exact h1.trans h2.symm
  have hμ_val : μ.p x₀ = (S.card : ℝ)⁻¹ := by
    have hsum : ∑ g : G, μ.p g = ∑ h ∈ S, μ.p (x₀ + h) := by
      have hshift : ∑ g : G, μ.p g = ∑ h : G, μ.p (x₀ + h) := by
        refine 𝓎              (fun g _ => x₀ + g) (fun _ _ => 𝒜               _) ?_ ?_ ?_
        · intro g₁ _ g₂ _ heq
          have := congrArg (x₀ + ·) heq; simpa [add_add_cancel_left_z2] using this
        · intro h _; exact ⟨x₀ + h, 𝒜               _, add_add_cancel_left_z2 x₀ h⟩
        · intro g _; rw [add_add_cancel_left_z2]
      rw [hshift]
      symm
      refine 𝓇                 (𝓋                  S) fun h _ hnot => ?_
      simp only [S, 𝒢                , 𝒜              , true_and] at hnot
      change ¬ μ.p (x₀ + h) ≠ 0 at hnot
      exact not_not.mp hnot
    have hsum2 : ∑ h ∈ S, μ.p (x₀ + h) = (S.card : ℝ) * μ.p x₀ := by
      calc
        ∑ h ∈ S, μ.p (x₀ + h) = ∑ _h ∈ S, μ.p x₀ :=
          𝒞                rfl fun h hh => hμ_const h (𝒢.mp                 hh).2
        _ = (S.card : ℝ) * μ.p x₀ := by rw [𝒽               , nsmul_eq_mul]
    rw [μ.sum_eq_one] at hsum
    have hSc : (S.card : ℝ) ≠ 0 := 𝓘.mpr                hS.card_pos.ne'
    have : (S.card : ℝ) * μ.p x₀ = 1 := hsum2.symm.trans hsum.symm
    exact eq_inv_of_mul_eq_one_right this
  -- Therefore μ.conv (uniform S hS) = μ!
  have hconv_eq : μ.conv (Dist.uniform S hS) = μ := by
    refine Dist.ext fun z => ?_
    rw [Dist.conv_apply]
    have hSc : (S.card : ℝ) ≠ 0 := 𝓘.mpr                hS.card_pos.ne'
    by_cases hz : x₀ + z ∈ Hsub
    · have hμz : μ.p z = (S.card : ℝ)⁻¹ := by
        have := hμ_const (x₀ + z) hz
        rw [add_add_cancel_left_z2] at this
        rw [this, hμ_val]
      rw [hμz]
      have hterm : ∀ x : G, μ.p x * (Dist.uniform S hS).p (z + x) =
          if x₀ + x ∈ Hsub then (S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹ else 0 := by
        intro x
        by_cases hx : x₀ + x ∈ Hsub
        · have hzx : z + x ∈ S := by
            refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
            have heq : z + x = (x₀ + z) + (x₀ + x) := by
              symm
              calc (x₀ + z) + (x₀ + x) = z + x + (x₀ + x₀) := by abel
                   _ = z + x := by rw [add_self_zero, add_zero]
            rw [heq]
            exact Hsub.add_mem hz hx
          have hμx : μ.p x = (S.card : ℝ)⁻¹ := by
            have := hμ_const (x₀ + x) hx
            rw [add_add_cancel_left_z2] at this
            rw [this, hμ_val]
          simp [hx, hzx, hμx, Dist.uniform]
        · have hμx : μ.p x = 0 := by
            change ¬ μ.p (x₀ + (x₀ + x)) ≠ 0 at hx
            rw [add_add_cancel_left_z2] at hx
            exact not_not.mp hx
          simp [hx, hμx]
      simp_rw [hterm]
      rw [𝓍             , 𝒿                    , add_zero, 𝒽               , nsmul_eq_mul]
      have hcard_eq : (𝒥.filter           fun x : G => x₀ + x ∈ Hsub).card = S.card := by
        refine 𝓆               (fun x _ => x₀ + x) ?_ ?_ ?_
        · intro x hx
          exact 𝒢.mpr                 ⟨𝒜               _, (𝒢.mp                 hx).2⟩
        · intro x₁ _ x₂ _ h
          have := congrArg (x₀ + ·) h; simpa [add_add_cancel_left_z2] using this
        · intro h hh
          refine ⟨x₀ + h, 𝒢.mpr                 ⟨𝒜               _, ?_⟩, add_add_cancel_left_z2 x₀ h⟩
          rw [add_add_cancel_left_z2]
          exact (𝒢.mp                 hh).2
      rw [hcard_eq, ← mul_assoc, mul_inv_cancel₀ hSc, one_mul]
    · have hμz : μ.p z = 0 := by
        change ¬ μ.p (x₀ + (x₀ + z)) ≠ 0 at hz
        rw [add_add_cancel_left_z2] at hz
        exact not_not.mp hz
      rw [hμz]
      refine 𝒷                  fun x _ => ?_
      by_cases hx : x₀ + x ∈ Hsub
      · have hzx : z + x ∉ S := by
          intro hmem
          have hmem' : z + x ∈ Hsub := (𝒢.mp                 hmem).2
          apply hz
          have heq : x₀ + z = (x₀ + x) + (z + x) := by
            symm
            calc (x₀ + x) + (z + x) = x₀ + z + (x + x) := by abel
                 _ = x₀ + z := by rw [add_self_zero, add_zero]
          rw [heq]
          exact Hsub.add_mem hx hmem'
        simp [Dist.uniform, hzx]
      · have hμx : μ.p x = 0 := by
          change ¬ μ.p (x₀ + (x₀ + x)) ≠ 0 at hx
          rw [add_add_cancel_left_z2] at hx
          exact not_not.mp hx
        simp [hμx]
  have hHμ : H μ = 𝒯        (S.card : ℝ) := by
    have hU : μ = (Dist.uniform S hS).map (fun h => x₀ + h) := by
      refine Dist.ext fun z => ?_
      rw [Dist.map_apply, 𝒬                ]
      rw [𝒪                    (x₀ + z)]
      · simp only [add_add_cancel_left_z2, ↓reduceIte, Dist.uniform]
        by_cases hz : x₀ + z ∈ Hsub
        · have hmem : x₀ + z ∈ S := 𝒢.mpr                 ⟨𝒜               _, hz⟩
          rw [if_pos hmem]
          have := hμ_const (x₀ + z) hz
          rw [add_add_cancel_left_z2] at this
          rw [this, hμ_val]
        · have hnot : x₀ + z ∉ S := fun h => hz (𝒢.mp                 h).2
          rw [if_neg hnot]
          change ¬ μ.p (x₀ + (x₀ + z)) ≠ 0 at hz
          rw [add_add_cancel_left_z2] at hz
          exact not_not.mp hz
      · intro h _ hne
        have : x₀ + h ≠ z := fun he => hne (by rw [← he, add_add_cancel_left_z2])
        simp [this]
      · intro h; exact (h (𝒜               _)).elim
    let e : G ≃ G :=
      { toFun := fun h => x₀ + h
        invFun := fun h => x₀ + h
        left_inv := add_add_cancel_left_z2 x₀
        right_inv := add_add_cancel_left_z2 x₀ }
    have := Hvar_comp_equiv (Dist.uniform S hS) id e
    unfold Hvar at this
    rw [Dist.map_id, H_uniform] at this
    change H ((Dist.uniform S hS).map fun h => x₀ + h) = 𝒯        (S.card : ℝ) at this
    rwa [← hU] at this
  have hdμ : ruzsaDist μ (Dist.uniform S hS) = 0 := by
    unfold ruzsaDist
    rw [hconv_eq, hHμ, H_uniform]
    ring
  have hdν : ruzsaDist ν (Dist.uniform S hS) = 0 := by
    have hle := ruzsaDist_triangle ν μ (Dist.uniform S hS)
    have hge := ruzsaDist_nonneg ν (Dist.uniform S hS)
    rw [ruzsaDist_comm ν μ] at hle
    have h0' : ruzsaDist μ ν = 0 := by unfold ruzsaDist; linarith
    linarith
  exact ⟨Hsub, hS, hdμ, hdν⟩

end RuzsaCore

end MO123940

-- === MO123940/EntropicPFR.lean ===

namespace MO123940

open scoped BigOperators

section PFR

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G]

/-- The probability simplex in `G → ℝ`. -/
def Simplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

omit [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G] in
lemma isCompact_simplex : IsCompact (Simplex G) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : G => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Simplex G ⊆ Set.pi Set.univ fun _ : G => Set.Icc (0 : ℝ) 1 := by
    intro p ⟨hnn, hsum⟩ x _
    refine ⟨hnn x, ?_⟩
    have hle : p x ≤ ∑ y, p y := 𝒴                    (f := p) (fun y _ => hnn y) (𝒜               x)
    linarith
  have hclosed : IsClosed (Simplex G) := by
    have h1 : IsClosed {p : G → ℝ | ∀ x, 0 ≤ p x} := by
      have : {p : G → ℝ | ∀ x, 0 ≤ p x} = ⋂ x : G, {p : G → ℝ | 0 ≤ p x} := by ext p; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {p : G → ℝ | ∑ x, p x = 1} :=
      isClosed_eq (continuous_finsetSum 𝒥           fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  exact hcube.of_isClosed_subset hclosed hsub

omit [Module (ZMod 2) G] in
lemma simplex_nonempty : (Simplex G).Nonempty := by
  refine ⟨fun x => if x = 0 then 1 else 0, ?_, ?_⟩
  · intro x; dsimp only; split_ifs <;> norm_num
  · simp

/-- Raw Ruzsa distance functional on `G → ℝ` pairs (agrees with `ruzsaDist` on `Simplex G`). -/
noncomputable def ruzsaRaw (p q : G → ℝ) : ℝ :=
  (∑ z : G, 𝒩              (∑ x : G, p x * q (z + x))) -
    (1 / 2) * (∑ x : G, 𝒩              (p x)) -
    (1 / 2) * (∑ x : G, 𝒩              (q x))

lemma ruzsaRaw_eq_ruzsaDist (μ ν : Dist G) : ruzsaRaw μ.p ν.p = ruzsaDist μ ν := by
  unfold ruzsaRaw ruzsaDist H
  simp_rw [Dist.conv_apply]

omit [DecidableEq G] [Module (ZMod 2) G] in
lemma continuous_ruzsaRaw : Continuous (fun pq : (G → ℝ) × (G → ℝ) => ruzsaRaw pq.1 pq.2) := by
  unfold ruzsaRaw
  have hconv : Continuous (fun pq : (G → ℝ) × (G → ℝ) =>
      ∑ z : G, 𝒩              (∑ x : G, pq.1 x * pq.2 (z + x))) :=
    continuous_finsetSum 𝒥           fun z _ =>
      𝓩.comp                         <|
        continuous_finsetSum 𝒥           fun x _ =>
          ((continuous_apply x).comp continuous_fst).mul
            ((continuous_apply (z + x)).comp continuous_snd)
  have hp : Continuous (fun pq : (G → ℝ) × (G → ℝ) => ∑ x : G, 𝒩              (pq.1 x)) :=
    continuous_H_raw.comp continuous_fst
  have hq : Continuous (fun pq : (G → ℝ) × (G → ℝ) => ∑ x : G, 𝒩              (pq.2 x)) :=
    continuous_H_raw.comp continuous_snd
  exact (hconv.sub (continuous_const.mul hp)).sub (continuous_const.mul hq)

/-- The GGMT `τ`-functional with parameter `η = 1 / 50`. -/
noncomputable def tauFn (X₁₀ X₂₀ X₁ X₂ : Dist G) : ℝ :=
  ruzsaDist X₁ X₂ + (1 / 50) * ruzsaDist X₁₀ X₁ + (1 / 50) * ruzsaDist X₂₀ X₂

lemma exists_tau_minimizer (X₁₀ X₂₀ : Dist G) :
    ∃ X₁ X₂ : Dist G, ∀ Y₁ Y₂ : Dist G, tauFn X₁₀ X₂₀ X₁ X₂ ≤ tauFn X₁₀ X₂₀ Y₁ Y₂ := by
  let S2 : Set ((G → ℝ) × (G → ℝ)) := Simplex G ×ˢ Simplex G
  have hcomp : IsCompact S2 := isCompact_simplex.prod isCompact_simplex
  have hne : S2.Nonempty := simplex_nonempty.prod simplex_nonempty
  let f : (G → ℝ) × (G → ℝ) → ℝ := fun pq =>
    ruzsaRaw pq.1 pq.2 + (1 / 50) * ruzsaRaw X₁₀.p pq.1 + (1 / 50) * ruzsaRaw X₂₀.p pq.2
  have hcont : Continuous f := by
    have h1 : Continuous (fun pq : (G → ℝ) × (G → ℝ) => ruzsaRaw pq.1 pq.2) :=
      continuous_ruzsaRaw (G := G)
    have h2 : Continuous (fun pq : (G → ℝ) × (G → ℝ) => ruzsaRaw X₁₀.p pq.1) :=
      Continuous.comp (g := fun pq : (G → ℝ) × (G → ℝ) => ruzsaRaw pq.1 pq.2)
        (f := fun pq : (G → ℝ) × (G → ℝ) => (X₁₀.p, pq.1))
        (continuous_ruzsaRaw (G := G)) (continuous_const.prodMk continuous_fst)
    have h3 : Continuous (fun pq : (G → ℝ) × (G → ℝ) => ruzsaRaw X₂₀.p pq.2) :=
      Continuous.comp (g := fun pq : (G → ℝ) × (G → ℝ) => ruzsaRaw pq.1 pq.2)
        (f := fun pq : (G → ℝ) × (G → ℝ) => (X₂₀.p, pq.2))
        (continuous_ruzsaRaw (G := G)) (continuous_const.prodMk continuous_snd)
    exact (h1.add (continuous_const.mul h2)).add (continuous_const.mul h3)
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  let X₁ : Dist G := ⟨p₁, hp₁.1, hp₁.2⟩
  let X₂ : Dist G := ⟨p₂, hp₂.1, hp₂.2⟩
  refine ⟨X₁, X₂, ?_⟩
  intro Y₁ Y₂
  have hle : f (X₁.p, X₂.p) ≤ f (Y₁.p, Y₂.p) :=
    hmin (show (Y₁.p, Y₂.p) ∈ S2 from ⟨⟨Y₁.nonneg, Y₁.sum_eq_one⟩, ⟨Y₂.nonneg, Y₂.sum_eq_one⟩⟩)
  unfold tauFn
  simpa only [f, ruzsaRaw_eq_ruzsaDist] using hle

omit [Module (ZMod 2) G] in
private lemma min_condIndep_of_pair {Ω₁ Ω₂ α β : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {X₁ X₂ : Dist G} {k η : ℝ}
    (hmin_pair : ∀ Y₁ Y₂ : Dist G, k - ruzsaDist Y₁ Y₂ ≤ η * (ruzsaDist X₁ Y₁ + ruzsaDist X₂ Y₂))
    (μ : Dist Ω₁) (Y₁ : Ω₁ → G) (Z : Ω₁ → α) (ν : Dist Ω₂) (Y₂ : Ω₂ → G) (W : Ω₂ → β) :
    k - ruzsaDistCondIndep μ Y₁ Z ν Y₂ W ≤
      η * (ruzsaDistCondR X₁ μ Y₁ Z + ruzsaDistCondR X₂ ν Y₂ W) := by
  have hsum1 : (∑ z : α, ∑ w : β,
      if 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then (μ.map Z).p z * (ν.map W).p w else 0) = 1 := by
    have h1 : (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) = 1 := by
      rw [← (μ.map Z).sum_eq_one]
      refine 𝒞                rfl fun z _ => ?_
      split_ifs with hz
      · rfl
      · exact (le_antisymm (not_lt.mp hz) ((μ.map Z).nonneg z)).symm
    have h2 : (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) = 1 := by
      rw [← (ν.map W).sum_eq_one]
      refine 𝒞                rfl fun w _ => ?_
      split_ifs with hw
      · rfl
      · exact (le_antisymm (not_lt.mp hw) ((ν.map W).nonneg w)).symm
    calc
      _ = (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) *
          (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) := by
        rw [𝒰             ]
        refine 𝒞                rfl fun z _ => ?_
        rw [𝒱             ]
        refine 𝒞                rfl fun w _ => ?_
        by_cases hz : 0 < (μ.map Z).p z <;> by_cases hw : 0 < (ν.map W).p w <;> simp [hz, hw]
      _ = 1 := by rw [h1, h2, mul_one]
  have hR1 : ruzsaDistCondR X₁ μ Y₁ Z = ∑ z : α, ∑ w : β,
      if hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then
        (μ.map Z).p z * (ν.map W).p w * ruzsaDist X₁ ((μ.cond Z z hzw.1).map Y₁)
      else 0 := by
    unfold ruzsaDistCondR
    refine 𝒞                rfl fun z _ => ?_
    by_cases hz : 0 < (μ.map Z).p z
    · rw [dif_pos hz]
      have h2 : (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) = 1 := by
        rw [← (ν.map W).sum_eq_one]
        refine 𝒞                rfl fun w _ => ?_
        split_ifs with hw
        · rfl
        · exact (le_antisymm (not_lt.mp hw) ((ν.map W).nonneg w)).symm
      calc
        _ = (∑ w : β, if 0 < (ν.map W).p w then (ν.map W).p w else 0) *
            ((μ.map Z).p z * ruzsaDist X₁ ((μ.cond Z z hz).map Y₁)) := by rw [h2, one_mul]
        _ = _ := by
          rw [𝒰             ]
          refine 𝒞                rfl fun w _ => ?_
          by_cases hw : 0 < (ν.map W).p w
          · rw [if_pos hw, dif_pos ⟨hz, hw⟩]; ring
          · rw [if_neg hw, dif_neg (fun h => hw h.2)]; ring
    · rw [dif_neg hz]
      symm
      exact 𝒷                  fun w _ => by rw [dif_neg (fun h => hz h.1)]
  have hR2 : ruzsaDistCondR X₂ ν Y₂ W = ∑ z : α, ∑ w : β,
      if hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then
        (μ.map Z).p z * (ν.map W).p w * ruzsaDist X₂ ((ν.cond W w hzw.2).map Y₂)
      else 0 := by
    unfold ruzsaDistCondR
    rw [𝒵              ]
    refine 𝒞                rfl fun w _ => ?_
    by_cases hw : 0 < (ν.map W).p w
    · rw [dif_pos hw]
      have h1 : (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) = 1 := by
        rw [← (μ.map Z).sum_eq_one]
        refine 𝒞                rfl fun z _ => ?_
        split_ifs with hz
        · rfl
        · exact (le_antisymm (not_lt.mp hz) ((μ.map Z).nonneg z)).symm
      calc
        _ = (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) *
            ((ν.map W).p w * ruzsaDist X₂ ((ν.cond W w hw).map Y₂)) := by rw [h1, one_mul]
        _ = _ := by
          rw [𝒰             ]
          refine 𝒞                rfl fun z _ => ?_
          by_cases hz : 0 < (μ.map Z).p z
          · rw [if_pos hz, dif_pos ⟨hz, hw⟩]; ring
          · rw [if_neg hz, dif_neg (fun h => hz h.1)]; ring
    · rw [dif_neg hw]
      symm
      exact 𝒷                  fun z _ => by rw [dif_neg (fun h => hw h.2)]
  have hk_eq : k = ∑ z : α, ∑ w : β,
      if 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then (μ.map Z).p z * (ν.map W).p w * k else 0 := by
    calc
      k = 1 * k := (one_mul k).symm
      _ = (∑ z : α, ∑ w : β,
            if 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w then (μ.map Z).p z * (ν.map W).p w else 0) * k := by
        rw [hsum1]
      _ = _ := by
        rw [𝒰             ]
        refine 𝒞                rfl fun z _ => ?_
        rw [𝒰             ]
        refine 𝒞                rfl fun w _ => by split_ifs <;> ring
  rw [hR1, hR2]
  unfold ruzsaDistCondIndep
  conv_lhs => rw [hk_eq]
  rw [← 𝒲                     , ← 𝒶                     , 𝒱             ]
  refine 𝒸                 fun z _ => ?_
  rw [← 𝒲                     , ← 𝒶                     , 𝒱             ]
  refine 𝒸                 fun w _ => ?_
  by_cases hzw : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w
  · simp only [if_pos hzw, dif_pos hzw]
    have hp := mul_pos hzw.1 hzw.2
    have hbase := hmin_pair ((μ.cond Z z hzw.1).map Y₁) ((ν.cond W w hzw.2).map Y₂)
    have hmul := mul_le_mul_of_nonneg_left hbase hp.le
    linarith
  · simp only [if_neg hzw, dif_neg hzw]; norm_num

private lemma min_condIndep_swap_of_pair {Ω₁ Ω₂ α β : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {X₁ X₂ : Dist G} {k η : ℝ}
    (hmin_pair : ∀ Y₁ Y₂ : Dist G, k - ruzsaDist Y₁ Y₂ ≤ η * (ruzsaDist X₁ Y₁ + ruzsaDist X₂ Y₂))
    (μ : Dist Ω₁) (Y₁ : Ω₁ → G) (Z : Ω₁ → α) (ν : Dist Ω₂) (Y₂ : Ω₂ → G) (W : Ω₂ → β) :
    k - ruzsaDistCondIndep μ Y₁ Z ν Y₂ W ≤
      η * (ruzsaDistCondR X₂ μ Y₁ Z + ruzsaDistCondR X₁ ν Y₂ W) := by
  have hcomm : ruzsaDistCondIndep μ Y₁ Z ν Y₂ W = ruzsaDistCondIndep ν Y₂ W μ Y₁ Z := by
    unfold ruzsaDistCondIndep
    rw [𝒵              ]
    refine 𝒞                rfl fun w _ => 𝒞                rfl fun z _ => ?_
    by_cases h : 0 < (μ.map Z).p z ∧ 0 < (ν.map W).p w
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, ruzsaDist_comm]; ring
    · have h' : ¬ (0 < (ν.map W).p w ∧ 0 < (μ.map Z).p z) := fun x => h ⟨x.2, x.1⟩
      rw [dif_neg h, dif_neg h']
  rw [hcomm]
  linarith [min_condIndep_of_pair hmin_pair ν Y₂ W μ Y₁ Z]

omit [Module (ZMod 2) G] in
private lemma min_condSame_of_pair {Ω α : Type*}
    [Fintype Ω] [Fintype α] [DecidableEq α]
    {X₁ X₂ : Dist G} {k η : ℝ}
    (hmin_pair : ∀ Y₁ Y₂ : Dist G, k - ruzsaDist Y₁ Y₂ ≤ η * (ruzsaDist X₁ Y₁ + ruzsaDist X₂ Y₂))
    (μ : Dist Ω) (Y₁ Y₂ : Ω → G) (Z : Ω → α) :
    k - ruzsaDistCondSame μ Y₁ Y₂ Z ≤
      η * (ruzsaDistCondR X₁ μ Y₁ Z + ruzsaDistCondR X₂ μ Y₂ Z) := by
  have hk_eq : k = ∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z * k else 0 := by
    have h1 : (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) = 1 := by
      rw [← (μ.map Z).sum_eq_one]
      refine 𝒞                rfl fun z _ => ?_
      split_ifs with hz
      · rfl
      · exact (le_antisymm (not_lt.mp hz) ((μ.map Z).nonneg z)).symm
    calc
      k = (∑ z : α, if 0 < (μ.map Z).p z then (μ.map Z).p z else 0) * k := by rw [h1, one_mul]
      _ = _ := by
        rw [𝒰             ]
        refine 𝒞                rfl fun z _ => by split_ifs <;> ring
  unfold ruzsaDistCondSame ruzsaDistCondR
  conv_lhs => rw [hk_eq]
  rw [← 𝒲                     , ← 𝒶                     , 𝒱             ]
  refine 𝒸                 fun z _ => ?_
  by_cases hz : 0 < (μ.map Z).p z
  · simp only [if_pos hz, dif_pos hz]
    have hbase := hmin_pair ((μ.cond Z z hz).map Y₁) ((μ.cond Z z hz).map Y₂)
    have hmul := mul_le_mul_of_nonneg_left hbase hz.le
    linarith
  · simp only [if_neg hz, dif_neg hz]; norm_num

/-- Core GGMT theorem: any `τ`-minimizer `(X₁, X₂)` satisfies `d[X₁ ; X₂] = 0`. -/
lemma minimizer_ruzsaDist_eq_zero (X₁₀ X₂₀ X₁ X₂ : Dist G)
    (hmin : ∀ Y₁ Y₂ : Dist G, tauFn X₁₀ X₂₀ X₁ X₂ ≤ tauFn X₁₀ X₂₀ Y₁ Y₂) :
    ruzsaDist X₁ X₂ = 0 := by
  set η : ℝ := 1 / 50 with hη_def
  set k : ℝ := ruzsaDist X₁ X₂ with hk_def
  have hk_nn : 0 ≤ k := ruzsaDist_nonneg X₁ X₂
  have hη_pos : 0 < η := by norm_num [hη_def]
  -- Basic minimality consequence for any pair (Y₁, Y₂):
  have hmin_pair : ∀ Y₁ Y₂ : Dist G,
      k - ruzsaDist Y₁ Y₂ ≤ η * (ruzsaDist X₁ Y₁ + ruzsaDist X₂ Y₂) := by
    intro Y₁ Y₂
    have h := hmin Y₁ Y₂
    unfold tauFn at h
    have ht1 := ruzsaDist_triangle X₁₀ X₁ Y₁
    have ht2 := ruzsaDist_triangle X₂₀ X₂ Y₂
    rw [hη_def, hk_def]
    linarith
  -- Self-distances: d[X₁; X₁] ≥ (1 - η) k and d[X₂; X₂] ≥ (1 - η) k
  have hd11_ge : (1 - η) * k ≤ ruzsaDist X₁ X₁ := by
    have h := hmin X₁ X₁
    unfold tauFn at h
    have ht := ruzsaDist_triangle X₂₀ X₂ X₁
    rw [ruzsaDist_comm X₂ X₁] at ht
    rw [hη_def, hk_def]
    linarith
  have hd22_ge : (1 - η) * k ≤ ruzsaDist X₂ X₂ := by
    have h := hmin X₂ X₂
    unfold tauFn at h
    have ht := ruzsaDist_triangle X₁₀ X₁ X₂
    rw [hη_def, hk_def]
    linarith
  have hd11_le : ruzsaDist X₁ X₁ ≤ 2 * k := by
    have := ruzsaDist_triangle X₁ X₂ X₁
    rw [ruzsaDist_comm X₂ X₁] at this
    linarith
  have hd22_le : ruzsaDist X₂ X₂ ≤ 2 * k := by
    have := ruzsaDist_triangle X₂ X₁ X₂
    rw [ruzsaDist_comm X₂ X₁] at this
    linarith
  -- Now set up the 4 independent random variables Ω4 = (X₁ × X₂) × (X₁ × X₂):
  set Ω4 : Dist ((G × G) × (G × G)) := (X₁.prod X₂).prod (X₁.prod X₂)
  let U : (G × G) × (G × G) → G := fun p => p.1.1 + p.1.2
  let U' : (G × G) × (G × G) → G := fun p => p.2.1 + p.2.2
  let V : (G × G) × (G × G) → G := fun p => p.1.1 + p.2.1
  let V' : (G × G) × (G × G) → G := fun p => p.1.2 + p.2.2
  let W : (G × G) × (G × G) → G := fun p => p.1.1 + p.2.2
  let S : (G × G) × (G × G) → G := fun p => p.1.1 + p.1.2 + p.2.1 + p.2.2
  -- Helper: π(a, b) = a + b as AddMonoidHom (G × G →+ G)
  let π : G × G →+ G :=
    { toFun := fun q => q.1 + q.2
      map_zero' := by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by dsimp; abel }
  -- Helper: for independent A, B : Dist G, ruzsaDist (A.prod B) (C.prod D) = ruzsaDist A C + ruzsaDist B D
  have hruzsa_prod : ∀ A B C D : Dist G,
      ruzsaDist (A.prod B) (C.prod D) = ruzsaDist A C + ruzsaDist B D := by
    intro A B C D
    unfold ruzsaDist
    have hconv : (A.prod B).conv (C.prod D) = (A.conv C).prod (B.conv D) := by
      refine Dist.ext fun ⟨z₁, z₂⟩ => ?_
      rw [Dist.conv_apply, Dist.prod_apply, Dist.conv_apply, Dist.conv_apply,
        𝒦                    , 𝒰             ]
      refine 𝒞                rfl fun x₁ _ => ?_
      rw [𝒱             ]
      refine 𝒞                rfl fun x₂ _ => ?_
      change A.p x₁ * B.p x₂ * (C.p (z₁ + x₁) * D.p (z₂ + x₂)) =
        A.p x₁ * C.p (z₁ + x₁) * (B.p x₂ * D.p (z₂ + x₂))
      ring
    rw [hconv, H_prod, H_prod, H_prod]
    ring
  -- Helper: ruzsaDistCondIndep (A.prod B) id π (C.prod D) id π = ruzsaDistCondIndep (A.prod B) Prod.fst π (C.prod D) Prod.fst π
  have hcond_fst : ∀ A B C D : Dist G,
      ruzsaDistCondIndep (A.prod B) id π (C.prod D) id π =
        ruzsaDistCondIndep (A.prod B) Prod.fst π (C.prod D) Prod.fst π := by
    intro A B C D
    rw [ruzsaDistCondIndep_eq, ruzsaDistCondIndep_eq]
    have hH1 : Hcond (A.prod B) id π = Hcond (A.prod B) Prod.fst π := by
      unfold Hcond
      have h1 : Hvar (A.prod B) (fun ω => (id ω, π ω)) = H A + H B := by
        have h := Hvar_pair_of_func (A.prod B) id π
        change Hvar (A.prod B) (fun ω => (id ω, π ω)) = Hvar (A.prod B) id at h
        rw [h]; unfold Hvar; rw [Dist.map_id, H_prod]
      have h2 : Hvar (A.prod B) (fun ω => (ω.1, π ω)) = H A + H B := by
        let e2 : G × G ≃ G × G :=
          { toFun := fun q => (q.1, q.1 + q.2)
            invFun := fun q => (q.1, q.1 + q.2)
            left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
            right_inv := fun ⟨a, s⟩ => by simp [add_add_cancel_left_z2] }
        have h := Hvar_comp_equiv (A.prod B) id e2
        unfold Hvar at h
        rw [Dist.map_id, H_prod] at h
        exact h
      linarith
    have hH2 : Hcond (C.prod D) id π = Hcond (C.prod D) Prod.fst π := by
      unfold Hcond
      have h1 : Hvar (C.prod D) (fun ω => (id ω, π ω)) = H C + H D := by
        have h := Hvar_pair_of_func (C.prod D) id π
        change Hvar (C.prod D) (fun ω => (id ω, π ω)) = Hvar (C.prod D) id at h
        rw [h]; unfold Hvar; rw [Dist.map_id, H_prod]
      have h2 : Hvar (C.prod D) (fun ω => (ω.1, π ω)) = H C + H D := by
        let e2 : G × G ≃ G × G :=
          { toFun := fun q => (q.1, q.1 + q.2)
            invFun := fun q => (q.1, q.1 + q.2)
            left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
            right_inv := fun ⟨a, s⟩ => by simp [add_add_cancel_left_z2] }
        have h := Hvar_comp_equiv (C.prod D) id e2
        unfold Hvar at h
        rw [Dist.map_id, H_prod] at h
        exact h
      linarith
    have hH3 : Hcond ((A.prod B).prod (C.prod D)) (fun p => id p.1 + id p.2) (fun p => (π p.1, π p.2)) =
        Hcond ((A.prod B).prod (C.prod D)) (fun p => p.1.1 + p.2.1) (fun p => (π p.1, π p.2)) := by
      unfold Hcond
      congr 1
      have hbij : Hvar ((A.prod B).prod (C.prod D))
          (fun p => ((p.1.1 + p.2.1, p.1.2 + p.2.2), (π p.1, π p.2))) =
          Hvar ((A.prod B).prod (C.prod D)) (fun p => (p.1.1 + p.2.1, (π p.1, π p.2))) := by
        have hfun : (fun p : (G × G) × (G × G) => ((p.1.1 + p.2.1, p.1.2 + p.2.2), (π p.1, π p.2))) =
            (fun q : G × (G × G) => ((q.1, q.1 + (q.2.1 + q.2.2)), q.2)) ∘
              (fun p => (p.1.1 + p.2.1, (π p.1, π p.2))) := by
          funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
          refine Prod.ext (Prod.ext rfl ?_) rfl
          dsimp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          symm
          calc (a + c) + ((a + b) + (c + d)) = (b + d) + (a + a) + (c + c) := by abel
               _ = b + d := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        rw [hfun]
        exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
      exact hbij
    linarith
  -- =========================================================
  -- EQUATION (E2): Fibring on (X₁ × X₂) and (X₂ × X₁)
  -- =========================================================
  have hE2 := fibring_eq π (X₁.prod X₂) (X₂.prod X₁)
  rw [hruzsa_prod, ruzsaDist_comm X₂ X₁, hcond_fst] at hE2
  have hmap12 : (X₁.prod X₂).map π = X₁.conv X₂ := rfl
  have hmap21 : (X₂.prod X₁).map π = X₁.conv X₂ := by
    change X₂.conv X₁ = X₁.conv X₂; exact Dist.conv_comm _ _
  -- Lower-bound d[X₁ + X₂ ; X₁ + X₂] via hmin_pair:
  have hdUU_ge : (1 - 3 * η) * k ≤ ruzsaDist (X₁.conv X₂) (X₁.conv X₂) := by
    have h1 := hmin_pair (X₁.conv X₂) (X₁.conv X₂)
    have h2 := ruzsaDist_conv_left_le X₁ X₂
    have h3 := ruzsaDist_conv_right_le X₁ X₂
    rw [← hk_def] at h2 h3
    have hsum : ruzsaDist X₁ (X₁.conv X₂) + ruzsaDist X₂ (X₁.conv X₂) ≤ 3 * k := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum hη_pos.le
    have hring : η * (3 * k) = 3 * η * k := by ring
    linarith
  -- Lower-bound d[X₁ | X₁+X₂ ; X₂ | X₂+X₁] via min_condIndep_swap_of_pair:
  have hcond_X12_ge : (1 - 3 * η) * k ≤
      ruzsaDistCondIndep (X₁.prod X₂) Prod.fst π (X₂.prod X₁) Prod.fst π := by
    have hmin_c := min_condIndep_swap_of_pair hmin_pair (X₁.prod X₂) Prod.fst π (X₂.prod X₁) Prod.fst π
    have hb1 : ruzsaDistCondR X₂ (X₁.prod X₂) Prod.fst π ≤
        (3 / 2) * k + (1 / 4) * (H X₁ - H X₂) := by
      have hle := ruzsaDistCondR_le X₂ (X₁.prod X₂) Prod.fst π
      rw [Dist.map_fst_prod, ruzsaDist_comm X₂ X₁] at hle
      have hH1 : Hvar (X₁.prod X₂) Prod.fst = H X₁ := Hvar_prod_fst X₁ X₂
      have hHc : Hcond (X₁.prod X₂) Prod.fst π = H X₁ + H X₂ - H (X₁.conv X₂) := by
        unfold Hcond
        have hpair : Hvar (X₁.prod X₂) (fun ω => (ω.1, π ω)) = H X₁ + H X₂ := by
          let e : G × G ≃ G × G :=
            { toFun := fun q => (q.1, q.1 + q.2)
              invFun := fun q => (q.1, q.1 + q.2)
              left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
              right_inv := fun ⟨a, s⟩ => by simp [add_add_cancel_left_z2] }
          have h := Hvar_comp_equiv (X₁.prod X₂) id e
          unfold Hvar at h; rw [Dist.map_id, H_prod] at h; exact h
        rw [hpair]; rfl
      rw [hk_def]; unfold ruzsaDist at *
      linarith
    have hb2 : ruzsaDistCondR X₁ (X₂.prod X₁) Prod.fst π ≤
        (3 / 2) * k + (1 / 4) * (H X₂ - H X₁) := by
      have hle := ruzsaDistCondR_le X₁ (X₂.prod X₁) Prod.fst π
      rw [Dist.map_fst_prod] at hle
      have hH2 : Hvar (X₂.prod X₁) Prod.fst = H X₂ := Hvar_prod_fst X₂ X₁
      have hHc : Hcond (X₂.prod X₁) Prod.fst π = H X₁ + H X₂ - H (X₁.conv X₂) := by
        unfold Hcond
        have hpair : Hvar (X₂.prod X₁) (fun ω => (ω.1, π ω)) = H X₂ + H X₁ := by
          let e : G × G ≃ G × G :=
            { toFun := fun q => (q.1, q.1 + q.2)
              invFun := fun q => (q.1, q.1 + q.2)
              left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
              right_inv := fun ⟨a, s⟩ => by simp [add_add_cancel_left_z2] }
          have h := Hvar_comp_equiv (X₂.prod X₁) id e
          unfold Hvar at h; rw [Dist.map_id, H_prod] at h; exact h
        rw [hpair]
        have hπ : Hvar (X₂.prod X₁) π = H (X₁.conv X₂) := by unfold Hvar; rw [hmap21]
        rw [hπ]; ring
      rw [hk_def]; unfold ruzsaDist at *
      linarith
    have hsum : ruzsaDistCondR X₂ (X₁.prod X₂) Prod.fst π +
        ruzsaDistCondR X₁ (X₂.prod X₁) Prod.fst π ≤ 3 * k := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum hη_pos.le
    have hring : η * (3 * k) = 3 * η * k := by ring
    linarith
  -- Identify the Icond term in hE2 with Icond Ω4 W U S:
  have hI2_eq : Icond ((X₁.prod X₂).prod (X₂.prod X₁))
      (fun p => p.1 + p.2) (fun p => (π p.1, π p.2)) (fun p => π (p.1 + p.2)) =
      Icond Ω4 W U S := by
    let sw : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
      { toFun := fun p => (p.1, (p.2.2, p.2.1))
        invFun := fun p => (p.1, (p.2.2, p.2.1))
        left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl
        right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
    have hmap_sw : Ω4.map sw = (X₁.prod X₂).prod (X₂.prod X₁) := by
      refine Dist.ext fun ⟨⟨a, b⟩, ⟨d, c⟩⟩ => ?_
      rw [Dist.map_apply, 𝒬                ]
      rw [𝒪                    ((a, b), (c, d))]
      · dsimp only [sw, Equiv.coe_fn_mk]; rw [if_pos rfl]; dsimp only [Ω4, Dist.prod_apply]; ring
      · intro p _ hne
        have : sw p ≠ ((a, b), (d, c)) := fun h => hne (by
          rcases p with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
          dsimp only [sw, Equiv.coe_fn_mk] at h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
        rw [if_neg this]
      · intro h; exact (h (𝒜               _)).elim
    unfold Icond
    rw [← hmap_sw, Hvar_map, Hvar_map, Hvar_map, Hvar_map]
    -- Each of the 4 terms matches up to explicit bijection on G × G / G:
    have ht1 : Hvar Ω4 ((fun p : (G × G) × (G × G) => (p.1 + p.2, π (p.1 + p.2))) ∘ sw) =
        Hvar Ω4 (fun p => (W p, S p)) := by
      have hfun : ((fun p : (G × G) × (G × G) => (p.1 + p.2, π (p.1 + p.2))) ∘ sw) =
          (fun q : G × G => ((q.1, q.1 + q.2), q.2)) ∘ (fun p => (W p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, W, S, Prod.snd_add]; symm
          calc a + d + (a + b + c + d) = b + c + (a + a) + (d + d) := by abel
               _ = b + c := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add]; abel
      rw [hfun]
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
    have ht2 : Hvar Ω4 ((fun p : (G × G) × (G × G) => ((π p.1, π p.2), π (p.1 + p.2))) ∘ sw) =
        Hvar Ω4 (fun p => (U p, S p)) := by
      have hfun : ((fun p : (G × G) × (G × G) => ((π p.1, π p.2), π (p.1 + p.2))) ∘ sw) =
          (fun q : G × G => ((q.1, q.1 + q.2), q.2)) ∘ (fun p => (U p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, U, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; symm
          calc a + b + (a + b + c + d) = d + c + (a + a) + (b + b) := by abel
               _ = d + c := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add]; abel
      rw [hfun]
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
    have ht3 : Hvar Ω4 ((fun p : (G × G) × (G × G) => (p.1 + p.2, (π p.1, π p.2), π (p.1 + p.2))) ∘ sw) =
        Hvar Ω4 (fun p => (W p, U p, S p)) := by
      have hfun : ((fun p : (G × G) × (G × G) => (p.1 + p.2, (π p.1, π p.2), π (p.1 + p.2))) ∘ sw) =
          (fun q : G × G × G => ((q.1, q.1 + q.2.2), (q.2.1, q.2.1 + q.2.2), q.2.2)) ∘
            (fun p => (W p, U p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) ?_)
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, W, S, Prod.snd_add]; symm
          calc a + d + (a + b + c + d) = b + c + (a + a) + (d + d) := by abel
               _ = b + c := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, U, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; symm
          calc a + b + (a + b + c + d) = d + c + (a + a) + (b + b) := by abel
               _ = d + c := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add]; abel
      rw [hfun]
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h =>
        Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1 (Prod.mk.inj (Prod.mk.inj h).2).2))
    have ht4 : Hvar Ω4 ((fun p : (G × G) × (G × G) => π (p.1 + p.2)) ∘ sw) = Hvar Ω4 S := by
      congr 1; funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      dsimp only [𝒳                  , sw, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Prod.fst_add, Prod.snd_add]; abel
    rw [ht1, ht2, ht3, ht4]
  have hI_WU_le : Icond Ω4 W U S ≤ 6 * η * k := by
    rw [hmap12, hmap21, hI2_eq] at hE2
    linarith
  have hdUU_le : ruzsaDist (X₁.conv X₂) (X₁.conv X₂) ≤ 2 * k := by
    rw [hmap12, hmap21, hI2_eq] at hE2
    have h1 : 0 ≤ ruzsaDistCondIndep (X₁.prod X₂) Prod.fst π (X₂.prod X₁) Prod.fst π := by
      unfold ruzsaDistCondIndep
      refine 𝒾                 fun z _ => 𝒾                 fun w _ => ?_
      split_ifs with hzw
      · exact mul_nonneg (mul_nonneg hzw.1.le hzw.2.le) (ruzsaDist_nonneg _ _)
      · exact le_rfl
    have h2 : 0 ≤ Icond Ω4 W U S := Icond_nonneg Ω4 W U S
    linarith
  -- =========================================================
  -- EQUATION (E3): Fibring on (X₁ × X₁) and (X₂ × X₂)
  -- =========================================================
  set s : ℝ := ruzsaDist X₁ X₁ + ruzsaDist X₂ X₂
  have hs_ge : 2 * (1 - η) * k ≤ s := by linarith
  have hs_le : s ≤ 4 * k := by linarith
  have hE3 := fibring_eq π (X₁.prod X₁) (X₂.prod X₂)
  rw [hruzsa_prod, hcond_fst] at hE3
  have hdVV_ge : k - (3 / 2) * η * s ≤ ruzsaDist (X₁.conv X₁) (X₂.conv X₂) := by
    have h1 := hmin_pair (X₁.conv X₁) (X₂.conv X₂)
    have h2 := ruzsaDist_conv_left_le X₁ X₁
    have h3 := ruzsaDist_conv_left_le X₂ X₂
    have hsum : ruzsaDist X₁ (X₁.conv X₁) + ruzsaDist X₂ (X₂.conv X₂) ≤ (3 / 2) * s := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum hη_pos.le
    have hring : η * ((3 / 2) * s) = (3 / 2) * η * s := by ring
    rw [hring] at hm
    exact sub_le_comm.mp (le_trans h1 hm)
  have hcond_X11_ge : k - (3 / 2) * η * s ≤
      ruzsaDistCondIndep (X₁.prod X₁) Prod.fst π (X₂.prod X₂) Prod.fst π := by
    have hmin_c := min_condIndep_of_pair hmin_pair (X₁.prod X₁) Prod.fst π (X₂.prod X₂) Prod.fst π
    have hb1 : ruzsaDistCondR X₁ (X₁.prod X₁) Prod.fst π ≤ (3 / 2) * ruzsaDist X₁ X₁ := by
      have hle := ruzsaDistCondR_le X₁ (X₁.prod X₁) Prod.fst π
      rw [Dist.map_fst_prod] at hle
      have hH1 : Hvar (X₁.prod X₁) Prod.fst = H X₁ := Hvar_prod_fst X₁ X₁
      have hHc : Hcond (X₁.prod X₁) Prod.fst π = 2 * H X₁ - H (X₁.conv X₁) := by
        unfold Hcond
        have hpair : Hvar (X₁.prod X₁) (fun ω => (ω.1, π ω)) = H X₁ + H X₁ := by
          let e : G × G ≃ G × G :=
            { toFun := fun q => (q.1, q.1 + q.2)
              invFun := fun q => (q.1, q.1 + q.2)
              left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
              right_inv := fun ⟨a, r⟩ => by simp [add_add_cancel_left_z2] }
          have h := Hvar_comp_equiv (X₁.prod X₁) id e
          unfold Hvar at h; rw [Dist.map_id, H_prod] at h; exact h
        rw [hpair]; change H X₁ + H X₁ - H (X₁.conv X₁) = _; ring
      unfold ruzsaDist at *
      linarith
    have hb2 : ruzsaDistCondR X₂ (X₂.prod X₂) Prod.fst π ≤ (3 / 2) * ruzsaDist X₂ X₂ := by
      have hle := ruzsaDistCondR_le X₂ (X₂.prod X₂) Prod.fst π
      rw [Dist.map_fst_prod] at hle
      have hH2 : Hvar (X₂.prod X₂) Prod.fst = H X₂ := Hvar_prod_fst X₂ X₂
      have hHc : Hcond (X₂.prod X₂) Prod.fst π = 2 * H X₂ - H (X₂.conv X₂) := by
        unfold Hcond
        have hpair : Hvar (X₂.prod X₂) (fun ω => (ω.1, π ω)) = H X₂ + H X₂ := by
          let e : G × G ≃ G × G :=
            { toFun := fun q => (q.1, q.1 + q.2)
              invFun := fun q => (q.1, q.1 + q.2)
              left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
              right_inv := fun ⟨a, r⟩ => by simp [add_add_cancel_left_z2] }
          have h := Hvar_comp_equiv (X₂.prod X₂) id e
          unfold Hvar at h; rw [Dist.map_id, H_prod] at h; exact h
        rw [hpair]; change H X₂ + H X₂ - H (X₂.conv X₂) = _; ring
      unfold ruzsaDist at *
      linarith
    have hsum : ruzsaDistCondR X₁ (X₁.prod X₁) Prod.fst π +
        ruzsaDistCondR X₂ (X₂.prod X₂) Prod.fst π ≤ (3 / 2) * s := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum hη_pos.le
    have hring : η * ((3 / 2) * s) = (3 / 2) * η * s := by ring
    rw [hring] at hm
    exact sub_le_comm.mp (le_trans hmin_c hm)
  -- Identify Icond in hE3 with Icond Ω4 U V S:
  have hI3_eq : Icond ((X₁.prod X₁).prod (X₂.prod X₂))
      (fun p => p.1 + p.2) (fun p => (π p.1, π p.2)) (fun p => π (p.1 + p.2)) =
      Icond Ω4 U V S := by
    let tr : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl
        right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
    have hmap_tr : Ω4.map tr = (X₁.prod X₁).prod (X₂.prod X₂) := by
      refine Dist.ext fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ?_
      rw [Dist.map_apply, 𝒬                ]
      rw [𝒪                    ((a, b), (c, d))]
      · dsimp only [tr, Equiv.coe_fn_mk]; rw [if_pos rfl]; dsimp only [Ω4, Dist.prod_apply]; ring
      · intro p _ hne
        have : tr p ≠ ((a, c), (b, d)) := fun h => hne (by
          rcases p with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
          dsimp only [tr, Equiv.coe_fn_mk] at h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
        rw [if_neg this]
      · intro h; exact (h (𝒜               _)).elim
    unfold Icond
    rw [← hmap_tr, Hvar_map, Hvar_map, Hvar_map, Hvar_map]
    have ht1 : Hvar Ω4 ((fun p : (G × G) × (G × G) => (p.1 + p.2, π (p.1 + p.2))) ∘ tr) =
        Hvar Ω4 (fun p => (U p, S p)) := by
      have hfun : ((fun p : (G × G) × (G × G) => (p.1 + p.2, π (p.1 + p.2))) ∘ tr) =
          (fun q : G × G => ((q.1, q.1 + q.2), q.2)) ∘ (fun p => (U p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, U, S, Prod.snd_add]; symm
          calc a + b + (a + b + c + d) = c + d + (a + a) + (b + b) := by abel
               _ = c + d := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add]; abel
      rw [hfun]
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
    have ht2 : Hvar Ω4 ((fun p : (G × G) × (G × G) => ((π p.1, π p.2), π (p.1 + p.2))) ∘ tr) =
        Hvar Ω4 (fun p => (V p, S p)) := by
      have hfun : ((fun p : (G × G) × (G × G) => ((π p.1, π p.2), π (p.1 + p.2))) ∘ tr) =
          (fun q : G × G => ((q.1, q.1 + q.2), q.2)) ∘ (fun p => (V p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, V, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; symm
          calc a + c + (a + b + c + d) = b + d + (a + a) + (c + c) := by abel
               _ = b + d := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add]; abel
      rw [hfun]
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
    have ht3 : Hvar Ω4 ((fun p : (G × G) × (G × G) => (p.1 + p.2, (π p.1, π p.2), π (p.1 + p.2))) ∘ tr) =
        Hvar Ω4 (fun p => (U p, V p, S p)) := by
      have hfun : ((fun p : (G × G) × (G × G) => (p.1 + p.2, (π p.1, π p.2), π (p.1 + p.2))) ∘ tr) =
          (fun q : G × G × G => ((q.1, q.1 + q.2.2), (q.2.1, q.2.1 + q.2.2), q.2.2)) ∘
            (fun p => (U p, V p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) ?_)
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, U, S, Prod.snd_add]; symm
          calc a + b + (a + b + c + d) = c + d + (a + a) + (b + b) := by abel
               _ = c + d := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, V, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; symm
          calc a + c + (a + b + c + d) = b + d + (a + a) + (c + c) := by abel
               _ = b + d := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
        · dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Prod.snd_add]; abel
      rw [hfun]
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h =>
        Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1 (Prod.mk.inj (Prod.mk.inj h).2).2))
    have ht4 : Hvar Ω4 ((fun p : (G × G) × (G × G) => π (p.1 + p.2)) ∘ tr) = Hvar Ω4 S := by
      congr 1; funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      dsimp only [𝒳                  , tr, Equiv.coe_fn_mk, S, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Prod.fst_add, Prod.snd_add]; abel
    rw [ht1, ht2, ht3, ht4]
  have hI_UV_le : Icond Ω4 U V S ≤ 3 * η * s := by
    rw [hI3_eq] at hE3
    change ruzsaDist (X₁.conv X₁) (X₂.conv X₂) +
      ruzsaDistCondIndep (X₁.prod X₁) Prod.fst π (X₂.prod X₂) Prod.fst π +
      Icond Ω4 U V S = k + k at hE3
    have hring : (3 / 2) * η * s + (3 / 2) * η * s = 3 * η * s := by ring
    rw [← hring]
    linarith only [hE3, hdVV_ge, hcond_X11_ge]
  have hdVV_le : ruzsaDist (X₁.conv X₁) (X₂.conv X₂) ≤ 2 * k := by
    rw [hI3_eq] at hE3
    change ruzsaDist (X₁.conv X₁) (X₂.conv X₂) +
      ruzsaDistCondIndep (X₁.prod X₁) Prod.fst π (X₂.prod X₂) Prod.fst π +
      Icond Ω4 U V S = k + k at hE3
    have h1 : 0 ≤ ruzsaDistCondIndep (X₁.prod X₁) Prod.fst π (X₂.prod X₂) Prod.fst π := by
      unfold ruzsaDistCondIndep
      refine 𝒾                 fun z _ => 𝒾                 fun w _ => ?_
      split_ifs with hzw
      · exact mul_nonneg (mul_nonneg hzw.1.le hzw.2.le) (ruzsaDist_nonneg _ _)
      · exact le_rfl
    have h2 : 0 ≤ Icond Ω4 U V S := Icond_nonneg Ω4 U V S
    linarith
  -- =========================================================
  -- SYMMETRY: swapping X₂ ↔ X̃₂ preserves Ω4, fixes V and S, swaps U ↔ W!
  -- =========================================================
  let sym2 : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
    { toFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
  have hmap_sym2 : Ω4.map sym2 = Ω4 := by
    refine Dist.ext fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ?_
    rw [Dist.map_apply, 𝒬                ]
    rw [𝒪                    ((a, d), (c, b))]
    · dsimp only [sym2, Equiv.coe_fn_mk]; rw [if_pos rfl]; dsimp only [Ω4, Dist.prod_apply]; ring
    · intro p _ hne
      have : sym2 p ≠ ((a, b), (c, d)) := fun h => hne (by
        rcases p with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
        dsimp only [sym2, Equiv.coe_fn_mk] at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
      rw [if_neg this]
    · intro h; exact (h (𝒜               _)).elim
  have hH_WS_eq_US : Hcond Ω4 W S = Hcond Ω4 U S := by
    unfold Hcond
    have h1 : Hvar Ω4 (fun p => (W p, S p)) = Hvar Ω4 (fun p => (U p, S p)) := by
      conv_rhs => rw [← hmap_sym2, Hvar_map]
      congr 1; funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      refine Prod.ext rfl ?_
      dsimp only [𝒳                  , sym2, Equiv.coe_fn_mk, S]; abel
    rw [h1]
  have hI_VW_eq_UV : Icond Ω4 V W S = Icond Ω4 U V S := by
    unfold Icond
    have h1 : Hvar Ω4 (fun p => (W p, S p)) = Hvar Ω4 (fun p => (U p, S p)) := by
      conv_rhs => rw [← hmap_sym2, Hvar_map]
      congr 1; funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      refine Prod.ext rfl ?_; dsimp only [𝒳                  , sym2, Equiv.coe_fn_mk, S]; abel
    have h2 : Hvar Ω4 (fun p => (V p, W p, S p)) = Hvar Ω4 (fun p => (U p, V p, S p)) := by
      conv_rhs => rw [← hmap_sym2, Hvar_map]
      have hfun : ((fun p => (U p, V p, S p)) ∘ sym2) =
          (fun q : G × G × G => (q.2.1, q.1, q.2.2)) ∘ (fun p => (V p, W p, S p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [𝒳                  , sym2, Equiv.coe_fn_mk, S]; abel
      rw [hfun]
      symm
      exact Hvar_comp_inj _ _ _ (fun _ _ _ _ h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h2 with ⟨h21, h22⟩
        exact Prod.ext h21 (Prod.ext h1 h22))
    rw [h1, h2]; ring
  -- =========================================================
  -- MARGINAL & CONDITIONAL ENTROPIES ON Ω4
  -- =========================================================
  have hΩ4_U : Ω4.map U = X₁.conv X₂ := by
    have : U = (fun q : G × G => q.1 + q.2) ∘ Prod.fst := rfl
    rw [this, ← Dist.map_comp, Dist.map_fst_prod]; rfl
  have hΩ4_W : Ω4.map W = X₁.conv X₂ := by
    have h := congrArg (fun d : Dist _ => d.map U) hmap_sym2
    rw [Dist.map_comp] at h
    have hUW : U ∘ sym2 = W := rfl
    rw [hUW] at h
    exact h.trans hΩ4_U
  have hΩ4_V : Ω4.map V = X₁.conv X₁ := by
    refine Dist.ext fun z => ?_
    rw [Dist.map_apply, 𝒬                , 𝒦                    ]
    simp_rw [𝒦                    , Dist.conv_apply]
    refine 𝒞                rfl fun a _ => ?_
    have hinner : ∀ b : G, (∑ c : G, ∑ d : G, if a + c = z then Ω4.p ((a, b), (c, d)) else 0) =
        X₂.p b * (X₁.p a * X₁.p (z + a)) := by
      intro b
      rw [𝒪                    (z + a)]
      · have ha : a + (z + a) = z := by rw [add_comm z a, add_add_cancel_left_z2]
        have hpull : (∑ d : G, if a + (z + a) = z then Ω4.p ((a, b), (z + a, d)) else 0) =
            (X₂.p b * (X₁.p a * X₁.p (z + a))) * ∑ d : G, X₂.p d := by
          rw [𝒱             ]
          refine 𝒞                rfl fun d _ => ?_
          rw [if_pos ha]; dsimp only [Ω4, Dist.prod_apply]; ring
        rw [hpull, X₂.sum_eq_one, mul_one]
      · intro c _ hc
        have hne : a + c ≠ z := fun he => hc (by rw [← he, add_comm a c, add_add_cancel_right_z2])
        simp [hne]
      · intro h; exact (h (𝒜               _)).elim
    have hsum_b : (∑ b : G, ∑ c : G, ∑ d : G, if V ((a, b), (c, d)) = z then Ω4.p ((a, b), (c, d)) else 0) =
        ∑ b : G, X₂.p b * (X₁.p a * X₁.p (z + a)) :=
      𝒞                rfl fun b _ => hinner b
    rw [hsum_b, ← 𝒰             , X₂.sum_eq_one, one_mul]
  have hΩ4_S : Ω4.map S = (X₁.conv X₂).conv (X₁.conv X₂) := by
    have h1 : S = (fun q : G × G => q.1 + q.2) ∘ (fun p => (U p, U' p)) := by
      funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp only [𝒳                  , U, U', S]; abel
    have hUU' : Ω4.map (fun p => (U p, U' p)) = (X₁.conv X₂).prod (X₁.conv X₂) := by
      refine Dist.ext fun ⟨u₁, u₂⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    , Dist.prod_apply, Dist.conv_apply]
      rw [𝒰             ]
      refine 𝒞                rfl fun a _ => ?_
      rw [𝒪                    (u₁ + a)]
      · have ha : a + (u₁ + a) = u₁ := by rw [add_comm u₁ a, add_add_cancel_left_z2]
        rw [𝒱             ]
        refine 𝒞                rfl fun c _ => ?_
        rw [𝒪                    (u₂ + c)]
        · have hc : c + (u₂ + c) = u₂ := by rw [add_comm u₂ c, add_add_cancel_left_z2]
          simp only [U, U', ha, hc, ↓reduceIte, Ω4, Dist.prod_apply]
        · intro d _ hd
          have hne : c + d ≠ u₂ := fun h => hd (by rw [← h, add_comm c d, add_add_cancel_right_z2])
          simp [U', hne]
        · intro h; exact (h (𝒜               _)).elim
      · intro b _ hb
        have hne : a + b ≠ u₁ := fun h => hb (by rw [← h, add_comm a b, add_add_cancel_right_z2])
        simp [U, hne]
      · intro h; exact (h (𝒜               _)).elim
    rw [h1, ← Dist.map_comp, hUU']; rfl
  have hΩ4_S_VV : Ω4.map S = (X₁.conv X₁).conv (X₂.conv X₂) := by
    have h1 : S = (fun q : G × G => q.1 + q.2) ∘ (fun p => (V p, V' p)) := by
      funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp only [𝒳                  , V, V', S]; abel
    have hVV' : Ω4.map (fun p => (V p, V' p)) = (X₁.conv X₁).prod (X₂.conv X₂) := by
      refine Dist.ext fun ⟨v₁, v₂⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    , Dist.prod_apply, Dist.conv_apply]
      rw [𝒰             ]
      refine 𝒞                rfl fun a _ => ?_
      rw [𝒱             ]
      refine 𝒞                rfl fun b _ => ?_
      rw [𝒪                    (v₁ + a)]
      · have ha : a + (v₁ + a) = v₁ := by rw [add_comm v₁ a, add_add_cancel_left_z2]
        rw [𝒪                    (v₂ + b)]
        · have hb : b + (v₂ + b) = v₂ := by rw [add_comm v₂ b, add_add_cancel_left_z2]
          simp only [V, V', ha, hb, ↓reduceIte, Ω4, Dist.prod_apply]; ring
        · intro d _ hd
          have hne : b + d ≠ v₂ := fun h => hd (by rw [← h, add_comm b d, add_add_cancel_right_z2])
          simp [V', hne]
        · intro h; exact (h (𝒜               _)).elim
      · intro c _ hc
        have hne : a + c ≠ v₁ := fun h => hc (by rw [← h, add_comm a c, add_add_cancel_right_z2])
        simp [V, hne]
      · intro h; exact (h (𝒜               _)).elim
    rw [h1, ← Dist.map_comp, hVV']; rfl
  -- Compute H(U | S) and H(V | S):
  have hH_US : Hcond Ω4 U S = 2 * H (X₁.conv X₂) - Hvar Ω4 S := by
    unfold Hcond
    congr 1
    have he : Hvar Ω4 (fun p => (U p, S p)) = Hvar Ω4 (fun p => (U p, U' p)) := by
      let e : G × G ≃ G × G :=
        { toFun := fun q => (q.1, q.1 + q.2)
          invFun := fun q => (q.1, q.1 + q.2)
          left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
          right_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2] }
      have hfun : (fun p => (U p, S p)) = e ∘ (fun p => (U p, U' p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; refine Prod.ext rfl ?_
        dsimp only [𝒳                  , e, Equiv.coe_fn_mk, U, U', S]; abel
      rw [hfun, Hvar_comp_equiv]
    rw [he]
    have hUU' : Ω4.map (fun p => (U p, U' p)) = (X₁.conv X₂).prod (X₁.conv X₂) := by
      refine Dist.ext fun ⟨u₁, u₂⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    , Dist.prod_apply, Dist.conv_apply]
      rw [𝒰             ]
      refine 𝒞                rfl fun a _ => ?_
      rw [𝒪                    (u₁ + a)]
      · have ha : a + (u₁ + a) = u₁ := by rw [add_comm u₁ a, add_add_cancel_left_z2]
        rw [𝒱             ]
        refine 𝒞                rfl fun c _ => ?_
        rw [𝒪                    (u₂ + c)]
        · have hc : c + (u₂ + c) = u₂ := by rw [add_comm u₂ c, add_add_cancel_left_z2]
          simp only [U, U', ha, hc, ↓reduceIte, Ω4, Dist.prod_apply]
        · intro d _ hd
          have hne : c + d ≠ u₂ := fun h => hd (by rw [← h, add_comm c d, add_add_cancel_right_z2])
          simp [U', hne]
        · intro h; exact (h (𝒜               _)).elim
      · intro b _ hb
        have hne : a + b ≠ u₁ := fun h => hb (by rw [← h, add_comm a b, add_add_cancel_right_z2])
        simp [U, hne]
      · intro h; exact (h (𝒜               _)).elim
    unfold Hvar; rw [hUU', H_prod]; ring
  have hH_VS : Hcond Ω4 V S = H (X₁.conv X₁) + H (X₂.conv X₂) - Hvar Ω4 S := by
    unfold Hcond
    congr 1
    have he : Hvar Ω4 (fun p => (V p, S p)) = Hvar Ω4 (fun p => (V p, V' p)) := by
      let e : G × G ≃ G × G :=
        { toFun := fun q => (q.1, q.1 + q.2)
          invFun := fun q => (q.1, q.1 + q.2)
          left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2]
          right_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_left_z2] }
      have hfun : (fun p => (V p, S p)) = e ∘ (fun p => (V p, V' p)) := by
        funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; refine Prod.ext rfl ?_
        dsimp only [𝒳                  , e, Equiv.coe_fn_mk, V, V', S]; abel
      rw [hfun, Hvar_comp_equiv]
    rw [he]
    have hVV' : Ω4.map (fun p => (V p, V' p)) = (X₁.conv X₁).prod (X₂.conv X₂) := by
      refine Dist.ext fun ⟨v₁, v₂⟩ => ?_
      rw [Dist.map_apply, 𝒬                , 𝒦                    ]
      simp_rw [𝒦                    , Dist.prod_apply, Dist.conv_apply]
      rw [𝒰             ]
      refine 𝒞                rfl fun a _ => ?_
      rw [𝒱             ]
      refine 𝒞                rfl fun b _ => ?_
      rw [𝒪                    (v₁ + a)]
      · have ha : a + (v₁ + a) = v₁ := by rw [add_comm v₁ a, add_add_cancel_left_z2]
        rw [𝒪                    (v₂ + b)]
        · have hb : b + (v₂ + b) = v₂ := by rw [add_comm v₂ b, add_add_cancel_left_z2]
          simp only [V, V', ha, hb, ↓reduceIte, Ω4, Dist.prod_apply]; ring
        · intro d _ hd
          have hne : b + d ≠ v₂ := fun h => hd (by rw [← h, add_comm b d, add_add_cancel_right_z2])
          simp [V', hne]
        · intro h; exact (h (𝒜               _)).elim
      · intro c _ hc
        have hne : a + c ≠ v₁ := fun h => hc (by rw [← h, add_comm a c, add_add_cancel_right_z2])
        simp [V, hne]
      · intro h; exact (h (𝒜               _)).elim
    unfold Hvar; rw [hVV', H_prod]
  have hH_US_sub_VS : Hcond Ω4 U S - Hcond Ω4 V S = 2 * k - s := by
    rw [hH_US, hH_VS]
    dsimp only [s, k]; unfold ruzsaDist; ring
  -- =========================================================
  -- UPPER BOUND via entropic_bsg_cond on (V, W) conditioned on S!
  -- =========================================================
  have hVW_sum : ∀ p, V p + W p = U p + S p := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    dsimp only [V, W, U, S]
    calc a + c + (a + d) = c + d + (a + a) := by abel
         _ = c + d := by rw [add_self_zero, add_zero]
         _ = c + d + (a + a) + (b + b) := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
         _ = a + b + (a + b + c + d) := by abel
  have hbsg := entropic_bsg_cond Ω4 V W S
  -- Re-index (V + W, S) to (U, S) via the bijection (q₁, q₂) ↦ (q₁ + q₂, q₂):
  have hsame_eq : ruzsaDistCondSame Ω4 V W (fun p => (V p + W p, S p)) =
      ruzsaDistCondSame Ω4 V W (fun p => (U p, S p)) := by
    unfold ruzsaDistCondSame
    refine 𝓎              (fun q _ => (q.1 + q.2, q.2)) (fun _ _ => 𝒜               _) ?_ ?_ ?_
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, rfl⟩
      have := congrArg (· + b₁) h1
      simpa [add_add_cancel_right_z2] using this
    · intro ⟨u, z⟩ _
      exact ⟨(u + z, z), 𝒜               _, by simp [add_add_cancel_right_z2]⟩
    · intro ⟨a, b⟩ _
      have hprob : (Ω4.map fun p => (V p + W p, S p)).p (a, b) =
          (Ω4.map fun p => (U p, S p)).p (a + b, b) := by
        rw [Dist.map_apply, Dist.map_apply, 𝒬                , 𝒬                ]
        refine 𝒞                rfl fun p _ => ?_
        have hiff : (V p + W p, S p) = (a, b) ↔ (U p, S p) = (a + b, b) := by
          rw [hVW_sum p, Prod.mk.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, rfl⟩; exact ⟨by rw [← h1, add_add_cancel_right_z2], rfl⟩
          · rintro ⟨h1, rfl⟩; exact ⟨by rw [h1, add_add_cancel_right_z2], rfl⟩
        by_cases h : (V p + W p, S p) = (a, b)
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      by_cases hpos : 0 < (Ω4.map fun p => (V p + W p, S p)).p (a, b)
      · have hpos' : 0 < (Ω4.map fun p => (U p, S p)).p (a + b, b) := by rwa [← hprob]
        rw [dif_pos hpos, dif_pos hpos', hprob]
        have hcond_eq : Ω4.cond (fun p => (V p + W p, S p)) (a, b) hpos =
            Ω4.cond (fun p => (U p, S p)) (a + b, b) hpos' := by
          refine Dist.ext fun p => ?_
          dsimp only [Dist.cond]
          rw [hprob]
          have hiff : (V p + W p, S p) = (a, b) ↔ (U p, S p) = (a + b, b) := by
            rw [hVW_sum p, Prod.mk.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨h1, rfl⟩; exact ⟨by rw [← h1, add_add_cancel_right_z2], rfl⟩
            · rintro ⟨h1, rfl⟩; exact ⟨by rw [h1, add_add_cancel_right_z2], rfl⟩
          by_cases h : (V p + W p, S p) = (a, b)
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        rw [hcond_eq]
      · have hpos' : ¬ 0 < (Ω4.map fun p => (U p, S p)).p (a + b, b) := by rwa [← hprob]
        rw [dif_neg hpos, dif_neg hpos']
  have hH_VWS_eq_US : Hcond Ω4 (fun p => V p + W p) S = Hcond Ω4 U S := by
    unfold Hcond
    congr 1
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1 + q.2, q.2)
        invFun := fun q => (q.1 + q.2, q.2)
        left_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_right_z2]
        right_inv := fun ⟨a, b⟩ => by simp [add_add_cancel_right_z2] }
    have hfun : (fun p => (V p + W p, S p)) = e ∘ (fun p => (U p, S p)) := by
      funext p; exact Prod.ext (hVW_sum p) rfl
    rw [hfun, Hvar_comp_equiv]
  have hupper : ruzsaDistCondSame Ω4 V W (fun p => (U p, S p)) ≤ 38 * η * k := by
    rw [hsame_eq, hH_VWS_eq_US, hH_WS_eq_US, hI_VW_eq_UV] at hbsg
    have hstep1 : ruzsaDistCondSame Ω4 V W (fun p => (U p, S p)) ≤
        3 * Icond Ω4 U V S + (Hcond Ω4 U S - Hcond Ω4 V S) := by linarith
    rw [hH_US_sub_VS] at hstep1
    nlinarith [hI_UV_le, hs_ge, hs_le, hη_pos, hk_nn]
  -- =========================================================
  -- LOWER BOUND via hmin_condSame + ruzsaDistCondR_le!
  -- =========================================================
  have hlower_raw := min_condSame_of_pair hmin_pair Ω4 V W (fun p => (U p, S p))
  -- Bound d[X₁ ; V | (U, S)] ≤ (5 + 6 η) k:
  have hd_X1_VUS : ruzsaDistCondR X₁ Ω4 V (fun p => (U p, S p)) ≤ (5 + 6 * η) * k := by
    have h1 := ruzsaDistCondR_le X₁ Ω4 V (fun p => (U p, S p))
    rw [hΩ4_V] at h1
    have hdX1V : ruzsaDist X₁ (X₁.conv X₁) ≤ 3 * k := by
      have := ruzsaDist_conv_left_le X₁ X₁
      linarith
    have hHV : Hvar Ω4 V = H (X₁.conv X₁) := by unfold Hvar; rw [hΩ4_V]
    -- H(V) - H(V | U, S) = (H(V) - H(V | S)) + I(U ; V | S):
    have hdrop : Hvar Ω4 V - Hcond Ω4 V (fun p => (U p, S p)) =
        (Hvar Ω4 V - Hcond Ω4 V S) + Icond Ω4 U V S := by
      unfold Hcond Icond
      have h3 : Hvar Ω4 (fun p => (V p, U p, S p)) = Hvar Ω4 (fun p => (U p, V p, S p)) := by
        let e : G × G × G ≃ G × G × G :=
          { toFun := fun q => (q.2.1, q.1, q.2.2)
            invFun := fun q => (q.2.1, q.1, q.2.2)
            left_inv := fun ⟨a, b, c⟩ => rfl
            right_inv := fun ⟨a, b, c⟩ => rfl }
        have := Hvar_comp_equiv Ω4 (fun p => (U p, V p, S p)) e
        exact this
      linarith
    have hIVS : Hvar Ω4 V - Hcond Ω4 V S ≤ 4 * k := by
      rw [hHV, hH_VS]
      have hHS : Hvar Ω4 S = H ((X₁.conv X₁).conv (X₂.conv X₂)) := by unfold Hvar; rw [hΩ4_S_VV]
      rw [hHS]
      have hdiffH : |H X₁ - H X₂| ≤ 2 * k := abs_H_sub_le_two_ruzsaDist X₁ X₂
      have hdiffH1 : H X₁ - H X₂ ≤ 2 * k := (abs_le.mp hdiffH).2
      have hd_def : ruzsaDist (X₁.conv X₁) (X₂.conv X₂) =
          H ((X₁.conv X₁).conv (X₂.conv X₂)) - (1 / 2) * H (X₁.conv X₁) - (1 / 2) * H (X₂.conv X₂) := rfl
      have hHV1 : H (X₁.conv X₁) = ruzsaDist X₁ X₁ + H X₁ := by unfold ruzsaDist; ring
      have hHV2 : H (X₂.conv X₂) = ruzsaDist X₂ X₂ + H X₂ := by unfold ruzsaDist; ring
      have hd22_nn : 0 ≤ ruzsaDist X₂ X₂ := ruzsaDist_nonneg X₂ X₂
      linarith
    have hIUV_le : Icond Ω4 U V S ≤ 12 * η * k := by
      have hm := mul_le_mul_of_nonneg_left hs_le (show 0 ≤ 3 * η by linarith)
      have hring : 3 * η * (4 * k) = 12 * η * k := by ring
      linarith [hI_UV_le, hm, hring]
    linarith [h1, hdX1V, hdrop, hIVS, hIUV_le]
  -- Bound d[X₂ ; W | (U, S)] ≤ (3 + 3 η) k:
  have hd_X2_WUS : ruzsaDistCondR X₂ Ω4 W (fun p => (U p, S p)) ≤ (3 + 3 * η) * k := by
    have h1 := ruzsaDistCondR_le X₂ Ω4 W (fun p => (U p, S p))
    rw [hΩ4_W] at h1
    have hdX2W : ruzsaDist X₂ (X₁.conv X₂) ≤ 2 * k := by
      have h2 := ruzsaDist_conv_right_le X₁ X₂
      have hdiff := (abs_le.mp (abs_H_sub_le_two_ruzsaDist X₁ X₂)).1
      linarith
    have hHW : Hvar Ω4 W = H (X₁.conv X₂) := by unfold Hvar; rw [hΩ4_W]
    have hdrop : Hvar Ω4 W - Hcond Ω4 W (fun p => (U p, S p)) =
        (Hvar Ω4 W - Hcond Ω4 W S) + Icond Ω4 W U S := by
      unfold Hcond Icond; ring
    have hIWS : Hvar Ω4 W - Hcond Ω4 W S ≤ 2 * k := by
      rw [hHW, hH_WS_eq_US, hH_US]
      have hHS : Hvar Ω4 S = H ((X₁.conv X₂).conv (X₁.conv X₂)) := by unfold Hvar; rw [hΩ4_S]
      rw [hHS]
      have hd_def : ruzsaDist (X₁.conv X₂) (X₁.conv X₂) =
          H ((X₁.conv X₂).conv (X₁.conv X₂)) - H (X₁.conv X₂) := by unfold ruzsaDist; ring
      linarith
    linarith [h1, hdX2W, hdrop, hIWS, hI_WU_le]
  -- Combine lower and upper bounds: (1 - 46 η - 9 η²) k ≤ 0 with η = 1/50!
  have hcomb : (1 - 46 * η - 9 * η ^ 2) * k ≤ 0 := by
    have hsum_d : ruzsaDistCondR X₁ Ω4 V (fun p => (U p, S p)) +
        ruzsaDistCondR X₂ Ω4 W (fun p => (U p, S p)) ≤ (8 + 9 * η) * k := by
      linarith [hd_X1_VUS, hd_X2_WUS]
    have hm := mul_le_mul_of_nonneg_left hsum_d hη_pos.le
    have hring : (1 - 46 * η - 9 * η ^ 2) * k = k - 38 * η * k - η * ((8 + 9 * η) * k) := by ring
    linarith [hupper, hlower_raw, hm, hring]
  have hpos_coeff : 0 < 1 - 46 * η - 9 * η ^ 2 := by norm_num [η]
  have hk_le : k ≤ 0 := nonpos_of_mul_nonpos_right hcomb hpos_coeff
  exact le_antisymm hk_le hk_nn

open Classical in
/-- Entropic PFR Theorem (Gowers–Green–Manners–Tao) over any finite elementary abelian 2-group. -/
theorem entropic_pfr (X₁₀ X₂₀ : Dist G) :
    ∃ (Hsub : AddSubgroup G) (hH : (𝒥.filter           fun g : G => g ∈ Hsub).Nonempty),
      ruzsaDist X₁₀ (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub) hH) +
      ruzsaDist X₂₀ (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub) hH) ≤
        54 * ruzsaDist X₁₀ X₂₀ := by
  obtain ⟨X₁, X₂, hmin⟩ := exists_tau_minimizer X₁₀ X₂₀
  have h0 : ruzsaDist X₁ X₂ = 0 := minimizer_ruzsaDist_eq_zero X₁₀ X₂₀ X₁ X₂ hmin
  obtain ⟨Hsub, hH, hd1, hd2⟩ := exists_subgroup_of_ruzsaDist_eq_zero X₁ X₂ h0
  refine ⟨Hsub, hH, ?_⟩
  have hle := hmin X₁₀ X₂₀
  unfold tauFn at hle
  have htr1 := ruzsaDist_triangle X₁₀ X₁ (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub) hH)
  have htr2 := ruzsaDist_triangle X₂₀ X₂ (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub) hH)
  have hd11 : ruzsaDist X₁₀ X₁₀ ≤ 2 * ruzsaDist X₁₀ X₂₀ := by
    have := ruzsaDist_triangle X₁₀ X₂₀ X₁₀
    rw [ruzsaDist_comm X₂₀ X₁₀] at this; linarith
  have hd22 : ruzsaDist X₂₀ X₂₀ ≤ 2 * ruzsaDist X₁₀ X₂₀ := by
    have := ruzsaDist_triangle X₂₀ X₁₀ X₂₀
    rw [ruzsaDist_comm X₂₀ X₁₀] at this; linarith
  linarith

open Classical in
/-- Direct dense-coset extraction from small Ruzsa distance between `U_S` and `U_H`. -/
lemma exists_dense_coset_of_ruzsaDist (S : Finset G) (hS : S.Nonempty) (Hsub : AddSubgroup G)
    (D : ℝ) (hD : ruzsaDist (Dist.uniform S hS)
      (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub)
        ⟨0, 𝒢.mpr                 ⟨𝒜               0, Hsub.zero_mem⟩⟩) ≤ D) :
    let SH := 𝒥.filter           fun g : G => g ∈ Hsub
    (SH.card : ℝ) ≤ 𝓖        (2 * D) * (S.card : ℝ) ∧
    ∃ c : G, 𝓖        (-(2 * D)) * (S.card : ℝ) ≤ ((S.filter fun x => x + c ∈ Hsub).card : ℝ) := by
  intro SH
  set hH : SH.Nonempty := ⟨0, 𝒢.mpr                 ⟨𝒜               0, Hsub.zero_mem⟩⟩
  set U_S := Dist.uniform S hS
  set U_H := Dist.uniform SH hH
  have hSpos : (0 : ℝ) < S.card := 𝓙.mpr            hS.card_pos
  have hHpos : (0 : ℝ) < SH.card := 𝓙.mpr            hH.card_pos
  have habs := abs_H_sub_le_two_ruzsaDist U_S U_H
  rw [H_uniform S hS, H_uniform SH hH] at habs
  have hlog_ratio1 : 𝒯        (SH.card : ℝ) - 𝒯        (S.card : ℝ) ≤ 2 * D := by
    linarith [(abs_le.mp habs).1]
  have hlog_ratio2 : 𝒯        (S.card : ℝ) - 𝒯        (SH.card : ℝ) ≤ 2 * D := by
    linarith [(abs_le.mp habs).2]
  have hH_le : (SH.card : ℝ) ≤ 𝓖        (2 * D) * (S.card : ℝ) := by
    have h := 𝓨.mpr               hlog_ratio1
    rw [𝔔           , 𝓐            hHpos, 𝓐            hSpos, div_le_iff₀ hSpos] at h
    exact h
  refine ⟨hH_le, ?_⟩
  -- Compute (U_S.conv U_H).p z = |S ∩ (z + H)| / (|S| * |H|):
  have hconv_val : ∀ z : G, (U_S.conv U_H).p z =
      ((S.filter fun x => x + z ∈ Hsub).card : ℝ) / ((S.card : ℝ) * (SH.card : ℝ)) := by
    intro z
    rw [Dist.conv_apply]
    have hterm : ∀ x : G, U_S.p x * U_H.p (z + x) =
        if x ∈ S ∧ x + z ∈ Hsub then ((S.card : ℝ) * (SH.card : ℝ))⁻¹ else 0 := by
      intro x
      dsimp only [U_S, U_H, Dist.uniform]
      by_cases hx : x ∈ S
      · by_cases hxz : x + z ∈ Hsub
        · have hmem : z + x ∈ SH := 𝒢.mpr                 ⟨𝒜               _, by rwa [add_comm]⟩
          rw [if_pos hx, if_pos hmem, if_pos ⟨hx, hxz⟩, mul_inv]
        · have hnot : z + x ∉ SH := fun h => hxz (by rw [add_comm]; exact (𝒢.mp                 h).2)
          rw [if_pos hx, if_neg hnot, mul_zero, if_neg (fun h => hxz h.2)]
      · rw [if_neg hx, zero_mul, if_neg (fun h => hx h.1)]
    simp_rw [hterm]
    rw [𝓍             , 𝒿                    , add_zero, 𝒽               , nsmul_eq_mul]
    have hfilt : (𝒥.filter           fun x : G => x ∈ S ∧ x + z ∈ Hsub) =
        S.filter fun x => x + z ∈ Hsub := by ext x; simp
    rw [hfilt, div_eq_mul_inv]
  -- Pick c ∈ G maximizing |S ∩ (c + H)|:
  obtain ⟨c, _, hc_max⟩ := 𝓌                       (𝒥           : Finset G)
    (fun z => (S.filter fun x => x + z ∈ Hsub).card) ⟨0, 𝒜               0⟩
  set M : ℕ := (S.filter fun x => x + c ∈ Hsub).card
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ := hS
    have hle := hc_max x₀ (𝒜               x₀)
    have hmem : x₀ ∈ S.filter fun x => x + x₀ ∈ Hsub :=
      𝒢.mpr                 ⟨hx₀, by rw [add_self_zero]; exact Hsub.zero_mem⟩
    exact lt_of_lt_of_le (𝓣.mpr               ⟨x₀, hmem⟩) hle
  have hM_rpos : (0 : ℝ) < M := 𝓙.mpr            hM_pos
  -- Lower bound H(U_S + U_H) ≥ - log(M / (|S| * |H|)) = log(|S| * |H| / M):
  have hH_conv_ge : 𝒯        ((S.card : ℝ) * (SH.card : ℝ) / (M : ℝ)) ≤ H (U_S.conv U_H) := by
    have hden : (0 : ℝ) < (S.card : ℝ) * (SH.card : ℝ) := mul_pos hSpos hHpos
    have hbound : ∀ z : G, (U_S.conv U_H).p z ≤ (M : ℝ) / ((S.card : ℝ) * (SH.card : ℝ)) := by
      intro z
      rw [hconv_val z]
      exact div_le_div_of_nonneg_right (𝓦.mpr           (hc_max z (𝒜               z))) hden.le
    have hlhs : 𝒯        ((S.card : ℝ) * (SH.card : ℝ) / (M : ℝ)) =
        ∑ z : G, (U_S.conv U_H).p z * (- 𝒯        ((M : ℝ) / ((S.card : ℝ) * (SH.card : ℝ)))) := by
      rw [← 𝒰             , (U_S.conv U_H).sum_eq_one, one_mul,
        𝓅            hden.ne' hM_rpos.ne', 𝓅            hM_rpos.ne' hden.ne']
      ring
    rw [hlhs]
    unfold H
    refine 𝒸                 fun z _ => ?_
    by_cases hz : (U_S.conv U_H).p z = 0
    · simp [hz]
    · have hzpos : 0 < (U_S.conv U_H).p z :=
        lt_of_le_of_ne ((U_S.conv U_H).nonneg z) (Ne.symm hz)
      have hlog : 𝒯        ((U_S.conv U_H).p z) ≤
          𝒯        ((M : ℝ) / ((S.card : ℝ) * (SH.card : ℝ))) :=
        𝓧               hzpos (hbound z)
      unfold 𝒩             
      nlinarith
  -- Compare with H(U_S + U_H) ≤ D + (1/2) log |S| + (1/2) log |SH|:
  have hH_conv_le : H (U_S.conv U_H) ≤ D + (1 / 2) * 𝒯        (S.card : ℝ) + (1 / 2) * 𝒯        (SH.card : ℝ) := by
    unfold ruzsaDist at hD
    rw [H_uniform S hS, H_uniform SH hH] at hD
    linarith
  have hlogM : 𝒯        ((S.card : ℝ) / (M : ℝ)) ≤ 2 * D := by
    have h1 : 𝒯        ((S.card : ℝ) * (SH.card : ℝ) / (M : ℝ)) =
        𝒯        (S.card : ℝ) + 𝒯        (SH.card : ℝ) - 𝒯        (M : ℝ) := by
      rw [𝓅            (mul_pos hSpos hHpos).ne' hM_rpos.ne', 𝓏            hSpos.ne' hHpos.ne']
    have h2 : 𝒯        ((S.card : ℝ) / (M : ℝ)) = 𝒯        (S.card : ℝ) - 𝒯        (M : ℝ) :=
      𝓅            hSpos.ne' hM_rpos.ne'
    linarith
  have hexp := 𝓨.mpr               hlogM
  rw [𝓐            (div_pos hSpos hM_rpos), div_le_iff₀ hM_rpos] at hexp
  refine ⟨c, ?_⟩
  have hpos_e : 0 < 𝓖        (2 * D) := 𝔖            _
  rw [𝓴           ]
  calc
    (𝓖        (2 * D))⁻¹ * (S.card : ℝ)
      ≤ (𝓖        (2 * D))⁻¹ * (𝓖        (2 * D) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hpos_e.le)
    _ = (M : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hpos_e.ne', one_mul]

end PFR

end MO123940

-- === MO123940/LinearExtraction.lean ===

/-!
# Linear Extraction from Entropic PFR for `mo-123940`

Combines:
1. BLR linearity testing when `ε ≥ 7 / 8`;
2. Entropic BSG + Entropic PFR + dense coset extraction + subgroup linear extraction
   + affine-to-linear hyperplane trick when `0 < ε < 7 / 8`.

Yields `k = 2000` for `OMA.S_mo_123940.main`.
-/

namespace MO123940

section LinearHelpers

/-- Every `AddSubgroup` of a `ZMod 2`-module is automatically a `ZMod 2`-submodule. -/
def addSubgroupToSubmodule {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (H : AddSubgroup M) : Submodule (ZMod 2) M where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' c x hx := by
    have hc : c = 0 ∨ c = 1 := by
      rcases c with ⟨val, hval⟩
      interval_cases val
      · left; rfl
      · right; rfl
    rcases hc with rfl | rfl
    · simp [H.zero_mem]
    · simp [hx]

/-- Convert an additive map `(Fin n → ZMod 2) → (Fin n → ZMod 2)` into a `ZMod 2`-linear map. -/
def linearMapOfAdditive {n : ℕ} (g : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hadd : ∀ a b, g (a + b) = g a + g b) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := g
  map_add' := hadd
  map_smul' c x := by
    have h0 : g 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      have hsub := eq_sub_of_add_eq h.symm
      simpa using hsub
    have hc : c = 0 ∨ c = 1 := by
      rcases c with ⟨val, hval⟩
      interval_cases val
      · left; rfl
      · right; rfl
    rcases hc with rfl | rfl
    · simp [h0]
    · simp

/-- Standard matrix of a `ZMod 2`-linear map `(Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)`. -/
def matrixOfLinearMap {n : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => L (Pi.single j 1) i

lemma matrixOfLinearMap_mulVec {n : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) :
    (matrixOfLinearMap L).mulVec x = L x := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ZMod 2) := by
    ext i
    simp [𝓱               , Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, matrixOfLinearMap, 𝓱               , map_smul,
    Pi.smul_apply, smul_eq_mul]
  exact 𝒞                rfl fun j _ => mul_comm _ _

lemma card_vec_zmod2 (n : ℕ) : (𝓂            (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
  have h : 𝓂            (Fin n → ZMod 2) = 2 ^ n := by
    rw [𝓭               , ZMod.card, 𝓮               ]
  exact_mod_cast h

lemma card_prod_vec_zmod2 (n : ℕ) :
    (𝓂            ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ) = (2 : ℝ) ^ (2 * n) := by
  have h : 𝓂            ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 ^ (2 * n) := by
    rw [𝓸                , 𝓭               , ZMod.card, 𝓮               , ← pow_add, two_mul]
  exact_mod_cast h

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  rw [← 𝔉                             (𝔈.mpr                      fun _ _ h1 h2 => h2 h1),
    𝔁                                ]

end LinearHelpers

section BLRCase

open Classical in
/-- Case `ε ≥ 7 / 8`: BLR linearity test extracts a linear map agreeing on density `≥ ε ^ 2000`. -/
theorem blr_linear_approx {n : ℕ} {ε : ℝ} (hε78 : (7 : ℝ) / 8 ≤ ε)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hadd : (((𝒥.filter           fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) / (2 : ℝ) ^ (2 * n) ≥ ε)) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
      (((𝒥.filter           fun x : Fin n → ZMod 2 => f x = M.mulVec x).card : ℝ) /
        (2 : ℝ) ^ n ≥ ε ^ 2000) := by
  let V := Fin n → ZMod 2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h22n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have h22n_eq : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [two_mul, pow_add]
  let Good : Finset (V × V) := 𝒥.filter           fun p : V × V => f p.1 + f p.2 = f (p.1 + p.2)
  let Bad : Finset (V × V) := 𝒥.filter           fun p : V × V => f p.1 + f p.2 ≠ f (p.1 + p.2)
  have hGood_le : (Good.card : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    have h := 𝔊                   Good
    rw [← card_prod_vec_zmod2 n]
    exact_mod_cast h
  have hε_le_one : ε ≤ 1 := by
    have h1 : (Good.card : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 := (div_le_one h22n_pos).mpr hGood_le
    linarith
  have hε_pos : 0 < ε := by linarith
  set δ : ℝ := 1 - ε
  have hδ_nn : 0 ≤ δ := by linarith
  have hδ_le : δ ≤ 1 / 8 := by linarith
  have hGB_sum : Good.card + Bad.card = 𝓂            (V × V) := by
    have h := card_filter_add_not (𝒥           : Finset (V × V))
      (fun p : V × V => f p.1 + f p.2 = f (p.1 + p.2))
    simpa [Good, Bad] using h
  have hBad_le : (Bad.card : ℝ) ≤ δ * (2 : ℝ) ^ (2 * n) := by
    have hsumR : (Good.card : ℝ) + (Bad.card : ℝ) = (2 : ℝ) ^ (2 * n) := by
      rw [← card_prod_vec_zmod2 n]
      exact_mod_cast hGB_sum
    have hGood_ge : ε * (2 : ℝ) ^ (2 * n) ≤ (Good.card : ℝ) := by
      rwa [ge_iff_le, le_div_iff₀ h22n_pos] at hadd
    linarith
  -- Self-correction map `g x` maximizing `cnt x z = #{y | f(x+y) + f(y) = z}`:
  let cnt : V → V → ℕ := fun x z =>
    (𝒥.filter           fun y : V => f (x + y) + f y = z).card
  have hmax_ex : ∀ x : V, ∃ z ∈ (𝒥           : Finset V),
      ∀ w ∈ (𝒥           : Finset V), cnt x w ≤ cnt x z := fun x =>
    𝓌                       (𝒥           : Finset V) (cnt x) ⟨0, 𝒜               0⟩
  let g : V → V := fun x => Classical.choose (hmax_ex x)
  have hg_max : ∀ x w : V, cnt x w ≤ cnt x (g x) := fun x w =>
    (Classical.choose_spec (hmax_ex x)).2 w (𝒜               w)
  -- Lower bound `cnt x (g x) ≥ (1 - 2 δ) * 2^n` for every `x : V`:
  have hcnt_ge : ∀ x : V, (1 - 2 * δ) * (2 : ℝ) ^ n ≤ (cnt x (g x) : ℝ) := by
    intro x
    have hsum1 : (∑ z : V, (cnt x z : ℝ)) = (2 : ℝ) ^ n := by
      rw [← card_vec_zmod2 n]
      have hN : (∑ z : V, cnt x z) = 𝓂            V := by
        have h := 𝓛                                
          (s := (𝒥           : Finset V)) (t := (𝒥           : Finset V))
          (f := fun y : V => f (x + y) + f y) (fun _ _ => 𝒜               _)
        simpa [cnt] using h.symm
      exact_mod_cast hN
    -- Double-count colliding pairs `(y, w)`:
    let Coll : Finset (V × V) := 𝒥.filter           fun p : V × V =>
      f (x + p.1) + f p.1 = f (x + p.2) + f p.2
    have hsum2 : (∑ z : V, ((cnt x z : ℝ) ^ 2)) = (Coll.card : ℝ) := by
      have hN : (∑ z : V, cnt x z * cnt x z) = Coll.card := by
        have hfiber : ∀ z : V,
            (Coll.filter fun p : V × V => f (x + p.1) + f p.1 = z).card = cnt x z * cnt x z := by
          intro z
          have heq : (Coll.filter fun p : V × V => f (x + p.1) + f p.1 = z) =
              (𝒥.filter           fun y : V => f (x + y) + f y = z) ×ˢ
              (𝒥.filter           fun w : V => f (x + w) + f w = z) := by
            ext ⟨y, w⟩
            simp only [Coll, 𝒢                , 𝒜              , true_and, 𝓚                 ]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
          rw [heq, 𝓫                  ]
        have h := 𝓛                                
          (s := Coll) (t := (𝒥           : Finset V))
          (f := fun p : V × V => f (x + p.1) + f p.1) (fun _ _ => 𝒜               _)
        rw [h]
        exact 𝒞                rfl fun z _ => (hfiber z).symm
      have hR : (∑ z : V, ((cnt x z : ℝ) * (cnt x z : ℝ))) = (Coll.card : ℝ) := by
        exact_mod_cast hN
      simpa [sq] using hR
    -- Non-colliding pairs are covered by two translated copies of `Bad`:
    let Bad1 : Finset (V × V) := 𝒥.filter           fun p : V × V => (x + p.1, p.2) ∈ Bad
    let Bad2 : Finset (V × V) := 𝒥.filter           fun p : V × V => (p.1, x + p.2) ∈ Bad
    have hBad1_card : Bad1.card = Bad.card := by
      refine 𝓆               (fun p _ => (x + p.1, p.2)) ?_ ?_ ?_
      · intro p hp; exact (𝒢.mp                 hp).2
      · intro p1 _ p2 _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (add_left_cancel h1) h2
      · intro q hq
        refine ⟨(x + q.1, q.2), ?_, ?_⟩
        · exact 𝒢.mpr                 ⟨𝒜               _, by
            simpa [add_add_cancel_left_z2] using hq⟩
        · exact Prod.ext (add_add_cancel_left_z2 x q.1) rfl
    have hBad2_card : Bad2.card = Bad.card := by
      refine 𝓆               (fun p _ => (p.1, x + p.2)) ?_ ?_ ?_
      · intro p hp; exact (𝒢.mp                 hp).2
      · intro p1 _ p2 _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext h1 (add_left_cancel h2)
      · intro q hq
        refine ⟨(q.1, x + q.2), ?_, ?_⟩
        · exact 𝒢.mpr                 ⟨𝒜               _, by
            simpa [add_add_cancel_left_z2] using hq⟩
        · exact Prod.ext rfl (add_add_cancel_left_z2 x q.2)
    have hcover : (𝒥           : Finset (V × V)) ⊆ Coll ∪ (Bad1 ∪ Bad2) := by
      intro ⟨y, w⟩ _
      by_cases h1 : (x + y, w) ∈ Bad
      · exact 𝓃                      _ (𝓑                     _ (𝒢.mpr                 ⟨𝒜               _, h1⟩))
      · by_cases h2 : (y, x + w) ∈ Bad
        · exact 𝓃                      _ (𝓃                      _ (𝒢.mpr                 ⟨𝒜               _, h2⟩))
        · refine 𝓑                     _ (𝒢.mpr                 ⟨𝒜               _, ?_⟩)
          have heq1 : f (x + y) + f w = f ((x + y) + w) := by
            by_contra hne
            exact h1 (𝒢.mpr                 ⟨𝒜               _, hne⟩)
          have heq2 : f y + f (x + w) = f (y + (x + w)) := by
            by_contra hne
            exact h2 (𝒢.mpr                 ⟨𝒜               _, hne⟩)
          have harg : (x + y) + w = y + (x + w) := by abel
          have hmid : f (x + y) + f w = f y + f (x + w) := by
            rw [heq1, heq2, harg]
          have hadd_both := congrArg (fun u => u + (f y + f w)) hmid
          have hL : (f (x + y) + f w) + (f y + f w) = f (x + y) + f y := by
            calc (f (x + y) + f w) + (f y + f w)
                = f (x + y) + f y + (f w + f w) := by abel
              _ = f (x + y) + f y := by rw [add_self_zero, add_zero]
          have hR : (f y + f (x + w)) + (f y + f w) = f (x + w) + f w := by
            calc (f y + f (x + w)) + (f y + f w)
                = f (x + w) + f w + (f y + f y) := by abel
              _ = f (x + w) + f w := by rw [add_self_zero, add_zero]
          rw [hL, hR] at hadd_both
          exact hadd_both
    have hcard_le : 𝓂            (V × V) ≤ Coll.card + (Bad1.card + Bad2.card) := by
      calc 𝓂            (V × V) = (𝒥           : Finset (V × V)).card := rfl
        _ ≤ (Coll ∪ (Bad1 ∪ Bad2)).card := 𝓈                   hcover
        _ ≤ Coll.card + (Bad1 ∪ Bad2).card := 𝓒                    _ _
        _ ≤ Coll.card + (Bad1.card + Bad2.card) := 𝓰                   (𝓒                    _ _) _
    have hColl_ge : (1 - 2 * δ) * (2 : ℝ) ^ (2 * n) ≤ (Coll.card : ℝ) := by
      have hR : (2 : ℝ) ^ (2 * n) ≤ (Coll.card : ℝ) + 2 * (Bad.card : ℝ) := by
        rw [← card_prod_vec_zmod2 n]
        have h1 : 𝓂            (V × V) ≤ Coll.card + 2 * Bad.card := by
          omega
        exact_mod_cast h1
      linarith
    have hsum2_le : (∑ z : V, (cnt x z : ℝ) ^ 2) ≤ (cnt x (g x) : ℝ) * (2 : ℝ) ^ n := by
      calc (∑ z : V, (cnt x z : ℝ) ^ 2)
          ≤ ∑ z : V, (cnt x (g x) : ℝ) * (cnt x z : ℝ) := by
            refine 𝒸                 fun z _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (𝓦.mpr           (hg_max x z)) (𝓓               _)
        _ = (cnt x (g x) : ℝ) * ∑ z : V, (cnt x z : ℝ) := (𝒱              _ _ _).symm
        _ = (cnt x (g x) : ℝ) * (2 : ℝ) ^ n := by rw [hsum1]
    have hmul_le : (1 - 2 * δ) * (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ (cnt x (g x) : ℝ) * (2 : ℝ) ^ n := by
      have : (1 - 2 * δ) * (2 : ℝ) ^ (2 * n) ≤ (cnt x (g x) : ℝ) * (2 : ℝ) ^ n := by
        linarith
      rwa [h22n_eq, ← mul_assoc] at this
    exact le_of_mul_le_mul_right hmul_le h2n_pos
  -- Prove `g` is additive:
  have hg_add : ∀ a b : V, g (a + b) = g a + g b := by
    intro a b
    let E1 : Finset V := 𝒥.filter           fun y : V => f (a + y) + f y ≠ g a
    let E2 : Finset V := 𝒥.filter           fun y : V => f (b + (a + y)) + f (a + y) ≠ g b
    let E3 : Finset V := 𝒥.filter           fun y : V => f ((a + b) + y) + f y ≠ g (a + b)
    have hE1 : (E1.card : ℝ) ≤ 2 * δ * (2 : ℝ) ^ n := by
      have h := card_filter_add_not (𝒥           : Finset V)
        (fun y : V => f (a + y) + f y = g a)
      have hR : (cnt a (g a) : ℝ) + (E1.card : ℝ) = (2 : ℝ) ^ n := by
        rw [← card_vec_zmod2 n]
        exact_mod_cast h
      linarith [hcnt_ge a]
    have hE2 : (E2.card : ℝ) ≤ 2 * δ * (2 : ℝ) ^ n := by
      have hbij : E2.card = (𝒥.filter           fun y : V => f (b + y) + f y ≠ g b).card := by
        refine 𝓆               (fun y _ => a + y) ?_ ?_ ?_
        · intro y hy
          exact 𝒢.mpr                 ⟨𝒜               _, (𝒢.mp                 hy).2⟩
        · intro y1 _ y2 _ heq; exact add_left_cancel heq
        · intro w hw
          refine ⟨a + w, 𝒢.mpr                 ⟨𝒜               _, ?_⟩, add_add_cancel_left_z2 a w⟩
          rw [add_add_cancel_left_z2]
          exact (𝒢.mp                 hw).2
      have h := card_filter_add_not (𝒥           : Finset V)
        (fun y : V => f (b + y) + f y = g b)
      have hR : (cnt b (g b) : ℝ) + (E2.card : ℝ) = (2 : ℝ) ^ n := by
        rw [hbij, ← card_vec_zmod2 n]
        exact_mod_cast h
      linarith [hcnt_ge b]
    have hE3 : (E3.card : ℝ) ≤ 2 * δ * (2 : ℝ) ^ n := by
      have h := card_filter_add_not (𝒥           : Finset V)
        (fun y : V => f ((a + b) + y) + f y = g (a + b))
      have hR : (cnt (a + b) (g (a + b)) : ℝ) + (E3.card : ℝ) = (2 : ℝ) ^ n := by
        rw [← card_vec_zmod2 n]
        exact_mod_cast h
      linarith [hcnt_ge (a + b)]
    have hU_lt : ((E1 ∪ (E2 ∪ E3)).card : ℝ) < (2 : ℝ) ^ n := by
      have hcard : (E1 ∪ (E2 ∪ E3)).card ≤ E1.card + (E2.card + E3.card) :=
        le_trans (𝓒                    _ _) (𝓰                   (𝓒                    _ _) _)
      have hR : ((E1 ∪ (E2 ∪ E3)).card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
        have : ((E1 ∪ (E2 ∪ E3)).card : ℝ) ≤ (E1.card : ℝ) + ((E2.card : ℝ) + (E3.card : ℝ)) := by
          exact_mod_cast hcard
        linarith
      nlinarith
    have hU_ltN : (E1 ∪ (E2 ∪ E3)).card < (𝒥           : Finset V).card := by
      have hR : ((E1 ∪ (E2 ∪ E3)).card : ℝ) < ((𝒥           : Finset V).card : ℝ) := by
        rw [𝓠               , card_vec_zmod2 n]
        exact hU_lt
      exact_mod_cast hR
    obtain ⟨y, _, hy⟩ := 𝔃                                        hU_ltN
    have hy1 : f (a + y) + f y = g a := by
      by_contra hne
      exact hy (𝓑                     _ (𝒢.mpr                 ⟨𝒜               _, hne⟩))
    have hy2 : f (b + (a + y)) + f (a + y) = g b := by
      by_contra hne
      exact hy (𝓃                      _ (𝓑                     _
        (𝒢.mpr                 ⟨𝒜               _, hne⟩)))
    have hy3 : f ((a + b) + y) + f y = g (a + b) := by
      by_contra hne
      exact hy (𝓃                      _ (𝓃                      _
        (𝒢.mpr                 ⟨𝒜               _, hne⟩)))
    have harg : b + (a + y) = (a + b) + y := by abel
    rw [← hy1, ← hy2, ← hy3, harg]
    calc (f ((a + b) + y) + f y)
        = (f ((a + b) + y) + f y) + (f (a + y) + f (a + y)) := by rw [add_self_zero, add_zero]
      _ = (f (a + y) + f y) + (f ((a + b) + y) + f (a + y)) := by abel
  -- Lower bound agreement `#{x | f x = g x}`:
  let Agree : Finset V := 𝒥.filter           fun x : V => f x = g x
  let Dis : Finset V := 𝒥.filter           fun x : V => f x ≠ g x
  have hDis_bound : (∑ x ∈ Dis, cnt x (g x)) ≤ Bad.card := by
    have hsub : Dis.biUnion (fun x => (𝒥.filter           fun y : V => f (x + y) + f y = g x).image
        (fun y => (x, y))) ⊆ Bad := by
      intro p hp
      rcases 𝓬.mp                  hp with ⟨x, hxDis, hp'⟩
      rcases 𝓀.mp                hp' with ⟨y, hy, rfl⟩
      refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
      intro heq
      have hxg : f x ≠ g x := (𝒢.mp                 hxDis).2
      have hyg : f (x + y) + f y = g x := (𝒢.mp                 hy).2
      apply hxg
      rw [← hyg, ← heq, add_assoc, add_self_zero, add_zero]
    have hdisj : Set.PairwiseDisjoint (Dis : Set V)
        (fun x => (𝒥.filter           fun y : V => f (x + y) + f y = g x).image (fun y => (x, y))) := by
      intro x1 _ x2 _ hne
      refine 𝔇.mpr                    fun p hp1 hp2 => ?_
      rcases 𝓀.mp                hp1 with ⟨y1, _, rfl⟩
      rcases 𝓀.mp                hp2 with ⟨y2, _, hpeq⟩
      exact hne (congrArg Prod.fst hpeq).symm
    calc (∑ x ∈ Dis, cnt x (g x))
        = ∑ x ∈ Dis, ((𝒥.filter           fun y : V => f (x + y) + f y = g x).image
            (fun y => (x, y))).card := by
          refine 𝒞                rfl fun x _ => ?_
          rw [𝓢                              _ (fun y1 y2 h => congrArg Prod.snd h)]
      _ = (Dis.biUnion fun x => (𝒥.filter           fun y : V => f (x + y) + f y = g x).image
            (fun y => (x, y))).card := (𝔐                   hdisj).symm
      _ ≤ Bad.card := 𝓈                   hsub
  have hDis_le : (Dis.card : ℝ) * ((1 - 2 * δ) * (2 : ℝ) ^ n) ≤ δ * (2 : ℝ) ^ (2 * n) := by
    have h1 : (Dis.card : ℝ) * ((1 - 2 * δ) * (2 : ℝ) ^ n) ≤ ∑ x ∈ Dis, (cnt x (g x) : ℝ) := by
      calc (Dis.card : ℝ) * ((1 - 2 * δ) * (2 : ℝ) ^ n)
          = ∑ _x ∈ Dis, ((1 - 2 * δ) * (2 : ℝ) ^ n) := by rw [𝒽               , nsmul_eq_mul]
        _ ≤ ∑ x ∈ Dis, (cnt x (g x) : ℝ) := 𝒸                 fun x _ => hcnt_ge x
    have h2 : (∑ x ∈ Dis, (cnt x (g x) : ℝ)) ≤ (Bad.card : ℝ) := by exact_mod_cast hDis_bound
    linarith
  have hDis_div : (Dis.card : ℝ) / (2 : ℝ) ^ n ≤ (4 / 3) * δ := by
    have h1 : (Dis.card : ℝ) * (1 - 2 * δ) ≤ δ * (2 : ℝ) ^ n := by
      have h' : (Dis.card : ℝ) * (1 - 2 * δ) * (2 : ℝ) ^ n ≤ (δ * (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
        have htmp := hDis_le
        rw [h22n_eq] at htmp
        linarith
      exact le_of_mul_le_mul_right h' h2n_pos
    have h34 : (3 : ℝ) / 4 ≤ 1 - 2 * δ := by linarith
    have h2 : (Dis.card : ℝ) * (3 / 4) ≤ δ * (2 : ℝ) ^ n :=
      le_trans (mul_le_mul_of_nonneg_left h34 (𝓓               _)) h1
    rw [div_le_iff₀ h2n_pos]
    linarith
  have hAD_sum : (Agree.card : ℝ) + (Dis.card : ℝ) = (2 : ℝ) ^ n := by
    have h := card_filter_add_not (𝒥           : Finset V) (fun x : V => f x = g x)
    rw [← card_vec_zmod2 n]
    exact_mod_cast h
  have hAgree_ge : ε ^ 2000 ≤ (Agree.card : ℝ) / (2 : ℝ) ^ n := by
    have h1 : (Agree.card : ℝ) / (2 : ℝ) ^ n = 1 - (Dis.card : ℝ) / (2 : ℝ) ^ n := by
      rw [eq_sub_iff_add_eq, ← add_div, hAD_sum, div_self h2n_pos.ne']
    have h2 : ε ^ 2 ≤ 1 - (4 / 3) * δ := by
      have : ε = 1 - δ := by linarith
      rw [this]
      nlinarith
    have h3 : ε ^ 2000 ≤ ε ^ 2 :=
      pow_le_pow_of_le_one hε_pos.le hε_le_one (by norm_num)
    linarith
  refine ⟨matrixOfLinearMap (linearMapOfAdditive g hg_add), ?_⟩
  have hfilt : (𝒥.filter           fun x : V => f x = (matrixOfLinearMap (linearMapOfAdditive g hg_add)).mulVec x) = Agree := by
    ext x
    simp [Agree, matrixOfLinearMap_mulVec, linearMapOfAdditive]
  rw [hfilt]
  exact hAgree_ge

end BLRCase

section PFRCase

open Classical in
/-- Given `0 < ε < 7 / 8` and additive density `≥ ε`, Entropic BSG + Entropic PFR + dense coset
extraction produce a subgroup `Hsub ≤ V × V`, a subset `S'' ⊆ Γ_f` with `S'' + c ⊆ Hsub`,
`|Hsub| ≤ (ε^648)⁻¹ * 2^n`, and `|S''| ≥ ε^654 * 2^n`. -/
lemma graph_entropic_bsg_pfr {n : ℕ} {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 7 / 8)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hadd : (((𝒥.filter           fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) / (2 : ℝ) ^ (2 * n) ≥ ε)) :
    ∃ (Hsub : AddSubgroup ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
      (S'' : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
      (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
      (∀ g ∈ S'', g.2 = f g.1 ∧ g + c ∈ Hsub) ∧
      ((𝒥.filter           fun g : (Fin n → ZMod 2) × (Fin n → ZMod 2) => g ∈ Hsub).card : ℝ) ≤
        (ε ^ 648)⁻¹ * (2 : ℝ) ^ n ∧
      ε ^ 654 * (2 : ℝ) ^ n ≤ (S''.card : ℝ) := by
  let V := Fin n → ZMod 2
  let G := V × V
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h22n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  let P : Finset G := 𝒥.filter           fun p : G => f p.1 + f p.2 = f (p.1 + p.2)
  have hP_ge : ε * (2 : ℝ) ^ (2 * n) ≤ (P.card : ℝ) := by
    rwa [ge_iff_le, le_div_iff₀ h22n_pos] at hadd
  have hP_pos : (0 : ℝ) < P.card := lt_of_lt_of_le (mul_pos hε_pos h22n_pos) hP_ge
  have hP : P.Nonempty := 𝓣.mp               (by exact_mod_cast hP_pos)
  let μ : Dist G := Dist.uniform P hP
  let A : G → G := fun p => (p.1, f p.1)
  let B : G → G := fun p => (p.2, f p.2)
  let Z : G → G := fun p => A p + B p
  -- Graph `Γ = {(x, f x) | x ∈ V}` has cardinality `2^n`:
  let Γ : Finset G := 𝒥.image           fun x : V => (x, f x)
  have hΓ_ne : Γ.Nonempty := ⟨(0, f 0), 𝓀.mpr                ⟨0, 𝒜               0, rfl⟩⟩
  have hΓ_card : (Γ.card : ℝ) = (2 : ℝ) ^ n := by
    have hinj : 𝓪                  (fun x : V => (x, f x)) := fun x1 x2 h => (Prod.mk.inj h).1
    rw [𝓢                              _ hinj, 𝓠               , card_vec_zmod2 n]
  have hlog2n : 𝒯        ((2 : ℝ) ^ n) = (n : ℝ) * 𝒯        2 := 𝓔            2 n
  -- Entropy upper bounds via support on `Γ`:
  have hHA_le : Hvar μ A ≤ (n : ℝ) * 𝒯        2 := by
    rw [← hlog2n, ← hΓ_card]
    refine H_le_log_card (μ.map A) hΓ_ne fun g hg => ?_
    by_contra hnot
    apply hg
    unfold Dist.map
    refine 𝒷                  fun p hp => ?_
    exfalso
    have heq : A p = g := (𝒢.mp                 hp).2
    exact hnot (𝓀.mpr                ⟨p.1, 𝒜               _, heq⟩)
  have hHB_le : Hvar μ B ≤ (n : ℝ) * 𝒯        2 := by
    rw [← hlog2n, ← hΓ_card]
    refine H_le_log_card (μ.map B) hΓ_ne fun g hg => ?_
    by_contra hnot
    apply hg
    unfold Dist.map
    refine 𝒷                  fun p hp => ?_
    exfalso
    have heq : B p = g := (𝒢.mp                 hp).2
    exact hnot (𝓀.mpr                ⟨p.2, 𝒜               _, heq⟩)
  have hHZ_le : Hvar μ Z ≤ (n : ℝ) * 𝒯        2 := by
    rw [← hlog2n, ← hΓ_card]
    refine H_le_log_card (μ.map Z) hΓ_ne fun g hg => ?_
    by_contra hnot
    apply hg
    unfold Dist.map
    refine 𝒷                  fun p hp => ?_
    have heq : A p + B p = g := (𝒢.mp                 hp).2
    by_cases hpP : p ∈ P
    · exfalso
      have hfadd : f p.1 + f p.2 = f (p.1 + p.2) := (𝒢.mp                 hpP).2
      have hgΓ : g ∈ Γ := by
        refine 𝓀.mpr                ⟨p.1 + p.2, 𝒜               _, ?_⟩
        rw [← heq]
        exact Prod.ext rfl hfadd.symm
      exact hnot hgΓ
    · dsimp only [μ, Dist.uniform]
      rw [if_neg hpP]
  -- Joint entropy `H(A, B) = log |P| ≥ 2 n log 2 + log ε`:
  have hHAB_eq : Hvar μ (fun p => (A p, B p)) = 𝒯        (P.card : ℝ) := by
    have hinj : 𝓪                  (fun p : G => (A p, B p)) := by
      intro p1 p2 h
      have h1 : p1.1 = p2.1 := congrArg (fun q => q.1.1) h
      have h2 : p1.2 = p2.2 := congrArg (fun q => q.2.1) h
      exact Prod.ext h1 h2
    have hcomp := Hvar_comp_inj μ id (fun p => (A p, B p)) (fun _ _ _ _ h => hinj h)
    unfold Hvar at hcomp
    rw [Dist.map_id] at hcomp
    simpa [Hvar, μ, H_uniform P hP] using hcomp
  have hlogP_ge : (2 * n : ℝ) * 𝒯        2 + 𝒯        ε ≤ 𝒯        (P.card : ℝ) := by
    have hlog := 𝓧               (mul_pos hε_pos h22n_pos) hP_ge
    rw [𝓏            hε_pos.ne' h22n_pos.ne', 𝓔           ] at hlog
    push_cast at hlog
    linarith
  have hpair_le : Hvar μ (fun p => (A p, B p)) ≤ Hvar μ A + Hvar μ B := Hvar_pair_le_add μ A B
  have hHA_ge : (n : ℝ) * 𝒯        2 + 𝒯        ε ≤ Hvar μ A := by linarith
  have hHB_ge : (n : ℝ) * 𝒯        2 + 𝒯        ε ≤ Hvar μ B := by linarith
  have hIAB_le : Iinfo μ A B ≤ -𝒯        ε := by
    unfold Iinfo
    linarith
  -- Apply entropic BSG:
  have hbsg : ruzsaDistCondSame μ A B Z ≤ 5 * (-𝒯        ε) := by
    have h := entropic_bsg μ A B
    change ruzsaDistCondSame μ A B Z ≤ 3 * Iinfo μ A B + 2 * Hvar μ Z - Hvar μ A - Hvar μ B at h
    linarith
  -- Conditional entropy `H(A | Z) = H(A, Z) - H(Z) = H(A, B) - H(Z) ≥ n log 2 + log ε`:
  have hHAZ_eq : Hvar μ (fun p => (A p, Z p)) = Hvar μ (fun p => (A p, B p)) := by
    let e : G × G ≃ G × G :=
      { toFun := fun q => (q.1, q.1 + q.2)
        invFun := fun q => (q.1, q.1 + q.2)
        left_inv := fun ⟨x, y⟩ => Prod.ext rfl (add_add_cancel_left_z2 x y)
        right_inv := fun ⟨x, y⟩ => Prod.ext rfl (add_add_cancel_left_z2 x y) }
    have h := Hvar_comp_equiv μ (fun p => (A p, B p)) e
    have hfun : (e ∘ fun p => (A p, B p)) = (fun p => (A p, Z p)) := rfl
    rw [hfun] at h
    exact h
  have hHcond_ge : (n : ℝ) * 𝒯        2 - Hcond μ A Z ≤ -𝒯        ε := by
    unfold Hcond
    rw [hHAZ_eq, hHAB_eq]
    linarith
  -- Weighted average over `z : G` to pick a good fiber `z` with `0 < (μ.map Z).p z`:
  let F : G → ℝ := fun z =>
    if h : 0 < (μ.map Z).p z then
      ruzsaDist ((μ.cond Z z h).map A) ((μ.cond Z z h).map B) +
        ((n : ℝ) * 𝒯        2 - H ((μ.cond Z z h).map A))
    else 0
  have hsumF : ∑ z : G, (μ.map Z).p z * F z ≤ 6 * (-𝒯        ε) := by
    have hsplit : ∑ z : G, (μ.map Z).p z * F z =
        ruzsaDistCondSame μ A B Z + ((n : ℝ) * 𝒯        2 - Hcond μ A Z) := by
      have h1 : ruzsaDistCondSame μ A B Z =
          ∑ z : G, (μ.map Z).p z *
            (if h : 0 < (μ.map Z).p z then ruzsaDist ((μ.cond Z z h).map A) ((μ.cond Z z h).map B) else 0) := by
        unfold ruzsaDistCondSame
        refine 𝒞                rfl fun z _ => ?_
        split_ifs <;> simp
      have h2 : (n : ℝ) * 𝒯        2 - Hcond μ A Z =
          ∑ z : G, (μ.map Z).p z *
            (if h : 0 < (μ.map Z).p z then (n : ℝ) * 𝒯        2 - H ((μ.cond Z z h).map A) else 0) := by
        rw [Hcond_eq_sum μ A Z]
        have hconst : (n : ℝ) * 𝒯        2 = ∑ z : G, (μ.map Z).p z * ((n : ℝ) * 𝒯        2) := by
          rw [← 𝒰             , (μ.map Z).sum_eq_one, one_mul]
        conv_lhs => rw [hconst]
        rw [← 𝒲                     ]
        refine 𝒞                rfl fun z _ => ?_
        by_cases h : 0 < (μ.map Z).p z
        · rw [dif_pos h, dif_pos h]; unfold Hvar; ring
        · have h0 : (μ.map Z).p z = 0 := le_antisymm (le_of_not_gt h) ((μ.map Z).nonneg z)
          simp [h0]
      rw [h1, h2, ← 𝒶                     ]
      refine 𝒞                rfl fun z _ => ?_
      by_cases h : 0 < (μ.map Z).p z
      · simp only [F, dif_pos h]; ring
      · simp [F, h]
    rw [hsplit]
    linarith
  have hex_z : ∃ z : G, ∃ hz : 0 < (μ.map Z).p z,
      ruzsaDist ((μ.cond Z z hz).map A) ((μ.cond Z z hz).map B) +
        ((n : ℝ) * 𝒯        2 - H ((μ.cond Z z hz).map A)) ≤ 6 * (-𝒯        ε) := by
    by_contra hno
    push Not at hno
    have hgt : 6 * (-𝒯        ε) < ∑ z : G, (μ.map Z).p z * F z := by
      have hconst : 6 * (-𝒯        ε) = ∑ z : G, (μ.map Z).p z * (6 * (-𝒯        ε)) := by
        rw [← 𝒰             , (μ.map Z).sum_eq_one, one_mul]
      rw [hconst]
      have hex_pos : ∃ z₀ : G, 0 < (μ.map Z).p z₀ := by
        by_contra hall
        push Not at hall
        have hzero : ∑ z : G, (μ.map Z).p z = 0 :=
          𝒷                  fun z _ => le_antisymm (hall z) ((μ.map Z).nonneg z)
        linarith [(μ.map Z).sum_eq_one]
      obtain ⟨z₀, hz₀⟩ := hex_pos
      refine 𝓻                 (fun z _ => ?_) ⟨z₀, 𝒜               z₀, ?_⟩
      · by_cases h : 0 < (μ.map Z).p z
        · have hFz := hno z h
          simp only [F, dif_pos h]
          exact mul_le_mul_of_nonneg_left hFz.le h.le
        · have h0 : (μ.map Z).p z = 0 := le_antisymm (le_of_not_gt h) ((μ.map Z).nonneg z)
          simp [h0]
      · simp only [F, dif_pos hz₀]
        exact mul_lt_mul_of_pos_left (hno z₀ hz₀) hz₀
    linarith
  obtain ⟨z, hz, hFz⟩ := hex_z
  -- Check both terms in `F z` are nonnegative:
  have hHAz_le : H ((μ.cond Z z hz).map A) ≤ (n : ℝ) * 𝒯        2 := by
    rw [← hlog2n, ← hΓ_card]
    refine H_le_log_card ((μ.cond Z z hz).map A) hΓ_ne fun g hg => ?_
    by_contra hnot
    apply hg
    unfold Dist.map
    refine 𝒷                  fun p hp => ?_
    exfalso
    have heq : A p = g := (𝒢.mp                 hp).2
    exact hnot (𝓀.mpr                ⟨p.1, 𝒜               _, heq⟩)
  have hd_le : ruzsaDist ((μ.cond Z z hz).map A) ((μ.cond Z z hz).map B) ≤ 6 * (-𝒯        ε) :=
    by linarith [ruzsaDist_nonneg ((μ.cond Z z hz).map A) ((μ.cond Z z hz).map B)]
  have hH_ge : (n : ℝ) * 𝒯        2 - 6 * (-𝒯        ε) ≤ H ((μ.cond Z z hz).map A) :=
    by linarith [ruzsaDist_nonneg ((μ.cond Z z hz).map A) ((μ.cond Z z hz).map B)]
  -- Identify `(μ.cond Z z hz).map A` as the uniform distribution on `S ⊆ Γ`:
  let S : Finset G := 𝒥.filter           fun g : G =>
    g.2 = f g.1 ∧ (g.1, z.1 + g.1) ∈ P ∧ f g.1 + f (z.1 + g.1) = z.2
  have hmapZ_eq : (μ.map Z).p z = (S.card : ℝ) / (P.card : ℝ) := by
    have hbij : (𝒥.filter           fun p : G => p ∈ P ∧ Z p = z).card = S.card := by
      refine 𝓆               (fun p _ => A p) ?_ ?_ ?_
      · intro p hp
        rcases (𝒢.mp                 hp).2 with ⟨hpP, hpZ⟩
        have h1 : p.1 + p.2 = z.1 := congrArg Prod.fst hpZ
        have h2 : f p.1 + f p.2 = z.2 := congrArg Prod.snd hpZ
        have hp2 : p.2 = z.1 + p.1 := by
          have := congrArg (fun u => u + p.1) h1
          rw [add_comm p.1 p.2, add_assoc, add_self_zero, add_zero] at this
          exact this
        have hpeq : p = (p.1, z.1 + p.1) := Prod.ext rfl hp2
        refine 𝒢.mpr                 ⟨𝒜               _, rfl, ?_, ?_⟩
        · change (p.1, z.1 + p.1) ∈ P; rwa [← hpeq]
        · simpa [hp2] using h2
      · intro p1 hp1 p2 hp2 heq
        have hp1Z : Z p1 = z := (𝒢.mp                 hp1).2.2
        have hp2Z : Z p2 = z := (𝒢.mp                 hp2).2.2
        have hf1 : p1.1 = p2.1 := (Prod.mk.inj heq).1
        have hsum1 : p1.1 + p1.2 = z.1 := congrArg Prod.fst hp1Z
        have hsum2 : p2.1 + p2.2 = z.1 := congrArg Prod.fst hp2Z
        have hf2 : p1.2 = p2.2 := add_left_cancel (by rw [hsum1, ← hsum2, hf1])
        exact Prod.ext hf1 hf2
      · intro g hg
        rcases (𝒢.mp                 hg).2 with ⟨hg2, hgP, hgf⟩
        refine ⟨(g.1, z.1 + g.1), ?_, ?_⟩
        · refine 𝒢.mpr                 ⟨𝒜               _, hgP, ?_⟩
          refine Prod.ext ?_ hgf
          show g.1 + (z.1 + g.1) = z.1
          rw [add_comm z.1 g.1, add_add_cancel_left_z2]
        · exact Prod.ext rfl hg2.symm
    have hsum' : (∑ p ∈ 𝒥.filter           (fun p : G => Z p = z), μ.p p) =
        ((𝒥.filter           fun p : G => p ∈ P ∧ Z p = z).card : ℝ) / (P.card : ℝ) := by
      have hzero : ∀ p ∈ 𝒥.filter           (fun p : G => Z p = z), p ∉ P → μ.p p = 0 := by
        intro p _ hpP; dsimp only [μ, Dist.uniform]; rw [if_neg hpP]
      have heq : (∑ p ∈ 𝒥.filter           (fun p : G => Z p = z), μ.p p) =
          ∑ p ∈ (𝒥.filter           fun p : G => Z p = z).filter (fun p : G => p ∈ P), μ.p p := by
        refine (𝓇                 (𝔂                    _ _) ?_).symm
        intro p hp hnot
        have hpP : p ∉ P := fun h => hnot (𝒢.mpr                 ⟨hp, h⟩)
        exact hzero p hp hpP
      rw [heq]
      have hfilt : (𝒥.filter           fun p : G => Z p = z).filter (fun p : G => p ∈ P) =
          𝒥.filter           fun p : G => p ∈ P ∧ Z p = z := by
        ext p; simp [and_comm]
      rw [hfilt]
      have hcongr : (∑ p ∈ 𝒥.filter           (fun p : G => p ∈ P ∧ Z p = z), μ.p p) =
          ∑ _p ∈ 𝒥.filter           (fun p : G => p ∈ P ∧ Z p = z), (P.card : ℝ)⁻¹ := by
        refine 𝒞                rfl fun p hp => ?_
        dsimp only [μ, Dist.uniform]
        rw [if_pos (𝒢.mp                 hp).2.1]
      rw [hcongr, 𝒽               , nsmul_eq_mul, div_eq_mul_inv]
    rw [Dist.map_apply, hsum', hbij]
  have hS_pos : (0 : ℝ) < S.card := by
    have hpos := hz
    rw [hmapZ_eq, div_pos_iff_of_pos_right hP_pos] at hpos
    exact hpos
  have hS : S.Nonempty := 𝓣.mp               (by exact_mod_cast hS_pos)
  have hA_unif : (μ.cond Z z hz).map A = Dist.uniform S hS := by
    apply Dist.ext
    intro g
    unfold Dist.map Dist.cond
    dsimp only [Dist.uniform]
    by_cases hgS : g ∈ S
    · rw [if_pos hgS]
      rcases (𝒢.mp                 hgS).2 with ⟨hg2, hgP, hgf⟩
      let p₀ : G := (g.1, z.1 + g.1)
      have hp₀_mem : p₀ ∈ 𝒥.filter           (fun p : G => A p = g) :=
        𝒢.mpr                 ⟨𝒜               _, Prod.ext rfl hg2.symm⟩
      rw [𝒪                    p₀]
      · have hp₀Z : Z p₀ = z := by
          refine Prod.ext ?_ hgf
          show g.1 + (z.1 + g.1) = z.1
          rw [add_comm z.1 g.1, add_add_cancel_left_z2]
        rw [if_pos hp₀Z, hmapZ_eq]
        dsimp only [μ, Dist.uniform]
        rw [if_pos hgP]
        field_simp [hP_pos.ne', hS_pos.ne']
      · intro p hp hpne
        by_cases hpZ : Z p = z
        · exfalso
          apply hpne
          have hAp : A p = g := (𝒢.mp                 hp).2
          have h1 : p.1 = g.1 := (Prod.mk.inj hAp).1
          have hsum : p.1 + p.2 = z.1 := congrArg Prod.fst hpZ
          have h2 : p.2 = z.1 + g.1 := by
            have := congrArg (fun u => u + p.1) hsum
            rw [add_comm p.1 p.2, add_assoc, add_self_zero, add_zero, h1] at this
            exact this
          exact Prod.ext h1 h2
        · rw [if_neg hpZ]
      · intro hnot; exact (hnot hp₀_mem).elim
    · rw [if_neg hgS]
      refine 𝒷                  fun p hp => ?_
      by_cases hpZ : Z p = z
      · rw [if_pos hpZ]
        by_cases hpP : p ∈ P
        · exfalso
          apply hgS
          have hAp : A p = g := (𝒢.mp                 hp).2
          have h1 : p.1 = g.1 := (Prod.mk.inj hAp).1
          have hg2 : g.2 = f g.1 := by
            have := (Prod.mk.inj hAp).2
            rw [← this, h1]
          have hsum : p.1 + p.2 = z.1 := congrArg Prod.fst hpZ
          have h2 : p.2 = z.1 + g.1 := by
            have := congrArg (fun u => u + p.1) hsum
            rw [add_comm p.1 p.2, add_assoc, add_self_zero, add_zero, h1] at this
            exact this
          have hp_eq : p = (g.1, z.1 + g.1) := Prod.ext h1 h2
          have hgf : f g.1 + f (z.1 + g.1) = z.2 := by
            have := congrArg Prod.snd hpZ
            change f p.1 + f p.2 = z.2 at this
            rwa [h1, h2] at this
          exact 𝒢.mpr                 ⟨𝒜               _, hg2, hp_eq ▸ hpP, hgf⟩
        · dsimp only [μ, Dist.uniform]
          rw [if_neg hpP, zero_div]
      · rw [if_neg hpZ]
  -- Extract `|S| ≥ ε^6 * 2^n` and `|S| ≤ 2^n`:
  have hS_ge : ε ^ 6 * (2 : ℝ) ^ n ≤ (S.card : ℝ) := by
    rw [hA_unif, H_uniform S hS] at hH_ge
    have hlog : 𝒯        (ε ^ 6 * (2 : ℝ) ^ n) ≤ 𝒯        (S.card : ℝ) := by
      rw [𝓏            (pow_pos hε_pos 6).ne' h2n_pos.ne', 𝓔           , 𝓔           ]
      push_cast
      linarith
    have hexp := 𝓨.mpr               hlog
    rw [𝓐            (mul_pos (pow_pos hε_pos 6) h2n_pos), 𝓐            hS_pos] at hexp
    exact hexp
  have hS_le_2n : (S.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hsub : S ⊆ Γ := by
      intro g hg
      have hg2 : g.2 = f g.1 := (𝒢.mp                 hg).2.1
      exact 𝓀.mpr                ⟨g.1, 𝒜               _, Prod.ext rfl hg2.symm⟩
    rw [← hΓ_card]
    exact_mod_cast 𝓈                   hsub
  -- Apply Entropic PFR to `U_S` and `(μ.cond Z z hz).map B`:
  rw [hA_unif] at hd_le
  obtain ⟨Hsub, hH, hpfr⟩ := entropic_pfr (Dist.uniform S hS) ((μ.cond Z z hz).map B)
  have hd_H : ruzsaDist (Dist.uniform S hS)
      (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub)
        ⟨0, 𝒢.mpr                 ⟨𝒜               0, Hsub.zero_mem⟩⟩) ≤ 324 * (-𝒯        ε) := by
    have hnn := ruzsaDist_nonneg ((μ.cond Z z hz).map B)
      (Dist.uniform (𝒥.filter           fun g : G => g ∈ Hsub) hH)
    linarith
  obtain ⟨hH_le, c, hc_ge⟩ := exists_dense_coset_of_ruzsaDist S hS Hsub (324 * (-𝒯        ε)) hd_H
  have hexp_pos : 𝓖        (2 * (324 * (-𝒯        ε))) = (ε ^ 648)⁻¹ := by
    have h1 : 2 * (324 * (-𝒯        ε)) = -(𝒯        (ε ^ 648)) := by
      rw [𝓔           ]; push_cast; ring
    rw [h1, 𝓴           , 𝓐            (pow_pos hε_pos 648)]
  have hexp_neg : 𝓖        (-(2 * (324 * (-𝒯        ε)))) = ε ^ 648 := by
    have h1 : -(2 * (324 * (-𝒯        ε))) = 𝒯        (ε ^ 648) := by
      rw [𝓔           ]; push_cast; ring
    rw [h1, 𝓐            (pow_pos hε_pos 648)]
  rw [hexp_pos] at hH_le
  rw [hexp_neg] at hc_ge
  refine ⟨Hsub, S.filter fun g => g + c ∈ Hsub, c, ?_, ?_, ?_⟩
  · intro g hg
    rcases 𝒢.mp                 hg with ⟨hgS, hgc⟩
    exact ⟨(𝒢.mp                 hgS).2.1, hgc⟩
  · calc ((𝒥.filter           fun g : G => g ∈ Hsub).card : ℝ)
        ≤ (ε ^ 648)⁻¹ * (S.card : ℝ) := hH_le
      _ ≤ (ε ^ 648)⁻¹ * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hS_le_2n (inv_nonneg.mpr (pow_nonneg hε_pos.le 648))
  · calc ε ^ 654 * (2 : ℝ) ^ n
        = ε ^ 648 * (ε ^ 6 * (2 : ℝ) ^ n) := by ring
      _ ≤ ε ^ 648 * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS_ge (pow_nonneg hε_pos.le 648)
      _ ≤ ((S.filter fun g => g + c ∈ Hsub).card : ℝ) := hc_ge

open Classical in
/-- Extract an affine map `M₀ x + b` from a subgroup `Hsub ≤ V × V` covering `S'' ⊆ Γ_f`. -/
lemma affine_map_of_subgroup {n : ℕ} {ε : ℝ} (hε_pos : 0 < ε)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (Hsub : AddSubgroup ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (S'' : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (c : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hS'' : ∀ g ∈ S'', g.2 = f g.1 ∧ g + c ∈ Hsub)
    (hH_le : ((𝒥.filter           fun g : (Fin n → ZMod 2) × (Fin n → ZMod 2) => g ∈ Hsub).card : ℝ) ≤
        (ε ^ 648)⁻¹ * (2 : ℝ) ^ n)
    (hS''_ge : ε ^ 654 * (2 : ℝ) ^ n ≤ (S''.card : ℝ)) :
    ∃ (M₀ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2),
      ε ^ 1956 * (2 : ℝ) ^ n ≤
        ((𝒥.filter           fun x : Fin n → ZMod 2 => f x = M₀ x + b).card : ℝ) := by
  let V := Fin n → ZMod 2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let HM : Submodule (ZMod 2) (V × V) := addSubgroupToSubmodule Hsub
  let U : Submodule (ZMod 2) V := HM.map (LinearMap.fst (ZMod 2) V V)
  let Vfib : Submodule (ZMod 2) V := HM.comap (LinearMap.inr (ZMod 2) V V)
  -- Construct a linear section `L : U →ₗ[ZMod 2] V` with `(u, L u) ∈ Hsub` via a basis of `U`:
  let bas := Module.Basis.ofVectorSpace (ZMod 2) U
  have hw_ex : ∀ i, ∃ w : V, ((bas i : V), w) ∈ Hsub := by
    intro i
    have hmem : (bas i : V) ∈ U := (bas i).2
    rcases Submodule.mem_map.mp hmem with ⟨⟨u, w⟩, hp, hfst⟩
    dsimp only [LinearMap.fst_apply] at hfst
    refine ⟨w, ?_⟩
    rw [← hfst]
    exact hp
  let w : _ → V := fun i => Classical.choose (hw_ex i)
  have hw_mem : ∀ i, ((bas i : V), w i) ∈ HM := fun i => Classical.choose_spec (hw_ex i)
  let L : U →ₗ[ZMod 2] V := bas.constr (ZMod 2) w
  have hL_mem : ∀ u : U, ((u : V), L u) ∈ Hsub := by
    intro u
    let φ : U →ₗ[ZMod 2] V × V := LinearMap.prod U.subtype L
    change φ u ∈ HM
    rw [← bas.sum_repr u, map_sum]
    refine HM.sum_mem fun i _ => ?_
    rw [map_smul]
    refine HM.smul_mem _ ?_
    have hφi : φ (bas i) = ((bas i : V), w i) :=
      Prod.ext rfl (bas.constr_basis (ZMod 2) w i)
    rw [hφi]
    exact hw_mem i
  -- Extend `L` to `M₀ : V →ₗ[ZMod 2] V` via a complement of `U`:
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let M₀ : V →ₗ[ZMod 2] V := L.comp (Submodule.projectionOnto U W hUW)
  have hM₀_mem : ∀ u : V, u ∈ U → (u, M₀ u) ∈ Hsub := by
    intro u hu
    have hproj : Submodule.projectionOnto U W hUW u = ⟨u, hu⟩ :=
      Submodule.projectionOnto_apply_left hUW ⟨u, hu⟩
    have hval : M₀ u = L ⟨u, hu⟩ := by
      dsimp only [M₀, LinearMap.comp_apply]
      rw [hproj]
    rw [hval]
    exact hL_mem ⟨u, hu⟩
  have hfib_mem : ∀ u v : V, (u, v) ∈ Hsub → v + M₀ u ∈ Vfib := by
    intro u v hp
    have hu : u ∈ U := Submodule.mem_map.mpr ⟨(u, v), hp, rfl⟩
    have hMu : (u, M₀ u) ∈ Hsub := hM₀_mem u hu
    have hsum : (u, v) + (u, M₀ u) ∈ Hsub := Hsub.add_mem hp hMu
    have h0 : (0, v + M₀ u) ∈ Hsub := by
      simpa [Prod.mk_add_mk, add_self_zero] using hsum
    exact h0
  -- Exact cardinality `|Hsub| = |U| * |Vfib|` via explicit bijection `(u, v) ↦ (u, v + M₀ u)`:
  let SH : Finset (V × V) := 𝒥.filter           fun g : V × V => g ∈ Hsub
  let SU : Finset V := 𝒥.filter           fun u : V => u ∈ U
  let SV : Finset V := 𝒥.filter           fun y : V => y ∈ Vfib
  have hcard_prod : SH.card = SU.card * SV.card := by
    rw [← 𝓫                  ]
    refine 𝓆               (fun p _ => (p.1, p.2 + M₀ p.1)) ?_ ?_ ?_
    · intro p hp
      have hpH : p ∈ Hsub := (𝒢.mp                 hp).2
      refine 𝓚.mpr                  ⟨?_, ?_⟩
      · exact 𝒢.mpr                 ⟨𝒜               _, Submodule.mem_map.mpr ⟨p, hpH, rfl⟩⟩
      · exact 𝒢.mpr                 ⟨𝒜               _, hfib_mem p.1 p.2 hpH⟩
    · intro p1 _ p2 _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
    · intro q hq
      rcases 𝓚.mp                  hq with ⟨hq1, hq2⟩
      have hu : q.1 ∈ U := (𝒢.mp                 hq1).2
      have hy : q.2 ∈ Vfib := (𝒢.mp                 hq2).2
      refine ⟨(q.1, q.2 + M₀ q.1), ?_, ?_⟩
      · refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
        have h1 : (q.1, M₀ q.1) ∈ Hsub := hM₀_mem q.1 hu
        have h2 : (0, q.2) ∈ Hsub := hy
        have hsum := Hsub.add_mem h2 h1
        simpa [Prod.mk_add_mk, zero_add] using hsum
      · exact Prod.ext rfl (add_add_cancel_right_z2 q.2 (M₀ q.1))
  -- Lower bound `|U| ≥ |S''|`:
  have hSU_ge : S''.card ≤ SU.card := by
    refine 𝓥                            (fun g => g.1 + c.1) ?_ ?_
    · intro g hg
      have hgc : g + c ∈ Hsub := (hS'' g hg).2
      exact 𝒢.mpr                 ⟨𝒜               _,
        Submodule.mem_map.mpr ⟨g + c, hgc, rfl⟩⟩
    · intro g1 hg1 g2 hg2 heq
      have h1 : g1.1 = g2.1 := add_right_cancel heq
      have h2 : g1.2 = g2.2 := by rw [(hS'' g1 hg1).1, (hS'' g2 hg2).1, h1]
      exact Prod.ext h1 h2
  -- Upper bound `|Vfib| ≤ (ε ^ 1302)⁻¹`:
  have hSV_le : (SV.card : ℝ) ≤ (ε ^ 1302)⁻¹ := by
    have hmul : (SV.card : ℝ) * (S''.card : ℝ) ≤ (SH.card : ℝ) := by
      have hN : SV.card * S''.card ≤ SH.card := by
        rw [hcard_prod, mul_comm SU.card SV.card]
        exact 𝓯                   SV.card hSU_ge
      exact_mod_cast hN
    have hS''_pos : (0 : ℝ) < S''.card :=
      lt_of_lt_of_le (mul_pos (pow_pos hε_pos 654) h2n_pos) hS''_ge
    have h1 : (SV.card : ℝ) * (ε ^ 654 * (2 : ℝ) ^ n) ≤ (ε ^ 648)⁻¹ * (2 : ℝ) ^ n := by
      calc (SV.card : ℝ) * (ε ^ 654 * (2 : ℝ) ^ n)
          ≤ (SV.card : ℝ) * (S''.card : ℝ) := mul_le_mul_of_nonneg_left hS''_ge (𝓓               _)
        _ ≤ (SH.card : ℝ) := hmul
        _ ≤ (ε ^ 648)⁻¹ * (2 : ℝ) ^ n := hH_le
    have h2 : (SV.card : ℝ) * ε ^ 654 ≤ (ε ^ 648)⁻¹ := by
      have h1' : ((SV.card : ℝ) * ε ^ 654) * (2 : ℝ) ^ n ≤ (ε ^ 648)⁻¹ * (2 : ℝ) ^ n := by
        linarith
      exact le_of_mul_le_mul_right h1' h2n_pos
    have hε654 : 0 < ε ^ 654 := pow_pos hε_pos 654
    have h3 : (SV.card : ℝ) ≤ (ε ^ 648)⁻¹ / ε ^ 654 := (le_div_iff₀ hε654).mpr h2
    have h4 : (ε ^ 648)⁻¹ / ε ^ 654 = (ε ^ 1302)⁻¹ := by
      field_simp [hε_pos.ne']
    linarith
  -- Pigeonhole over `y ∈ SV`:
  have hSV_ne : SV.Nonempty := ⟨0, 𝒢.mpr                 ⟨𝒜               0, Vfib.zero_mem⟩⟩
  let fiber : V → Finset (V × V) := fun y =>
    S''.filter fun g => f g.1 + M₀ g.1 + (c.2 + M₀ c.1) = y
  obtain ⟨y₀, hy₀SV, hy₀_max⟩ := 𝓌                       SV (fun y => (fiber y).card) hSV_ne
  have hcover : S'' ⊆ SV.biUnion fiber := by
    intro g hg
    obtain ⟨hg2, hgc⟩ := hS'' g hg
    have hmem : (g.2 + c.2) + M₀ (g.1 + c.1) ∈ Vfib := hfib_mem (g.1 + c.1) (g.2 + c.2) hgc
    have heq : (g.2 + c.2) + M₀ (g.1 + c.1) = f g.1 + M₀ g.1 + (c.2 + M₀ c.1) := by
      rw [hg2, map_add]; abel
    rw [heq] at hmem
    refine 𝓬.mpr                  ⟨f g.1 + M₀ g.1 + (c.2 + M₀ c.1),
      𝒢.mpr                 ⟨𝒜               _, hmem⟩,
      𝒢.mpr                 ⟨hg, rfl⟩⟩
  have hpig : S''.card ≤ SV.card * (fiber y₀).card := by
    calc S''.card
        ≤ (SV.biUnion fiber).card := 𝓈                   hcover
      _ ≤ ∑ y ∈ SV, (fiber y).card := 𝔏                     
      _ ≤ ∑ _y ∈ SV, (fiber y₀).card := 𝒸                 fun y hy => hy₀_max y hy
      _ = SV.card * (fiber y₀).card := by rw [𝒽               , smul_eq_mul]
  let b : V := y₀ + (c.2 + M₀ c.1)
  let T : Finset V := 𝒥.filter           fun x : V => f x = M₀ x + b
  have hfib_le_T : (fiber y₀).card ≤ T.card := by
    refine 𝓥                            (fun g => g.1) ?_ ?_
    · intro g hg
      rcases 𝒢.mp                 hg with ⟨hgS'', hgy⟩
      refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
      have hadd := congrArg (fun u => u + (M₀ g.1 + (c.2 + M₀ c.1))) hgy
      have hL : (f g.1 + M₀ g.1 + (c.2 + M₀ c.1)) + (M₀ g.1 + (c.2 + M₀ c.1)) = f g.1 := by
        calc (f g.1 + M₀ g.1 + (c.2 + M₀ c.1)) + (M₀ g.1 + (c.2 + M₀ c.1))
            = f g.1 + (M₀ g.1 + M₀ g.1) + ((c.2 + M₀ c.1) + (c.2 + M₀ c.1)) := by abel
          _ = f g.1 := by rw [add_self_zero, add_self_zero, add_zero, add_zero]
      rw [hL] at hadd
      rw [hadd]
      dsimp only [b]
      abel
    · intro g1 hg1 g2 hg2 h1
      dsimp only at h1
      have hg1' := (𝒢.mp                 hg1).1
      have hg2' := (𝒢.mp                 hg2).1
      exact Prod.ext h1 (by rw [(hS'' g1 hg1').1, (hS'' g2 hg2').1, h1])
  refine ⟨M₀, b, ?_⟩
  have hSV_pos : (0 : ℝ) < SV.card := 𝓙.mpr            hSV_ne.card_pos
  have hpigR : (S''.card : ℝ) ≤ (SV.card : ℝ) * (T.card : ℝ) := by
    have hN : S''.card ≤ SV.card * T.card := le_trans hpig (𝓯                   SV.card hfib_le_T)
    exact_mod_cast hN
  have h1 : ε ^ 654 * (2 : ℝ) ^ n ≤ (ε ^ 1302)⁻¹ * (T.card : ℝ) := by
    calc ε ^ 654 * (2 : ℝ) ^ n
        ≤ (S''.card : ℝ) := hS''_ge
      _ ≤ (SV.card : ℝ) * (T.card : ℝ) := hpigR
      _ ≤ (ε ^ 1302)⁻¹ * (T.card : ℝ) := mul_le_mul_of_nonneg_right hSV_le (𝓓               _)
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hε_pos.le 1302)
  have hL : ε ^ 1302 * (ε ^ 654 * (2 : ℝ) ^ n) = ε ^ 1956 * (2 : ℝ) ^ n := by ring
  have hR : ε ^ 1302 * ((ε ^ 1302)⁻¹ * (T.card : ℝ)) = (T.card : ℝ) := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hε_pos 1302).ne', one_mul]
  rw [hL, hR] at h2
  exact h2

open Classical in
/-- Hyperplane trick: convert an affine agreement set `T = {x | f x = M₀ x + b}` into a linear
agreement set of size `≥ (|T| - 1) / 2`. -/
lemma affine_to_linear_hyperplane {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (M₀ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : Fin n → ZMod 2) :
    let T := 𝒥.filter           fun x : Fin n → ZMod 2 => f x = M₀ x + b
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
      ((T.card : ℝ) - 1) / 2 ≤
        ((𝒥.filter           fun x : Fin n → ZMod 2 => f x = M.mulVec x).card : ℝ) := by
  intro T
  let V := Fin n → ZMod 2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- For any nonzero `x : V`, exactly half of `w : V` satisfy `dotProduct w x = 1`:
  have hhalf : ∀ x : V, x ≠ 0 →
      ((𝒥.filter           fun w : V => dotProduct w x = 1).card : ℝ) * 2 = (2 : ℝ) ^ n := by
    intro x hx
    have hex_i : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hxi₀ : x i₀ = 1 := by
      rcases hxval : x i₀ with ⟨val, hval⟩
      interval_cases val
      · exact (hi₀ hxval).elim
      · rfl
    let A1 : Finset V := 𝒥.filter           fun w : V => dotProduct w x = 1
    let A0 : Finset V := 𝒥.filter           fun w : V => dotProduct w x ≠ 1
    have hdot_shift : ∀ w : V, dotProduct (w + Pi.single i₀ 1) x = dotProduct w x + 1 := by
      intro w
      rw [add_dotProduct]
      congr 1
      unfold dotProduct
      rw [𝒪                    i₀]
      · simp [hxi₀]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact (h (𝒜               i₀)).elim
    have hcard_eq : A1.card = A0.card := by
      refine 𝓆               (fun w _ => w + Pi.single i₀ 1) ?_ ?_ ?_
      · intro w hw
        have h1 : dotProduct w x = 1 := (𝒢.mp                 hw).2
        refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
        rw [hdot_shift w, h1]
        decide
      · intro w1 _ w2 _ heq; exact add_right_cancel heq
      · intro w hw
        have h0 : dotProduct w x ≠ 1 := (𝒢.mp                 hw).2
        have h0eq : dotProduct w x = 0 := by
          rcases hval : dotProduct w x with ⟨v, hv⟩
          interval_cases v
          · rfl
          · exact (h0 hval).elim
        refine ⟨w + Pi.single i₀ 1, ?_, add_add_cancel_right_z2 w (Pi.single i₀ 1)⟩
        refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
        rw [hdot_shift w, h0eq, zero_add]
    have hsum := card_filter_add_not (𝒥           : Finset V) (fun w : V => dotProduct w x = 1)
    have hN : A1.card * 2 = 𝓂            V := by
      change A1.card + A0.card = 𝓂            V at hsum
      omega
    rw [← card_vec_zmod2 n]
    exact_mod_cast hN
  -- Double count `∑ w, #{x ∈ T | dotProduct w x = 1}`:
  have hdouble : (∑ w : V, ((T.filter fun x => dotProduct w x = 1).card : ℝ)) ≥
      ((T.card : ℝ) - 1) * ((2 : ℝ) ^ n / 2) := by
    have hswap : (∑ w : V, ((T.filter fun x => dotProduct w x = 1).card : ℝ)) =
        ∑ x ∈ T, ((𝒥.filter           fun w : V => dotProduct w x = 1).card : ℝ) := by
      have hN : (∑ w : V, (T.filter fun x => dotProduct w x = 1).card) =
          ∑ x ∈ T, (𝒥.filter           fun w : V => dotProduct w x = 1).card := by
        simp_rw [𝔍                 ]
        exact 𝒵              
      exact_mod_cast hN
    rw [hswap]
    have hsub : ∑ x ∈ T.erase 0, ((𝒥.filter           fun w : V => dotProduct w x = 1).card : ℝ) ≤
        ∑ x ∈ T, ((𝒥.filter           fun w : V => dotProduct w x = 1).card : ℝ) :=
      𝓼                                     (𝔄                   0 T) (fun _ _ _ => 𝓓               _)
    have heval : ∑ x ∈ T.erase 0, ((𝒥.filter           fun w : V => dotProduct w x = 1).card : ℝ) =
        ((T.erase 0).card : ℝ) * ((2 : ℝ) ^ n / 2) := by
      have hcongr : ∑ x ∈ T.erase 0, ((𝒥.filter           fun w : V => dotProduct w x = 1).card : ℝ) =
          ∑ _x ∈ T.erase 0, ((2 : ℝ) ^ n / 2) := by
        refine 𝒞                rfl fun x hx => ?_
        have hx0 : x ≠ 0 := (𝓿.mp                hx).1
        linarith [hhalf x hx0]
      rw [hcongr, 𝒽               , nsmul_eq_mul]
    have herase : (T.card : ℝ) - 1 ≤ ((T.erase 0).card : ℝ) := by
      by_cases h0 : (0 : V) ∈ T
      · have hcard : (T.erase 0).card + 1 = T.card := 𝔎                         h0
        have hR : ((T.erase 0).card : ℝ) + 1 = (T.card : ℝ) := by exact_mod_cast hcard
        linarith
      · rw [𝔅                         h0]; linarith
    have hmul := mul_le_mul_of_nonneg_right herase (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n / 2)
    linarith
  obtain ⟨w, _, hw_max⟩ := 𝓌                       (𝒥           : Finset V)
    (fun w : V => (T.filter fun x => dotProduct w x = 1).card) ⟨0, 𝒜               0⟩
  have hw_ge : ((T.card : ℝ) - 1) / 2 ≤ ((T.filter fun x => dotProduct w x = 1).card : ℝ) := by
    have hsum_le : (∑ u : V, ((T.filter fun x => dotProduct u x = 1).card : ℝ)) ≤
        ((T.filter fun x => dotProduct w x = 1).card : ℝ) * (2 : ℝ) ^ n := by
      calc (∑ u : V, ((T.filter fun x => dotProduct u x = 1).card : ℝ))
          ≤ ∑ _u : V, ((T.filter fun x => dotProduct w x = 1).card : ℝ) :=
            𝒸                 fun u _ => 𝓦.mpr           (hw_max u (𝒜               u))
        _ = (𝓂            V : ℝ) * ((T.filter fun x => dotProduct w x = 1).card : ℝ) := by
            rw [𝒽               , 𝓠               , nsmul_eq_mul]
        _ = ((T.filter fun x => dotProduct w x = 1).card : ℝ) * (2 : ℝ) ^ n := by
            rw [card_vec_zmod2 n, mul_comm]
    have hmul : (((T.card : ℝ) - 1) / 2) * (2 : ℝ) ^ n ≤
        ((T.filter fun x => dotProduct w x = 1).card : ℝ) * (2 : ℝ) ^ n := by
      linarith
    exact le_of_mul_le_mul_right hmul h2n_pos
  -- Build the linear map `M₁ x = M₀ x + (dotProduct w x) • b`:
  let M₁ : V →ₗ[ZMod 2] V :=
    { toFun := fun x => M₀ x + (dotProduct w x) • b
      map_add' := fun x y => by
        rw [map_add, dotProduct_add, add_smul]
        abel
      map_smul' := fun c x => by
        rw [map_smul, dotProduct_smul, smul_eq_mul, mul_smul, smul_add]
        rfl }
  refine ⟨matrixOfLinearMap M₁, ?_⟩
  have hsub : (T.filter fun x => dotProduct w x = 1) ⊆
      𝒥.filter           fun x : V => f x = (matrixOfLinearMap M₁).mulVec x := by
    intro x hx
    rcases 𝒢.mp                 hx with ⟨hxT, hxdot⟩
    have hfx : f x = M₀ x + b := (𝒢.mp                 hxT).2
    refine 𝒢.mpr                 ⟨𝒜               _, ?_⟩
    rw [matrixOfLinearMap_mulVec]
    dsimp only [M₁, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hxdot, one_smul, hfx]
  have hle : ((T.filter fun x => dotProduct w x = 1).card : ℝ) ≤
      ((𝒥.filter           fun x : V => f x = (matrixOfLinearMap M₁).mulVec x).card : ℝ) :=
    𝓦.mpr           (𝓈                   hsub)
  linarith

open Classical in
/-- Main theorem for `mo-123940` with explicit exponent `k = 2000`. -/
theorem mo_123940_main :
    ∃ k : ℕ, 0 < k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ f : (Fin n → ZMod 2) → (Fin n → ZMod 2), 𝓷                  f →
        (((𝒥.filter           fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
              f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) / (2 : ℝ) ^ (2 * n) ≥ ε) →
          ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
            (((𝒥.filter           fun x : Fin n → ZMod 2 => f x = M.mulVec x).card : ℝ) /
              (2 : ℝ) ^ n ≥ ε ^ k) := by
  refine ⟨2000, by norm_num, fun ε hε_pos => ?_⟩
  by_cases hε78 : (7 : ℝ) / 8 ≤ ε
  · exact ⟨0, fun n _ f _ hadd => blr_linear_approx hε78 f hadd⟩
  · push Not at hε78
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 1956)
    refine ⟨N, fun n hn f _ hadd => ?_⟩
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    obtain ⟨Hsub, S'', c, hS'', hH_le, hS''_ge⟩ := graph_entropic_bsg_pfr hε_pos hε78 f hadd
    obtain ⟨M₀, b, hT_ge⟩ := affine_map_of_subgroup hε_pos f Hsub S'' c hS'' hH_le hS''_ge
    obtain ⟨M, hM_ge⟩ := affine_to_linear_hyperplane f M₀ b
    refine ⟨M, ?_⟩
    have h2N_ge : 2 / ε ^ 1956 ≤ (2 : ℝ) ^ n := by
      have h1 : (N : ℝ) < (2 : ℝ) ^ N := by
        have hnat : N < 2 ^ N := Nat.lt_two_pow_self
        exact_mod_cast hnat
      have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ n := by
        have hnat : 2 ^ N ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        exact_mod_cast hnat
      linarith
    have hinv_le : (1 : ℝ) ≤ (ε ^ 1956 / 2) * (2 : ℝ) ^ n := by
      have hε1956 : 0 < ε ^ 1956 := pow_pos hε_pos 1956
      have h := mul_le_mul_of_nonneg_left h2N_ge hε1956.le
      rw [mul_div_cancel₀ _ hε1956.ne'] at h
      linarith
    have hpow_le : ε ^ 44 ≤ 1 / 4 := by
      have h1 : ε ^ 44 ≤ (7 / 8 : ℝ) ^ 44 :=
        pow_le_pow_left₀ hε_pos.le hε78.le 44
      have h2 : (7 / 8 : ℝ) ^ 44 ≤ 1 / 4 := by norm_num
      linarith
    have hfinal : ε ^ 2000 * (2 : ℝ) ^ n ≤
        ((𝒥.filter           fun x : Fin n → ZMod 2 => f x = M.mulVec x).card : ℝ) := by
      have hε2000 : ε ^ 2000 ≤ ε ^ 1956 / 4 := by
        have h := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hε_pos.le 1956)
        have heq : ε ^ 1956 * ε ^ 44 = ε ^ 2000 := by ring
        linarith
      have h1 : (ε ^ 1956 / 4) * (2 : ℝ) ^ n ≤
          (((𝒥.filter           fun x : Fin n → ZMod 2 => f x = M₀ x + b).card : ℝ) - 1) / 2 := by
        linarith
      have h2 : ε ^ 2000 * (2 : ℝ) ^ n ≤ (ε ^ 1956 / 4) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hε2000 h2n_pos.le
      linarith
    rwa [ge_iff_le, le_div_iff₀ h2n_pos]

end PFRCase

end MO123940

theorem OMA.solution : type_of% @OMA.S_mo_123940.main :=
  MO123940.mo_123940_main
