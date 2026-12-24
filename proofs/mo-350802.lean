import OMAStatements.S_mo_350802
open Bool renaming false_eq_true → 𝒱,true_eq_false → 𝕓
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_powersetCard → 𝒢,sum_congr → 𝒦,mem_univ → 𝒩,subset_univ → 𝒪,card_powersetCard → 𝒬,range → 𝒯,sum_le_sum → 𝒰,erase_insert → 𝒲,sum_filter_add_sum_filter_not → 𝒴,mul_sum → 𝒵,card_insert_of_notMem → 𝒶,mem_range → 𝒸,card_univ → 𝒹,mem_erase → 𝒽,insert_erase → 𝒾,mem_insert_self → 𝓀,card_filter → 𝓂,mem_map → 𝓅,card_filter_add_card_filter_not → 𝓆,sum_le_sum_of_subset_of_nonneg → 𝓇,mem_coe → 𝓈,eq_empty_of_isEmpty → 𝓉,sum_comm → 𝓋,disjoint_left → 𝓌,card_erase_of_mem → 𝓍,sum_mul → 𝓎,sum_boole → 𝓏,sum_eq_zero → 𝓑,mem_product → 𝓒,sum_add_distrib → 𝓓,card_bij → 𝓔,mem_insert → 𝓖,mem_sdiff → 𝓘,erase_eq_of_notMem → 𝓛,card_le_univ → 𝓜,card_le_card → 𝓠,card_biUnion → 𝓢,mem_biUnion → 𝓥,sum_const → 𝓨,filter_subset → 𝓪,erase_subset_erase → 𝓬,prod_congr → 𝓭,mem_union_left → 𝓲,card_filter_le → 𝓳,ext_iff → 𝓴,card_product → 𝓵,union_sdiff_cancel_left → 𝓶,sum_nbij → 𝓸,card_pos → 𝓹,exists_subset_card_eq → 𝓺,sum_product_right → 𝓻,subset_union_left → 𝓼,sum_sub_distrib → 𝓾,mem_union_right → 𝓿,mul_prod_erase → 𝔁,mem_singleton → 𝔂,map_injective → 𝔃,card_union_le → 𝔄,notMem_empty → 𝔇,sum_product → 𝔈,sum_ite_mem → 𝔉,univ_inter → 𝔏,sum_filter → 𝔐,mem_union → 𝔑,mem_inter → 𝔒,map_union → 𝔓,prod_map → 𝔘,card_map → 𝔙,sum_div → 𝔜,union_subset_union_left → 𝔭,sum_nonneg → 𝔮,sum_mul_sq_le_sq_mul_sq → 𝔯,sum_lt_sum_of_nonempty → 𝔰,sum_le_univ_sum_of_nonneg → 𝔱,sum_ite_eq' → 𝔲,sum_biUnion → 𝔳,single_le_sum → 𝔴,prod_insert → 𝔵,one_le_card → 𝔶,nonempty_iff_ne_empty → 𝔷,mem_of_mem_filter → 𝔸,mem_insert_of_mem → 𝔹,inter_subset_right → 𝔾,exists_superset_card_eq → 𝕀,exists_max_image → 𝕁,eq_univ_of_card → 𝕂,eq_univ_iff_forall → 𝕃,eq_of_subset_of_card_le → 𝕄,card_union_of_disjoint → 𝕆,card_union_add_card_inter → 𝕊,card_le_card_of_injOn → 𝕌,card_insert_le → 𝕍,card_compl → 𝕎,card → 𝕏,add_sum_erase → 𝕐
open Fintype renaming card_fin → 𝒷,card → 𝓗,sum_prod_type → 𝓧,sum_bool → 𝓮,sum_eq_single → 𝔩,equivOfCardEq → 𝔪,card_pos → 𝔫,card_finset → 𝔬
open Function renaming onFun → 𝓱,comp_apply → 𝔨
open Function.Embedding renaming coeFn_mk → 𝓃
open Nat renaming cast_pos → 𝒳,cast_nonneg → 𝒻,choose_pos → 𝒿,ceil → 𝓐,le_ceil → 𝓙,cast_le → 𝓚,lt_succ_iff → 𝓦,le_succ → 𝓫,add_one_mul_choose_eq → 𝓯,lt_succ_of_le → 𝓷,mul_sub_left_distrib → 𝔀,le_mul_of_pos_left → 𝔅,cast_lt → 𝔍,sub_one_lt_floor → 𝔎,floor_le_of_le → 𝔖,add_sub_cancel → 𝔗,le_succ_of_le → 𝔚,add_sub_of_le → 𝔛,lt_of_not_ge → 𝔞,zero_lt_one → 𝔟,div_add_mod → 𝔡,cast_id → 𝔥,sub_le → 𝔦,not_lt → 𝔧
open Real renaming sqrt → 𝒥,sq_sqrt → 𝓁,mul_self_sqrt → 𝓊,sqrt_pos → 𝓣,sqrt_nonneg → 𝓩,sqrt_mul → 𝓽,sqrt_le_sqrt → 𝔔,sqrt_one → 𝔢,sqrt_div → 𝔣,sqrt_mul_self → 𝕒
open Set renaming mem_setOf_eq → 𝓰,univ → 𝔊


open OMA.S_mo_350802

namespace OMA.P_mo_350802

open scoped BigOperators

section BiasedCube

noncomputable def w {N : ℕ} (p : ℝ) (S : Finset (Fin N)) : ℝ :=
  p ^ S.card * (1 - p) ^ (N - S.card)

lemma w_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin N)) :
    0 ≤ w p S := by
  unfold w
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma w_pos {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset (Fin N)) :
    0 < w p S := by
  unfold w
  exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

noncomputable def E {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  ∑ S : Finset (Fin N), w p S * f S

lemma E_add {N : ℕ} (p : ℝ) (f g : Finset (Fin N) → ℝ) :
    E p (fun S => f S + g S) = E p f + E p g := by
  simp only [E, mul_add, 𝓓                     ]

lemma E_sub {N : ℕ} (p : ℝ) (f g : Finset (Fin N) → ℝ) :
    E p (fun S => f S - g S) = E p f - E p g := by
  simp only [E, mul_sub, 𝓾                     ]

lemma E_const_mul {N : ℕ} (p c : ℝ) (f : Finset (Fin N) → ℝ) :
    E p (fun S => c * f S) = c * E p f := by
  simp only [E, 𝒵             ]
  congr 1; ext S; ring

lemma E_mono {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset (Fin N) → ℝ} (h : ∀ S, f S ≤ g S) :
    E p f ≤ E p g := by
  apply 𝒰                
  intro S _
  exact mul_le_mul_of_nonneg_left (h S) (w_nonneg hp0 hp1 S)

lemma E_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Finset (Fin N) → ℝ} (h : ∀ S, 0 ≤ f S) :
    0 ≤ E p f := by
  apply 𝔮                
  intro S _
  exact mul_nonneg (w_nonneg hp0 hp1 S) (h S)

lemma E_cauchy_schwarz {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : Finset (Fin N) → ℝ) :
    (E p (fun S => f S * g S)) ^ 2 ≤ E p (fun S => (f S) ^ 2) * E p (fun S => (g S) ^ 2) := by
  have hcs := 𝔯                              (𝒜           : Finset (Finset (Fin N)))
    (fun S => 𝒥         (w p S) * f S) (fun S => 𝒥         (w p S) * g S)
  have h1 : ∑ S : Finset (Fin N), (𝒥         (w p S) * f S) * (𝒥         (w p S) * g S) =
      E p (fun S => f S * g S) := by
    unfold E
    apply 𝒦                rfl
    intro S _
    have hw := w_nonneg hp0 hp1 S
    calc (𝒥         (w p S) * f S) * (𝒥         (w p S) * g S)
        = (𝒥         (w p S) * 𝒥         (w p S)) * (f S * g S) := by ring
      _ = w p S * (f S * g S) := by rw [𝓊                  hw]
  have h2 : ∑ S : Finset (Fin N), (𝒥         (w p S) * f S) ^ 2 = E p (fun S => (f S) ^ 2) := by
    unfold E
    apply 𝒦                rfl
    intro S _
    rw [mul_pow, 𝓁            (w_nonneg hp0 hp1 S)]
  have h3 : ∑ S : Finset (Fin N), (𝒥         (w p S) * g S) ^ 2 = E p (fun S => (g S) ^ 2) := by
    unfold E
    apply 𝒦                rfl
    intro S _
    rw [mul_pow, 𝓁            (w_nonneg hp0 hp1 S)]
  rw [h1, h2, h3] at hcs
  exact hcs

def splitEquiv (N : ℕ) : Finset (Fin (N + 1)) ≃ Finset (Fin N) × Bool where
  toFun S := (𝒜.filter           (fun i : Fin N => i.castSucc ∈ S), decide (Fin.last N ∈ S))
  invFun p :=
    let T := p.1.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩
    if p.2 then insert (Fin.last N) T else T
  left_inv S := by
    ext x
    refine Fin.lastCases ?_ ?_ x
    · by_cases h : Fin.last N ∈ S
      · simp [h]
      · simp [h]
    · intro i
      by_cases h : Fin.last N ∈ S
      · simp [h, Fin.castSucc_ne_last]
      · simp [h]
  right_inv p := by
    rcases p with ⟨S', b⟩
    cases b
    · ext x
      · simp
      · simp
    · ext x
      · simp [Fin.castSucc_ne_last]
      · simp

lemma splitEquiv_symm_false {N : ℕ} (U' : Finset (Fin N)) :
    (splitEquiv N).symm (U', false) = U'.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩ := rfl

lemma splitEquiv_symm_true {N : ℕ} (U' : Finset (Fin N)) :
    (splitEquiv N).symm (U', true) =
      insert (Fin.last N) (U'.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩) := rfl

lemma sum_fin0 (h : Finset (Fin 0) → ℝ) : ∑ S : Finset (Fin 0), h S = h ∅ :=
  𝔩                     (∅ : Finset (Fin 0))
    (fun S hS => absurd (𝓉                          S) hS)

lemma mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * 𝒥         (b / a) = 𝒥         (a * b) := by
  have hs := 𝓊                  (div_nonneg hb.le ha.le)
  have h0 : 0 ≤ a * 𝒥         (b / a) := mul_nonneg ha.le (𝓩                _)
  have h1 : a * 𝒥         (b / a) * (a * 𝒥         (b / a)) = a * b := by
    calc a * 𝒥         (b / a) * (a * 𝒥         (b / a))
        = a * a * (𝒥         (b / a) * 𝒥         (b / a)) := by ring
      _ = a * a * (b / a) := by rw [hs]
      _ = a * b := by field_simp
  rw [← h1, 𝕒                  h0]

lemma aux_r {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpq : p + q = 1)
    (hr2 : r * r = p * q) : r / p + r / q = 1 / r := by
  rw [div_add_div _ _ hp.ne' hq.ne', div_eq_div_iff (mul_pos hp hq).ne' hr.ne']
  have : (r * q + p * r) * r = r * r * (p + q) := by ring
  rw [this, hr2, hpq]; ring

lemma splitEquiv_symm_card {N : ℕ} (S' : Finset (Fin N)) (b : Bool) :
    ((splitEquiv N).symm (S', b)).card = S'.card + if b then 1 else 0 := by
  cases b
  · simp [splitEquiv]
  · simp only [splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte]
    rw [𝒶                           , 𝔙              ]
    simp only [𝓅             , 𝓃                          , not_exists, not_and]
    intro a _ ha
    exact Fin.castSucc_ne_last a ha

lemma w_splitEquiv_symm {N : ℕ} (p : ℝ) (S' : Finset (Fin N)) (b : Bool) :
    w p ((splitEquiv N).symm (S', b)) = w p S' * (if b then p else 1 - p) := by
  unfold w
  rw [splitEquiv_symm_card]
  have hle : S'.card ≤ N := by
    simpa using 𝓜                   S'
  cases b
  · simp only [𝒱                 , ↓reduceIte, add_zero]
    have hsub : N + 1 - S'.card = (N - S'.card) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  · simp only [↓reduceIte]
    have hsub : N + 1 - (S'.card + 1) = N - S'.card := by omega
    rw [hsub, pow_succ]
    ring

lemma E_split {N : ℕ} (p : ℝ) (f : Finset (Fin (N + 1)) → ℝ) :
    E p f = E p (fun S' =>
      p * f ((splitEquiv N).symm (S', true)) +
      (1 - p) * f ((splitEquiv N).symm (S', false))) := by
  unfold E
  rw [← Equiv.sum_comp (splitEquiv N).symm]
  rw [𝓧                    ]
  apply 𝒦                rfl
  intro S' _
  rw [𝓮               ]
  simp only [w_splitEquiv_symm, ↓reduceIte, 𝒱                 ]
  ring

lemma E_one {N : ℕ} (p : ℝ) : E p (fun _ : Finset (Fin N) => (1 : ℝ)) = 1 := by
  induction N with
  | zero =>
    unfold E
    rw [sum_fin0]
    simp [w]
  | succ N ih =>
    rw [E_split]
    have h1 : (fun _ : Finset (Fin N) => p * (1 : ℝ) + (1 - p) * 1) = fun _ => 1 := by
      ext _; ring
    rw [h1, ih]

lemma E_const {N : ℕ} (p c : ℝ) : E p (fun _ : Finset (Fin N) => c) = c := by
  have h := E_const_mul p c (fun _ : Finset (Fin N) => (1 : ℝ))
  simp only [mul_one, E_one] at h
  exact h

noncomputable def phi (p : ℝ) (b : Bool) : ℝ :=
  if b then 𝒥         ((1 - p) / p) else -𝒥         (p / (1 - p))

lemma phi_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * phi p true + (1 - p) * phi p false = 0 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  simp only [phi, ↓reduceIte, 𝒱                 ]
  have h1 : p * 𝒥         ((1 - p) / p) = 𝒥         (p * (1 - p)) := mul_sqrt_div hp0 hq
  have h2 : (1 - p) * 𝒥         (p / (1 - p)) = 𝒥         (p * (1 - p)) := by
    rw [mul_sqrt_div hq hp0, mul_comm]
  linarith

lemma phi_sq_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * (phi p true) ^ 2 + (1 - p) * (phi p false) ^ 2 = 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  simp only [phi, ↓reduceIte, 𝒱                 , neg_sq]
  rw [𝓁            (div_nonneg hq.le hp0.le), 𝓁            (div_nonneg hp0.le hq.le)]
  field_simp
  ring

lemma phi_mul_self_plus_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s t : Bool) :
    1 + phi p s * phi p t = if s = t then (if s then p else 1 - p)⁻¹ else 0 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  cases s <;> cases t <;> simp only [phi, ↓reduceIte, 𝒱                 , reduceCtorEq]
  · rw [neg_mul_neg, 𝓊                  (div_nonneg hp0.le hq.le)]
    field_simp
    ring
  · rw [neg_mul, ← 𝓽             (div_nonneg hp0.le hq.le)]
    have h1 : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp
    rw [h1, 𝔢            ]; ring
  · rw [mul_neg, ← 𝓽             (div_nonneg hq.le hp0.le)]
    have h1 : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp
    rw [h1, 𝔢            ]; ring
  · rw [𝓊                  (div_nonneg hq.le hp0.le)]
    field_simp
    ring

lemma phi_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi p true - phi p false = 1 / 𝒥         (p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  simp only [phi, ↓reduceIte, 𝒱                 , sub_neg_eq_add]
  have h1 : p * 𝒥         ((1 - p) / p) = 𝒥         (p * (1 - p)) := mul_sqrt_div hp0 hq
  have h2 : (1 - p) * 𝒥         (p / (1 - p)) = 𝒥         (p * (1 - p)) := by
    rw [mul_sqrt_div hq hp0, mul_comm]
  have hr : 0 < 𝒥         (p * (1 - p)) := 𝓣.mpr             (mul_pos hp0 hq)
  have hr2 := 𝓊                  (mul_pos hp0 hq).le
  have e1 : 𝒥         ((1 - p) / p) = 𝒥         (p * (1 - p)) / p :=
    eq_div_of_mul_eq hp0.ne' (by rw [mul_comm]; exact h1)
  have e2 : 𝒥         (p / (1 - p)) = 𝒥         (p * (1 - p)) / (1 - p) :=
    eq_div_of_mul_eq hq.ne' (by rw [mul_comm]; exact h2)
  rw [e1, e2]
  exact aux_r hp0 hq hr (by ring) hr2

noncomputable def chi {N : ℕ} (p : ℝ) (U S : Finset (Fin N)) : ℝ :=
  ∏ i ∈ U, phi p (decide (i ∈ S))

lemma chi_empty {N : ℕ} (p : ℝ) (S : Finset (Fin N)) : chi p ∅ S = 1 := by
  simp [chi]

lemma chi_splitEquiv_symm {N : ℕ} (p : ℝ) (U' S' : Finset (Fin N)) (u s : Bool) :
    chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', s)) =
      chi p U' S' * (if u then phi p s else 1) := by
  unfold chi
  have hmem : ∀ i : Fin N,
      (i.castSucc ∈ (splitEquiv N).symm (S', s)) ↔ (i ∈ S') := by
    intro i
    cases s <;> simp [splitEquiv, Fin.castSucc_ne_last]
  have hlast : (Fin.last N ∈ (splitEquiv N).symm (S', s)) ↔ (s = true) := by
    cases s
    · simp only [splitEquiv, Equiv.coe_fn_symm_mk, 𝒱                 , ↓reduceIte,
        𝓅             , 𝓃                          , iff_false, not_exists, not_and]
      intro a _ ha; exact Fin.castSucc_ne_last a ha
    · simp [splitEquiv]
  cases u
  · rw [splitEquiv_symm_false U', 𝔘              ]
    simp only [𝒱                 , ↓reduceIte, mul_one]
    apply 𝓭                 rfl
    intro i _
    simp only [𝓃                          , hmem]
  · rw [splitEquiv_symm_true U', 𝔵                 , 𝔘              , mul_comm]
    · simp only [↓reduceIte]
      congr 1
      · apply 𝓭                 rfl
        intro i _
        simp only [𝓃                          , hmem]
      · cases s <;> simp [hlast]
    · simp only [𝓅             , 𝓃                          , not_exists, not_and]
      intro a _ ha; exact Fin.castSucc_ne_last a ha

lemma chi_orthonormal {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (U V : Finset (Fin N)) :
    E p (fun S => chi p U S * chi p V S) = if U = V then 1 else 0 := by
  induction N with
  | zero =>
    have hU : U = ∅ := 𝓉                          U
    have hV : V = ∅ := 𝓉                          V
    subst hU; subst hV
    simp [chi_empty, E_one]
  | succ N ih =>
    obtain ⟨⟨U', u⟩, rfl⟩ := (splitEquiv N).symm.surjective U
    obtain ⟨⟨V', v⟩, rfl⟩ := (splitEquiv N).symm.surjective V
    rw [E_split]
    have hfactor : ∀ S' : Finset (Fin N),
        p * (chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', true)) *
             chi p ((splitEquiv N).symm (V', v)) ((splitEquiv N).symm (S', true))) +
        (1 - p) * (chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', false)) *
             chi p ((splitEquiv N).symm (V', v)) ((splitEquiv N).symm (S', false))) =
        (if u = v then (1 : ℝ) else 0) * (chi p U' S' * chi p V' S') := by
      intro S'
      have hm := phi_mean hp0 hp1
      have hs := phi_sq_mean hp0 hp1
      simp only [chi_splitEquiv_symm]
      cases u <;> cases v <;>
        simp only [𝒱                 , 𝕓                 , eq_self_iff_true, if_true, if_false,
          ↓reduceIte, mul_one, one_mul, zero_mul, reduceCtorEq] <;>
        first
          | ring1
          | linear_combination (chi p U' S' * chi p V' S') * hm
          | linear_combination (chi p U' S' * chi p V' S') * hs
    simp_rw [hfactor]
    rw [E_const_mul, ih U' V']
    have heq : ((splitEquiv N).symm (U', u) = (splitEquiv N).symm (V', v)) ↔ (U' = V' ∧ u = v) := by
      simp
    try simp only [heq]
    by_cases huv : u = v <;> by_cases hUV : U' = V' <;> simp [huv, hUV]

lemma sum_chi_mul_chi {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S T : Finset (Fin N)) :
    ∑ U : Finset (Fin N), chi p U S * chi p U T = if S = T then (w p S)⁻¹ else 0 := by
  induction N with
  | zero =>
    have hS : S = ∅ := 𝓉                          S
    have hT : T = ∅ := 𝓉                          T
    subst hS; subst hT
    rw [sum_fin0]
    simp [chi_empty, w]
  | succ N ih =>
    obtain ⟨⟨S', s⟩, rfl⟩ := (splitEquiv N).symm.surjective S
    obtain ⟨⟨T', t⟩, rfl⟩ := (splitEquiv N).symm.surjective T
    rw [← Equiv.sum_comp (splitEquiv N).symm, 𝓧                    ]
    have hstep : ∀ U' : Finset (Fin N),
        ∑ u : Bool, chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', s)) *
                    chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (T', t)) =
        (chi p U' S' * chi p U' T') * (1 + phi p s * phi p t) := by
      intro U'
      rw [𝓮               ]
      simp only [chi_splitEquiv_symm, ↓reduceIte, 𝒱                 , mul_one]
      ring
    simp_rw [hstep, ← 𝓎             , ih S' T', phi_mul_self_plus_one hp0 hp1 s t, w_splitEquiv_symm]
    have heq : ((splitEquiv N).symm (S', s) = (splitEquiv N).symm (T', t)) ↔ (S' = T' ∧ s = t) := by
      simp
    try simp only [heq]
    by_cases hST : S' = T' <;> by_cases hst : s = t <;> simp [hST, hst, mul_inv] <;>
      cases t <;> simp [mul_inv] <;> ring

noncomputable def fhat {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) (U : Finset (Fin N)) : ℝ :=
  E p (fun S => f S * chi p U S)

lemma fhat_empty {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) :
    fhat p f ∅ = E p f := by
  simp [fhat, chi_empty]

lemma fourier_inversion {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    ∑ U : Finset (Fin N), fhat p f U * chi p U S = f S := by
  simp only [fhat, E, 𝓎             ]
  rw [𝓋              ]
  have hterm : ∀ T : Finset (Fin N),
      ∑ U : Finset (Fin N), w p T * (f T * chi p U T) * chi p U S =
      w p T * f T * ∑ U : Finset (Fin N), chi p U T * chi p U S := by
    intro T
    rw [𝒵             ]
    apply 𝒦                rfl
    intro U _; ring
  simp_rw [hterm, sum_chi_mul_chi hp0 hp1]
  simp only [mul_ite, mul_zero, 𝔲                 , 𝒩              , ↓reduceIte]
  have hw : w p S ≠ 0 := (w_pos hp0 hp1 S).ne'
  field_simp

lemma parseval {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f g : Finset (Fin N) → ℝ) :
    E p (fun S => f S * g S) = ∑ U : Finset (Fin N), fhat p f U * fhat p g U := by
  have h1 : E p (fun S => f S * g S) =
      E p (fun S => (∑ U : Finset (Fin N), fhat p f U * chi p U S) * g S) := by
    congr 1; ext S; rw [fourier_inversion hp0 hp1 f S]
  rw [h1]
  simp only [E, 𝓎             , 𝒵             ]
  rw [𝓋              ]
  apply 𝒦                rfl
  intro U _
  simp only [fhat, E, 𝒵             ]
  apply 𝒦                rfl
  intro S _
  ring

lemma parseval_sq {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) :
    E p (fun S => (f S) ^ 2) = ∑ U : Finset (Fin N), (fhat p f U) ^ 2 := by
  simpa [sq] using parseval hp0 hp1 f f

lemma variance_fourier {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (hf : ∀ S, f S = 0 ∨ f S = 1) :
    E p f * (1 - E p f) = ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅), (fhat p f U) ^ 2 := by
  have hsq : E p (fun S => (f S) ^ 2) = E p f := by
    congr 1; ext S
    rcases hf S with h | h <;> simp [h]
  rw [parseval_sq hp0 hp1 f] at hsq
  have hsplit : ∑ U : Finset (Fin N), (fhat p f U) ^ 2 =
      (fhat p f ∅) ^ 2 + ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅), (fhat p f U) ^ 2 := by
    have := 𝕐                    𝒜           (fun U : Finset (Fin N) => (fhat p f U) ^ 2) (𝒩               ∅)
    rw [← this]
    congr 1
    apply 𝒦                _ (fun _ _ => rfl)
    ext U; simp
  rw [hsplit, fhat_empty] at hsq
  nlinarith

end BiasedCube

section Hypercontractivity

noncomputable def noise {N : ℕ} (p rho : ℝ) (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ U : Finset (Fin N), rho ^ U.card * fhat p f U * chi p U S

lemma fhat_noise {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (rho : ℝ)
    (f : Finset (Fin N) → ℝ) (V : Finset (Fin N)) :
    fhat p (noise p rho f) V = rho ^ V.card * fhat p f V := by
  have h1 : fhat p (noise p rho f) V =
      ∑ U : Finset (Fin N), rho ^ U.card * fhat p f U * E p (fun S => chi p U S * chi p V S) := by
    show E p (fun S => noise p rho f S * chi p V S) = _
    unfold E
    simp only [noise, 𝓎             , 𝒵             ]
    refine 𝓋.trans               ?_
    apply 𝒦                rfl
    intro U _
    apply 𝒦                rfl
    intro S _
    ring
  rw [h1]
  simp_rw [chi_orthonormal hp0 hp1]
  simp

lemma noise_self_adjoint {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (rho : ℝ)
    (f g : Finset (Fin N) → ℝ) :
    E p (fun S => noise p rho f S * g S) = E p (fun S => f S * noise p rho g S) := by
  rw [parseval hp0 hp1, parseval hp0 hp1]
  apply 𝒦                rfl
  intro U _
  rw [fhat_noise hp0 hp1, fhat_noise hp0 hp1]
  ring

lemma noise_two_point {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    let rho := 𝒥         (p * (1 - p)) / 3
    p * (a + rho * b * phi p true) ^ 4 + (1 - p) * (a + rho * b * phi p false) ^ 4 ≤
      (a ^ 2 + b ^ 2) ^ 2 := by
  intro rho
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hq
  have hpq_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hrho_nn : 0 ≤ rho := div_nonneg (𝓩                _) (by norm_num)
  have hrho2 : rho ^ 2 = p * (1 - p) / 9 := by
    dsimp [rho]
    rw [div_pow, 𝓁            hpq_pos.le]
    norm_num
  have h1 : p * phi p true + (1 - p) * phi p false = 0 := phi_mean hp0 hp1
  have h2 : p * (phi p true) ^ 2 + (1 - p) * (phi p false) ^ 2 = 1 := phi_sq_mean hp0 hp1
  have h3_eq : p * (phi p true) ^ 3 + (1 - p) * (phi p false) ^ 3 =
      (1 - 2 * p) / 𝒥         (p * (1 - p)) := by
    simp only [phi, ↓reduceIte, 𝒱                 ]
    have ht : (𝒥         ((1 - p) / p)) ^ 3 = ((1 - p) / p) * 𝒥         ((1 - p) / p) := by
      rw [pow_succ, 𝓁            (div_nonneg hq.le hp0.le)]
    have hf : (-𝒥         (p / (1 - p))) ^ 3 = -((p / (1 - p)) * 𝒥         (p / (1 - p))) := by
      have hsq := 𝓁            (div_nonneg hp0.le hq.le)
      calc (-𝒥         (p / (1 - p))) ^ 3
          = -(𝒥         (p / (1 - p)) ^ 2 * 𝒥         (p / (1 - p))) := by ring
        _ = -((p / (1 - p)) * 𝒥         (p / (1 - p))) := by rw [hsq]
    rw [ht, hf, 𝔣             hq.le, 𝔣             hp0.le, 𝓽             hp0.le]
    have hsp : 𝒥         p ≠ 0 := (𝓣.mpr             hp0).ne'
    have hsq : 𝒥         (1 - p) ≠ 0 := (𝓣.mpr             hq).ne'
    field_simp
    have hsqp := 𝓊                  hp0.le
    have hsqq := 𝓊                  hq.le
    nlinarith
  have h4_eq : p * (phi p true) ^ 4 + (1 - p) * (phi p false) ^ 4 =
      ((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)) := by
    simp only [phi, ↓reduceIte, 𝒱                 ]
    have ht : (𝒥         ((1 - p) / p)) ^ 4 = ((1 - p) / p) ^ 2 := by
      calc (𝒥         ((1 - p) / p)) ^ 4 = ((𝒥         ((1 - p) / p)) ^ 2) ^ 2 := by ring
        _ = ((1 - p) / p) ^ 2 := by rw [𝓁            (div_nonneg hq.le hp0.le)]
    have hf : (-𝒥         (p / (1 - p))) ^ 4 = (p / (1 - p)) ^ 2 := by
      calc (-𝒥         (p / (1 - p))) ^ 4 = ((𝒥         (p / (1 - p))) ^ 2) ^ 2 := by ring
        _ = (p / (1 - p)) ^ 2 := by rw [𝓁            (div_nonneg hp0.le hq.le)]
    rw [ht, hf]
    field_simp
  have hexp : p * (a + rho * b * phi p true) ^ 4 + (1 - p) * (a + rho * b * phi p false) ^ 4 =
      a ^ 4 + 4 * rho * a ^ 3 * b * (p * phi p true + (1 - p) * phi p false) +
      6 * rho ^ 2 * a ^ 2 * b ^ 2 * (p * (phi p true) ^ 2 + (1 - p) * (phi p false) ^ 2) +
      4 * rho ^ 3 * a * b ^ 3 * (p * (phi p true) ^ 3 + (1 - p) * (phi p false) ^ 3) +
      rho ^ 4 * b ^ 4 * (p * (phi p true) ^ 4 + (1 - p) * (phi p false) ^ 4) := by
    ring
  rw [hexp, h1, h2, h3_eq, h4_eq]
  have h3_bound : rho ^ 3 * ((1 - 2 * p) / 𝒥         (p * (1 - p))) =
      p * (1 - p) * (1 - 2 * p) / 27 := by
    have hspq : 𝒥         (p * (1 - p)) ≠ 0 := (𝓣.mpr             hpq_pos).ne'
    have hrho3 : rho ^ 3 = (p * (1 - p) / 9) * (𝒥         (p * (1 - p)) / 3) := by
      rw [pow_succ, hrho2]
    rw [hrho3]
    field_simp
    ring
  have h4_bound : rho ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p))) =
      p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81 := by
    have hrho4 : rho ^ 4 = (p * (1 - p)) ^ 2 / 81 := by
      calc rho ^ 4 = (rho ^ 2) ^ 2 := by ring
        _ = (p * (1 - p) / 9) ^ 2 := by rw [hrho2]
        _ = (p * (1 - p)) ^ 2 / 81 := by ring
    rw [hrho4]
    field_simp
  have hc3 : |p * (1 - p) * (1 - 2 * p) / 27| ≤ 1 / 108 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_pos hp0 hpq_pos, mul_pos hq hpq_pos]
  have hc4 : p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81 ≤ 1 / 324 := by
    have hsum : (1 - p) ^ 3 + p ^ 3 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hpq_pos.le]
  have hab : 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) ≤
      (1 / 27) * (a ^ 2 * b ^ 2 + b ^ 4) := by
    have h1' : -(1 / 108) ≤ p * (1 - p) * (1 - 2 * p) / 27 := (abs_le.mp hc3).1
    have h2' : p * (1 - p) * (1 - 2 * p) / 27 ≤ 1 / 108 := (abs_le.mp hc3).2
    have h3' : 2 * |a * b ^ 3| ≤ a ^ 2 * b ^ 2 + b ^ 4 := by
      have : 0 ≤ (|a * b| - b ^ 2) ^ 2 := sq_nonneg _
      have hsq : |a * b| ^ 2 = a ^ 2 * b ^ 2 := by rw [sq_abs]; ring
      have hab3 : |a * b ^ 3| = |a * b| * b ^ 2 := by
        rw [show a * b ^ 3 = (a * b) * b ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg b)]
      rw [hab3]
      nlinarith
    have h4' : 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) ≤
        4 * (1 / 108) * |a * b ^ 3| := by
      calc 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3)
          ≤ |4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3)| := le_abs_self _
        _ = 4 * |p * (1 - p) * (1 - 2 * p) / 27| * |a * b ^ 3| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        _ ≤ 4 * (1 / 108) * |a * b ^ 3| := by
            gcongr
    have hnn : 0 ≤ a ^ 2 * b ^ 2 + b ^ 4 := by positivity
    linarith
  have hterm3 : 4 * rho ^ 3 * a * b ^ 3 * ((1 - 2 * p) / 𝒥         (p * (1 - p))) =
      4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) := by
    calc 4 * rho ^ 3 * a * b ^ 3 * ((1 - 2 * p) / 𝒥         (p * (1 - p)))
        = 4 * (rho ^ 3 * ((1 - 2 * p) / 𝒥         (p * (1 - p)))) * (a * b ^ 3) := by ring
      _ = 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) := by rw [h3_bound]
  have hterm4 : rho ^ 4 * b ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p))) =
      (p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81) * b ^ 4 := by
    calc rho ^ 4 * b ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)))
        = (rho ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)))) * b ^ 4 := by ring
      _ = (p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81) * b ^ 4 := by rw [h4_bound]
  rw [hterm3, hterm4, hrho2]
  have ha2b2 : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hb4 : 0 ≤ b ^ 4 := by positivity
  have e1 : p * (1 - p) * (a ^ 2 * b ^ 2) ≤ 1 / 4 * (a ^ 2 * b ^ 2) :=
    mul_le_mul_of_nonneg_right hpq_le ha2b2
  have e2 : (p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81) * b ^ 4 ≤ 1 / 324 * b ^ 4 :=
    mul_le_mul_of_nonneg_right hc4 hb4
  nlinarith [e1, e2, hab, ha2b2, hb4]

lemma hypercontractivity_2_4 {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) :
    let rho := 𝒥         (p * (1 - p)) / 3
    E p (fun S => (noise p rho f S) ^ 4) ≤ (E p (fun S => (f S) ^ 2)) ^ 2 := by
  intro rho
  induction N with
  | zero =>
    have hE : ∀ h : Finset (Fin 0) → ℝ, E p h = h ∅ := by
      intro h; unfold E; rw [sum_fin0]; simp [w]
    rw [hE, hE]
    have hnoise : noise p rho f ∅ = f ∅ := by
      unfold noise
      rw [sum_fin0]
      simp [fhat_empty, chi_empty, hE]
    simp only [hnoise]
    exact le_of_eq (by ring)
  | succ N ih =>
    let g : Finset (Fin N) → ℝ := fun S' =>
      p * f ((splitEquiv N).symm (S', true)) + (1 - p) * f ((splitEquiv N).symm (S', false))
    let h : Finset (Fin N) → ℝ := fun S' =>
      p * f ((splitEquiv N).symm (S', true)) * phi p true +
      (1 - p) * f ((splitEquiv N).symm (S', false)) * phi p false
    have hfhat_g : ∀ U' : Finset (Fin N),
        fhat p g U' = fhat p f ((splitEquiv N).symm (U', false)) := by
      intro U'
      unfold fhat
      rw [E_split p (fun S => f S * chi p ((splitEquiv N).symm (U', false)) S)]
      congr 1; ext S'
      simp only [g, chi_splitEquiv_symm, 𝒱                 , ↓reduceIte, mul_one]
      ring
    have hfhat_h : ∀ U' : Finset (Fin N),
        fhat p h U' = fhat p f ((splitEquiv N).symm (U', true)) := by
      intro U'
      unfold fhat
      rw [E_split p (fun S => f S * chi p ((splitEquiv N).symm (U', true)) S)]
      congr 1; ext S'
      simp only [h, chi_splitEquiv_symm, ↓reduceIte]
      ring
    have hnoise_split : ∀ (S' : Finset (Fin N)) (s : Bool),
        noise p rho f ((splitEquiv N).symm (S', s)) =
          noise p rho g S' + rho * noise p rho h S' * phi p s := by
      intro S' s
      unfold noise
      rw [← Equiv.sum_comp (splitEquiv N).symm, 𝓧                    ]
      simp_rw [𝓮               ]
      rw [𝓓                     ]
      rw [add_comm]
      congr 1
      · apply 𝒦                rfl
        intro U' _
        rw [splitEquiv_symm_card, chi_splitEquiv_symm, hfhat_g]
        simp
      · rw [𝒵             , 𝓎             ]
        apply 𝒦                rfl
        intro U' _
        rw [splitEquiv_symm_card, chi_splitEquiv_symm, hfhat_h]
        simp only [↓reduceIte, pow_succ]
        ring
    have hE_f2 : E p (fun S => (f S) ^ 2) =
        E p (fun S' => (g S') ^ 2) + E p (fun S' => (h S') ^ 2) := by
      rw [parseval_sq hp0 hp1 f, parseval_sq hp0 hp1 g, parseval_sq hp0 hp1 h]
      rw [← Equiv.sum_comp (splitEquiv N).symm, 𝓧                    ]
      simp_rw [𝓮               ]
      rw [𝓓                     , add_comm]
      congr 1 <;> (apply 𝒦                rfl; intro U' _; simp [hfhat_g, hfhat_h])
    rw [E_split]
    have hstep1 : E p (fun S' =>
        p * (noise p rho f ((splitEquiv N).symm (S', true))) ^ 4 +
        (1 - p) * (noise p rho f ((splitEquiv N).symm (S', false))) ^ 4) ≤
        E p (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) := by
      apply E_mono hp0.le hp1.le
      intro S'
      rw [hnoise_split S' true, hnoise_split S' false]
      exact noise_two_point hp0 hp1 (noise p rho g S') (noise p rho h S')
    have hstep2 : E p (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) =
        E p (fun S' => (noise p rho g S') ^ 4) +
        2 * E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2) +
        E p (fun S' => (noise p rho h S') ^ 4) := by
      have hexp : (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) =
          (fun S' => ((noise p rho g S') ^ 4 +
            2 * ((noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) +
            (noise p rho h S') ^ 4) := by
        ext S'; ring
      rw [hexp, E_add, E_add, E_const_mul]
    have hcs := E_cauchy_schwarz hp0.le hp1.le
      (fun S' => (noise p rho g S') ^ 2) (fun S' => (noise p rho h S') ^ 2)
    have hcs_simp : (E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) ^ 2 ≤
        E p (fun S' => (noise p rho g S') ^ 4) * E p (fun S' => (noise p rho h S') ^ 4) := by
      have e4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
      have h' := hcs
      simp only [e4] at h'
      exact h'
    have hg4_le := ih g
    have hh4_le := ih h
    have hg2_nn : 0 ≤ E p (fun S' => (g S') ^ 2) := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
    have hh2_nn : 0 ≤ E p (fun S' => (h S') ^ 2) := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
    have hg4_nn : 0 ≤ E p (fun S' => (noise p rho g S') ^ 4) :=
      E_nonneg hp0.le hp1.le (fun _ => by positivity)
    have hh4_nn : 0 ≤ E p (fun S' => (noise p rho h S') ^ 4) :=
      E_nonneg hp0.le hp1.le (fun _ => by positivity)
    have hcross : E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2) ≤
        E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2) := by
      have hsq_le : (E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) ^ 2 ≤
          (E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2)) ^ 2 := by
        calc (E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) ^ 2
            ≤ E p (fun S' => (noise p rho g S') ^ 4) * E p (fun S' => (noise p rho h S') ^ 4) := hcs_simp
          _ ≤ (E p (fun S' => (g S') ^ 2)) ^ 2 * (E p (fun S' => (h S') ^ 2)) ^ 2 :=
              mul_le_mul hg4_le hh4_le hh4_nn (sq_nonneg _)
          _ = (E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2)) ^ 2 := by ring
      nlinarith [mul_nonneg hg2_nn hh2_nn]
    rw [hE_f2]
    calc E p (fun S' =>
            p * (noise p rho f ((splitEquiv N).symm (S', true))) ^ 4 +
            (1 - p) * (noise p rho f ((splitEquiv N).symm (S', false))) ^ 4)
        ≤ E p (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) := hstep1
      _ = E p (fun S' => (noise p rho g S') ^ 4) +
          2 * E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2) +
          E p (fun S' => (noise p rho h S') ^ 4) := hstep2
      _ ≤ (E p (fun S' => (g S') ^ 2)) ^ 2 +
          2 * (E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2)) +
          (E p (fun S' => (h S') ^ 2)) ^ 2 := by linarith
      _ = (E p (fun S' => (g S') ^ 2) + E p (fun S' => (h S') ^ 2)) ^ 2 := by ring

lemma hypercontractivity_ternary {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : Finset (Fin N) → ℝ) (hg : ∀ S, g S = 0 ∨ g S = 1 ∨ g S = -1) :
    let rho := 𝒥         (p * (1 - p)) / 3
    E p (fun S => (noise p rho g S) ^ 2) ≤
      E p (fun S => (g S) ^ 2) * 𝒥         (E p (fun S => (g S) ^ 2)) := by
  intro rho
  let T := noise p rho g
  let F := noise p rho T
  have h1 : E p (fun S => (T S) ^ 2) = E p (fun S => g S * F S) := by
    have h := noise_self_adjoint hp0 hp1 rho g T
    simpa [T, F, sq] using h
  have hg_sq : ∀ S, (g S) ^ 2 = if g S = 0 then 0 else 1 := by
    intro S
    rcases hg S with h | h | h <;> simp [h]
  have hg_abs : ∀ S, g S * F S ≤ (g S) ^ 2 * |F S| := by
    intro S
    rcases hg S with h | h | h
    · simp [h]
    · simp [h, le_abs_self]
    · simp [h, neg_le_abs]
  have h2 : E p (fun S => (T S) ^ 2) ≤ E p (fun S => (g S) ^ 2 * |F S|) := by
    rw [h1]
    exact E_mono hp0.le hp1.le hg_abs
  have h3_cs1 : (E p (fun S => (g S) ^ 2 * |F S|)) ^ 2 ≤
      E p (fun S => (g S) ^ 2) * E p (fun S => (g S) ^ 2 * (F S) ^ 2) := by
    have hcs := E_cauchy_schwarz hp0.le hp1.le (fun S => (g S) ^ 2) (fun S => (g S) ^ 2 * |F S|)
    have hl : (fun S => (g S) ^ 2 * ((g S) ^ 2 * |F S|)) = fun S => (g S) ^ 2 * |F S| := by
      ext S; rcases hg S with h | h | h <;> simp [h]
    have hr1 : (fun S => ((g S) ^ 2) ^ 2) = fun S => (g S) ^ 2 := by
      ext S; rcases hg S with h | h | h <;> simp [h]
    have hr2 : (fun S => ((g S) ^ 2 * |F S|) ^ 2) = fun S => (g S) ^ 2 * (F S) ^ 2 := by
      ext S; rcases hg S with h | h | h <;> simp [h, sq_abs]
    rw [hl, hr1, hr2] at hcs
    exact hcs
  have h3_cs2 : (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 ≤
      E p (fun S => (g S) ^ 2) * E p (fun S => (F S) ^ 4) := by
    have hcs := E_cauchy_schwarz hp0.le hp1.le (fun S => (g S) ^ 2) (fun S => (F S) ^ 2)
    have hr1 : (fun S => ((g S) ^ 2) ^ 2) = fun S => (g S) ^ 2 := by
      ext S; rcases hg S with h | h | h <;> simp [h]
    have hr2 : (fun S => ((F S) ^ 2) ^ 2) = fun S => (F S) ^ 4 := by
      ext S; ring
    rw [hr1, hr2] at hcs
    exact hcs
  have h4 : E p (fun S => (F S) ^ 4) ≤ (E p (fun S => (T S) ^ 2)) ^ 2 :=
    hypercontractivity_2_4 hp0 hp1 T
  set a := E p (fun S => (T S) ^ 2)
  set b := E p (fun S => (g S) ^ 2)
  have ha_nn : 0 ≤ a := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
  have hb_nn : 0 ≤ b := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
  have hE_nn : 0 ≤ E p (fun S => (g S) ^ 2 * |F S|) :=
    E_nonneg hp0.le hp1.le (fun S => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hEF2_nn : 0 ≤ E p (fun S => (g S) ^ 2 * (F S) ^ 2) :=
    E_nonneg hp0.le hp1.le (fun S => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha4 : a ^ 4 ≤ b ^ 3 * a ^ 2 := by
    have h2sq : a ^ 2 ≤ (E p (fun S => (g S) ^ 2 * |F S|)) ^ 2 := by nlinarith
    have h2p4 : a ^ 4 ≤ ((E p (fun S => (g S) ^ 2 * |F S|)) ^ 2) ^ 2 := by
      have : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg a) h2sq 2
    have hstep : ((E p (fun S => (g S) ^ 2 * |F S|)) ^ 2) ^ 2 ≤
        b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 := by
      calc ((E p (fun S => (g S) ^ 2 * |F S|)) ^ 2) ^ 2
          ≤ (b * E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h3_cs1 2
        _ = b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 := by ring
    have hstep2 : b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 ≤
        b ^ 3 * a ^ 2 := by
      calc b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2
          ≤ b ^ 2 * (b * E p (fun S => (F S) ^ 4)) :=
            mul_le_mul_of_nonneg_left h3_cs2 (sq_nonneg b)
        _ ≤ b ^ 2 * (b * a ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hb_nn) (sq_nonneg b)
        _ = b ^ 3 * a ^ 2 := by ring
    exact h2p4.trans (hstep.trans hstep2)
  by_cases ha0 : a = 0
  · rw [ha0]; exact mul_nonneg hb_nn (𝓩                _)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have ha2_le : a ^ 2 ≤ b ^ 3 := by
      have : a ^ 2 * a ^ 2 ≤ b ^ 3 * a ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (sq_pos_of_pos ha_pos)
    have hrhs_sq : (b * 𝒥         b) ^ 2 = b ^ 3 := by
      rw [mul_pow, 𝓁            hb_nn]; ring
    rw [← hrhs_sq] at ha2_le
    nlinarith [mul_nonneg hb_nn (𝓩                b)]

end Hypercontractivity

section BiasedKKL

def deriv {N : ℕ} (f : Finset (Fin N) → ℝ) (i : Fin N) (S : Finset (Fin N)) : ℝ :=
  f (insert i S) - f (S.erase i)

noncomputable def infl {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) (i : Fin N) : ℝ :=
  E p (fun S => (deriv f i S) ^ 2)

lemma E_split_coord {N : ℕ} (p : ℝ) (i : Fin N) (h : Finset (Fin N) → ℝ) :
    E p h = ∑ S ∈ 𝒜.filter           (fun S : Finset (Fin N) => i ∉ S),
      (w p (insert i S) * h (insert i S) + w p S * h S) := by
  unfold E
  rw [← 𝒴                                    𝒜           (fun S : Finset (Fin N) => i ∈ S)]
  rw [𝓓                     ]
  congr 1
  symm
  apply 𝓸               (fun S => insert i S)
  · intro S hS
    simp only [𝒞                , 𝒩              , true_and] at hS ⊢
    exact 𝓀                      i S
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [𝓈             , 𝒞                , 𝒩              , true_and] at hS₁ hS₂
    have := congr_arg (fun T => T.erase i) heq
    simpa [𝒲                   hS₁, 𝒲                   hS₂] using this
  · intro T hT
    simp only [𝓈             , 𝒞                , 𝒩              , true_and] at hT
    refine ⟨T.erase i, ?_, 𝒾                   hT⟩
    simp
  · intro S _; rfl

lemma w_insert_of_notMem {N : ℕ} {p : ℝ} (hp1 : p < 1) {i : Fin N} {S : Finset (Fin N)}
    (hi : i ∉ S) :
    w p (insert i S) * (1 - p) = w p S * p := by
  unfold w
  rw [𝒶                            hi]
  have hlt : S.card < N := by
    have hsub : insert i S ⊆ 𝒜           := 𝒪                  _
    have hc := 𝓠                   hsub
    rw [𝒶                            hi, 𝒹               , 𝒷               ] at hc
    omega
  have hsub : N - S.card = (N - (S.card + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ]
  ring

lemma chi_insert_of_notMem {N : ℕ} (p : ℝ) {i : Fin N} {U S : Finset (Fin N)} (hi : i ∉ S) :
    chi p U (insert i S) = if i ∈ U then phi p true * chi p (U.erase i) S else chi p U S := by
  unfold chi
  by_cases hiU : i ∈ U
  · simp only [hiU, ↓reduceIte]
    rw [← 𝔁                     U _ hiU]
    congr 1
    · simp
    · apply 𝓭                 rfl
      intro j hj
      have hji : j ≠ i := (𝒽.mp                hj).1
      simp [𝓖                , hji]
  · simp only [hiU, ↓reduceIte]
    apply 𝓭                 rfl
    intro j hj
    have hji : j ≠ i := fun h => hiU (h ▸ hj)
    simp [𝓖                , hji]

lemma chi_of_notMem {N : ℕ} (p : ℝ) {i : Fin N} {U S : Finset (Fin N)} (hi : i ∉ S) :
    chi p U S = if i ∈ U then phi p false * chi p (U.erase i) S else chi p U S := by
  unfold chi
  by_cases hiU : i ∈ U
  · simp only [hiU, ↓reduceIte]
    rw [← 𝔁                     U _ hiU]
    simp [hi]
  · simp only [hiU, ↓reduceIte]

lemma fhat_deriv {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (i : Fin N) (U : Finset (Fin N)) :
    fhat p (deriv f i) U =
      if i ∈ U then 0 else fhat p f (insert i U) / 𝒥         (p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have hspq : 𝒥         (p * (1 - p)) ≠ 0 := (𝓣.mpr             hpq).ne'
  unfold fhat
  rw [E_split_coord p i]
  by_cases hiU : i ∈ U
  · simp only [hiU, ↓reduceIte]
    apply 𝓑                 
    intro S hS
    simp only [𝒞                , 𝒩              , true_and] at hS
    have hd1 : deriv f i (insert i S) = f (insert i S) - f S := by
      simp [deriv, 𝒲                   hS]
    have hd2 : deriv f i S = f (insert i S) - f S := by
      simp [deriv, 𝓛                         hS]
    rw [hd1, hd2, chi_insert_of_notMem p (U := U) hS, chi_of_notMem p (i := i) (U := U) hS]
    simp only [hiU, ↓reduceIte, if_true]
    have hw := w_insert_of_notMem hp1 hS
    have hm := phi_mean hp0 hp1
    have hcomb : w p (insert i S) * phi p true + w p S * phi p false = 0 := by
      have hmul : (w p (insert i S) * phi p true + w p S * phi p false) * (1 - p) = 0 := by
        calc (w p (insert i S) * phi p true + w p S * phi p false) * (1 - p)
            = (w p (insert i S) * (1 - p)) * phi p true + w p S * ((1 - p) * phi p false) := by ring
          _ = w p S * (p * phi p true + (1 - p) * phi p false) := by rw [hw]; ring
          _ = 0 := by rw [hm, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_right hq.ne'
    calc w p (insert i S) * ((f (insert i S) - f S) * (phi p true * chi p (U.erase i) S)) +
          w p S * ((f (insert i S) - f S) * (phi p false * chi p (U.erase i) S))
        = (w p (insert i S) * phi p true + w p S * phi p false) *
            ((f (insert i S) - f S) * chi p (U.erase i) S) := by ring
      _ = 0 := by rw [hcomb, zero_mul]
  · simp only [hiU, ↓reduceIte]
    rw [E_split_coord p i, 𝔜             ]
    apply 𝒦                rfl
    intro S hS
    simp only [𝒞                , 𝒩              , true_and] at hS
    have hd1 : deriv f i (insert i S) = f (insert i S) - f S := by
      simp [deriv, 𝒲                   hS]
    have hd2 : deriv f i S = f (insert i S) - f S := by
      simp [deriv, 𝓛                         hS]
    rw [hd1, hd2, chi_insert_of_notMem p (U := U) hS, chi_insert_of_notMem p (U := insert i U) hS,
      chi_of_notMem p (i := i) (U := insert i U) hS]
    simp only [hiU, ↓reduceIte, 𝓀                     , 𝒲                   hiU, if_true, if_false]
    have hw := w_insert_of_notMem hp1 hS
    have hpt : p * phi p true = 𝒥         (p * (1 - p)) := by
      simp only [phi, ↓reduceIte]
      exact mul_sqrt_div hp0 hq
    have hpf : (1 - p) * phi p false = -𝒥         (p * (1 - p)) := by
      have hm := phi_mean hp0 hp1
      linarith
    have hLHS : w p (insert i S) + w p S = w p S / (1 - p) := by
      have : (w p (insert i S) + w p S) * (1 - p) = w p S := by linarith
      field_simp [hq.ne']
      linarith
    have hRHS1 : w p (insert i S) * phi p true = w p S * 𝒥         (p * (1 - p)) / (1 - p) := by
      have : (w p (insert i S) * phi p true) * (1 - p) = w p S * 𝒥         (p * (1 - p)) := by
        calc (w p (insert i S) * phi p true) * (1 - p)
            = (w p (insert i S) * (1 - p)) * phi p true := by ring
          _ = w p S * (p * phi p true) := by rw [hw]; ring
          _ = w p S * 𝒥         (p * (1 - p)) := by rw [hpt]
      field_simp [hq.ne']
      linarith
    have hRHS2 : w p S * phi p false = -(w p S * 𝒥         (p * (1 - p)) / (1 - p)) := by
      have : (w p S * phi p false) * (1 - p) = -(w p S * 𝒥         (p * (1 - p))) := by
        calc (w p S * phi p false) * (1 - p)
            = w p S * ((1 - p) * phi p false) := by ring
          _ = -(w p S * 𝒥         (p * (1 - p))) := by rw [hpf]; ring
      field_simp [hq.ne']
      linarith
    calc w p (insert i S) * ((f (insert i S) - f S) * chi p U S) +
          w p S * ((f (insert i S) - f S) * chi p U S)
        = (w p (insert i S) + w p S) * ((f (insert i S) - f S) * chi p U S) := by ring
      _ = (w p S / (1 - p)) * ((f (insert i S) - f S) * chi p U S) := by rw [hLHS]
      _ = (w p (insert i S) * (f (insert i S) * (phi p true * chi p U S)) +
            w p S * (f S * (phi p false * chi p U S))) / 𝒥         (p * (1 - p)) := by
          have hnum : w p (insert i S) * (f (insert i S) * (phi p true * chi p U S)) +
              w p S * (f S * (phi p false * chi p U S)) =
              (w p S * 𝒥         (p * (1 - p)) / (1 - p)) * ((f (insert i S) - f S) * chi p U S) := by
            calc w p (insert i S) * (f (insert i S) * (phi p true * chi p U S)) +
                  w p S * (f S * (phi p false * chi p U S))
                = (w p (insert i S) * phi p true) * (f (insert i S) * chi p U S) +
                  (w p S * phi p false) * (f S * chi p U S) := by ring
              _ = (w p S * 𝒥         (p * (1 - p)) / (1 - p)) *
                    ((f (insert i S) - f S) * chi p U S) := by rw [hRHS1, hRHS2]; ring
          rw [hnum]
          field_simp [hspq, hq.ne']

lemma infl_fourier {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (i : Fin N) :
    p * (1 - p) * infl p f i =
      ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => i ∈ U), (fhat p f U) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  unfold infl
  rw [parseval_sq hp0 hp1]
  simp_rw [fhat_deriv hp0 hp1 f i]
  rw [← 𝒴                                    𝒜           (fun U : Finset (Fin N) => i ∈ U)]
  have hzero : ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => i ∈ U),
      (if i ∈ U then (0 : ℝ) else fhat p f (insert i U) / 𝒥         (p * (1 - p))) ^ 2 = 0 := by
    apply 𝓑                 
    intro U hU
    simp only [𝒞                , 𝒩              , true_and] at hU
    simp [hU]
  rw [hzero, zero_add, 𝒵             ]
  apply 𝓸               (fun U => insert i U)
  · intro U hU
    simp only [𝒞                , 𝒩              , true_and] at hU ⊢
    exact 𝓀                      i U
  · intro U₁ hU₁ U₂ hU₂ heq
    simp only [𝓈             , 𝒞                , 𝒩              , true_and] at hU₁ hU₂
    have := congr_arg (fun T => T.erase i) heq
    simpa [𝒲                   hU₁, 𝒲                   hU₂] using this
  · intro V hV
    simp only [𝓈             , 𝒞                , 𝒩              , true_and] at hV
    refine ⟨V.erase i, ?_, 𝒾                   hV⟩
    simp
  · intro U hU
    simp only [𝒞                , 𝒩              , true_and] at hU
    simp only [hU, ↓reduceIte, div_pow, 𝓁            hpq.le]
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp

lemma noise_deriv_fourier {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (rho : ℝ)
    (f : Finset (Fin N) → ℝ) (i : Fin N) :
    p * (1 - p) * E p (fun S => (noise p rho (deriv f i) S) ^ 2) =
      ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => i ∈ U),
        rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [parseval_sq hp0 hp1]
  simp_rw [fhat_noise hp0 hp1 rho (deriv f i), fhat_deriv hp0 hp1 f i]
  rw [← 𝒴                                    𝒜           (fun U : Finset (Fin N) => i ∈ U)]
  have hzero : ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => i ∈ U),
      (rho ^ U.card * if i ∈ U then (0 : ℝ) else fhat p f (insert i U) / 𝒥         (p * (1 - p))) ^ 2 = 0 := by
    apply 𝓑                 
    intro U hU
    simp only [𝒞                , 𝒩              , true_and] at hU
    simp [hU]
  rw [hzero, zero_add, 𝒵             ]
  apply 𝓸               (fun U => insert i U)
  · intro U hU
    simp only [𝒞                , 𝒩              , true_and] at hU ⊢
    exact 𝓀                      i U
  · intro U₁ hU₁ U₂ hU₂ heq
    simp only [𝓈             , 𝒞                , 𝒩              , true_and] at hU₁ hU₂
    have := congr_arg (fun T => T.erase i) heq
    simpa [𝒲                   hU₁, 𝒲                   hU₂] using this
  · intro V hV
    simp only [𝓈             , 𝒞                , 𝒩              , true_and] at hV
    refine ⟨V.erase i, ?_, 𝒾                   hV⟩
    simp
  · intro U hU
    simp only [𝒞                , 𝒩              , true_and] at hU
    simp only [hU, ↓reduceIte, 𝒶                            hU, 𝔗                 ]
    rw [mul_pow, div_pow, 𝓁            hpq.le, ← pow_mul, mul_comm U.card 2]
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp

lemma biased_kkl {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (hf : ∀ S, f S = 0 ∨ f S = 1)
    (k : ℕ) (hk : 1 ≤ k) (hN : 0 < N) :
    let V := E p f * (1 - E p f)
    let rho := 𝒥         (p * (1 - p)) / 3
    0 < V →
    ∃ i : Fin N, min ((k : ℝ) * V / (2 * p * (1 - p) * (N : ℝ)))
      (rho ^ (4 * (k - 1)) / ((k : ℝ) ^ 2)) ≤ infl p f i := by
  intro V rho hV
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have hrho_pos : 0 < rho := div_pos (𝓣.mpr             hpq) (by norm_num)
  have hrho_le1 : rho ≤ 1 := by
    have hpq_le : p * (1 - p) ≤ 1 := by nlinarith
    have hsq : 𝒥         (p * (1 - p)) ≤ 1 := by
      simpa using 𝔔                 hpq_le
    dsimp [rho]; linarith
  have hne : (𝒜           : Finset (Fin N)).Nonempty := by
    exact ⟨⟨0, hN⟩, 𝒩               _⟩
  obtain ⟨i₀, _, hi₀⟩ := 𝕁                       𝒜           (infl p f) hne
  refine ⟨i₀, ?_⟩
  set M := infl p f i₀
  have hM_nn : 0 ≤ M := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
  set I := ∑ i : Fin N, infl p f i
  have hI_le : I ≤ (N : ℝ) * M := by
    calc I = ∑ i : Fin N, infl p f i := rfl
      _ ≤ ∑ _i : Fin N, M := 𝒰                 (fun i _ => hi₀ i (𝒩               i))
      _ = (N : ℝ) * M := by simp
  have hI_fourier : p * (1 - p) * I =
      ∑ U : Finset (Fin N), (U.card : ℝ) * (fhat p f U) ^ 2 := by
    simp only [I, 𝒵             , infl_fourier hp0 hp1 f]
    have hrewrite : ∀ i : Fin N,
        ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => i ∈ U), (fhat p f U) ^ 2 =
        ∑ U : Finset (Fin N), if i ∈ U then (fhat p f U) ^ 2 else 0 := by
      intro i; rw [𝔐                ]
    simp_rw [hrewrite]
    rw [𝓋              ]
    apply 𝒦                rfl
    intro U _
    simp only [𝔉                 , 𝔏                , 𝓨               , nsmul_eq_mul]
  by_cases hcase : (k : ℝ) * V / 2 ≤ p * (1 - p) * I
  · apply le_trans (min_le_left _ _)
    have hNpos : (0 : ℝ) < N := 𝒳.mpr            hN
    rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) * V ≤ 2 * (p * (1 - p) * I) := by linarith
    have : 2 * (p * (1 - p) * I) ≤ 2 * (p * (1 - p) * ((N : ℝ) * M)) := by nlinarith
    nlinarith
  · push_neg at hcase
    apply le_trans (min_le_right _ _)
    have hhyper_sum : ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅),
        (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 ≤
        p * (1 - p) * 𝒥         M * I := by
      have hLHS : ∑ i : Fin N, p * (1 - p) * E p (fun S => (noise p rho (deriv f i) S) ^ 2) =
          ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅),
            (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
        simp_rw [noise_deriv_fourier hp0 hp1 rho f]
        have hrew : ∀ i : Fin N,
            ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => i ∈ U),
              rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 =
            ∑ U : Finset (Fin N), if i ∈ U then rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 else 0 := by
          intro i; rw [𝔐                ]
        simp_rw [hrew]
        rw [𝓋              ]
        rw [← 𝒴                                    𝒜           (fun U : Finset (Fin N) => U ≠ ∅)]
        have hz : ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => ¬U ≠ ∅),
            ∑ i : Fin N, (if i ∈ U then rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 else 0) = 0 := by
          apply 𝓑                 
          intro U hU
          simp only [𝒞                , 𝒩              , true_and, not_not] at hU
          subst hU; simp
        rw [hz, add_zero]
        apply 𝒦                rfl
        intro U _
        simp only [𝔉                 , 𝔏                , 𝓨               , nsmul_eq_mul]
        ring
      rw [← hLHS]
      calc ∑ i : Fin N, p * (1 - p) * E p (fun S => (noise p rho (deriv f i) S) ^ 2)
          ≤ ∑ i : Fin N, p * (1 - p) * (infl p f i * 𝒥         (infl p f i)) := by
            apply 𝒰                
            intro i _
            apply mul_le_mul_of_nonneg_left _ hpq.le
            have htern : ∀ S, deriv f i S = 0 ∨ deriv f i S = 1 ∨ deriv f i S = -1 := by
              intro S
              unfold deriv
              rcases hf (insert i S) with h1 | h1 <;> rcases hf (S.erase i) with h2 | h2 <;>
                simp [h1, h2]
            exact hypercontractivity_ternary hp0 hp1 (deriv f i) htern
        _ ≤ ∑ i : Fin N, p * (1 - p) * (infl p f i * 𝒥         M) := by
            apply 𝒰                
            intro i _
            have hinf_nn : 0 ≤ infl p f i := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (𝔔                 (hi₀ i (𝒩               i))) hinf_nn)
              hpq.le
        _ = p * (1 - p) * 𝒥         M * I := by
            simp only [I, 𝒵             ]
            apply 𝒦                rfl; intro i _; ring
    have htail : ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => k < U.card),
        (fhat p f U) ^ 2 ≤ p * (1 - p) * I / (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := 𝒳.mpr            (by omega)
      rw [le_div_iff₀ hkpos, hI_fourier, 𝓎             ]
      calc ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => k < U.card), (fhat p f U) ^ 2 * (k : ℝ)
          ≤ ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => k < U.card), (U.card : ℝ) * (fhat p f U) ^ 2 := by
            apply 𝒰                
            intro U hU
            simp only [𝒞                , 𝒩              , true_and] at hU
            have : (k : ℝ) ≤ (U.card : ℝ) := 𝓚.mpr           hU.le
            nlinarith [sq_nonneg (fhat p f U)]
        _ ≤ ∑ U : Finset (Fin N), (U.card : ℝ) * (fhat p f U) ^ 2 := by
            apply 𝔱                               
            intro U; exact mul_nonneg (𝒻               _) (sq_nonneg _)
    have hlow : V / 2 ≤ ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k),
        (fhat p f U) ^ 2 := by
      have hvar := variance_fourier hp0 hp1 f hf
      have hsplit : ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅), (fhat p f U) ^ 2 =
          ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k), (fhat p f U) ^ 2 +
          ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => k < U.card), (fhat p f U) ^ 2 := by
        rw [← 𝒴                                   
          (𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅)) (fun U => U.card ≤ k)]
        congr 1
        · apply 𝒦                _ (fun _ _ => rfl)
          ext U; simp
        · apply 𝒦                _ (fun _ _ => rfl)
          ext U; simp only [𝒞                , 𝒩              , true_and, not_le]
          constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩
            intro he; subst he; simp at h
      have hkpos : (0 : ℝ) < k := 𝒳.mpr            (by omega)
      have htail_lt : p * (1 - p) * I / (k : ℝ) < V / 2 := by
        rw [div_lt_iff₀ hkpos]; linarith
      linarith
    have hlow_rho : rho ^ (2 * (k - 1)) * (V / 2) ≤
        ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅),
          (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
      calc rho ^ (2 * (k - 1)) * (V / 2)
          ≤ rho ^ (2 * (k - 1)) *
              ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k), (fhat p f U) ^ 2 :=
            mul_le_mul_of_nonneg_left hlow (pow_nonneg hrho_pos.le _)
        _ = ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k),
              rho ^ (2 * (k - 1)) * (fhat p f U) ^ 2 := by rw [𝒵             ]
        _ ≤ ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k),
              (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
            apply 𝒰                
            intro U hU
            simp only [𝒞                , 𝒩              , true_and] at hU
            have hcard1 : 1 ≤ U.card := 𝔶.mpr                  (𝔷.mpr                            hU.1)
            have hcard1' : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr hcard1
            have hexp : 2 * (U.card - 1) ≤ 2 * (k - 1) := by omega
            have hpow : rho ^ (2 * (k - 1)) ≤ rho ^ (2 * (U.card - 1)) :=
              pow_le_pow_of_le_one hrho_pos.le hrho_le1 hexp
            have h1 : rho ^ (2 * (k - 1)) ≤ (U.card : ℝ) * rho ^ (2 * (U.card - 1)) := by
              nlinarith [pow_nonneg hrho_pos.le (2 * (U.card - 1))]
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ ∑ U ∈ 𝒜.filter           (fun U : Finset (Fin N) => U ≠ ∅),
              (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
            apply 𝓇                                    
            · intro U hU
              simp only [𝒞                , 𝒩              , true_and] at hU ⊢
              exact hU.1
            · intro U _ _
              exact mul_nonneg (mul_nonneg (𝒻               _) (pow_nonneg hrho_pos.le _)) (sq_nonneg _)
    have hsqrt_bound : rho ^ (2 * (k - 1)) * (V / 2) ≤ 𝒥         M * ((k : ℝ) * V / 2) := by
      have : p * (1 - p) * 𝒥         M * I = 𝒥         M * (p * (1 - p) * I) := by ring
      have h1 : rho ^ (2 * (k - 1)) * (V / 2) ≤ 𝒥         M * (p * (1 - p) * I) := by linarith
      have h2 : 𝒥         M * (p * (1 - p) * I) ≤ 𝒥         M * ((k : ℝ) * V / 2) :=
        mul_le_mul_of_nonneg_left hcase.le (𝓩                _)
      exact h1.trans h2
    have hsqrt_le : rho ^ (2 * (k - 1)) / (k : ℝ) ≤ 𝒥         M := by
      have hkpos : (0 : ℝ) < k := 𝒳.mpr            (by omega)
      rw [div_le_iff₀ hkpos]
      have hV2 : 0 < V / 2 := by linarith
      have : rho ^ (2 * (k - 1)) * (V / 2) ≤ (𝒥         M * (k : ℝ)) * (V / 2) := by linarith
      exact le_of_mul_le_mul_right this hV2
    have hsq : (rho ^ (2 * (k - 1)) / (k : ℝ)) ^ 2 ≤ (𝒥         M) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (pow_nonneg hrho_pos.le _) (𝒻               _)) hsqrt_le 2
    rw [𝓁            hM_nn, div_pow, ← pow_mul] at hsq
    have h4 : 2 * (k - 1) * 2 = 4 * (k - 1) := by ring
    rw [h4] at hsq
    exact hsq

def expand {N : ℕ} (A : Set (Finset (Fin N))) (T : Finset (Fin N)) : Set (Finset (Fin N)) :=
  {S | ∃ U ∈ A, S \ T = U \ T}

noncomputable def ind {N : ℕ} (B : Set (Finset (Fin N))) (S : Finset (Fin N)) : ℝ := by
  classical
  exact if S ∈ B then 1 else 0

lemma ind_zero_or_one {N : ℕ} (B : Set (Finset (Fin N))) (S : Finset (Fin N)) :
    ind B S = 0 ∨ ind B S = 1 := by
  classical
  unfold ind
  split_ifs <;> simp

lemma expand_empty {N : ℕ} (A : Set (Finset (Fin N))) : expand A ∅ = A := by
  ext S; simp [expand]

lemma expand_insert_iff {N : ℕ} (A : Set (Finset (Fin N))) (T : Finset (Fin N))
    (i : Fin N) (S : Finset (Fin N)) :
    S ∈ expand A (insert i T) ↔ insert i S ∈ expand A T ∨ S.erase i ∈ expand A T := by
  constructor
  · rintro ⟨U, hU, hEq⟩
    by_cases hiU : i ∈ U
    · left
      refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi
        by_cases hiT : x ∈ T <;> simp [hiT, hiU]
      · have hx := 𝓴.mp              hEq x
        simp only [𝓘               , 𝓖                , hxi, false_or] at hx ⊢
        exact hx
    · right
      refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hiU]
      · have hx := 𝓴.mp              hEq x
        simp only [𝓘               , 𝓖                , 𝒽               , hxi, false_or,
          ne_eq, not_false_eq_true, true_and] at hx ⊢
        exact hx
  · rintro (⟨U, hU, hEq⟩ | ⟨U, hU, hEq⟩)
    · refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · have hx := 𝓴.mp              hEq x
        simp only [𝓘               , 𝓖                , hxi, false_or] at hx ⊢
        exact hx
    · refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · have hx := 𝓴.mp              hEq x
        simp only [𝓘               , 𝓖                , 𝒽               , hxi, false_or,
          ne_eq, not_false_eq_true, true_and] at hx ⊢
        exact hx

lemma expand_greedy_step {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset (Fin N))) (T : Finset (Fin N)) (i : Fin N) :
    min p (1 - p) * infl p (ind (expand A T)) i ≤
      E p (ind (expand A (insert i T))) - E p (ind (expand A T)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [← E_sub]
  unfold infl
  rw [← E_const_mul, E_split_coord p i, E_split_coord p i]
  apply 𝒰                
  intro S hS
  simp only [𝒞                , 𝒩              , true_and] at hS
  have hw := w_insert_of_notMem hp1 hS
  have hw_nn : 0 ≤ w p S := w_nonneg hp0.le hp1.le S
  have hwi_nn : 0 ≤ w p (insert i S) := w_nonneg hp0.le hp1.le (insert i S)
  have hd1 : deriv (ind (expand A T)) i (insert i S) =
      ind (expand A T) (insert i S) - ind (expand A T) S := by
    simp [deriv, 𝒲                   hS]
  have hd2 : deriv (ind (expand A T)) i S =
      ind (expand A T) (insert i S) - ind (expand A T) S := by
    simp [deriv, 𝓛                         hS]
  have hmem1 : insert i S ∈ expand A (insert i T) ↔
      insert i S ∈ expand A T ∨ S ∈ expand A T := by
    rw [expand_insert_iff]; simp [𝒲                   hS]
  have hmem2 : S ∈ expand A (insert i T) ↔
      insert i S ∈ expand A T ∨ S ∈ expand A T := by
    rw [expand_insert_iff]; simp [𝓛                         hS]
  rw [hd1, hd2]
  by_cases h1 : insert i S ∈ expand A T <;> by_cases h2 : S ∈ expand A T
  · simp [ind, h1, h2, hmem1, hmem2]
  · simp only [ind, h1, h2, hmem1, hmem2, true_or, ↓reduceIte, sub_zero, one_pow, mul_one,
      sub_self, mul_zero, zero_add]
    have hsum : w p (insert i S) + w p S = w p S / (1 - p) := by
      have : (w p (insert i S) + w p S) * (1 - p) = w p S := by linarith
      field_simp [hq.ne']; linarith
    have hmin : min p (1 - p) ≤ 1 - p := min_le_right _ _
    calc w p (insert i S) * min p (1 - p) + w p S * min p (1 - p)
        = (w p (insert i S) + w p S) * min p (1 - p) := by ring
      _ = (w p S / (1 - p)) * min p (1 - p) := by rw [hsum]
      _ ≤ (w p S / (1 - p)) * (1 - p) :=
          mul_le_mul_of_nonneg_left hmin (div_nonneg hw_nn hq.le)
      _ = w p S := by field_simp [hq.ne']
  · simp only [ind, h1, h2, hmem1, hmem2, or_true, ↓reduceIte, zero_sub, neg_sq, one_pow,
      mul_one, sub_self, mul_zero, add_zero, sub_zero]
    have hsum : w p (insert i S) + w p S = w p (insert i S) / p := by
      have : (w p (insert i S) + w p S) * p = w p (insert i S) := by linarith
      field_simp [hp0.ne']; linarith
    have hmin : min p (1 - p) ≤ p := min_le_left _ _
    calc w p (insert i S) * min p (1 - p) + w p S * min p (1 - p)
        = (w p (insert i S) + w p S) * min p (1 - p) := by ring
      _ = (w p (insert i S) / p) * min p (1 - p) := by rw [hsum]
      _ ≤ (w p (insert i S) / p) * p :=
          mul_le_mul_of_nonneg_left hmin (div_nonneg hwi_nn hp0.le)
      _ = w p (insert i S) := by field_simp [hp0.ne']
  · simp [ind, h1, h2, hmem1, hmem2]

lemma biased_agreement {p c δ ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Set (Finset (Fin N)),
      c ≤ E p (ind A) →
      ∃ T : Finset (Fin N), (T.card : ℝ) < δ * (N : ℝ) ∧
        1 - ε ≤ E p (ind (expand A T)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have hm_pos : 0 < min p (1 - p) := lt_min hp0 hq
  let rho := 𝒥         (p * (1 - p)) / 3
  have hrho_pos : 0 < rho := div_pos (𝓣.mpr             hpq) (by norm_num)
  let k : ℕ := 𝓐        (6 * p * (1 - p) / (δ * c * ε * min p (1 - p))) + 1
  have hk1 : 1 ≤ k := by omega
  have hk_ge : 6 * p * (1 - p) / (δ * c * ε * min p (1 - p)) ≤ (k : ℝ) := by
    have h1 := 𝓙           (6 * p * (1 - p) / (δ * c * ε * min p (1 - p)))
    have h2 : (𝓐        (6 * p * (1 - p) / (δ * c * ε * min p (1 - p))) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast 𝓫           _
    exact h1.trans h2
  let N₁ : ℕ := 𝓐        (3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1)))) + 1
  let N₂ : ℕ := 𝓐        (6 / δ) + 1
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN A hA
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < N := 𝒳.mpr            hN_pos
  have hstep_size : ∀ T : Finset (Fin N),
      c ≤ E p (ind (expand A T)) → E p (ind (expand A T)) < 1 - ε →
      ∃ i : Fin N, 3 / (δ * (N : ℝ)) ≤
        E p (ind (expand A (insert i T))) - E p (ind (expand A T)) := by
    intro T hT_lo hT_hi
    have hV_ge : c * ε ≤ E p (ind (expand A T)) * (1 - E p (ind (expand A T))) := by
      have : ε ≤ 1 - E p (ind (expand A T)) := by linarith
      exact mul_le_mul hT_lo this hε.le (le_trans hc.le hT_lo)
    have hV_pos : 0 < E p (ind (expand A T)) * (1 - E p (ind (expand A T))) :=
      lt_of_lt_of_le (mul_pos hc hε) hV_ge
    obtain ⟨i, hi⟩ := biased_kkl hp0 hp1 (ind (expand A T)) (ind_zero_or_one _) k hk1 hN_pos hV_pos
    refine ⟨i, ?_⟩
    have h1 : 3 / (δ * (N : ℝ)) ≤
        min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
          (2 * p * (1 - p) * (N : ℝ))) := by
      have hk_mul : 6 * p * (1 - p) ≤ (k : ℝ) * (δ * c * ε * min p (1 - p)) := by
        rwa [div_le_iff₀ (by positivity)] at hk_ge
      rw [div_le_iff₀ (by positivity)]
      have hV_mul : 6 * p * (1 - p) ≤
          (k : ℝ) * (δ * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) * min p (1 - p)) := by
        have hkn : (0 : ℝ) ≤ (k : ℝ) := 𝒻               _
        have h0 : 0 ≤ (k : ℝ) * (δ * min p (1 - p)) := mul_nonneg hkn (mul_pos hδ hm_pos).le
        have h00 := mul_le_mul_of_nonneg_left hV_ge h0
        nlinarith [h00]
      have : 3 * (2 * p * (1 - p) * (N : ℝ)) ≤
          min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T))))) *
            (δ * (N : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hV_mul hN_real_pos.le]
      have hden : 0 < 2 * p * (1 - p) * (N : ℝ) := by positivity
      calc 3 = 3 * (2 * p * (1 - p) * (N : ℝ)) / (2 * p * (1 - p) * (N : ℝ)) := by field_simp
        _ ≤ min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T))))) *
              (δ * (N : ℝ)) / (2 * p * (1 - p) * (N : ℝ)) :=
            div_le_div_of_nonneg_right this hden.le
        _ = min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
              (2 * p * (1 - p) * (N : ℝ))) * (δ * (N : ℝ)) := by ring
    have h2 : 3 / (δ * (N : ℝ)) ≤ min p (1 - p) * (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2) := by
      have hN1' : 3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1))) ≤ (N : ℝ) := by
        have ha := 𝓙           (3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1))))
        have hb : (𝓐        (3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1)))) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (𝓫           _) hN1
        exact ha.trans hb
      have hden1 : 0 < δ * min p (1 - p) * rho ^ (4 * (k - 1)) := by positivity
      rw [div_le_iff₀ hden1] at hN1'
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ (by positivity)]
      calc 3 = 3 * (k : ℝ) ^ 2 / (k : ℝ) ^ 2 := by field_simp
        _ ≤ (N : ℝ) * (δ * min p (1 - p) * rho ^ (4 * (k - 1))) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hN1' hk_pos.le
        _ = min p (1 - p) * (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2) * (δ * (N : ℝ)) := by ring
    have hmin : 3 / (δ * (N : ℝ)) ≤ min p (1 - p) * infl p (ind (expand A T)) i := by
      calc 3 / (δ * (N : ℝ))
          ≤ min (min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
              (2 * p * (1 - p) * (N : ℝ))))
              (min p (1 - p) * (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2)) := le_min h1 h2
        _ = min p (1 - p) * min ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
              (2 * p * (1 - p) * (N : ℝ)))
              (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2) := (mul_min_of_nonneg _ _ hm_pos.le).symm
        _ ≤ min p (1 - p) * infl p (ind (expand A T)) i :=
            mul_le_mul_of_nonneg_left hi hm_pos.le
    exact hmin.trans (expand_greedy_step hp0 hp1 A T i)
  have hbuild : ∀ m : ℕ,
      ∃ T : Finset (Fin N), T.card ≤ m ∧
        (1 - ε ≤ E p (ind (expand A T)) ∨
         c + (m : ℝ) * (3 / (δ * (N : ℝ))) ≤ E p (ind (expand A T))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, by simp, Or.inr ?_⟩
      simpa [expand_empty] using hA
    | succ m ihm =>
      obtain ⟨T, hTcard, hTprop⟩ := ihm
      rcases hTprop with hdone | hprog
      · exact ⟨T, 𝔚                 hTcard, Or.inl hdone⟩
      · by_cases hdone : 1 - ε ≤ E p (ind (expand A T))
        · exact ⟨T, 𝔚                 hTcard, Or.inl hdone⟩
        · push_neg at hdone
          have hT_lo : c ≤ E p (ind (expand A T)) := by
            have : (0 : ℝ) ≤ (m : ℝ) * (3 / (δ * (N : ℝ))) := by positivity
            linarith
          obtain ⟨i, hi⟩ := hstep_size T hT_lo hdone
          refine ⟨insert i T, ?_, Or.inr ?_⟩
          · exact le_trans (𝕍                     i T) (Nat.succ_le_succ hTcard)
          · push_cast; linarith
  let m : ℕ := Nat.floor (δ * (N : ℝ) / 2)
  obtain ⟨T, hTcard, hTprop⟩ := hbuild m
  have hm_lt : (m : ℝ) < δ * (N : ℝ) := by
    have h1 : (m : ℝ) ≤ δ * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    linarith [mul_pos hδ hN_real_pos]
  have hT_lt : (T.card : ℝ) < δ * (N : ℝ) := lt_of_le_of_lt (𝓚.mpr           hTcard) hm_lt
  refine ⟨T, hT_lt, ?_⟩
  rcases hTprop with hdone | hprog
  · exact hdone
  · exfalso
    have hE_le1 : E p (ind (expand A T)) ≤ 1 := by
      calc E p (ind (expand A T)) ≤ E p (fun _ => 1) := by
            apply E_mono hp0.le hp1.le
            intro S; rcases ind_zero_or_one (expand A T) S with h | h <;> linarith
        _ = 1 := E_one p
    have hN2' : 6 / δ < (N : ℝ) := by
      have ha := 𝓙           (6 / δ)
      have hb : (𝓐        (6 / δ) : ℝ) < (N : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) hN2
      exact lt_of_le_of_lt ha hb
    have hm_gt : δ * (N : ℝ) / 2 - 1 < (m : ℝ) := 𝔎                    _
    have h3 : 1 < (m : ℝ) * (3 / (δ * (N : ℝ))) := by
      have h6 : 6 < δ * (N : ℝ) := by rwa [div_lt_iff₀ hδ, mul_comm] at hN2'
      have : (δ * (N : ℝ) / 2 - 1) * (3 / (δ * (N : ℝ))) < (m : ℝ) * (3 / (δ * (N : ℝ))) :=
        mul_lt_mul_of_pos_right hm_gt (by positivity)
      have heq : (δ * (N : ℝ) / 2 - 1) * (3 / (δ * (N : ℝ))) = 3 / 2 - 3 / (δ * (N : ℝ)) := by
        field_simp [hδ.ne', hN_real_pos.ne']
      have hfrac : 3 / (δ * (N : ℝ)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    linarith

end BiasedKKL

section Agreement

lemma E_half_eq_fraction {N : ℕ} (B : Set (Finset (Fin N))) :
    E (1 / 2 : ℝ) (ind B) = fraction 𝒜           (fun S => S ∈ B) := by
  classical
  unfold E fraction w ind
  have hw : ∀ S : Finset (Fin N),
      (1 / 2 : ℝ) ^ S.card * (1 - 1 / 2 : ℝ) ^ (N - S.card) = (2 ^ N : ℝ)⁻¹ := by
    intro S
    have hle : S.card ≤ N := by simpa using 𝓜                   S
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add, 𝔛                 hle, one_div, inv_pow]
  simp_rw [hw, ← 𝒵             ]
  have hsum : (∑ S : Finset (Fin N), if S ∈ B then (1 : ℝ) else 0) =
      ((𝒜.filter           (fun S => S ∈ B)).card : ℝ) := by
    simp [𝓏               ]
  rw [hsum]
  have hcard : ((𝒜           : Finset (Finset (Fin N))).card : ℝ) = (2 ^ N : ℝ) := by
    rw [𝒹               , 𝔬                  , 𝒷               ]
    norm_cast
  rw [hcard, div_eq_inv_mul]

lemma agreement_proof : AgreementQuestion := by
  intro c δ ε hc hδ hε
  obtain ⟨N₀, hN₀⟩ := biased_agreement (p := 1 / 2) (by norm_num) (by norm_num) hc hδ hε
  refine ⟨N₀, fun N hN A hA => ?_⟩
  rw [← E_half_eq_fraction] at hA
  obtain ⟨T, hTcard, hTE⟩ := hN₀ N hN A hA
  refine ⟨T, hTcard, ?_⟩
  rw [E_half_eq_fraction] at hTE
  exact hTE

end Agreement

section Partition

lemma exists_perm_map_eq {N : ℕ} (Q₁ Q₂ : Finset (Fin N)) (hcard : Q₁.card = Q₂.card) :
    ∃ τ : Equiv.Perm (Fin N), Q₁.map τ.toEmbedding = Q₂ := by
  classical
  have e1 : {x : Fin N // x ∈ Q₁} ≃ {x : Fin N // x ∈ Q₂} :=
    𝔪                     (by simp [hcard])
  refine ⟨e1.extendSubtype, ?_⟩
  apply 𝕄                             
  · intro y hy
    simp only [𝓅             , Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Equiv.extendSubtype_apply_of_mem e1 x hx]
    exact (e1 ⟨x, hx⟩).2
  · rw [𝔙              , hcard]

lemma map_mul_perm {N : ℕ} (P : Finset (Fin N)) (τ σ : Equiv.Perm (Fin N)) :
    P.map (τ * σ).toEmbedding = (P.map σ.toEmbedding).map τ.toEmbedding := by
  ext x
  simp only [𝓅             , Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, 𝔨                  ]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

lemma map_inv_map {N : ℕ} (τ : Equiv.Perm (Fin N)) (Q : Finset (Fin N)) :
    (Q.map τ.toEmbedding).map τ⁻¹.toEmbedding = Q := by
  ext x
  simp only [𝓅             , Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, by simp⟩

lemma map_map_inv {N : ℕ} (τ : Equiv.Perm (Fin N)) (Q : Finset (Fin N)) :
    (Q.map τ⁻¹.toEmbedding).map τ.toEmbedding = Q := by
  ext x
  simp only [𝓅             , Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨τ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩

lemma card_perm_map_eq {N : ℕ} (P Q₁ Q₂ : Finset (Fin N))
    (h1 : Q₁.card = P.card) (h2 : Q₂.card = P.card) :
    (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q₁)).card =
    (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q₂)).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq Q₁ Q₂ (h1.trans h2.symm)
  apply 𝓔               (fun σ _ => τ * σ)
  · intro σ hσ
    simp only [𝒞                , 𝒩              , true_and] at hσ ⊢
    calc P.map (τ * σ).toEmbedding = (P.map σ.toEmbedding).map τ.toEmbedding :=
          map_mul_perm P τ σ
      _ = Q₁.map τ.toEmbedding := by rw [hσ]
      _ = Q₂ := hτ
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [𝒞                , 𝒩              , true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [𝒞                , 𝒩              , true_and]
    have hτ' : Q₂.map τ⁻¹.toEmbedding = Q₁ := by
      rw [← hτ]
      exact map_inv_map τ Q₁
    calc P.map (τ⁻¹ * σ).toEmbedding = (P.map σ.toEmbedding).map τ⁻¹.toEmbedding :=
          map_mul_perm P τ⁻¹ σ
      _ = Q₂.map τ⁻¹.toEmbedding := by rw [hσ]
      _ = Q₁ := hτ'

lemma perm_avg_eq_slice_fraction {N n : ℕ} (P : Finset (Fin N)) (hP : P.card = n)
    (good : Finset (Fin N) → Prop) [hdec : DecidablePred good] :
    ((𝒜.filter           (fun σ : Equiv.Perm (Fin N) => good (P.map σ.toEmbedding))).card : ℝ) /
      (𝓗            (Equiv.Perm (Fin N)) : ℝ) =
    fraction (𝒜.powersetCard           n) good := by
  classical
  obtain rfl : hdec = fun S => Classical.propDecidable (good S) := Subsingleton.elim _ _
  unfold fraction
  have hPmem : P ∈ (𝒜           : Finset (Fin N)).powersetCard n := by
    simp [𝒢                      , hP]
  set F := (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = P)).card
  have hF_all : ∀ Q ∈ (𝒜           : Finset (Fin N)).powersetCard n,
      (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q)).card = F := by
    intro Q hQ
    simp only [𝒢                      , 𝒪                 , true_and] at hQ
    exact card_perm_map_eq P Q P (hQ.trans hP.symm) rfl
  have hcount : ∀ (Sset : Finset (Finset (Fin N))),
      Sset ⊆ (𝒜           : Finset (Fin N)).powersetCard n →
      (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding ∈ Sset)).card =
      Sset.card * F := by
    intro Sset hsub
    have hbi : (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding ∈ Sset)).card =
        ∑ Q ∈ Sset, (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q)).card := by
      rw [← 𝓢                  ]
      · congr 1; ext σ; simp
      · intro Q₁ _ Q₂ _ hne
        change Disjoint _ _
        rw [𝓌                   ]
        intro σ h1 h2
        simp only [𝒞                , 𝒩              , true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hbi]
    calc ∑ Q ∈ Sset, (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q)).card
        = ∑ _Q ∈ Sset, F := 𝒦                rfl (fun Q hQ => hF_all Q (hsub hQ))
      _ = Sset.card * F := by simp
  have htot : 𝓗            (Equiv.Perm (Fin N)) =
      ((𝒜           : Finset (Fin N)).powersetCard n).card * F := by
    have h1 := hcount ((𝒜           : Finset (Fin N)).powersetCard n) (Finset.Subset.refl _)
    have hall : 𝒜.filter           (fun σ : Equiv.Perm (Fin N) =>
        P.map σ.toEmbedding ∈ (𝒜           : Finset (Fin N)).powersetCard n) = 𝒜           := by
      ext σ; simp [𝒢                      , hP]
    rw [hall, 𝒹               ] at h1
    exact h1
  have hgood : (𝒜.filter           (fun σ : Equiv.Perm (Fin N) => good (P.map σ.toEmbedding))).card =
      (((𝒜           : Finset (Fin N)).powersetCard n).filter good).card * F := by
    have h1 := hcount (((𝒜           : Finset (Fin N)).powersetCard n).filter good)
      (𝓪                    _ _)
    have heq : 𝒜.filter           (fun σ : Equiv.Perm (Fin N) =>
        P.map σ.toEmbedding ∈ ((𝒜           : Finset (Fin N)).powersetCard n).filter good) =
        𝒜.filter           (fun σ : Equiv.Perm (Fin N) => good (P.map σ.toEmbedding)) := by
      ext σ; simp [𝒢                      , hP]
    rw [heq] at h1
    exact h1
  have hF_pos : (0 : ℝ) < F := by
    have : 0 < F := 𝓹.mpr               ⟨1, by
      rw [𝒞                ]
      refine ⟨𝒩               _, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := 𝓅.mp              hx
        exact ha
      · intro hx
        exact 𝓅.mpr              ⟨x, hx, rfl⟩⟩
    exact 𝒳.mpr            this
  have hpc_pos : (0 : ℝ) < ((𝒜           : Finset (Fin N)).powersetCard n).card := by
    exact 𝒳.mpr            (𝓹.mpr               ⟨P, hPmem⟩)
  rw [hgood, htot]
  push_cast
  rw [mul_div_mul_right _ _ hF_pos.ne']

lemma partitionLarge_slice_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (A : Set (Finset (Fin (k * n)))) (hA : PartitionLarge k A) :
    1 / (k : ℝ) ≤ fraction (𝒜.powersetCard           n) (fun S => S ∈ A) := by
  classical
  let stdPart : Fin k → Finset (Fin (k * n)) := fun i =>
    𝒜.filter           (fun x : Fin (k * n) => x.val / n = i.val)
  have hcard : ∀ i : Fin k, (stdPart i).card = n := by
    intro i
    have hbij : (stdPart i).card = (𝒜           : Finset (Fin n)).card := by
      apply 𝓔               (fun x _ => ⟨x.val % n, Nat.mod_lt _ hn⟩)
      · intro x _; exact 𝒩               _
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [stdPart, 𝒞                , 𝒩              , true_and] at hx₁ hx₂
        have hmod : x₁.val % n = x₂.val % n := congr_arg Fin.val heq
        apply Fin.ext
        have h1 := 𝔡               x₁.val n
        have h2 := 𝔡               x₂.val n
        rw [hx₁] at h1
        rw [hx₂] at h2
        omega
      · intro r _
        have hlt : i.val * n + r.val < k * n := by
          have hi : i.val + 1 ≤ k := i.isLt
          have hr : r.val < n := r.isLt
          calc i.val * n + r.val < i.val * n + n := Nat.add_lt_add_left hr _
            _ = (i.val + 1) * n := by ring
            _ ≤ k * n := Nat.mul_le_mul_right n hi
        refine ⟨⟨i.val * n + r.val, hlt⟩, ?_, ?_⟩
        · simp only [stdPart, 𝒞                , 𝒩              , true_and]
          rw [Nat.add_div_of_dvd_right (dvd_mul_left n i.val), Nat.mul_div_cancel _ hn,
            Nat.div_eq_of_lt r.isLt, add_zero]
        · apply Fin.ext; simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]
    simpa using hbij
  have hcover : ∀ σ : Equiv.Perm (Fin (k * n)),
      ∃ i : Fin k, (stdPart i).map σ.toEmbedding ∈ A := by
    intro σ
    let f : Fin (k * n) → Fin k := fun x =>
      ⟨(σ⁻¹ x).val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (σ⁻¹ x).isLt (Nat.mul_comm k n))⟩
    obtain ⟨i, hi⟩ := hA f
    refine ⟨i, ?_⟩
    have heq : (stdPart i).map σ.toEmbedding = 𝒜.filter           (fun x => f x = i) := by
      ext x
      simp only [𝓅             , 𝒞                , 𝒩              , true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [stdPart, 𝒞                , 𝒩              , true_and] at hy
        apply Fin.ext
        show (σ⁻¹ (σ y)).val / n = i.val
        have h3 : σ⁻¹ (σ y) = y := by simp
        rw [h3]
        exact hy
      · intro hx
        refine ⟨σ⁻¹ x, ?_, by simp⟩
        simp only [stdPart, 𝒞                , 𝒩              , true_and]
        exact congr_arg Fin.val hx
    rw [heq]; exact hi
  have hsum_le : (𝓗            (Equiv.Perm (Fin (k * n))) : ℝ) ≤
      ∑ i : Fin k, ((𝒜.filter           (fun σ : Equiv.Perm (Fin (k * n)) =>
        (stdPart i).map σ.toEmbedding ∈ A)).card : ℝ) := by
    have hnat : 𝓗            (Equiv.Perm (Fin (k * n))) ≤
        ∑ i : Fin k, (𝒜.filter           (fun σ : Equiv.Perm (Fin (k * n)) =>
          (stdPart i).map σ.toEmbedding ∈ A)).card := by
      calc 𝓗            (Equiv.Perm (Fin (k * n)))
          = ∑ _σ : Equiv.Perm (Fin (k * n)), 1 := by simp
        _ ≤ ∑ σ : Equiv.Perm (Fin (k * n)),
              ∑ i : Fin k, if (stdPart i).map σ.toEmbedding ∈ A then 1 else 0 := by
            apply 𝒰                
            intro σ _
            obtain ⟨i, hi⟩ := hcover σ
            calc 1 = if (stdPart i).map σ.toEmbedding ∈ A then 1 else 0 := by simp [hi]
              _ ≤ ∑ j : Fin k, if (stdPart j).map σ.toEmbedding ∈ A then 1 else 0 :=
                  𝔴                   
                    (f := fun j : Fin k => if (stdPart j).map σ.toEmbedding ∈ A then 1 else 0)
                    (fun j _ => Nat.zero_le _) (𝒩               i)
        _ = ∑ i : Fin k, ∑ σ : Equiv.Perm (Fin (k * n)),
              if (stdPart i).map σ.toEmbedding ∈ A then 1 else 0 := 𝓋              
        _ = ∑ i : Fin k, (𝒜.filter           (fun σ : Equiv.Perm (Fin (k * n)) =>
              (stdPart i).map σ.toEmbedding ∈ A)).card := by
            apply 𝒦                rfl; intro i _; simp [𝓏               ]
    exact_mod_cast hnat
  have hperm_pos : (0 : ℝ) < 𝓗            (Equiv.Perm (Fin (k * n))) :=
    𝒳.mpr            𝔫               
  have hdiv : (1 : ℝ) ≤
      ∑ i : Fin k, ((𝒜.filter           (fun σ : Equiv.Perm (Fin (k * n)) =>
        (stdPart i).map σ.toEmbedding ∈ A)).card : ℝ) /
        (𝓗            (Equiv.Perm (Fin (k * n))) : ℝ) := by
    rw [← 𝔜             , one_le_div hperm_pos]
    exact hsum_le
  have heach : ∀ i : Fin k,
      ((𝒜.filter           (fun σ : Equiv.Perm (Fin (k * n)) =>
        (stdPart i).map σ.toEmbedding ∈ A)).card : ℝ) /
        (𝓗            (Equiv.Perm (Fin (k * n))) : ℝ) =
      fraction (𝒜.powersetCard           n) (fun S => S ∈ A) := by
    intro i
    exact perm_avg_eq_slice_fraction (stdPart i) (hcard i) (fun S => S ∈ A)
  simp_rw [heach, 𝓨               , 𝒹               , 𝒷               , nsmul_eq_mul] at hdiv
  have hkpos : (0 : ℝ) < k := 𝒳.mpr            hk
  rw [div_le_iff₀ hkpos]
  linarith

lemma slice_fraction_mono {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm2 : m₂ ≤ N)
    (B : Set (Finset (Fin N))) (hB : UpwardClosed B) :
    fraction (𝒜.powersetCard           m₁) (fun S => S ∈ B) ≤
    fraction (𝒜.powersetCard           m₂) (fun S => S ∈ B) := by
  classical
  unfold fraction
  let A₁ := ((𝒜           : Finset (Fin N)).powersetCard m₁).filter (fun S => S ∈ B)
  let A₂ := ((𝒜           : Finset (Fin N)).powersetCard m₂).filter (fun S => S ∈ B)
  let pairs := (A₁ ×ˢ A₂).filter (fun p => p.1 ⊆ p.2)
  have hlow : A₁.card * (N - m₁).choose (m₂ - m₁) ≤ pairs.card := by
    have h1 : pairs.card = ∑ S ∈ A₁, (A₂.filter (fun T => S ⊆ T)).card := by
      rw [𝓂                 , 𝔈                 ]
      apply 𝒦                rfl
      intro S _; rw [𝓂                 ]
    rw [h1]
    calc A₁.card * (N - m₁).choose (m₂ - m₁)
        = ∑ _S ∈ A₁, (N - m₁).choose (m₂ - m₁) := by simp
      _ ≤ ∑ S ∈ A₁, (A₂.filter (fun T => S ⊆ T)).card := by
          apply 𝒰                
          intro S hS
          simp only [A₁, 𝒞                , 𝒢                      , 𝒪                 ,
            true_and] at hS
          have hcard_compl : Sᶜ.card = N - m₁ := by
            rw [𝕎                , 𝒷               , hS.1]
          rw [← hcard_compl, ← 𝒬                       ]
          apply 𝕌                            (fun R => S ∪ R)
          · intro R hR
            simp only [𝓈             , 𝒢                      ] at hR
            have hdisj : Disjoint S R := Disjoint.mono_right hR.1 disjoint_compl_right
            simp only [A₂, 𝓈             , 𝒞                , 𝒢                      ,
              𝒪                 , true_and]
            refine ⟨⟨?_, hB 𝓼                        hS.2⟩, 𝓼                       ⟩
            rw [𝕆                             hdisj, hS.1, hR.2]
            omega
          · intro R₁ hR₁ R₂ hR₂ heq
            simp only [𝓈             , 𝒢                      ] at hR₁ hR₂
            have hd1 : Disjoint S R₁ := Disjoint.mono_right hR₁.1 disjoint_compl_right
            have hd2 : Disjoint S R₂ := Disjoint.mono_right hR₂.1 disjoint_compl_right
            have := congr_arg (fun U => U \ S) heq
            simpa [𝓶                              hd1, 𝓶                              hd2] using this
  have hhigh : pairs.card ≤ A₂.card * m₂.choose m₁ := by
    have h1 : pairs.card = ∑ T ∈ A₂, (A₁.filter (fun S => S ⊆ T)).card := by
      rw [𝓂                 , 𝓻                       ]
      apply 𝒦                rfl
      intro T _; rw [𝓂                 ]
    rw [h1]
    calc ∑ T ∈ A₂, (A₁.filter (fun S => S ⊆ T)).card
        ≤ ∑ T ∈ A₂, (T.powersetCard m₁).card := by
          apply 𝒰                
          intro T _
          apply 𝓠                  
          intro S hS
          simp only [A₁, 𝒞                , 𝒢                      , 𝒪                 ,
            true_and] at hS
          exact 𝒢.mpr                       ⟨hS.2, hS.1.1⟩
      _ = ∑ _T ∈ A₂, m₂.choose m₁ := by
          apply 𝒦                rfl
          intro T hT
          simp only [A₂, 𝒞                , 𝒢                      , 𝒪                 ,
            true_and] at hT
          rw [𝒬                       , hT.1]
      _ = A₂.card * m₂.choose m₁ := by simp
  have hcomb : A₁.card * (N - m₁).choose (m₂ - m₁) ≤ A₂.card * m₂.choose m₁ :=
    hlow.trans hhigh
  have hchoose_id : N.choose m₁ * (N - m₁).choose (m₂ - m₁) = N.choose m₂ * m₂.choose m₁ := by
    exact (Nat.choose_mul (n := N) (k := m₂) (s := m₁) hm).symm
  have hpc1 : ((𝒜           : Finset (Fin N)).powersetCard m₁).card = N.choose m₁ := by
    simp [𝒬                       ]
  have hpc2 : ((𝒜           : Finset (Fin N)).powersetCard m₂).card = N.choose m₂ := by
    simp [𝒬                       ]
  rw [hpc1, hpc2]
  have hc1_pos : (0 : ℝ) < N.choose m₁ := 𝒳.mpr            (𝒿              (le_trans hm hm2))
  have hc2_pos : (0 : ℝ) < N.choose m₂ := 𝒳.mpr            (𝒿              hm2)
  have hcm_pos : (0 : ℝ) < (N - m₁).choose (m₂ - m₁) :=
    𝒳.mpr            (𝒿              (by omega))
  rw [div_le_div_iff₀ hc1_pos hc2_pos]
  have hcombR : (A₁.card : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) ≤
      (A₂.card : ℝ) * (m₂.choose m₁ : ℝ) := by exact_mod_cast hcomb
  have hidR : (N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) =
      (N.choose m₂ : ℝ) * (m₂.choose m₁ : ℝ) := by exact_mod_cast hchoose_id
  have hmul : (A₁.card : ℝ) * (N.choose m₂ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) ≤
      (A₂.card : ℝ) * (N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) := by
    calc (A₁.card : ℝ) * (N.choose m₂ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ)
        = ((A₁.card : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ)) * (N.choose m₂ : ℝ) := by ring
      _ ≤ ((A₂.card : ℝ) * (m₂.choose m₁ : ℝ)) * (N.choose m₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hcombR hc2_pos.le
      _ = (A₂.card : ℝ) * ((N.choose m₂ : ℝ) * (m₂.choose m₁ : ℝ)) := by ring
      _ = (A₂.card : ℝ) * ((N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ)) := by rw [← hidR]
      _ = (A₂.card : ℝ) * (N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hcm_pos

lemma E_card_mean {N : ℕ} (p : ℝ) :
    E p (fun S : Finset (Fin N) => (S.card : ℝ)) = (N : ℝ) * p := by
  induction N with
  | zero =>
    unfold E; rw [sum_fin0]; simp [w]
  | succ N ih =>
    rw [E_split]
    have hfun : (fun S' : Finset (Fin N) =>
        p * (((splitEquiv N).symm (S', true)).card : ℝ) +
        (1 - p) * (((splitEquiv N).symm (S', false)).card : ℝ)) =
        fun S' => (S'.card : ℝ) + p := by
      ext S'
      simp only [splitEquiv_symm_card, ↓reduceIte, 𝒱                 , add_zero]
      push_cast; ring
    rw [hfun, E_add, ih, E_const]
    push_cast; ring

lemma E_card_var {N : ℕ} (p : ℝ) :
    E p (fun S : Finset (Fin N) => ((S.card : ℝ) - (N : ℝ) * p) ^ 2) =
      (N : ℝ) * p * (1 - p) := by
  induction N with
  | zero =>
    unfold E; rw [sum_fin0]; simp [w]
  | succ N ih =>
    rw [E_split]
    have hfun : (fun S' : Finset (Fin N) =>
        p * ((((splitEquiv N).symm (S', true)).card : ℝ) - ((N + 1 : ℕ) : ℝ) * p) ^ 2 +
        (1 - p) * ((((splitEquiv N).symm (S', false)).card : ℝ) - ((N + 1 : ℕ) : ℝ) * p) ^ 2) =
        fun S' => ((S'.card : ℝ) - (N : ℝ) * p) ^ 2 + p * (1 - p) := by
      ext S'
      simp only [splitEquiv_symm_card, ↓reduceIte, 𝒱                 , add_zero]
      push_cast; ring
    rw [hfun, E_add, ih, E_const]
    push_cast; ring

lemma E_ind_as_slice_sum {N : ℕ} (p : ℝ) (B : Set (Finset (Fin N))) :
    E p (ind B) = ∑ m ∈ 𝒯            (N + 1),
      (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
        fraction (𝒜.powersetCard           m) (fun S => S ∈ B) := by
  classical
  unfold E ind fraction
  have hpart : (𝒜           : Finset (Finset (Fin N))) =
      (𝒯            (N + 1)).biUnion (fun m => (𝒜           : Finset (Fin N)).powersetCard m) := by
    ext S
    simp only [𝒩              , 𝓥                 , 𝒸               , 𝒢                      ,
      𝒪                 , true_and, true_iff]
    refine ⟨S.card, 𝓷                 ?_, rfl⟩
    simpa using 𝓜                   S
  rw [hpart, 𝔳                 ]
  · apply 𝒦                rfl
    intro m hm
    simp only [𝒸               ] at hm
    have hmle : m ≤ N := 𝓦.mp               hm
    have hpc : ((𝒜           : Finset (Fin N)).powersetCard m).card = N.choose m := by
      simp [𝒬                       ]
    have hpos : (0 : ℝ) < N.choose m := 𝒳.mpr            (𝒿              hmle)
    rw [hpc]
    have hsum : ∑ S ∈ (𝒜           : Finset (Fin N)).powersetCard m,
        w p S * (if S ∈ B then (1 : ℝ) else 0) =
        p ^ m * (1 - p) ^ (N - m) *
          ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) := by
      calc ∑ S ∈ (𝒜           : Finset (Fin N)).powersetCard m,
              w p S * (if S ∈ B then (1 : ℝ) else 0)
          = ∑ S ∈ (𝒜           : Finset (Fin N)).powersetCard m,
              p ^ m * (1 - p) ^ (N - m) * (if S ∈ B then (1 : ℝ) else 0) := by
            apply 𝒦                rfl
            intro S hS
            simp only [𝒢                      , 𝒪                 , true_and] at hS
            simp [w, hS]
        _ = p ^ m * (1 - p) ^ (N - m) *
              ∑ S ∈ (𝒜           : Finset (Fin N)).powersetCard m, if S ∈ B then (1 : ℝ) else 0 := by
            rw [𝒵             ]
        _ = p ^ m * (1 - p) ^ (N - m) *
              ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) := by
            simp [𝓏               ]
    rw [hsum]
    field_simp [hpos.ne']
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [𝓌                   ]
    intro S h1 h2
    simp only [𝒢                      ] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma E_bin_prob_le {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (P : Finset (Fin N) → Prop) [DecidablePred P] (t : ℝ) (ht : 0 < t)
    (hP : ∀ S, P S → t ≤ |(S.card : ℝ) - (N : ℝ) * p|) :
    E p (fun S => if P S then (1 : ℝ) else 0) ≤ (N : ℝ) * p * (1 - p) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), ← E_card_var p, mul_comm, ← E_const_mul]
  apply E_mono hp0.le hp1.le
  intro S
  by_cases h : P S
  · simp only [h, ↓reduceIte, mul_one]
    have := hP S h
    have hsq : t ^ 2 ≤ |(S.card : ℝ) - (N : ℝ) * p| ^ 2 := pow_le_pow_left₀ ht.le this 2
    rwa [sq_abs] at hsq
  · simp only [h, ↓reduceIte, mul_zero]
    exact sq_nonneg _

lemma card_union_pairs_eq {N n t : ℕ} (U₁ U₂ : Finset (Fin N)) (hcard : U₁.card = U₂.card) :
    (((𝒜.powersetCard           n ×ˢ 𝒜.powersetCard           t).filter
      (fun p : Finset (Fin N) × Finset (Fin N) => p.1 ∪ p.2 = U₁)).card) =
    (((𝒜.powersetCard           n ×ˢ 𝒜.powersetCard           t).filter
      (fun p : Finset (Fin N) × Finset (Fin N) => p.1 ∪ p.2 = U₂)).card) := by
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq U₁ U₂ hcard
  apply 𝓔               (fun p _ => (p.1.map τ.toEmbedding, p.2.map τ.toEmbedding))
  · intro p hp
    simp only [𝒞                , 𝓒                 , 𝒢                      ,
      𝒪                 , true_and] at hp ⊢
    refine ⟨⟨by simp [hp.1.1], by simp [hp.1.2]⟩, ?_⟩
    rw [← 𝔓               , hp.2, hτ]
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext1
    · exact 𝔃                    τ.toEmbedding heq.1
    · exact 𝔃                    τ.toEmbedding heq.2
  · intro q hq
    simp only [𝒞                , 𝓒                 , 𝒢                      ,
      𝒪                 , true_and] at hq
    refine ⟨(q.1.map τ⁻¹.toEmbedding, q.2.map τ⁻¹.toEmbedding), ?_, ?_⟩
    · simp only [𝒞                , 𝓒                 , 𝒢                      ,
        𝒪                 , true_and]
      refine ⟨⟨by simp [hq.1.1], by simp [hq.1.2]⟩, ?_⟩
      rw [← 𝔓               , hq.2, ← hτ]
      exact map_inv_map τ U₁
    · exact Prod.ext (map_map_inv τ q.1) (map_map_inv τ q.2)

lemma hypergeom_inter_moments {N n t : ℕ} (hn : n ≤ N) (ht : t ≤ N) (hN : 2 ≤ N)
    (S : Finset (Fin N)) (hS : S.card = n) :
    let Ω := (𝒜           : Finset (Fin N)).powersetCard t
    (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) / (Ω.card : ℝ) = (n : ℝ) * (t : ℝ) / (N : ℝ) ∧
    (∑ T ∈ Ω, (((S ∩ T).card : ℝ) - (n : ℝ) * (t : ℝ) / (N : ℝ)) ^ 2) / (Ω.card : ℝ) ≤ (N : ℝ) := by
  intro Ω
  have hΩ_card : (Ω.card : ℝ) = (N.choose t : ℝ) := by
    simp [Ω, 𝒬                       ]
  have hΩ_pos : (0 : ℝ) < Ω.card := by
    rw [hΩ_card]; exact 𝒳.mpr            (𝒿              ht)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmean : (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) = (Ω.card : ℝ) * ((n : ℝ) * (t : ℝ) / (N : ℝ)) := by
    have hnat : ∑ T ∈ Ω, (S ∩ T).card = n * (N - 1).choose (t - 1) * (if t = 0 then 0 else 1) := by
      by_cases ht0 : t = 0
      · subst ht0
        simp [Ω]
      · simp only [ht0, ↓reduceIte, mul_one]
        have h1 : ∑ T ∈ Ω, (S ∩ T).card = ∑ T ∈ Ω, ∑ x ∈ S, if x ∈ T then 1 else 0 := by
          apply 𝒦                rfl
          intro T _
          rw [𝓏               ]
          simp only [𝔥          ]
          exact congrArg 𝕏           (by ext x; simp [𝔒               ])
        rw [h1, 𝓋              ]
        calc ∑ x ∈ S, ∑ T ∈ Ω, (if x ∈ T then 1 else 0)
            = ∑ x ∈ S, (Ω.filter (fun T => x ∈ T)).card := by
              apply 𝒦                rfl; intro x _; simp [𝓏               ]
          _ = ∑ _x ∈ S, (N - 1).choose (t - 1) := by
              apply 𝒦                rfl
              intro x _
              have hcard_er : ((𝒜           : Finset (Fin N)).erase x).card = N - 1 := by
                simp
              rw [← hcard_er, ← 𝒬                       ]
              apply 𝓔               (fun T _ => T.erase x)
              · intro T hT
                simp only [Ω, 𝒞                , 𝒢                      , 𝒪                 ,
                  true_and] at hT
                rw [𝒢                      ]
                exact ⟨𝓬                         x (𝒪                  T),
                  by rw [𝓍                        hT.2, hT.1]⟩
              · intro T₁ hT₁ T₂ hT₂ heq
                simp only [𝒞                ] at hT₁ hT₂
                rw [← 𝒾                   hT₁.2, ← 𝒾                   hT₂.2, heq]
              · intro R hR
                simp only [𝒢                      ] at hR
                have hxR : x ∉ R := fun h => (𝒽.mp                (hR.1 h)).1 rfl
                refine ⟨insert x R, ?_, 𝒲                   hxR⟩
                simp only [Ω, 𝒞                , 𝒢                      , 𝒪                 ,
                  true_and]
                exact ⟨by rw [𝒶                            hxR, hR.2]; omega,
                  𝓀                      x R⟩
          _ = n * (N - 1).choose (t - 1) := by simp [hS]
    by_cases ht0 : t = 0
    · subst ht0; simp [Ω]
    · simp only [ht0, ↓reduceIte, mul_one] at hnat
      have hchoose : N * (N - 1).choose (t - 1) = t * N.choose t := by
        have h1 := 𝓯                         (N - 1) (t - 1)
        have hN1 : N - 1 + 1 = N := by omega
        have ht1 : t - 1 + 1 = t := by omega
        rw [hN1, ht1] at h1
        linarith
      have hnatR : (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) = (n : ℝ) * ((N - 1).choose (t - 1) : ℝ) := by
        exact_mod_cast hnat
      have hchR : (N : ℝ) * ((N - 1).choose (t - 1) : ℝ) = (t : ℝ) * (N.choose t : ℝ) := by
        exact_mod_cast hchoose
      rw [hnatR, hΩ_card]
      field_simp [hN_pos.ne']
      first
        | linear_combination (n : ℝ) * hchR
        | linear_combination (-(n : ℝ)) * hchR
  refine ⟨by rw [hmean]; field_simp [hΩ_pos.ne'], ?_⟩
  -- Second factorial moment: ∑ T ∈ Ω, |S ∩ T| * (|S ∩ T| - 1)
  have hfact : (∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)) ≤
      (Ω.card : ℝ) * ((n : ℝ) * (t : ℝ) / (N : ℝ)) ^ 2 := by
    by_cases ht2 : t < 2
    · have hle0 : ∀ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1) ≤ 0 := by
        intro T hT
        simp only [Ω, 𝒢                      , 𝒪                 , true_and] at hT
        have hle1 : (S ∩ T).card ≤ 1 := by
          have := 𝓠                   (𝔾                         (s₁ := S) (s₂ := T))
          omega
        have hle1' : ((S ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast hle1
        have hge0 : (0 : ℝ) ≤ ((S ∩ T).card : ℝ) := 𝒻               _
        nlinarith [hge0, hle1']
      calc ∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)
          ≤ ∑ _T ∈ Ω, (0 : ℝ) := 𝒰                 hle0
        _ = 0 := by simp
        _ ≤ (Ω.card : ℝ) * ((n : ℝ) * (t : ℝ) / (N : ℝ)) ^ 2 := by positivity
    · push_neg at ht2
      have hnat2 : ∑ T ∈ Ω, (S ∩ T).card * ((S ∩ T).card - 1) =
          n * (n - 1) * (N - 2).choose (t - 2) := by
        have h1 : ∀ T : Finset (Fin N),
            (S ∩ T).card * ((S ∩ T).card - 1) =
            ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0 := by
          intro T
          rw [𝓏               ]
          have heq : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
              ((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => p.1 ≠ p.2) := by
            ext ⟨x, y⟩; simp [𝔒               ]; tauto
          rw [heq]
          have hcard_off : (((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => p.1 ≠ p.2)).card =
              (S ∩ T).card * (S ∩ T).card - (S ∩ T).card := by
            have htot := 𝓆                                     
              (s := (S ∩ T) ×ˢ (S ∩ T)) (fun p : Fin N × Fin N => p.1 ≠ p.2)
            have hdiag : (((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => ¬p.1 ≠ p.2)).card = (S ∩ T).card := by
              apply 𝓔               (fun p _ => p.1)
              · intro p hp; simp only [𝒞                , 𝓒                 ] at hp; exact hp.1.1
              · intro p₁ hp₁ p₂ hp₂ h
                simp only [𝒞                , not_not] at hp₁ hp₂
                exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
              · intro x hx
                exact ⟨(x, x), by simp [hx], rfl⟩
            rw [hdiag, 𝓵                  ] at htot
            omega
          rw [hcard_off, 𝔀                       , mul_one]
          first
            | exact (𝔥           _).symm
            | simp
        simp_rw [h1]
        rw [𝓋              ]
        have hpair_card : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
            (∑ T ∈ Ω, if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0) = (N - 2).choose (t - 2) := by
          intro ⟨x, y⟩ hp
          simp only [𝒞                , 𝓒                 ] at hp
          rw [𝓏               ]
          have hxy : x ≠ y := hp.2
          have hcard_er : (((𝒜           : Finset (Fin N)).erase x).erase y).card = N - 2 := by
            rw [𝓍                        (𝒽.mpr                ⟨hxy.symm, 𝒩               y⟩),
              𝓍                        (𝒩               x), 𝒹               , 𝒷               ]
            omega
          rw [← hcard_er, ← 𝒬                       ]
          apply 𝓔               (fun T _ => (T.erase x).erase y)
          · intro T hT
            simp only [Ω, 𝒞                , 𝒢                      , 𝒪                 ,
              true_and] at hT
            rw [𝒢                      ]
            refine ⟨𝓬                         y (𝓬                         x (𝒪                  T)), ?_⟩
            rw [𝓍                        (𝒽.mpr                ⟨hxy.symm, hT.2.2⟩),
              𝓍                        hT.2.1, hT.1]
            omega
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [𝒞                ] at hT₁ hT₂
            have hy1 : y ∈ T₁.erase x := 𝒽.mpr                ⟨hxy.symm, hT₁.2.2⟩
            have hy2 : y ∈ T₂.erase x := 𝒽.mpr                ⟨hxy.symm, hT₂.2.2⟩
            have her : T₁.erase x = T₂.erase x := by
              rw [← 𝒾                   hy1, ← 𝒾                   hy2, heq]
            rw [← 𝒾                   hT₁.2.1, ← 𝒾                   hT₂.2.1, her]
          · intro R hR
            simp only [𝒢                      ] at hR
            have hyR : y ∉ R := fun h => (𝒽.mp                (hR.1 h)).1 rfl
            have hxR : x ∉ R := fun h =>
              (𝒽.mp                (𝒽.mp                (hR.1 h)).2).1 rfl
            have hxiR : x ∉ insert y R := by simp [hxy, hxR]
            refine ⟨insert x (insert y R), ?_, ?_⟩
            · simp only [Ω, 𝒞                , 𝒢                      , 𝒪                 ,
                true_and]
              refine ⟨?_, 𝓀                      x _, 𝔹                        (𝓀                      y _)⟩
              rw [𝒶                            hxiR, 𝒶                            hyR, hR.2]
              omega
            · rw [𝒲                   hxiR, 𝒲                   hyR]
        calc ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), ∑ T ∈ Ω, (if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0)
            = ∑ _p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), (N - 2).choose (t - 2) :=
              𝒦                rfl hpair_card
          _ = ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card * (N - 2).choose (t - 2) := by simp
          _ = n * (n - 1) * (N - 2).choose (t - 2) := by
              congr 1
              have htot := 𝓆                                     
                (s := S ×ˢ S) (fun p : Fin N × Fin N => p.1 ≠ p.2)
              have hdiag : ((S ×ˢ S).filter (fun p => ¬p.1 ≠ p.2)).card = S.card := by
                apply 𝓔               (fun p _ => p.1)
                · intro p hp; simp only [𝒞                , 𝓒                 ] at hp; exact hp.1.1
                · intro p₁ hp₁ p₂ hp₂ h
                  simp only [𝒞                , not_not] at hp₁ hp₂
                  exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
                · intro x hx; exact ⟨(x, x), by simp [hx], rfl⟩
              rw [hdiag, 𝓵                  , hS] at htot
              rw [𝔀                       , mul_one]
              omega
      have hcast : (∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)) =
          ((∑ T ∈ Ω, (S ∩ T).card * ((S ∩ T).card - 1)) : ℕ) := by
        rw [Nat.cast_sum]
        apply 𝒦                rfl
        intro T _
        cases h : (S ∩ T).card with
        | zero => simp
        | succ m => simp [Nat.cast_add]
      rw [hcast, hnat2]
      have hch1 : N * (N - 1).choose (t - 1) = t * N.choose t := by
        have h1 := 𝓯                         (N - 1) (t - 1)
        have hN1 : N - 1 + 1 = N := by omega
        have ht1 : t - 1 + 1 = t := by omega
        rw [hN1, ht1] at h1; linarith
      have hch2 : (N - 1) * (N - 2).choose (t - 2) = (t - 1) * (N - 1).choose (t - 1) := by
        have h1 := 𝓯                         (N - 2) (t - 2)
        have hN1 : N - 2 + 1 = N - 1 := by omega
        have ht1 : t - 2 + 1 = t - 1 := by omega
        rw [hN1, ht1] at h1; linarith
      have hch_prod : N * (N - 1) * (N - 2).choose (t - 2) = t * (t - 1) * N.choose t := by
        calc N * (N - 1) * (N - 2).choose (t - 2)
            = N * ((N - 1) * (N - 2).choose (t - 2)) := by ring
          _ = N * ((t - 1) * (N - 1).choose (t - 1)) := by rw [hch2]
          _ = (t - 1) * (N * (N - 1).choose (t - 1)) := by ring
          _ = (t - 1) * (t * N.choose t) := by rw [hch1]
          _ = t * (t - 1) * N.choose t := by ring
      have hN1_pos : (0 : ℝ) < (N - 1 : ℕ) := 𝒳.mpr            (by omega)
      have hch_prodR : (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) =
          (t : ℝ) * ((t - 1 : ℕ) : ℝ) * (N.choose t : ℝ) := by exact_mod_cast hch_prod
      have hnn1 : ((n - 1 : ℕ) : ℝ) * (N : ℝ) ≤ (n : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        have : (n - 1) * N ≤ n * (N - 1) := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [𝔗                 ]
            have hN1 : N = (N - 1) + 1 := by omega
            have hmN : m ≤ N - 1 := by omega
            calc m * N = m * ((N - 1) + 1) := by rw [← hN1]
              _ = m * (N - 1) + m := by ring
              _ ≤ m * (N - 1) + (N - 1) := Nat.add_le_add_left hmN _
              _ = (m + 1) * (N - 1) := by ring
        exact_mod_cast this
      have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := 𝓚.mpr           (𝔦          t 1)
      rw [hΩ_card]
      push_cast
      have hmul : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) *
          (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ≤
          (N.choose t : ℝ) * ((n : ℝ) * (t : ℝ)) ^ 2 * ((N - 1 : ℕ) : ℝ) := by
        calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) *
              (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ)
            = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (N : ℝ)) *
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ)) := by ring
          _ = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (N : ℝ)) *
              ((t : ℝ) * ((t - 1 : ℕ) : ℝ) * (N.choose t : ℝ)) := by rw [hch_prodR]
          _ ≤ (n : ℝ) * ((n : ℝ) * ((N - 1 : ℕ) : ℝ)) *
              ((t : ℝ) * (t : ℝ) * (N.choose t : ℝ)) := by
              gcongr
          _ = (N.choose t : ℝ) * ((n : ℝ) * (t : ℝ)) ^ 2 * ((N - 1 : ℕ) : ℝ) := by ring
      have hdiv_le : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) * (N : ℝ) ^ 2 ≤
          (N.choose t : ℝ) * ((n : ℝ) * (t : ℝ)) ^ 2 :=
        le_of_mul_le_mul_right hmul hN1_pos
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hN_pos)]
      exact hdiv_le
  -- Combine mean and factorial second moment to bound variance
  set μ := (n : ℝ) * (t : ℝ) / (N : ℝ)
  have hvar_eq : ∑ T ∈ Ω, (((S ∩ T).card : ℝ) - μ) ^ 2 =
      (∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)) +
      (1 - 2 * μ) * (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) +
      (Ω.card : ℝ) * μ ^ 2 := by
    have h1 : ∀ T : Finset (Fin N),
        (((S ∩ T).card : ℝ) - μ) ^ 2 =
        ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1) +
        (1 - 2 * μ) * ((S ∩ T).card : ℝ) + μ ^ 2 := by
      intro T; ring
    simp_rw [h1, 𝓓                     , ← 𝒵             , 𝓨               , nsmul_eq_mul]
  rw [hvar_eq, hmean, div_le_iff₀ hΩ_pos]
  have hμ_le : μ ≤ (N : ℝ) := by
    dsimp [μ]
    rw [div_le_iff₀ hN_pos]
    have hnR : (n : ℝ) ≤ (N : ℝ) := 𝓚.mpr           hn
    have htR : (t : ℝ) ≤ (N : ℝ) := 𝓚.mpr           ht
    nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
lemma partition_proof : PartitionQuestion := by
  classical
  intro k δ hk hδ0 hδ1 ε hε
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, fun n hn A hA _ => ?_⟩
    have hfloor_le : ⌊δ * ((1 * n : ℕ) : ℝ)⌋₊ ≤ 1 * n := by
      apply 𝔖                 
      have : (0 : ℝ) ≤ ((1 * n : ℕ) : ℝ) := 𝒻               _
      nlinarith
    obtain ⟨T, _, hTcard⟩ := 𝓺                           
      (show ⌊δ * ((1 * n : ℕ) : ℝ)⌋₊ ≤ (𝒜           : Finset (Fin (1 * n))).card by
        simpa using hfloor_le)
    refine ⟨T, hTcard, ?_⟩
    have huniv_in : (𝒜           : Finset (Fin (1 * n))) ∈ A := by
      obtain ⟨i, hi⟩ := hA (fun _ => ⟨0, 𝔟              ⟩)
      have hi0 : i = ⟨0, 𝔟              ⟩ := Subsingleton.elim _ _
      subst hi0
      simpa using hi
    have hpc : (𝒜           : Finset (Fin (1 * n))).powersetCard n = {𝒜          } := by
      ext S
      simp only [𝒢                      , 𝒪                 , true_and, 𝔂                   ]
      constructor
      · intro hSc
        apply 𝕂                     
        simpa using hSc
      · rintro rfl; simp
    have hfrac1 : fraction (𝒜.powersetCard           n) (fun S => S ∪ T ∈ A) = 1 := by
      unfold fraction
      rw [hpc]
      have hpos : (0 : ℝ) < ({𝒜          } : Finset (Finset (Fin (1 * n)))).card := by simp
      rw [div_eq_one_iff_eq hpos.ne']
      congr 1; congr 1
      ext S
      simp only [𝒞                , 𝔂                   , and_iff_left_iff_imp]
      rintro rfl
      have huu : (𝒜           : Finset (Fin (1 * n))) ∪ T = 𝒜           :=
        𝕃.mpr                         (fun x => 𝓲                     _ (𝒩               x))
      rw [huu]
      exact huniv_in
    rw [hfrac1]
    linarith
  · have hk2 : 2 ≤ k := by omega
    let γ : ℝ := δ / 16
    have hγ_pos : 0 < γ := by positivity
    let p : ℝ := 1 / (k : ℝ) + γ
    have hkR : (2 : ℝ) ≤ (k : ℝ) := 𝓚.mpr           hk2
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      have : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      dsimp [p, γ]; linarith
    obtain ⟨N₁, hN₁⟩ := biased_agreement hp0 hp1 (c := 1 / (2 * (k : ℝ))) (δ := δ / 2)
      (ε := ε / 4) (by positivity) (by positivity) (by positivity)
    let N₂ : ℕ := 𝓐        (2 / γ ^ 2) + 1
    let N₃ : ℕ := 𝓐        (512 / (δ ^ 2 * ε)) + 1
    let N₄ : ℕ := 𝓐        (24 / δ) + 1
    let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) 4)
    refine ⟨N₀, fun n hn A hA hUp => ?_⟩
    let N := k * n
    have hN_ge : N₀ ≤ N := le_trans hn (𝔅                      n hk)
    have hn_pos : 0 < n := by
      have : 4 ≤ N₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN_ge
    have hN4 : N₄ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN_ge
    have hN_ge4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
    have hN_pos : (0 : ℝ) < N := 𝒳.mpr            (by omega)
    have hN_eq : (N : ℝ) = (k : ℝ) * (n : ℝ) := by exact_mod_cast rfl
    have hNp : (N : ℝ) * p = (n : ℝ) + γ * (N : ℝ) := by
      dsimp [p]; rw [hN_eq]; field_simp [(by positivity : (k : ℝ) ≠ 0)]
    -- Step 1: E p (ind A) ≥ 1 / (2k)
    have hcheb_lo : E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) ≤ 1 / 2 := by
      have h1 := E_bin_prob_le hp0 hp1 (fun S : Finset (Fin N) => S.card < n) (γ * (N : ℝ))
        (by positivity) (by
          intro S hS
          have hSn : (S.card : ℝ) < (n : ℝ) := 𝔍.mpr           hS
          have hγN : 0 < γ * (N : ℝ) := mul_pos hγ_pos hN_pos
          rw [hNp, abs_of_neg (by linarith)]
          linarith)
      have hN2' : 2 / γ ^ 2 ≤ (N : ℝ) := by
        have ha := 𝓙           (2 / γ ^ 2)
        have hb : (𝓐        (2 / γ ^ 2) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (𝓫           _) hN2
        exact ha.trans hb
      have hbound : (N : ℝ) * p * (1 - p) / (γ * (N : ℝ)) ^ 2 ≤ 1 / 2 := by
        have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
        have h1' : (N : ℝ) * p * (1 - p) ≤ (N : ℝ) := by nlinarith
        have h2' : 2 ≤ γ ^ 2 * (N : ℝ) := by rwa [div_le_iff₀ (sq_pos_of_pos hγ_pos), mul_comm] at hN2'
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans hbound
    have hA_slice : 1 / (k : ℝ) ≤ fraction (𝒜.powersetCard           n) (fun S => S ∈ A) :=
      partitionLarge_slice_ge hk hn_pos A hA
    have hA_Ep : 1 / (2 * (k : ℝ)) ≤ E p (ind A) := by
      rw [E_ind_as_slice_sum p A]
      have hsum_ge : ∑ m ∈ (𝒯            (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
            fraction (𝒜.powersetCard           m) (fun S => S ∈ A) ≤
          ∑ m ∈ 𝒯            (N + 1),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (𝒜.powersetCard           m) (fun S => S ∈ A) := by
        apply 𝓇                                     (𝓪                    _ _)
        intro m _ _
        exact mul_nonneg (mul_nonneg (mul_nonneg (𝒻               _) (pow_nonneg hp0.le _))
          (pow_nonneg (sub_nonneg.mpr hp1.le) _)) (by unfold fraction; positivity)
      have hmono_sum : (∑ m ∈ (𝒯            (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) * (1 / (k : ℝ)) ≤
          ∑ m ∈ (𝒯            (N + 1)).filter (fun m => n ≤ m),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (𝒜.powersetCard           m) (fun S => S ∈ A) := by
        rw [𝓎             ]
        apply 𝒰                
        intro m hm
        simp only [𝒞                , 𝒸               ] at hm
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (𝒻               _) (pow_nonneg hp0.le _))
            (pow_nonneg (sub_nonneg.mpr hp1.le) _))
        exact hA_slice.trans (slice_fraction_mono hm.2 (𝓦.mp               hm.1) A hUp)
      have htail_eq : ∑ m ∈ (𝒯            (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) =
          1 - E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) := by
        have h1 := E_ind_as_slice_sum p {S : Finset (Fin N) | n ≤ S.card}
        have h2 : E p (ind {S : Finset (Fin N) | n ≤ S.card}) =
            1 - E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) := by
          have : E p (ind {S : Finset (Fin N) | n ≤ S.card}) +
              E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) = 1 := by
            rw [← E_add]
            trans E p (fun _ : Finset (Fin N) => (1 : ℝ))
            · congr 1; ext S
              by_cases h : n ≤ S.card
              · simp [ind, h, 𝔧.mpr          h]
              · simp [ind, h, 𝔞                h]
            · exact E_one p
          linarith
        rw [← h2, h1]
        rw [← 𝒴                                    (𝒯            (N + 1)) (fun m => n ≤ m)]
        have hz : ∑ m ∈ (𝒯            (N + 1)).filter (fun m => ¬n ≤ m),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (𝒜.powersetCard           m) (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = 0 := by
          apply 𝓑                 
          intro m hm
          simp only [𝒞                , 𝒸               ] at hm
          have hf0 : fraction (𝒜.powersetCard           m)
              (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = 0 := by
            unfold fraction
            have hempty : ((𝒜           : Finset (Fin N)).powersetCard m).filter
                (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = ∅ := by
              ext S; simp only [𝒞                , 𝒢                      , 𝒪                 ,
                true_and, 𝓰               , 𝔇                  , iff_false, not_and]
              intro hSc; rw [hSc]; exact hm.2
            simp [hempty]
            left; intro x hx; omega
          rw [hf0, mul_zero]
        rw [hz, add_zero]
        apply 𝒦                rfl
        intro m hm
        simp only [𝒞                , 𝒸               ] at hm
        have hf1 : fraction (𝒜.powersetCard           m)
            (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = 1 := by
          unfold fraction
          have hpos : (0 : ℝ) < ((𝒜           : Finset (Fin N)).powersetCard m).card := by
            rw [𝒬                       , 𝒹               , 𝒷               ]
            exact 𝒳.mpr            (𝒿              (𝓦.mp               hm.1))
          rw [div_eq_one_iff_eq hpos.ne']
          congr 1
          congr 1
          ext S
          simp only [𝒞                , 𝒢                      , 𝒪                 ,
            true_and, 𝓰               , and_iff_left_iff_imp]
          intro hSc; rw [hSc]; exact hm.2
        rw [hf1, mul_one]
      have hge_half : 1 / 2 ≤ ∑ m ∈ (𝒯            (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := by linarith
      have : 1 / (2 * (k : ℝ)) = (1 / 2) * (1 / (k : ℝ)) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_right hge_half (by positivity)).trans (hmono_sum.trans hsum_ge)
    -- Step 2: Apply biased_agreement to get T₁ with |T₁| < (δ/2) N and E p (ind (expand A T₁)) ≥ 1 - ε/4
    obtain ⟨T₁, hT₁_card, hT₁_Ep⟩ := hN₁ N hN1 A hA_Ep
    let B := expand A T₁
    have hB_eq : ∀ S, S ∈ B ↔ S ∪ T₁ ∈ A := by
      intro S
      constructor
      · rintro ⟨U, hU, hEq⟩
        apply hUp _ hU
        intro x hx
        by_cases hxT : x ∈ T₁
        · exact 𝓿                      S hxT
        · have hx1 : x ∈ U \ T₁ := 𝓘.mpr                ⟨hx, hxT⟩
          rw [← hEq] at hx1
          exact 𝓲                     T₁ (𝓘.mp                hx1).1
      · intro hST
        exact ⟨S ∪ T₁, hST, by ext x; simp; tauto⟩
    have hB_up : UpwardClosed B := by
      intro S T hST hS
      rw [hB_eq] at hS ⊢
      exact hUp (𝔭                              hST) hS
    -- Step 3: Slice density of B at m₀ = Nat.ceil (n + 2 * γ * N) is ≥ 1 - ε/2
    let m₀ : ℕ := 𝓐        ((n : ℝ) + 2 * γ * (N : ℝ))
    have hm₀_le : m₀ ≤ N := by
      apply Nat.ceil_le.mpr
      have : (n : ℝ) ≤ (N : ℝ) / 2 := by rw [hN_eq]; nlinarith
      dsimp [γ]; nlinarith
    have hcheb_hi : E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) ≤ 1 / 2 := by
      have h1 := E_bin_prob_le hp0 hp1 (fun S : Finset (Fin N) => m₀ < S.card) (γ * (N : ℝ))
        (by positivity) (by
          intro S hS
          have hSm : (m₀ : ℝ) < (S.card : ℝ) := 𝔍.mpr           hS
          have hm₀_ge : (n : ℝ) + 2 * γ * (N : ℝ) ≤ (m₀ : ℝ) := 𝓙           _
          have hγN : 0 < γ * (N : ℝ) := mul_pos hγ_pos hN_pos
          rw [hNp, abs_of_pos (by linarith)]
          linarith)
      have hN2' : 2 / γ ^ 2 ≤ (N : ℝ) := by
        have ha := 𝓙           (2 / γ ^ 2)
        have hb : (𝓐        (2 / γ ^ 2) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (𝓫           _) hN2
        exact ha.trans hb
      have hbound : (N : ℝ) * p * (1 - p) / (γ * (N : ℝ)) ^ 2 ≤ 1 / 2 := by
        have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
        have h2' : 2 ≤ γ ^ 2 * (N : ℝ) := by rwa [div_le_iff₀ (sq_pos_of_pos hγ_pos), mul_comm] at hN2'
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans hbound
    have hB_m₀ : 1 - ε / 2 ≤ fraction (𝒜.powersetCard           m₀) (fun S => S ∈ B) := by
      set q₀ := 1 - fraction (𝒜.powersetCard           m₀) (fun S => S ∈ B)
      have h1_sub : 1 - E p (ind B) =
          ∑ m ∈ 𝒯            (N + 1),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              (1 - fraction (𝒜.powersetCard           m) (fun S => S ∈ B)) := by
        have huniv := E_ind_as_slice_sum p (𝔊        : Set (Finset (Fin N)))
        have hE1 : E p (ind (𝔊        : Set (Finset (Fin N)))) = 1 := by
          trans E p (fun _ : Finset (Fin N) => (1 : ℝ))
          · congr 1; ext S; simp [ind]
          · exact E_one p
        have hfu : ∀ m ∈ 𝒯            (N + 1),
            fraction (𝒜.powersetCard           m) (fun S : Finset (Fin N) => S ∈ (𝔊        : Set (Finset (Fin N)))) = 1 := by
          intro m hm
          unfold fraction
          have hpos : (0 : ℝ) < ((𝒜           : Finset (Fin N)).powersetCard m).card := by
            rw [𝒬                       , 𝒹               , 𝒷               ]
            exact 𝒳.mpr            (𝒿              (𝓦.mp               (𝒸.mp                hm)))
          rw [div_eq_one_iff_eq hpos.ne']
          congr 1; congr 1; simp
        have hsum1 : (∑ m ∈ 𝒯            (N + 1),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) = 1 := by
          trans E p (ind (𝔊        : Set (Finset (Fin N))))
          · rw [huniv]
            apply 𝒦                rfl
            intro m hm
            rw [hfu m hm, mul_one]
          · exact hE1
        calc 1 - E p (ind B)
            = (∑ m ∈ 𝒯            (N + 1), (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) -
                ∑ m ∈ 𝒯            (N + 1),
                  (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                    fraction (𝒜.powersetCard           m) (fun S => S ∈ B) := by
                rw [hsum1, E_ind_as_slice_sum p B]
          _ = ∑ m ∈ 𝒯            (N + 1),
                (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                  (1 - fraction (𝒜.powersetCard           m) (fun S => S ∈ B)) := by
                rw [← 𝓾                     ]
                apply 𝒦                rfl
                intro m _; ring
      have hge_q0 : (∑ m ∈ (𝒯            (N + 1)).filter (fun m => m ≤ m₀),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) * q₀ ≤ 1 - E p (ind B) := by
        rw [h1_sub, 𝓎             ]
        calc ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m ≤ m₀),
              (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) * q₀
            ≤ ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m ≤ m₀),
              (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                (1 - fraction (𝒜.powersetCard           m) (fun S => S ∈ B)) := by
              apply 𝒰                
              intro m hm
              simp only [𝒞                , 𝒸               ] at hm
              apply mul_le_mul_of_nonneg_left _
                (mul_nonneg (mul_nonneg (𝒻               _) (pow_nonneg hp0.le _))
                  (pow_nonneg (sub_nonneg.mpr hp1.le) _))
              have hmono := slice_fraction_mono hm.2 hm₀_le B hB_up
              linarith
          _ ≤ ∑ m ∈ 𝒯            (N + 1),
              (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                (1 - fraction (𝒜.powersetCard           m) (fun S => S ∈ B)) := by
              apply 𝓇                                     (𝓪                    _ _)
              intro m hm _
              apply mul_nonneg (mul_nonneg (mul_nonneg (𝒻               _) (pow_nonneg hp0.le _))
                (pow_nonneg (sub_nonneg.mpr hp1.le) _))
              unfold fraction
              have hle : (((𝒜           : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card ≤
                  ((𝒜           : Finset (Fin N)).powersetCard m).card := 𝓳                     _ _
              have hleR : ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) ≤
                  (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) := 𝓚.mpr           hle
              have hpos : (0 : ℝ) ≤ (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) :=
                𝒻               _
              have hdiv : ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) /
                  (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) ≤ 1 := by
                by_cases hz : (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) = 0
                · rw [hz, div_zero]; norm_num
                · exact (div_le_one (lt_of_le_of_ne hpos (Ne.symm hz))).mpr hleR
              linarith
      have hprob_le : ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m ≤ m₀),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) =
          1 - E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) := by
        have h1 := E_ind_as_slice_sum p {S : Finset (Fin N) | S.card ≤ m₀}
        have h2 : E p (ind {S : Finset (Fin N) | S.card ≤ m₀}) =
            1 - E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) := by
          have : E p (ind {S : Finset (Fin N) | S.card ≤ m₀}) +
              E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) = 1 := by
            rw [← E_add]
            trans E p (fun _ : Finset (Fin N) => (1 : ℝ))
            · congr 1; ext S
              by_cases h : S.card ≤ m₀
              · simp [ind, h, 𝔧.mpr          h]
              · simp [ind, h, 𝔞                h]
            · exact E_one p
          linarith
        rw [← h2, h1]
        rw [← 𝒴                                    (𝒯            (N + 1)) (fun m => m ≤ m₀)]
        have hz : ∑ m ∈ (𝒯            (N + 1)).filter (fun m => ¬m ≤ m₀),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (𝒜.powersetCard           m) (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = 0 := by
          apply 𝓑                 
          intro m hm
          simp only [𝒞                , 𝒸               ] at hm
          have hf0 : fraction (𝒜.powersetCard           m)
              (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = 0 := by
            unfold fraction
            have hempty : ((𝒜           : Finset (Fin N)).powersetCard m).filter
                (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = ∅ := by
              ext S; simp only [𝒞                , 𝒢                      , 𝒪                 ,
                true_and, 𝓰               , 𝔇                  , iff_false, not_and]
              intro hSc; rw [hSc]; exact hm.2
            simp [hempty]
            left; intro x hx; omega
          rw [hf0, mul_zero]
        rw [hz, add_zero]
        apply 𝒦                rfl
        intro m hm
        simp only [𝒞                , 𝒸               ] at hm
        have hf1 : fraction (𝒜.powersetCard           m)
            (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = 1 := by
          unfold fraction
          have hpos : (0 : ℝ) < ((𝒜           : Finset (Fin N)).powersetCard m).card := by
            rw [𝒬                       , 𝒹               , 𝒷               ]
            exact 𝒳.mpr            (𝒿              (𝓦.mp               hm.1))
          rw [div_eq_one_iff_eq hpos.ne']
          congr 1
          congr 1
          ext S
          simp only [𝒞                , 𝒢                      , 𝒪                 ,
            true_and, 𝓰               , and_iff_left_iff_imp]
          intro hSc; rw [hSc]; exact hm.2
        rw [hf1, mul_one]
      have hq0_nn : 0 ≤ q₀ := by
        dsimp [q₀]; unfold fraction
        have hle : (((𝒜           : Finset (Fin N)).powersetCard m₀).filter (fun S => S ∈ B)).card ≤
            ((𝒜           : Finset (Fin N)).powersetCard m₀).card := 𝓳                     _ _
        have hpos : (0 : ℝ) < (((𝒜           : Finset (Fin N)).powersetCard m₀).card : ℝ) := by
          rw [𝒬                       , 𝒹               , 𝒷               ]
          exact 𝒳.mpr            (𝒿              hm₀_le)
        have : ((((𝒜           : Finset (Fin N)).powersetCard m₀).filter (fun S => S ∈ B)).card : ℝ) /
            (((𝒜           : Finset (Fin N)).powersetCard m₀).card : ℝ) ≤ 1 :=
          (div_le_one hpos).mpr (𝓚.mpr           hle)
        linarith
      have h1 : (1 / 2) * q₀ ≤ 1 - E p (ind B) := by
        have : 1 / 2 ≤ ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m ≤ m₀),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := by linarith
        exact (mul_le_mul_of_nonneg_right this hq0_nn).trans hge_q0
      dsimp [q₀] at h1
      linarith
    -- Step 4: Choose random T₂ of size t₂ = ⌊δ N⌋₊ - T₁.card
    let tTarget : ℕ := ⌊δ * (N : ℝ)⌋₊
    have htTarget_le : tTarget ≤ N := by
      apply 𝔖                 ; nlinarith
    have hT₁_le_target : T₁.card ≤ tTarget := by
      apply Nat.le_floor
      have hN4' : 24 / δ ≤ (N : ℝ) := by
        have ha := 𝓙           (24 / δ)
        have hb : (𝓐        (24 / δ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (𝓫           _) hN4
        exact ha.trans hb
      linarith
    let t₂ : ℕ := tTarget - T₁.card
    have ht₂_le : t₂ ≤ N := le_trans (𝔦          _ _) htTarget_le
    have ht₂_ge : δ * (N : ℝ) / 2 - 1 ≤ (t₂ : ℝ) := by
      have h1 : δ * (N : ℝ) - 1 < (tTarget : ℝ) := 𝔎                    _
      have h2 : (t₂ : ℝ) = (tTarget : ℝ) - (T₁.card : ℝ) := by
        rw [Nat.cast_sub hT₁_le_target]
      linarith
    let Ωn := (𝒜           : Finset (Fin N)).powersetCard n
    let Ωt := (𝒜           : Finset (Fin N)).powersetCard t₂
    have hn_le_N : n ≤ N := 𝔅                      n hk
    have hΩn_pos : (0 : ℝ) < Ωn.card := by
      simp only [Ωn, 𝒬                       , 𝒹               , 𝒷               ]
      exact 𝒳.mpr            (𝒿              hn_le_N)
    have hΩt_pos : (0 : ℝ) < Ωt.card := by
      simp only [Ωt, 𝒬                       , 𝒹               , 𝒷               ]
      exact 𝒳.mpr            (𝒿              ht₂_le)
    -- Bound Pr_{S, T₂}[|S ∪ T₂| < m₀] ≤ ε / 2
    have hsmall_union :
        (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card : ℝ) /
          ((Ωn.card : ℝ) * (Ωt.card : ℝ)) ≤ ε / 2 := by
      have hperS : ∀ S ∈ Ωn,
          ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) / (Ωt.card : ℝ) ≤ ε / 2 := by
        intro S hS
        simp only [Ωn, 𝒢                      , 𝒪                 , true_and] at hS
        have hmom := hypergeom_inter_moments hn_le_N ht₂_le (by omega) S hS
        have hN4' : 24 / δ ≤ (N : ℝ) := by
          have ha := 𝓙           (24 / δ)
          have hb : (𝓐        (24 / δ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (𝓫           _) hN4
          exact ha.trans hb
        have h24 : 24 ≤ δ * (N : ℝ) := by rwa [div_le_iff₀ hδ0, mul_comm] at hN4'
        have hgap : δ * (N : ℝ) / 16 ≤
            (n : ℝ) + (t₂ : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ) - (m₀ : ℝ) := by
          have hm₀_lt : (m₀ : ℝ) < (n : ℝ) + 2 * γ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hnt : (n : ℝ) * (t₂ : ℝ) / (N : ℝ) = (t₂ : ℝ) / (k : ℝ) := by
            rw [hN_eq]; field_simp [(by positivity : (n : ℝ) ≠ 0), (by positivity : (k : ℝ) ≠ 0)]
          have htk : (t₂ : ℝ) / (k : ℝ) ≤ (t₂ : ℝ) / 2 :=
            div_le_div_of_nonneg_left (𝒻               t₂) (by norm_num) hkR
          dsimp [γ] at hm₀_lt
          linarith
        have hcheb : ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) * (δ * (N : ℝ) / 16) ^ 2 ≤
            ∑ T₂ ∈ Ωt, (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 := by
          calc ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) * (δ * (N : ℝ) / 16) ^ 2
              = ∑ _T₂ ∈ Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀), (δ * (N : ℝ) / 16) ^ 2 := by
                simp
            _ ≤ ∑ T₂ ∈ Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀),
                  (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 := by
                apply 𝒰                
                intro T₂ hT₂
                simp only [Ωt, 𝒞                , 𝒢                      , 𝒪                 ,
                  true_and] at hT₂
                have hunion := 𝕊                                S T₂
                rw [hS, hT₂.1] at hunion
                have hunionR : ((S ∪ T₂).card : ℝ) + ((S ∩ T₂).card : ℝ) = (n : ℝ) + (t₂ : ℝ) := by
                  exact_mod_cast hunion
                have hlt : ((S ∪ T₂).card : ℝ) < (m₀ : ℝ) := 𝔍.mpr           hT₂.2
                have hdiff : δ * (N : ℝ) / 16 ≤ ((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ) := by
                  linarith
                exact pow_le_pow_left₀ (by positivity) hdiff 2
            _ ≤ ∑ T₂ ∈ Ωt, (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 := by
                apply 𝓇                                     (𝓪                    _ _)
                intro T₂ _ _; exact sq_nonneg _
        have hvar_le : ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) / (Ωt.card : ℝ) ≤
            (N : ℝ) / (δ * (N : ℝ) / 16) ^ 2 := by
          rw [div_le_div_iff₀ hΩt_pos (by positivity)]
          have h2 : ∑ T₂ ∈ Ωt, (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 ≤
              (N : ℝ) * (Ωt.card : ℝ) := by
            have := hmom.2
            rwa [div_le_iff₀ hΩt_pos] at this
          exact hcheb.trans h2
        have hN3' : 512 / (δ ^ 2 * ε) ≤ (N : ℝ) := by
          have ha := 𝓙           (512 / (δ ^ 2 * ε))
          have hb : (𝓐        (512 / (δ ^ 2 * ε)) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (𝓫           _) hN3
          exact ha.trans hb
        have hfinal : (N : ℝ) / (δ * (N : ℝ) / 16) ^ 2 ≤ ε / 2 := by
          have : 512 ≤ (N : ℝ) * (δ ^ 2 * ε) := by rwa [div_le_iff₀ (by positivity)] at hN3'
          rw [div_le_iff₀ (by positivity)]
          have h1 : (N : ℝ) * 512 ≤ (N : ℝ) * ((N : ℝ) * (δ ^ 2 * ε)) :=
            mul_le_mul_of_nonneg_left this hN_pos.le
          linarith
        exact hvar_le.trans hfinal
      have hsum_eq : (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card : ℝ) =
          ∑ S ∈ Ωn, ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) := by
        have hnat : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card =
            ∑ S ∈ Ωn, (Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card := by
          rw [𝓂                 , 𝔈                 ]
          apply 𝒦                rfl; intro S _; rw [𝓂                 ]
        exact_mod_cast hnat
      rw [hsum_eq, div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)]
      calc ∑ S ∈ Ωn, ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ)
          ≤ ∑ _S ∈ Ωn, (ε / 2) * (Ωt.card : ℝ) := by
            apply 𝒰                
            intro S hS
            exact (div_le_iff₀ hΩt_pos).mp (hperS S hS)
        _ = ε / 2 * ((Ωn.card : ℝ) * (Ωt.card : ℝ)) := by simp; ring
    -- Bound Pr_{S, T₂}[|S ∪ T₂| ≥ m₀ ∧ S ∪ T₂ ∉ B] ≤ ε / 2
    have hbig_bad :
        (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) /
          ((Ωn.card : ℝ) * (Ωt.card : ℝ)) ≤ ε / 2 := by
      have hby_m : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) ≤
          (ε / 2) * (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card : ℝ) := by
        have hsplit1 : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) =
            ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m₀ ≤ m),
              (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) := by
          have hnat : ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card =
              ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m₀ ≤ m),
                ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card := by
            rw [← 𝓢                  ]
            · congr 1; ext pr
              simp only [𝒞                , 𝓥                 , 𝒸               ]
              constructor
              · intro h
                refine ⟨(pr.1 ∪ pr.2).card, ⟨𝓷                 (by simpa using 𝓜                   (pr.1 ∪ pr.2)), h.2.1⟩,
                  h.1, rfl, h.2.2⟩
              · rintro ⟨m, ⟨_, hm⟩, h1, h2, h3⟩
                exact ⟨h1, h2 ▸ hm, h3⟩
            · intro m₁ _ m₂ _ hne
              simp only [𝓱             , 𝓌                   ]
              intro pr h1 h2
              simp only [𝒞                ] at h1 h2
              exact hne (h1.2.1.symm.trans h2.2.1)
          exact_mod_cast hnat
        have hsplit2 : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card : ℝ) =
            ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m₀ ≤ m),
              (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card : ℝ) := by
          have hnat : ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card =
              ∑ m ∈ (𝒯            (N + 1)).filter (fun m => m₀ ≤ m),
                ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card := by
            rw [← 𝓢                  ]
            · congr 1; ext pr
              simp only [𝒞                , 𝓥                 , 𝒸               ]
              constructor
              · intro h
                refine ⟨(pr.1 ∪ pr.2).card, ⟨𝓷                 (by simpa using 𝓜                   (pr.1 ∪ pr.2)), h.2⟩,
                  h.1, rfl⟩
              · rintro ⟨m, ⟨_, hm⟩, h1, h2⟩
                exact ⟨h1, h2 ▸ hm⟩
            · intro m₁ _ m₂ _ hne
              simp only [𝓱             , 𝓌                   ]
              intro pr h1 h2
              simp only [𝒞                ] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          exact_mod_cast hnat
        rw [hsplit1, hsplit2, 𝒵             ]
        apply 𝒰                
        intro m hm
        simp only [𝒞                , 𝒸               ] at hm
        have hmN : m ≤ N := 𝓦.mp               hm.1
        obtain ⟨U₀, _, hU₀⟩ := 𝓺                           
          (show m ≤ (𝒜           : Finset (Fin N)).card by simpa using hmN)
        set c_m := ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U₀)).card
        have hfib : ∀ U ∈ (𝒜           : Finset (Fin N)).powersetCard m,
            ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card = c_m := by
          intro U hU
          simp only [𝒢                      , 𝒪                 , true_and] at hU
          exact card_union_pairs_eq U U₀ (hU.trans hU₀.symm)
        have hcnt_bad : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card =
            (((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card * c_m := by
          have h1 : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card =
              ∑ U ∈ ((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B),
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card := by
            rw [← 𝓢                  ]
            · congr 1; ext pr
              simp only [𝒞                , 𝓥                 , 𝒢                      ,
                𝒪                 , true_and]
              constructor
              · intro h; exact ⟨pr.1 ∪ pr.2, ⟨h.2.1, h.2.2⟩, h.1, rfl⟩
              · rintro ⟨U, ⟨hUm, hUB⟩, h1, h2⟩; exact ⟨h1, h2 ▸ hUm, h2 ▸ hUB⟩
            · intro U₁ _ U₂ _ hne
              simp only [𝓱             , 𝓌                   ]
              intro pr h1 h2
              simp only [𝒞                ] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [h1]
          calc ∑ U ∈ ((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B),
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card
              = ∑ _U ∈ ((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B), c_m :=
                𝒦                rfl (fun U hU => hfib U (𝔸                        U hU))
            _ = _ := by simp
        have hcnt_all : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card =
            ((𝒜           : Finset (Fin N)).powersetCard m).card * c_m := by
          have h1 : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card =
              ∑ U ∈ (𝒜           : Finset (Fin N)).powersetCard m,
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card := by
            rw [← 𝓢                  ]
            · congr 1; ext pr
              simp only [𝒞                , 𝓥                 , 𝒢                      ,
                𝒪                 , true_and]
              constructor
              · intro h; exact ⟨pr.1 ∪ pr.2, h.2, h.1, rfl⟩
              · rintro ⟨U, hUm, h1, h2⟩; exact ⟨h1, h2 ▸ hUm⟩
            · intro U₁ _ U₂ _ hne
              simp only [𝓱             , 𝓌                   ]
              intro pr h1 h2
              simp only [𝒞                ] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [h1]
          calc ∑ U ∈ (𝒜           : Finset (Fin N)).powersetCard m,
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card
              = ∑ _U ∈ (𝒜           : Finset (Fin N)).powersetCard m, c_m :=
                𝒦                rfl hfib
            _ = _ := by simp
        rw [hcnt_bad, hcnt_all]
        push_cast
        have hfrac_m : 1 - ε / 2 ≤ fraction (𝒜.powersetCard           m) (fun U => U ∈ B) :=
          hB_m₀.trans (slice_fraction_mono hm.2 hmN B hB_up)
        have hbad_le : ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card : ℝ) ≤
            (ε / 2) * (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) := by
          unfold fraction at hfrac_m
          have hpos : (0 : ℝ) < ((𝒜           : Finset (Fin N)).powersetCard m).card := by
            rw [𝒬                       , 𝒹               , 𝒷               ]
            exact 𝒳.mpr            (𝒿              hmN)
          have hadd := 𝓆                                     
            (s := (𝒜           : Finset (Fin N)).powersetCard m) (fun U => U ∈ B)
          have haddR : ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∈ B)).card : ℝ) +
              ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card : ℝ) =
              (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) := by exact_mod_cast hadd
          rw [le_div_iff₀ hpos] at hfrac_m
          linarith
        have hcm_nn : (0 : ℝ) ≤ (c_m : ℝ) := 𝒻               _
        calc ((((𝒜           : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card : ℝ) * (c_m : ℝ)
            ≤ (ε / 2 * (((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ)) * (c_m : ℝ) :=
              mul_le_mul_of_nonneg_right hbad_le hcm_nn
          _ = ε / 2 * ((((𝒜           : Finset (Fin N)).powersetCard m).card : ℝ) * (c_m : ℝ)) := by ring
      have hsub_le : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card : ℝ) ≤
          (Ωn.card : ℝ) * (Ωt.card : ℝ) := by
        have h1 : ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card ≤ (Ωn ×ˢ Ωt).card :=
          𝓳                     _ _
        rw [𝓵                  ] at h1
        exact_mod_cast h1
      rw [div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)]
      exact hby_m.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
    -- Combine: total bad pairs ≤ ε * |Ωn| * |Ωt|, so ∃ T₂ ∈ Ωt with bad S ≤ ε * |Ωn|
    have htotal_bad :
        (((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card : ℝ) ≤
          ε * ((Ωn.card : ℝ) * (Ωt.card : ℝ)) := by
      have hsub : ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card ≤
          ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card +
          ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card := by
        calc ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card
            ≤ (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)) ∪
                ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B))).card := by
              apply 𝓠                  
              intro pr hpr
              simp only [𝒞                , 𝔑               ] at hpr ⊢
              by_cases hlt : (pr.1 ∪ pr.2).card < m₀
              · exact Or.inl ⟨hpr.1, hlt⟩
              · exact Or.inr ⟨hpr.1, Nat.le_of_not_lt hlt, hpr.2⟩
          _ ≤ _ := 𝔄                    _ _
      have hsubR : (((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card : ℝ) ≤
          (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card : ℝ) +
          (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) := by
        exact_mod_cast hsub
      have h1 := (div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)).mp hsmall_union
      have h2 := (div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)).mp hbig_bad
      linarith
    have hsum_T₂ : ∑ T₂ ∈ Ωt, ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) ≤
        ∑ _T₂ ∈ Ωt, ε * (Ωn.card : ℝ) := by
      have hrew : ∑ T₂ ∈ Ωt, ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) =
          (((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card : ℝ) := by
        have hnat : ∑ T₂ ∈ Ωt, (Ωn.filter (fun S => S ∪ T₂ ∉ B)).card =
            ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card := by
          rw [𝓂                 , 𝓻                       ]
          apply 𝒦                rfl; intro T₂ _; rw [𝓂                 ]
        exact_mod_cast hnat
      rw [hrew, 𝓨               , nsmul_eq_mul]
      linarith
    have hΩt_ne : Ωt.Nonempty := 𝓹.mp               (by exact_mod_cast hΩt_pos)
    obtain ⟨T₂, hT₂_mem, hT₂_good⟩ : ∃ T₂ ∈ Ωt,
        ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) ≤ ε * (Ωn.card : ℝ) := by
      by_contra hcontra
      push_neg at hcontra
      have hlt : ∑ _T₂ ∈ Ωt, ε * (Ωn.card : ℝ) <
          ∑ T₂ ∈ Ωt, ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) :=
        𝔰                             hΩt_ne (fun T₂ hT₂ => hcontra T₂ hT₂)
      linarith
    -- Extend T₁ ∪ T₂ to T of exact cardinality tTarget
    simp only [Ωt, 𝒢                      , 𝒪                 , true_and] at hT₂_mem
    have hcard_union : (T₁ ∪ T₂).card ≤ tTarget := by
      calc (T₁ ∪ T₂).card ≤ T₁.card + T₂.card := 𝔄                    T₁ T₂
        _ = T₁.card + (tTarget - T₁.card) := by rw [hT₂_mem]
        _ = tTarget := 𝔛                 hT₁_le_target
    obtain ⟨T, hT_sub, hT_card⟩ := 𝕀                             
      (s := T₁ ∪ T₂) (n := tTarget) hcard_union (by simpa using htTarget_le)
    refine ⟨T, hT_card, ?_⟩
    unfold fraction
    have hadd := 𝓆                                      (s := Ωn) (fun S => S ∪ T₂ ∈ B)
    have haddR : ((Ωn.filter (fun S => S ∪ T₂ ∈ B)).card : ℝ) +
        ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) = (Ωn.card : ℝ) := by exact_mod_cast hadd
    have hsub_good : (Ωn.filter (fun S => S ∪ T₂ ∈ B)).card ≤
        (Ωn.filter (fun S => S ∪ T ∈ A)).card := by
      apply 𝓠                  
      intro S hS
      simp only [𝒞                ] at hS ⊢
      refine ⟨hS.1, ?_⟩
      have h1 : (S ∪ T₂) ∪ T₁ ∈ A := (hB_eq (S ∪ T₂)).mp hS.2
      have hsub : (S ∪ T₂) ∪ T₁ ⊆ S ∪ T := by
        intro x hx
        simp only [𝔑               ] at hx ⊢
        rcases hx with (hS' | hT₂') | hT₁'
        · exact Or.inl hS'
        · exact Or.inr (hT_sub (𝓿                      T₁ hT₂'))
        · exact Or.inr (hT_sub (𝓲                     T₂ hT₁'))
      exact hUp hsub h1
    have hsub_goodR : ((Ωn.filter (fun S => S ∪ T₂ ∈ B)).card : ℝ) ≤
        ((Ωn.filter (fun S => S ∪ T ∈ A)).card : ℝ) := 𝓚.mpr           hsub_good
    change 1 - ε ≤ ((Ωn.filter (fun S => S ∪ T ∈ A)).card : ℝ) / (Ωn.card : ℝ)
    rw [le_div_iff₀ hΩn_pos]
    linarith

end Partition

end OMA.P_mo_350802

theorem OMA.solution : type_of% @OMA.S_mo_350802.main :=
  ⟨OMA.P_mo_350802.partition_proof, OMA.P_mo_350802.agreement_proof⟩
