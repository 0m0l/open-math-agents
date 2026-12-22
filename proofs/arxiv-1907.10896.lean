import OMAStatements.S_arxiv_1907_10896
open Bool renaming false_eq_true → 𝒱,false_or → 𝔏,not_true → 𝕓,not_false → 𝕔
open Filter.Eventually renaming of_forall → 𝓧
open Finset renaming range → 𝒢,mul_sum → 𝒥,sum_congr → 𝒦,sum_le_sum → 𝒪,sum_add_distrib → 𝒬,sum_nonneg → 𝒯,mem_range → 𝒲,univ → 𝒳,sum_sub_distrib → 𝒴,Icc → 𝒵,sum_comm → 𝒶,sum_neg_distrib → 𝒷,abs_sum_le_sum_abs → 𝒸,mem_univ → 𝒽,Ico → 𝒿,sum_mul → 𝓀,single_le_sum → 𝓅,sum_const → 𝓇,prod_congr → 𝓋,sum_div → 𝓏,mem_Icc → 𝓐,sum_mul_sq_le_sq_mul_sq → 𝓑,ne_of_mem_erase → 𝓒,sum_const_zero → 𝓖,sum_nonpos → 𝓘,card_range → 𝓙,card_univ → 𝓜,prod_mul_distrib → 𝓥,mul_prod_erase → 𝓪,sum_ite_eq' → 𝓰,mem_Ico → 𝓺,sum_range_sub → 𝓻,sum_le_sum_of_subset_of_nonneg → 𝓼,sum_product → 𝓾,prod_nonneg → 𝓿,prod_const → 𝔁,le_sup' → 𝔉,mem_insert_of_mem → 𝔊,mem_insert_self → 𝔑,prod_eq_zero → 𝔔,induction_on → 𝔖,sum_eq_zero → 𝔗,univ_nonempty → 𝔫,univ_eq_empty → 𝔬,sup'_le → 𝔭,sum_range_succ → 𝔮,sum_range_sub' → 𝔯,sum_pos' → 𝔰,sum_pos → 𝔱,sum_ite → 𝔲,sum_insert → 𝔳,sum_empty → 𝔴,sum_bij → 𝔵,prod_pos → 𝔶,prod_ne_zero_iff → 𝔷,prod_le_prod → 𝔸,prod_insert → 𝔹,mem_filter → 𝔾,card_le_card → 𝕀
open Fintype renaming card_fin → 𝓛,sum_bijective → 𝓩,sum_bool → 𝔃,sum_prod_type → 𝔐,prod_sum → 𝔨,card_fun → 𝔩,card_bool → 𝔪
open Function renaming update → 𝒻,update_of_ne → 𝓨,Involutive → 𝓬,update_self → 𝓶,Bijective → 𝔧
open Nat renaming cast_nonneg → 𝓁,cast_pos → 𝓆,succ_le_of_lt → 𝓎,cast_zero → 𝓚,le_ceil → 𝓠,lt_floor_add_one → 𝓮,ceil_lt_add_one → 𝓯,ceil → 𝓱,le_of_succ_le → 𝓳,cast_sub → 𝓷,cast_one → 𝓸,eq_zero_of_not_pos → 𝓹,floor_le → 𝔅,succ_pos → 𝔓,ceil_le → 𝔘,cast_le → 𝔙,floor → 𝔜,cast_add → 𝔦
open Real renaming sqrt → 𝒜,exp → 𝒞,log → 𝒩,exp_pos → 𝒰,sq_sqrt → 𝒹,sqrt_le_sqrt → 𝒾,exp_add → 𝓂,hasDerivAt_exp → 𝓃,log_le_sub_one_of_pos → 𝓈,exp_le_exp → 𝓉,sqrt_nonneg → 𝓊,hasDerivAt_log → 𝓌,sqrt_sq → 𝓍,log_div → 𝓓,exp_log → 𝓔,sqrt_pos → 𝓗,add_one_le_exp → 𝓢,log_le_log → 𝓣,mul_self_sqrt → 𝓦,le_sqrt_of_sq_le → 𝓫,rpow_def_of_pos → 𝓭,sqrt_mul → 𝓲,log_mul → 𝓴,le_log_iff_exp_le → 𝓵,exp_lt_one_iff → 𝓽,exp_zero → 𝔀,rpow_le_rpow_of_exponent_le → 𝔄,exp_nat_mul → 𝔇,one_le_exp → 𝔈,rpow_one → 𝔍,rpow_add → 𝔎,lt_log_iff_exp_lt → 𝔒,exp_le_one_iff → 𝔚,rpow_le_one → 𝔛,log_nonneg → 𝔞,sqrt_one → 𝔟,sqrt_div → 𝔡,log_pow → 𝔢,log_pos → 𝔣,exp_sub → 𝔤,exp_neg → 𝔥,sqrt_le_iff → 𝕁,rpow_zero → 𝕂,rpow_nonneg → 𝕃,rpow_neg_one → 𝕄,one_rpow → 𝕆,log_one → 𝕊,log_lt_iff_lt_exp → 𝕌,log_le_iff_le_exp → 𝕍,log_inv → 𝕎,log_exp → 𝕏,geom_mean_le_arith_mean2_weighted → 𝕐,exp_one_lt_d9 → 𝕒


open scoped BigOperators
open OMA.S_arxiv_1907_10896

namespace TalagrandConv

abbrev Cube (n : ℕ) := Fin n → Bool

noncomputable def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  𝒻               x i (!x i)

lemma flip_flip {n : ℕ} (i : Fin n) (x : Cube n) : flip i (flip i x) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

lemma flip_involutive {n : ℕ} (i : Fin n) : 𝓬                   (@flip n i) :=
  flip_flip i

lemma flip_bijective {n : ℕ} (i : Fin n) : 𝔧                  (@flip n i) :=
  (flip_involutive i).bijective

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma sgn_abs (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

lemma flip_sgn_eq {n : ℕ} (i : Fin n) (x : Cube n) : sgn (flip i x i) = -sgn (x i) := by
  simp [flip, sgn_not]

lemma flip_sgn_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    sgn (flip i x j) = sgn (x j) := by
  simp [flip, h]

/-- Normalized uniform expectation on the Boolean hypercube. -/
noncomputable def E {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, g x

lemma E_const {n : ℕ} (c : ℝ) : E (fun _ : Cube n => c) = c := by
  unfold E
  simp only [𝓇               , 𝓜               , 𝔩               , 𝔪                ,
    𝓛               , nsmul_eq_mul]
  rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℤ) by norm_cast]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

lemma E_add {n : ℕ} (g h : Cube n → ℝ) : E (fun x => g x + h x) = E g + E h := by
  simp [E, 𝒬                     , mul_add]

lemma E_sub {n : ℕ} (g h : Cube n → ℝ) : E (fun x => g x - h x) = E g - E h := by
  simp [E, 𝒴                     , mul_sub]

lemma E_mul_const {n : ℕ} (c : ℝ) (g : Cube n → ℝ) : E (fun x => c * g x) = c * E g := by
  simp [E, ← 𝒥             ]; ring

lemma E_nonneg {n : ℕ} {g : Cube n → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ E g :=
  mul_nonneg (by positivity) (𝒯                 fun x _ => hg x)

lemma E_mono {n : ℕ} {g h : Cube n → ℝ} (hgh : ∀ x, g x ≤ h x) : E g ≤ E h :=
  mul_le_mul_of_nonneg_left (𝒪                 fun x _ => hgh x) (by positivity)

lemma E_flip {n : ℕ} (i : Fin n) (g : Cube n → ℝ) : E (fun x => g (flip i x)) = E g := by
  unfold E
  congr 1
  exact 𝓩                     (flip i) (flip_bijective i) _ _ fun _ => rfl

/-- Discrete Laplacian L g x = (1/2) * sum_i (g (flip i x) - g x). -/
noncomputable def lap {n : ℕ} (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (g (flip i x) - g x)

/-- Dirichlet form on the Boolean hypercube. -/
noncomputable def dirichlet {n : ℕ} (g h : Cube n → ℝ) : ℝ :=
  (1 / 4 : ℝ) * E (fun x => ∑ i : Fin n, (g (flip i x) - g x) * (h (flip i x) - h x))

lemma E_mul_lap_eq_neg_dirichlet {n : ℕ} (g h : Cube n → ℝ) :
    E (fun x => g x * lap h x) = -dirichlet g h := by
  have h1 : E (fun x => g x * lap h x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, E (fun x => g x * (h (flip i x) - h x)) := by
    simp only [lap, E, 𝒥             ]
    rw [𝒶              ]
    apply 𝒦                rfl; intro i _
    apply 𝒦                rfl; intro x _; ring
  have h2 : ∀ i : Fin n,
      E (fun x => g x * (h (flip i x) - h x)) =
        -(1 / 2 : ℝ) * E (fun x => (g (flip i x) - g x) * (h (flip i x) - h x)) := by
    intro i
    have hfl := E_flip i (fun x => g x * (h (flip i x) - h x))
    simp only [flip_flip] at hfl
    have hadd : E (fun x => g x * (h (flip i x) - h x)) +
        E (fun x => g (flip i x) * (h x - h (flip i x))) =
        -E (fun x => (g (flip i x) - g x) * (h (flip i x) - h x)) := by
      rw [← E_add, ← neg_one_mul, ← E_mul_const]
      congr 1; ext x; ring
    linarith
  rw [h1]
  simp_rw [h2]
  simp only [dirichlet, E, 𝒥             ]
  rw [𝒶              ]
  rw [← 𝒷                     ]
  apply 𝒦                rfl; intro i _
  rw [← 𝒷                     ]
  apply 𝒦                rfl; intro x _; ring

/-- Product kernel for the Boolean heat semigroup. -/
noncomputable def heatKernel {n : ℕ} (t : ℝ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, (1 + 𝒞        (-t) * sgn (x i) * sgn (y i))

lemma P_eq_E {n : ℕ} (t : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    P t f x = E (fun y => f y * heatKernel t x y) := rfl

lemma heatKernel_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Cube n) :
    0 < heatKernel t x y := by
  apply 𝔶              
  intro i _
  have h1 : 𝒞        (-t) < 1 := 𝓽.mpr                   (by linarith)
  have h2 : 0 < 𝒞        (-t) := 𝒰            (-t)
  cases x i <;> cases y i <;> simp [sgn] <;> linarith

lemma heatKernel_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (x y : Cube n) :
    0 ≤ heatKernel t x y := by
  apply 𝓿                 
  intro i _
  have h1 : 𝒞        (-t) ≤ 1 := 𝔚.mpr                   (by linarith)
  have h2 : 0 ≤ 𝒞        (-t) := le_of_lt (𝒰            (-t))
  cases x i <;> cases y i <;> simp [sgn] <;> linarith

lemma sum_prod_cube {n : ℕ} (w : Fin n → Bool → ℝ) :
    ∑ y : Cube n, ∏ i : Fin n, w i (y i) = ∏ i : Fin n, (w i true + w i false) := by
  rw [← 𝔨                w]
  apply 𝓋                 rfl; intro i _
  rw [𝔃               ]

lemma E_heatKernel {n : ℕ} (t : ℝ) (x : Cube n) : E (fun y => heatKernel t x y) = 1 := by
  unfold E heatKernel
  dsimp only
  rw [sum_prod_cube (fun i b => 1 + 𝒞        (-t) * sgn (x i) * sgn b)]
  have hterm : ∀ i : Fin n,
      (1 + 𝒞        (-t) * sgn (x i) * sgn true) +
      (1 + 𝒞        (-t) * sgn (x i) * sgn false) = 2 := by
    intro i; cases x i <;> simp [sgn] <;> ring
  simp_rw [hterm, 𝔁                , 𝓜               , 𝓛               ]
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) by norm_cast]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

lemma P_const {n : ℕ} (t c : ℝ) (x : Cube n) : P t (fun _ => c) x = c := by
  rw [P_eq_E, E_mul_const, E_heatKernel, mul_one]

lemma P_add {n : ℕ} (t : ℝ) (f g : Cube n → ℝ) (x : Cube n) :
    P t (fun y => f y + g y) x = P t f x + P t g x := by
  simp only [P_eq_E, add_mul, E_add]

lemma P_mul_const {n : ℕ} (t c : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    P t (fun y => c * f y) x = c * P t f x := by
  simp only [P_eq_E, mul_assoc, E_mul_const]

lemma P_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : Cube n → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Cube n) :
    0 ≤ P t f x := by
  rw [P_eq_E]
  exact E_nonneg fun y => mul_nonneg (hf y) (heatKernel_nonneg ht x y)

lemma P_mono {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {f g : Cube n → ℝ} (hfg : ∀ y, f y ≤ g y) (x : Cube n) :
    P t f x ≤ P t g x := by
  rw [P_eq_E, P_eq_E]
  exact E_mono fun y => mul_le_mul_of_nonneg_right (hfg y) (heatKernel_nonneg ht x y)

lemma P_pos {n : ℕ} {t : ℝ} (ht : 0 < t) {f : Cube n → ℝ} (hf : ∀ y, 0 < f y) (x : Cube n) :
    0 < P t f x := by
  unfold P
  apply mul_pos (by positivity)
  apply 𝔱             
  · intro y _
    exact mul_pos (hf y) (heatKernel_pos ht x y)
  · exact 𝔫                   

lemma P_zero {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : P 0 f x = f x := by
  unfold P
  have hterm : ∀ y : Cube n,
      ∏ i : Fin n, (1 + 𝒞        (-0) * sgn (x i) * sgn (y i)) =
        if y = x then (2 : ℝ) ^ n else 0 := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, neg_zero, 𝔀            , one_mul, sgn_sq]
      norm_num
    · rw [if_neg hy]
      have ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
        by_contra h; push Not at h; exact hy (funext h)
      apply 𝔔                   (𝒽               i)
      cases hxi : x i <;> cases hyi : y i <;> simp_all [sgn]
  simp_rw [hterm, mul_ite, mul_zero, 𝓰                 , 𝒽              , ite_true]
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) by norm_cast]
  rw [mul_comm (f x), ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

lemma E_P {n : ℕ} (t : ℝ) (f : Cube n → ℝ) : E (P t f) = E f := by
  unfold E P
  rw [𝒥             ]
  simp_rw [← mul_assoc, 𝒥             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro y _
  have hsym : ∀ x : Cube n,
      ∏ i : Fin n, (1 + 𝒞        (-t) * sgn (x i) * sgn (y i)) = heatKernel t y x := by
    intro x; unfold heatKernel; apply 𝓋                 rfl; intro i _; ring
  simp_rw [hsym]
  have he := E_heatKernel t y
  unfold E at he
  calc
    ∑ x : Cube n, (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) * (f y * heatKernel t y x)
        = (2 : ℝ) ^ (-(n : ℤ)) * f y * ((2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, heatKernel t y x) := by
            rw [𝒥             , 𝒥             ]; apply 𝒦                rfl; intro x _; ring
    _ = (2 : ℝ) ^ (-(n : ℤ)) * f y := by rw [he, mul_one]

lemma P_add_time {n : ℕ} (t1 t2 : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    P t1 (P t2 f) x = P (t1 + t2) f x := by
  simp only [P_eq_E]
  unfold E
  simp only [𝓀             , 𝒥             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro z _
  have hmid : (2 : ℝ) ^ (-(n : ℤ)) * ∑ y : Cube n, heatKernel t1 x y * heatKernel t2 y z =
      heatKernel (t1 + t2) x z := by
    unfold heatKernel
    simp_rw [← 𝓥                      ]
    rw [sum_prod_cube (fun i b =>
      (1 + 𝒞        (-t1) * sgn (x i) * sgn b) * (1 + 𝒞        (-t2) * sgn b * sgn (z i)))]
    have hfac : ∀ i : Fin n,
        (1 + 𝒞        (-t1) * sgn (x i) * sgn true) * (1 + 𝒞        (-t2) * sgn true * sgn (z i)) +
        (1 + 𝒞        (-t1) * sgn (x i) * sgn false) * (1 + 𝒞        (-t2) * sgn false * sgn (z i)) =
        2 * (1 + 𝒞        (-(t1 + t2)) * sgn (x i) * sgn (z i)) := by
      intro i
      rw [neg_add, 𝓂           ]
      cases x i <;> cases z i <;> simp [sgn] <;> ring
    simp_rw [hfac, 𝓥                      , 𝔁                , 𝓜               , 𝓛               ]
    rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) by norm_cast]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  calc
    ∑ y : Cube n, (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ)) * (f z * heatKernel t2 y z) * heatKernel t1 x y)
        = (2 : ℝ) ^ (-(n : ℤ)) * (f z * ((2 : ℝ) ^ (-(n : ℤ)) * ∑ y : Cube n, heatKernel t1 x y * heatKernel t2 y z)) := by
            rw [𝒥             , 𝒥             , 𝒥             ]; apply 𝒦                rfl; intro y _; ring
    _ = (2 : ℝ) ^ (-(n : ℤ)) * (f z * heatKernel (t1 + t2) x z) := by rw [hmid]

lemma hasDerivAt_heatKernel {n : ℕ} (x y : Cube n) (t : ℝ) :
    HasDerivAt (fun s => heatKernel s x y)
      ((1 / 2 : ℝ) * ∑ i : Fin n, (heatKernel t (flip i x) y - heatKernel t x y)) t := by
  unfold heatKernel
  have h1 : ∀ i : Fin n,
      HasDerivAt (fun s => 1 + 𝒞        (-s) * sgn (x i) * sgn (y i))
        (-𝒞        (-t) * sgn (x i) * sgn (y i)) t := by
    intro i
    have hd : HasDerivAt (fun s => 𝒞        (-s)) (-𝒞        (-t)) t := by
      have := (𝓃                   (-t)).comp t (hasDerivAt_neg t)
      exact this.congr_deriv (by ring)
    have hmul : HasDerivAt (fun s => 𝒞        (-s) * sgn (x i) * sgn (y i))
        ((-𝒞        (-t)) * sgn (x i) * sgn (y i)) t :=
      (hd.mul_const (sgn (x i))).mul_const (sgn (y i))
    have hadd := (hasDerivAt_const t (1 : ℝ)).fun_add hmul
    exact hadd.congr_deriv (by ring)
  have hprod := (HasDerivAt.finsetProd (u := 𝒳          )
    (f := fun i s => 1 + 𝒞        (-s) * sgn (x i) * sgn (y i))
    (f' := fun i => -𝒞        (-t) * sgn (x i) * sgn (y i))
    (x := t) (fun i _ => h1 i)).congr_of_eventuallyEq
      (f₁ := fun s => ∏ i : Fin n, (1 + 𝒞        (-s) * sgn (x i) * sgn (y i)))
      (𝓧                           fun s => by simp)
  refine hprod.congr_deriv ?_
  rw [𝒥             ]
  apply 𝒦                rfl; intro i _
  have hsplit : ∀ z : Cube n,
      ∏ j : Fin n, (1 + 𝒞        (-t) * sgn (z j) * sgn (y j)) =
      (1 + 𝒞        (-t) * sgn (z i) * sgn (y i)) *
        ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-t) * sgn (z j) * sgn (y j)) := by
    intro z
    rw [← 𝓪                     𝒳           _ (𝒽               i)]
  rw [hsplit (flip i x), hsplit x]
  have hrest :
      ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-t) * sgn (flip i x j) * sgn (y j)) =
      ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-t) * sgn (x j) * sgn (y j)) := by
    apply 𝓋                 rfl
    intro j hj
    rw [flip_sgn_ne (𝓒                      hj)]
  rw [hrest, flip_sgn_eq]
  ring

lemma hasDerivAt_P {n : ℕ} (f : Cube n → ℝ) (x : Cube n) (t : ℝ) :
    HasDerivAt (fun s => P s f x) (lap (P t f) x) t := by
  have hsum : HasDerivAt (fun s => ∑ y : Cube n, f y * heatKernel s x y)
      (∑ y : Cube n, f y * ((1 / 2 : ℝ) * ∑ i : Fin n, (heatKernel t (flip i x) y - heatKernel t x y))) t := by
    exact HasDerivAt.fun_sum fun y _ => (hasDerivAt_heatKernel x y t).const_mul (f y)
  have hP := hsum.const_mul ((2 : ℝ) ^ (-(n : ℤ)))
  refine hP.congr_deriv ?_
  simp only [lap, P_eq_E, E]
  rw [𝒥             , 𝒥             ]
  simp_rw [← mul_sub, ← 𝒴                     , 𝒥             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro y _
  apply 𝒦                rfl; intro i _; ring

/-- Ratio bound Y_i(t, x) in [kappa^{-1}, kappa] for r >= s. -/
lemma heat_ratio_bounds {n : ℕ} {s : ℝ} (hs : 0 < s) {f : Cube n → ℝ} (hf : ∀ y, 0 < f y)
    {r : ℝ} (hr : s ≤ r) (i : Fin n) (x : Cube n) :
    let kap := (1 + 𝒞        (-s)) / (1 - 𝒞        (-s))
    kap⁻¹ * P r f x ≤ P r f (flip i x) ∧ P r f (flip i x) ≤ kap * P r f x := by
  intro kap
  have ha0 : 0 < 𝒞        (-s) := 𝒰            (-s)
  have ha1 : 𝒞        (-s) < 1 := 𝓽.mpr                   (by linarith)
  have hr0 : 0 < 𝒞        (-r) := 𝒰            (-r)
  have hra : 𝒞        (-r) ≤ 𝒞        (-s) := 𝓉.mpr               (by linarith)
  have h1a : 0 < 1 - 𝒞        (-s) := by linarith
  have h1r : 0 < 1 - 𝒞        (-r) := by linarith
  have hpoint : ∀ y : Cube n,
      kap⁻¹ * heatKernel r x y ≤ heatKernel r (flip i x) y ∧
      heatKernel r (flip i x) y ≤ kap * heatKernel r x y := by
    intro y
    have hsplit : ∀ z : Cube n,
        heatKernel r z y = (1 + 𝒞        (-r) * sgn (z i) * sgn (y i)) *
          ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-r) * sgn (z j) * sgn (y j)) := by
      intro z; unfold heatKernel
      rw [← 𝓪                     𝒳           _ (𝒽               i)]
    rw [hsplit (flip i x), hsplit x]
    have hrest :
        ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-r) * sgn (flip i x j) * sgn (y j)) =
        ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-r) * sgn (x j) * sgn (y j)) := by
      apply 𝓋                 rfl
      intro j hj; rw [flip_sgn_ne (𝓒                      hj)]
    rw [hrest, flip_sgn_eq]
    have hprod_nn : 0 ≤ ∏ j ∈ 𝒳.erase           i, (1 + 𝒞        (-r) * sgn (x j) * sgn (y j)) := by
      apply 𝓿                 ; intro j _
      cases x j <;> cases y j <;> simp [sgn] <;> linarith
    have hfac :
        kap⁻¹ * (1 + 𝒞        (-r) * sgn (x i) * sgn (y i)) ≤
          1 + 𝒞        (-r) * -sgn (x i) * sgn (y i) ∧
        1 + 𝒞        (-r) * -sgn (x i) * sgn (y i) ≤
          kap * (1 + 𝒞        (-r) * sgn (x i) * sgn (y i)) := by
      dsimp only [kap]
      rw [inv_div]
      cases x i <;> cases y i <;> simp only [sgn, 𝒱                 , ite_true, ite_false] <;> constructor
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
    constructor
    · have := mul_le_mul_of_nonneg_right hfac.1 hprod_nn; linarith
    · have := mul_le_mul_of_nonneg_right hfac.2 hprod_nn; linarith
  constructor
  · rw [P_eq_E, P_eq_E, ← E_mul_const]
    exact E_mono fun y => by
      have := mul_le_mul_of_nonneg_left (hpoint y).1 (le_of_lt (hf y))
      linarith
  · rw [P_eq_E, P_eq_E, ← E_mul_const]
    exact E_mono fun y => by
      have := mul_le_mul_of_nonneg_left (hpoint y).2 (le_of_lt (hf y))
      linarith

/-- Second-order Taylor bound from a uniform derivative Lipschitz bound. -/
lemma taylor_err_of_deriv_lip {g g' : ℝ → ℝ} {a b M : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hlip : ∀ t1 ∈ Set.Icc a b, ∀ t2 ∈ Set.Icc a b, |g' t1 - g' t2| ≤ M * |t1 - t2|)
    {t h : ℝ} (ht : t ∈ Set.Icc a b) (hth : t + h ∈ Set.Icc a b) (hh : 0 ≤ h) :
    |g (t + h) - g t - h * g' t| ≤ M * h ^ 2 := by
  by_cases h0 : h = 0
  · subst h0; simp
  have hpos : 0 < h := lt_of_le_of_ne hh (Ne.symm h0)
  have hsub : Set.Icc t (t + h) ⊆ Set.Icc a b := fun x hx => ⟨le_trans ht.1 hx.1, le_trans hx.2 hth.2⟩
  have hcont : ContinuousOn g (Set.Icc t (t + h)) :=
    fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo t (t + h), HasDerivAt g (g' x) x :=
    fun x hx => hd x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith) hcont hdiff
  have heq : g (t + h) - g t - h * g' t = h * (g' c - g' t) := by
    have h1 : g (t + h) - g t = g' c * ((t + h) - t) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith)]
    linarith
  rw [heq, abs_mul, abs_of_pos hpos]
  have hc_mem : c ∈ Set.Icc a b := hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have h1 := hlip c hc_mem t ht
  have h2 : |c - t| ≤ h := by
    rw [abs_of_pos (by linarith [hc.1])]; linarith [hc.2]
  have hM : 0 ≤ M := by
    have hnn : 0 ≤ M * |c - t| := le_trans (abs_nonneg _) h1
    have hct : 0 < |c - t| := abs_pos.mpr (by linarith [hc.1])
    nlinarith
  calc h * |g' c - g' t| ≤ h * (M * |c - t|) := mul_le_mul_of_nonneg_left h1 hh
    _ ≤ h * (M * h) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM) hh
    _ = M * h ^ 2 := by ring

lemma taylor_err_of_C2 {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hd1 : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hb2 : ∀ t ∈ Set.Icc a b, |g'' t| ≤ M)
    {t h : ℝ} (ht : t ∈ Set.Icc a b) (hth : t + h ∈ Set.Icc a b) (hh : 0 ≤ h) :
    |g (t + h) - g t - h * g' t| ≤ M * h ^ 2 := by
  apply taylor_err_of_deriv_lip hd1 _ ht hth hh
  intro t1 ht1 t2 ht2
  rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
  · have hsub : Set.Icc t1 t2 ⊆ Set.Icc a b := fun x hx => ⟨le_trans ht1.1 hx.1, le_trans hx.2 ht2.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' hlt
      (fun x hx => (hd2 x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd2 x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have heq : g' t2 - g' t1 = g'' c * (t2 - t1) := by
      rw [hsl, div_mul_cancel₀ _ (by linarith)]
    rw [show g' t1 - g' t2 = -(g' t2 - g' t1) by ring, abs_neg, heq, abs_mul,
      show |t1 - t2| = |t2 - t1| by rw [abs_sub_comm]]
    exact mul_le_mul_of_nonneg_right (hb2 c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)) (abs_nonneg _)
  · simp
  · have hsub : Set.Icc t2 t1 ⊆ Set.Icc a b := fun x hx => ⟨le_trans ht2.1 hx.1, le_trans hx.2 ht1.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g' g'' hgt
      (fun x hx => (hd2 x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd2 x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have heq : g' t1 - g' t2 = g'' c * (t1 - t2) := by
      rw [hsl, div_mul_cancel₀ _ (by linarith)]
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb2 c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)) (abs_nonneg _)

/-! ### 1D Elementary Calculus Lemmas -/

lemma log_ineq_score {kap y : ℝ} (hkap : 1 < kap) (hy1 : kap⁻¹ ≤ y) (hy2 : y ≤ kap) :
    (1 / kap) * ((1 - y) / 2) ^ 2 ≤ (1 / 2) * (y * 𝒩        y - y + 1) := by
  have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hy1
  let h : ℝ → ℝ := fun z => (1 / 2) * (z * 𝒩        z - z + 1) - (1 / (4 * kap)) * (z - 1) ^ 2
  let h' : ℝ → ℝ := fun z => (1 / 2) * 𝒩        z - (1 / (2 * kap)) * (z - 1)
  have hh1 : h 1 = 0 := by simp [h]
  have hh'1 : h' 1 = 0 := by simp [h']
  have hderiv1 : ∀ z > 0, HasDerivAt h (h' z) z := by
    intro z hz
    have hdlog : HasDerivAt (fun w => w * 𝒩        w) (1 * 𝒩        z + z * z⁻¹) z :=
      (hasDerivAt_id' z).fun_mul (𝓌                   (ne_of_gt hz))
    have h1 : HasDerivAt (fun w => w * 𝒩        w - w + 1) (𝒩        z) z := by
      have h1a := (hdlog.fun_sub (hasDerivAt_id' z)).fun_add (hasDerivAt_const z (1 : ℝ))
      exact h1a.congr_deriv (by rw [mul_inv_cancel₀ (ne_of_gt hz)]; ring)
    have h2 : HasDerivAt (fun w => (w - 1) ^ 2) (2 * (z - 1)) z := by
      have h2a := ((hasDerivAt_id' z).fun_sub (hasDerivAt_const z (1 : ℝ))).fun_pow 2
      exact h2a.congr_deriv (by ring)
    exact ((h1.const_mul (1 / 2 : ℝ)).fun_sub (h2.const_mul (1 / (4 * kap)))).congr_deriv
      (by dsimp only [h']; ring)
  have hderiv2 : ∀ z > 0, HasDerivAt h' (1 / (2 * z) - 1 / (2 * kap)) z := by
    intro z hz
    have h1 := (𝓌                   (ne_of_gt hz)).const_mul (1 / 2 : ℝ)
    have h2 := ((hasDerivAt_id' z).fun_sub (hasDerivAt_const z (1 : ℝ))).const_mul (1 / (2 * kap))
    exact (h1.fun_sub h2).congr_deriv (by field_simp [ne_of_gt hz, show kap ≠ 0 by linarith]; ring)
  have hmono' : MonotoneOn h' (Set.Ioc 0 kap) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 kap)
    · intro z hz; exact (hderiv2 z hz.1).continuousAt.continuousWithinAt
    · intro z hz; rw [interior_Ioc] at hz; exact (hderiv2 z hz.1).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(hderiv2 z hz.1).deriv]
      have hz0 : 0 < 2 * z := by linarith [hz.1]
      have hk0 : 0 < 2 * kap := by linarith
      rw [sub_nonneg, one_div_le_one_div hk0 hz0]
      linarith [hz.2]
  have hnn : 0 ≤ h y := by
    rcases le_or_gt y 1 with hle | hgt
    · have hanti : AntitoneOn h (Set.Icc y 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc y 1)
        · intro z hz; exact (hderiv1 z (lt_of_lt_of_le hy0 hz.1)).continuousAt.continuousWithinAt
        · intro z hz; rw [interior_Icc] at hz; exact (hderiv1 z (lt_trans hy0 hz.1)).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hderiv1 z (lt_trans hy0 hz.1)).deriv, ← hh'1]
          exact hmono' ⟨lt_trans hy0 hz.1, by linarith [hz.2]⟩ ⟨by linarith, le_of_lt hkap⟩ (le_of_lt hz.2)
      rw [← hh1]
      exact hanti ⟨le_refl y, hle⟩ ⟨hle, le_refl 1⟩ hle
    · have hmono : MonotoneOn h (Set.Icc 1 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 y)
        · intro z hz; exact (hderiv1 z (by linarith [hz.1])).continuousAt.continuousWithinAt
        · intro z hz; rw [interior_Icc] at hz; exact (hderiv1 z (by linarith [hz.1])).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hderiv1 z (by linarith [hz.1])).deriv, ← hh'1]
          exact hmono' ⟨by linarith, le_of_lt hkap⟩ ⟨by linarith [hz.1], le_trans (le_of_lt hz.2) hy2⟩ (le_of_lt hz.1)
      rw [← hh1]
      exact hmono ⟨le_refl 1, le_of_lt hgt⟩ ⟨le_of_lt hgt, le_refl y⟩ (le_of_lt hgt)
  dsimp only [h] at hnn
  have heq : (1 / kap) * ((1 - y) / 2) ^ 2 = (1 / (4 * kap)) * (y - 1) ^ 2 := by ring
  linarith

lemma rpow_le_linear {y d : ℝ} (hy : 0 < y) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    y ^ d ≤ (1 - d) + d * y := by
  by_cases h0 : d = 0
  · subst h0; simp
  by_cases h1 : d = 1
  · subst h1; simp
  have hd0' : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
  have hd1' : 0 < 1 - d := sub_pos.mpr (lt_of_le_of_ne hd1 h1)
  have h := 𝕐                                      (le_of_lt hd1') (le_of_lt hd0')
    (show (0 : ℝ) ≤ 1 by norm_num) (le_of_lt hy) (by ring)
  rw [𝕆            , one_mul, mul_one] at h
  exact h

lemma power_split_bound_lt {kap y d : ℝ} (hkap : 1 < kap) (hy1 : kap⁻¹ ≤ y) (hy2 : y < 1)
    (hd0 : 0 ≤ d) :
    (1 - y ^ d) / (1 - y) ≤ kap * d := by
  have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hy1
  have h1y : 0 < 1 - y := by linarith
  rw [div_le_iff₀ h1y]
  have h1 : 1 + d * 𝒩        y ≤ y ^ d := by
    rw [𝓭                    hy0]
    have := 𝓢                   (𝒩        y * d)
    linarith
  have h2 : -𝒩        y ≤ (1 - y) / y := by
    have := 𝓈                          (inv_pos.mpr hy0)
    rw [𝕎           ] at this
    have heq : y⁻¹ - 1 = (1 - y) / y := by field_simp [ne_of_gt hy0]
    linarith
  have h3 : 1 - y ^ d ≤ d * ((1 - y) / y) := by nlinarith
  have h4 : (1 - y) / y ≤ kap * (1 - y) := by
    rw [div_le_iff₀ hy0]
    have hky : 1 ≤ kap * y := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : 0 ≤ kap)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    nlinarith
  nlinarith

lemma power_split_bound_gt {y d : ℝ} (hy : 1 < y) (hd0 : 0 ≤ d) :
    (1 - y ^ (-d)) / (y - 1) ≤ d := by
  have hy0 : 0 < y := by linarith
  have h1y : 0 < y - 1 := by linarith
  rw [div_le_iff₀ h1y]
  have h1 : 1 - d * 𝒩        y ≤ y ^ (-d) := by
    rw [𝓭                    hy0]
    have := 𝓢                   (𝒩        y * (-d))
    linarith
  have h2 : 𝒩        y ≤ y - 1 := 𝓈                          hy0
  nlinarith

/-! ### Boolean Log-Sobolev Inequality -/

lemma gross_two_point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a ^ 2 * 𝒩        (a ^ 2) + b ^ 2 * 𝒩        (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * 𝒩        ((a ^ 2 + b ^ 2) / 2)) ≤ (a - b) ^ 2 := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp
  suffices hmain : ∀ u v : ℝ, 0 ≤ v → v ≤ u → 0 < u →
      ((u ^ 2 * 𝒩        (u ^ 2) + v ^ 2 * 𝒩        (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * 𝒩        ((u ^ 2 + v ^ 2) / 2)) ≤ (u - v) ^ 2 by
    rcases le_total b a with hba | hab'
    · have ha_pos : 0 < a := by
        by_contra h; push Not at h
        have ha0 : a = 0 := le_antisymm h ha
        have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb
        exact hab ⟨ha0, hb0⟩
      exact hmain a b hb hba ha_pos
    · have hb_pos : 0 < b := by
        by_contra h; push Not at h
        have hb0 : b = 0 := le_antisymm h hb
        have ha0 : a = 0 := le_antisymm (hb0 ▸ hab') ha
        exact hab ⟨ha0, hb0⟩
      have hres := hmain b a ha hab' hb_pos
      have h1 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
      have h2 : a ^ 2 + b ^ 2 = b ^ 2 + a ^ 2 := add_comm _ _
      rw [h1, h2]
      linarith
  intro u v hv hvu hu
  set t := v / u with ht_def
  have ht0 : 0 ≤ t := div_nonneg hv (le_of_lt hu)
  have ht1 : t ≤ 1 := (div_le_one hu).mpr hvu
  have h1d : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (x ^ 2 * 𝒩        (x ^ 2) / 2 - ((1 + x ^ 2) / 2) * 𝒩        ((1 + x ^ 2) / 2)) ≤ (1 - x) ^ 2 := by
    intro x hx0 hx1
    by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero, sub_zero, one_pow, zero_sub]
      rw [𝓓            (by norm_num) (by norm_num), 𝕊           , zero_sub, mul_neg, neg_neg]
      have hlog2 : 𝒩        2 ≤ 1 := by
        have := 𝓈                          (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hlogx2 : x ^ 2 * 𝒩        (x ^ 2) / 2 = x ^ 2 * 𝒩        x := by
      rw [𝔢           ]; push_cast; ring
    rw [hlogx2]
    let g : ℝ → ℝ := fun z =>
      (1 - z) ^ 2 - z ^ 2 * 𝒩        z + ((1 + z ^ 2) / 2) * 𝒩        ((1 + z ^ 2) / 2)
    let g' : ℝ → ℝ := fun z =>
      2 * (z - 1) - 2 * z * 𝒩        z + z * 𝒩        ((1 + z ^ 2) / 2)
    let g'' : ℝ → ℝ := fun z =>
      𝒩        ((1 + z ^ 2) / 2) - 2 * 𝒩        z + 2 * z ^ 2 / (1 + z ^ 2)
    have hg1 : g 1 = 0 := by simp [g]
    have hg'1 : g' 1 = 0 := by simp [g']
    have hd1 : ∀ z > 0, HasDerivAt g (g' z) z := by
      intro z hz
      have h1 : HasDerivAt (fun w => (1 - w) ^ 2) (2 * (z - 1)) z := by
        exact (((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)).fun_pow 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun w => w ^ 2 * 𝒩        w) (2 * z * 𝒩        z + z) z := by
        have h2a := ((hasDerivAt_id' z).fun_pow 2).fun_mul (𝓌                   (ne_of_gt hz))
        exact h2a.congr_deriv (by field_simp [ne_of_gt hz]; ring)
      have h3a : HasDerivAt (fun w => (1 + w ^ 2) / 2) z z := by
        have := ((hasDerivAt_const z (1 : ℝ)).fun_add ((hasDerivAt_id' z).fun_pow 2)).div_const 2
        exact this.congr_deriv (by ring)
      have hpos3 : 0 < (1 + z ^ 2) / 2 := by positivity
      have h3b : HasDerivAt (fun w => 𝒩        ((1 + w ^ 2) / 2)) (z / ((1 + z ^ 2) / 2)) z := by
        have := (𝓌                   (ne_of_gt hpos3)).comp z h3a
        exact this.congr_deriv (by ring)
      have h3 : HasDerivAt (fun w => ((1 + w ^ 2) / 2) * 𝒩        ((1 + w ^ 2) / 2))
          (z * 𝒩        ((1 + z ^ 2) / 2) + z) z := by
        have := h3a.fun_mul h3b
        exact this.congr_deriv (by field_simp [ne_of_gt hpos3])
      exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp only [g']; ring)
    have hd2 : ∀ z > 0, HasDerivAt g' (g'' z) z := by
      intro z hz
      have h1 : HasDerivAt (fun w => 2 * (w - 1)) 2 z := by
        exact (((hasDerivAt_id' z).fun_sub (hasDerivAt_const z (1 : ℝ))).const_mul 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun w => 2 * w * 𝒩        w) (2 * 𝒩        z + 2) z := by
        have := ((hasDerivAt_id' z).const_mul 2).fun_mul (𝓌                   (ne_of_gt hz))
        exact this.congr_deriv (by field_simp [ne_of_gt hz])
      have h3a : HasDerivAt (fun w => (1 + w ^ 2) / 2) z z := by
        have := ((hasDerivAt_const z (1 : ℝ)).fun_add ((hasDerivAt_id' z).fun_pow 2)).div_const 2
        exact this.congr_deriv (by ring)
      have hpos3 : 0 < (1 + z ^ 2) / 2 := by positivity
      have h3b : HasDerivAt (fun w => 𝒩        ((1 + w ^ 2) / 2)) (z / ((1 + z ^ 2) / 2)) z := by
        have := (𝓌                   (ne_of_gt hpos3)).comp z h3a
        exact this.congr_deriv (by ring)
      have h3 : HasDerivAt (fun w => w * 𝒩        ((1 + w ^ 2) / 2))
          (𝒩        ((1 + z ^ 2) / 2) + 2 * z ^ 2 / (1 + z ^ 2)) z := by
        have := (hasDerivAt_id' z).fun_mul h3b
        exact this.congr_deriv (by field_simp [ne_of_gt hpos3])
      exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp only [g'']; ring)
    have hg''_nn : ∀ z > 0, 0 ≤ g'' z := by
      intro z hz
      have hpos : 0 < 1 + z ^ 2 := by positivity
      have hspos : 0 < 2 * z ^ 2 / (1 + z ^ 2) := by positivity
      have hlogeq : 𝒩        ((1 + z ^ 2) / 2) - 2 * 𝒩        z =
          -𝒩        (2 * z ^ 2 / (1 + z ^ 2)) := by
        rw [𝓓            (ne_of_gt hpos) (by norm_num),
            𝓓            (by positivity) (ne_of_gt hpos),
            𝓴            (by norm_num) (by positivity),
            𝔢           ]
        push_cast; ring
      have hlogle := 𝓈                          hspos
      dsimp only [g'']
      linarith
    have hmono' : MonotoneOn g' (Set.Icc x 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x 1)
      · intro z hz; exact (hd2 z (lt_of_lt_of_le hxpos hz.1)).continuousAt.continuousWithinAt
      · intro z hz; rw [interior_Icc] at hz; exact (hd2 z (lt_trans hxpos hz.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hd2 z (lt_trans hxpos hz.1)).deriv]
        exact hg''_nn z (lt_trans hxpos hz.1)
    have hanti : AntitoneOn g (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      · intro z hz; exact (hd1 z (lt_of_lt_of_le hxpos hz.1)).continuousAt.continuousWithinAt
      · intro z hz; rw [interior_Icc] at hz; exact (hd1 z (lt_trans hxpos hz.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hd1 z (lt_trans hxpos hz.1)).deriv, ← hg'1]
        exact hmono' ⟨le_of_lt hz.1, le_of_lt hz.2⟩ ⟨hx1, le_refl 1⟩ (le_of_lt hz.2)
    have hgx : 0 ≤ g x := by
      rw [← hg1]
      exact hanti ⟨le_refl x, hx1⟩ ⟨hx1, le_refl 1⟩ hx1
    dsimp only [g] at hgx
    linarith
  have hscaled := h1d t ht0 ht1
  have hu2 : 0 < u ^ 2 := by positivity
  have hv_eq : v = u * t := by rw [ht_def, mul_div_cancel₀ _ (ne_of_gt hu)]
  rw [hv_eq]
  have hmul : (u * t) ^ 2 = u ^ 2 * t ^ 2 := by ring
  have hsum : ((u ^ 2 + (u * t) ^ 2) / 2) = u ^ 2 * ((1 + t ^ 2) / 2) := by ring
  have hlogsum : 𝒩        ((u ^ 2 + (u * t) ^ 2) / 2) =
      𝒩        (u ^ 2) + 𝒩        ((1 + t ^ 2) / 2) := by
    rw [hsum, 𝓴            (ne_of_gt hu2) (by positivity)]
  have hlogt : (u * t) ^ 2 * 𝒩        ((u * t) ^ 2) =
      u ^ 2 * (t ^ 2 * 𝒩        (u ^ 2) + t ^ 2 * 𝒩        (t ^ 2)) := by
    by_cases ht : t = 0
    · rw [ht]; simp
    · rw [hmul, 𝓴            (ne_of_gt hu2) (by positivity)]; ring
  have hmain_eq :
      ((u ^ 2 * 𝒩        (u ^ 2) + (u * t) ^ 2 * 𝒩        ((u * t) ^ 2)) / 2 -
        ((u ^ 2 + (u * t) ^ 2) / 2) * 𝒩        ((u ^ 2 + (u * t) ^ 2) / 2)) =
      u ^ 2 * (t ^ 2 * 𝒩        (t ^ 2) / 2 - ((1 + t ^ 2) / 2) * 𝒩        ((1 + t ^ 2) / 2)) := by
    rw [hlogt, hlogsum, hsum]; ring
  rw [hmain_eq]
  have hrhs : (u - u * t) ^ 2 = u ^ 2 * (1 - t) ^ 2 := by ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hscaled (le_of_lt hu2)

/-- Entropy of a nonnegative function on the Boolean hypercube. -/
noncomputable def ent {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  E (fun x => h x * 𝒩        (h x)) - E h * 𝒩        (E h)

lemma E_succ {n : ℕ} (g : Cube (n + 1) → ℝ) :
    E g = (1 / 2 : ℝ) * (E (fun y : Cube n => g (Fin.cons true y)) +
                         E (fun y : Cube n => g (Fin.cons false y))) := by
  unfold E
  have hcard : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  rw [hcard]
  have hsum : ∑ x : Cube (n + 1), g x =
      (∑ y : Cube n, g (Fin.cons true y)) + (∑ y : Cube n, g (Fin.cons false y)) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    rw [𝔐                    , 𝔃               ]
    rfl
  rw [hsum]; ring

lemma sq_sub_sqrt_E_le {n : ℕ} (a b : Cube n → ℝ) (_ha : ∀ x, 0 ≤ a x) (_hb : ∀ x, 0 ≤ b x) :
    (𝒜         (E (fun x => a x ^ 2)) - 𝒜         (E (fun x => b x ^ 2))) ^ 2 ≤
      E (fun x => (a x - b x) ^ 2) := by
  have ha2 : 0 ≤ E (fun x => a x ^ 2) := E_nonneg fun x => sq_nonneg _
  have hb2 : 0 ≤ E (fun x => b x ^ 2) := E_nonneg fun x => sq_nonneg _
  have hcs : E (fun x => a x * b x) ≤
      𝒜         (E (fun x => a x ^ 2)) * 𝒜         (E (fun x => b x ^ 2)) := by
    have hsq : E (fun x => a x * b x) ^ 2 ≤ E (fun x => a x ^ 2) * E (fun x => b x ^ 2) := by
      unfold E
      have hfin := 𝓑                              (𝒳           : Finset (Cube n)) a b
      nlinarith [sq_nonneg ((2 : ℝ) ^ (-(n : ℤ)))]
    rw [← 𝓲             ha2]
    exact 𝓫                     hsq
  have hexp1 : (𝒜         (E (fun x => a x ^ 2)) - 𝒜         (E (fun x => b x ^ 2))) ^ 2 =
      E (fun x => a x ^ 2) + E (fun x => b x ^ 2) -
        2 * (𝒜         (E (fun x => a x ^ 2)) * 𝒜         (E (fun x => b x ^ 2))) := by
    rw [sub_sq, 𝒹            ha2, 𝒹            hb2]; ring
  have hexp2 : E (fun x => (a x - b x) ^ 2) =
      E (fun x => a x ^ 2) + E (fun x => b x ^ 2) - 2 * E (fun x => a x * b x) := by
    have : (fun x => (a x - b x) ^ 2) = fun x => (a x ^ 2 + b x ^ 2) - 2 * (a x * b x) := by
      ext x; ring
    rw [this, E_sub, E_add, E_mul_const]
  linarith

/-- Boolean Log-Sobolev Inequality: Ent(h) <= 4 * Dirichlet(sqrt h, sqrt h). -/
lemma boolean_lsi : ∀ (n : ℕ) (h : Cube n → ℝ), (∀ x, 0 ≤ h x) →
    ent h ≤ 4 * dirichlet (fun x => 𝒜         (h x)) (fun x => 𝒜         (h x)) := by
  intro n
  induction n with
  | zero =>
    intro h _
    unfold ent dirichlet E
    simp
  | succ n ih =>
    intro h hh
    let hT : Cube n → ℝ := fun y => h (Fin.cons true y)
    let hF : Cube n → ℝ := fun y => h (Fin.cons false y)
    have hhT : ∀ y, 0 ≤ hT y := fun y => hh _
    have hhF : ∀ y, 0 ≤ hF y := fun y => hh _
    have hET : 0 ≤ E hT := E_nonneg hhT
    have hEF : 0 ≤ E hF := E_nonneg hhF
    have hent_split : ent h = (1 / 2 : ℝ) * (ent hT + ent hF) +
        ((E hT * 𝒩        (E hT) + E hF * 𝒩        (E hF)) / 2 -
          ((E hT + E hF) / 2) * 𝒩        ((E hT + E hF) / 2)) := by
      unfold ent
      rw [E_succ (fun x => h x * 𝒩        (h x)), E_succ h]
      dsimp only [hT, hF]
      ring
    have hgross := gross_two_point (𝒜         (E hT)) (𝒜         (E hF))
      (𝓊                _) (𝓊                _)
    rw [𝒹            hET, 𝒹            hEF] at hgross
    have hcs := sq_sub_sqrt_E_le (fun y => 𝒜         (hT y)) (fun y => 𝒜         (hF y))
      (fun _ => 𝓊                _) (fun _ => 𝓊                _)
    have hsqT : (fun y => 𝒜         (hT y) ^ 2) = hT := funext fun y => 𝒹            (hhT y)
    have hsqF : (fun y => 𝒜         (hF y) ^ 2) = hF := funext fun y => 𝒹            (hhF y)
    rw [hsqT, hsqF] at hcs
    have hdir_split :
        4 * dirichlet (fun x => 𝒜         (h x)) (fun x => 𝒜         (h x)) =
        (1 / 2 : ℝ) * (4 * dirichlet (fun y => 𝒜         (hT y)) (fun y => 𝒜         (hT y)) +
                       4 * dirichlet (fun y => 𝒜         (hF y)) (fun y => 𝒜         (hF y))) +
        E (fun y => (𝒜         (hT y) - 𝒜         (hF y)) ^ 2) := by
      unfold dirichlet
      rw [E_succ]
      have hcoord : ∀ b : Bool, ∀ y : Cube n,
          ∑ i : Fin (n + 1), (𝒜         (h (flip i (Fin.cons b y))) - 𝒜         (h (Fin.cons b y))) *
                             (𝒜         (h (flip i (Fin.cons b y))) - 𝒜         (h (Fin.cons b y))) =
          (𝒜         (hT y) - 𝒜         (hF y)) ^ 2 +
          ∑ j : Fin n, (𝒜         (h (Fin.cons b (flip j y))) - 𝒜         (h (Fin.cons b y))) *
                       (𝒜         (h (Fin.cons b (flip j y))) - 𝒜         (h (Fin.cons b y))) := by
        intro b y
        rw [Fin.sum_univ_succ]
        congr 1
        · have hfl0 : flip 0 (Fin.cons b y) = Fin.cons (!b) y := by
            ext k; cases k using Fin.cases with
            | zero => simp [flip]
            | succ j => simp [flip]
          rw [hfl0]
          cases b <;> dsimp only [hT, hF] <;> simp only [𝕓            , 𝕔             ] <;> ring
        · apply 𝒦                rfl
          intro j _
          have hfls : flip j.succ (Fin.cons b y) = Fin.cons b (flip j y) := by
            ext k; cases k using Fin.cases with
            | zero => simp [flip, (Fin.succ_ne_zero j).symm]
            | succ m =>
              by_cases hm : m = j
              · subst hm; simp [flip]
              · simp [flip, hm]
          rw [hfls]
      simp_rw [hcoord true, hcoord false]
      rw [E_add, E_add]
      dsimp only [hT, hF]
      ring
    have ihT := ih hT hhT
    have ihF := ih hF hhF
    linarith

/-! ### Variational Entropy, Coarea, and Time-Smoothed Profile Bound -/

lemma ent_variational_ge {n : ℕ} {h : Cube n → ℝ} (hh : ∀ x, 0 ≤ h x)
    {phi : Cube n → ℝ} (hphi : E (fun x => 𝒞        (phi x)) ≤ 1) :
    E (fun x => h x * phi x) ≤ ent h := by
  by_cases h0 : E h = 0
  · have hzero : ∀ x, h x = 0 := by
      intro x
      by_contra hne
      have hpos : 0 < h x := lt_of_le_of_ne (hh x) (Ne.symm hne)
      have hsum : 0 < ∑ y : Cube n, h y :=
        𝔰               (fun y _ => hh y) ⟨x, 𝒽               x, hpos⟩
      have : 0 < E h := mul_pos (by positivity) hsum
      linarith
    simp [ent, hzero, E]
  have hEpos : 0 < E h := lt_of_le_of_ne (E_nonneg hh) (Ne.symm h0)
  have hpoint : ∀ x : Cube n,
      h x * phi x + (h x - E h * 𝒞        (phi x)) ≤
        h x * 𝒩        (h x) - h x * 𝒩        (E h) := by
    intro x
    by_cases hx : h x = 0
    · rw [hx]; simp; positivity
    have hxpos : 0 < h x := lt_of_le_of_ne (hh x) (Ne.symm hx)
    have hlog := 𝓈                          (div_pos (mul_pos hEpos (𝒰            (phi x))) hxpos)
    rw [𝓓            (ne_of_gt (mul_pos hEpos (𝒰            (phi x)))) (ne_of_gt hxpos),
        𝓴            (ne_of_gt hEpos) (ne_of_gt (𝒰            (phi x))),
        𝕏           ] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have hsimp : h x * (E h * 𝒞        (phi x) / h x - 1) = E h * 𝒞        (phi x) - h x := by
      field_simp [ne_of_gt hxpos]
    linarith
  have hE := E_mono hpoint
  have hlhs : E (fun x => h x * phi x + (h x - E h * 𝒞        (phi x))) =
      E (fun x => h x * phi x) + E h * (1 - E (fun x => 𝒞        (phi x))) := by
    rw [E_add, E_sub, E_mul_const]; ring
  have hrhs : E (fun x => h x * 𝒩        (h x) - h x * 𝒩        (E h)) = ent h := by
    unfold ent
    rw [E_sub]
    have : (fun x => h x * 𝒩        (E h)) = fun x => 𝒩        (E h) * h x := by ext x; ring
    rw [this, E_mul_const]; ring
  rw [hlhs, hrhs] at hE
  have hnn : 0 ≤ E h * (1 - E (fun x => 𝒞        (phi x))) :=
    mul_nonneg (le_of_lt hEpos) (by linarith)
  linarith

def tent (u : ℝ) : ℝ := max 0 (min 1 (min (u + 1) (2 - u)))

lemma tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

lemma tent_le_one (u : ℝ) : tent u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma tent_eq_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : tent u = 1 := by
  unfold tent
  have h1' : 1 ≤ min (u + 1) (2 - u) := le_min (by linarith) (by linarith)
  rw [min_eq_left h1', max_eq_right (by norm_num)]

lemma tent_eq_zero_of_le {u : ℝ} (hu : u ≤ -1) : tent u = 0 := by
  unfold tent
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith)))

lemma tent_eq_zero_of_ge {u : ℝ} (hu : 2 ≤ u) : tent u = 0 := by
  unfold tent
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))

lemma tent_lip (u v : ℝ) : |tent u - tent v| ≤ |u - v| := by
  unfold tent
  have h1 : |min (u + 1) (2 - u) - min (v + 1) (2 - v)| ≤ |u - v| := by
    rcases le_total (u + 1) (2 - u) with hu | hu <;>
    rcases le_total (v + 1) (2 - v) with hv | hv <;>
    simp only [min_eq_left, min_eq_right, hu, hv, abs_le] <;>
    constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have h2 : |min 1 (min (u + 1) (2 - u)) - min 1 (min (v + 1) (2 - v))| ≤
      |min (u + 1) (2 - u) - min (v + 1) (2 - v)| := by
    set a := min (u + 1) (2 - u)
    set b := min (v + 1) (2 - v)
    rcases le_total 1 a with ha | ha <;>
    rcases le_total 1 b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb, abs_le] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h3 : |max 0 (min 1 (min (u + 1) (2 - u))) - max 0 (min 1 (min (v + 1) (2 - v)))| ≤
      |min 1 (min (u + 1) (2 - u)) - min 1 (min (v + 1) (2 - v))| := by
    set a := min 1 (min (u + 1) (2 - u))
    set b := min 1 (min (v + 1) (2 - v))
    rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb, abs_le] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact le_trans h3 (le_trans h2 h1)

lemma sq_sub_exp_half_le {a b : ℝ} (hab : a ≤ b) :
    (𝒞        (b / 2) - 𝒞        (a / 2)) ^ 2 ≤ (1 / 4 : ℝ) * (b - a) * (𝒞        b - 𝒞        a) := by
  set x := (b - a) / 2 with hx_def
  have hx0 : 0 ≤ x := by linarith
  have h1d : ∀ z : ℝ, 0 ≤ z → 2 * (𝒞        z - 1) ≤ z * (𝒞        z + 1) := by
    intro z hz
    let g : ℝ → ℝ := fun w => w * (𝒞        w + 1) - 2 * (𝒞        w - 1)
    let g' : ℝ → ℝ := fun w => 1 + (w - 1) * 𝒞        w
    have hg0 : g 0 = 0 := by simp [g]
    have hg'0 : g' 0 = 0 := by simp [g']
    have hd1 : ∀ w, HasDerivAt g (g' w) w := by
      intro w
      have h1 := (hasDerivAt_id' w).fun_mul ((𝓃                   w).fun_add (hasDerivAt_const w (1 : ℝ)))
      have h2 := ((𝓃                   w).fun_sub (hasDerivAt_const w (1 : ℝ))).const_mul 2
      exact (h1.fun_sub h2).congr_deriv (by dsimp only [g']; ring)
    have hd2 : ∀ w, HasDerivAt g' (w * 𝒞        w) w := by
      intro w
      have h1 := ((hasDerivAt_id' w).fun_sub (hasDerivAt_const w (1 : ℝ))).fun_mul (𝓃                   w)
      exact ((hasDerivAt_const w (1 : ℝ)).fun_add h1).congr_deriv (by ring)
    have hmono' : MonotoneOn g' (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro w _; exact (hd2 w).continuousAt.continuousWithinAt
      · intro w _; exact (hd2 w).differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Ici] at hw
        rw [(hd2 w).deriv]
        exact mul_nonneg (le_of_lt hw) (le_of_lt (𝒰            w))
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro w _; exact (hd1 w).continuousAt.continuousWithinAt
      · intro w _; exact (hd1 w).differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Ici] at hw
        rw [(hd1 w).deriv, ← hg'0]
        exact hmono' (by simp : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.mpr (le_of_lt hw)) (le_of_lt hw)
    have := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hz hz
    rw [hg0] at this; dsimp only [g] at this; linarith
  have hexp_b2 : 𝒞        (b / 2) = 𝒞        (a / 2) * 𝒞        x := by
    rw [← 𝓂           ]; congr 1; linarith
  have hexp_b : 𝒞        b = 𝒞        a * (𝒞        x * 𝒞        x) := by
    rw [← 𝓂           , ← 𝓂           ]; congr 1; linarith
  have hexp_a : 𝒞        a = 𝒞        (a / 2) * 𝒞        (a / 2) := by
    rw [← 𝓂           ]; congr 1; ring
  have hdiff_nn : 0 ≤ 𝒞        x - 1 := by
    have := 𝔈               hx0; linarith
  have hineq := h1d x hx0
  have hmul := mul_le_mul_of_nonneg_left hineq hdiff_nn
  have ha_pos : 0 ≤ 𝒞        a := le_of_lt (𝒰            a)
  have hmul2 := mul_le_mul_of_nonneg_left hmul ha_pos
  have hba : b - a = 2 * x := by linarith
  rw [hexp_b2, hexp_b, hba]
  nlinarith [hexp_a]

lemma coarea_pointwise (ell a b : ℝ) (hab : a ≤ b) :
    (𝒞        (b / 2) * tent (b - ell) - 𝒞        (a / 2) * tent (a - ell)) ^ 2 ≤
      (9 / 4 : ℝ) * max 0 (min b (ell + 2) - max a (ell - 1)) * (𝒞        b - 𝒞        a) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let psi : ℝ → ℝ := fun u => 𝒞        (u / 2) * tent (u - ell)
  change (psi b - psi a) ^ 2 ≤ _
  set a' := max a (ell - 1)
  set b' := min b (ell + 2)
  rcases le_or_gt b' a' with hle | hlt
  · have hzero : psi b = psi a := by
      have hor : b ≤ ell - 1 ∨ ell + 2 ≤ a := by
        dsimp only [a', b'] at hle
        rcases le_total a (ell - 1) with ha | ha <;>
        rcases le_total b (ell + 2) with hb | hb
        · left; rw [max_eq_right ha, min_eq_left hb] at hle; linarith
        · rw [max_eq_right ha, min_eq_right hb] at hle; linarith
        · rw [max_eq_left ha, min_eq_left hb] at hle; linarith
        · right; rw [max_eq_left ha, min_eq_right hb] at hle; linarith
      rcases hor with hb | ha
      · have ha' : a ≤ ell - 1 := le_trans hab hb
        simp [psi, tent_eq_zero_of_le (show b - ell ≤ -1 by linarith),
              tent_eq_zero_of_le (show a - ell ≤ -1 by linarith)]
      · have hb' : ell + 2 ≤ b := le_trans ha hab
        simp [psi, tent_eq_zero_of_ge (show 2 ≤ b - ell by linarith),
              tent_eq_zero_of_ge (show 2 ≤ a - ell by linarith)]
    rw [hzero, sub_self, zero_pow (by norm_num)]
    have h1 : 0 ≤ max 0 (b' - a') := le_max_left _ _
    have h2 : 0 ≤ 𝒞        b - 𝒞        a := by
      have := 𝓉.mpr               hab; linarith
    positivity
  · have ha_le : a ≤ a' := le_max_left _ _
    have hb_le : b' ≤ b := min_le_left _ _
    have hpsi_a : psi a = psi a' := by
      by_cases h : a ≤ ell - 1
      · have ha' : a' = ell - 1 := max_eq_right h
        rw [ha']
        dsimp only [psi]
        rw [tent_eq_zero_of_le (by linarith : a - ell ≤ -1),
            tent_eq_zero_of_le (by linarith : ell - 1 - ell ≤ -1)]
        ring
      · push Not at h
        rw [show a' = a from max_eq_left (le_of_lt h)]
    have hpsi_b : psi b = psi b' := by
      by_cases h : ell + 2 ≤ b
      · have hb' : b' = ell + 2 := min_eq_right h
        rw [hb']
        dsimp only [psi]
        rw [tent_eq_zero_of_ge (by linarith : 2 ≤ b - ell),
            tent_eq_zero_of_ge (by linarith : 2 ≤ ell + 2 - ell)]
        ring
      · push Not at h
        rw [show b' = b from min_eq_left (le_of_lt h)]
    rw [hpsi_a, hpsi_b]
    have hlip : |psi b' - psi a'| ≤ 3 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) := by
      have hdecomp : psi b' - psi a' =
          (𝒞        (b' / 2) - 𝒞        (a' / 2)) * tent (b' - ell) +
          𝒞        (a' / 2) * (tent (b' - ell) - tent (a' - ell)) := by
        dsimp only [psi]; ring
      rw [hdecomp]
      have hd1 : 0 ≤ 𝒞        (b' / 2) - 𝒞        (a' / 2) := by
        have := 𝓉.mpr               (show a' / 2 ≤ b' / 2 by linarith); linarith
      have ht1 : |𝒞        (b' / 2) - 𝒞        (a' / 2)| * |tent (b' - ell)| ≤
          1 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) := by
        rw [abs_of_nonneg hd1, abs_of_nonneg (tent_nonneg _)]
        have := tent_le_one (b' - ell)
        nlinarith
      have htent := tent_lip (b' - ell) (a' - ell)
      rw [show (b' - ell) - (a' - ell) = b' - a' by ring,
          show |b' - a'| = b' - a' from abs_of_pos (sub_pos.mpr hlt)] at htent
      have hexp_diff : b' - a' ≤ 2 * (𝒞        ((b' - a') / 2) - 1) := by
        have := 𝓢                   ((b' - a') / 2)
        linarith
      have hexp_mul : 𝒞        (a' / 2) * (b' - a') ≤ 2 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hexp_diff (le_of_lt (𝒰            (a' / 2)))
        have h2 : 𝒞        (a' / 2) * 𝒞        ((b' - a') / 2) = 𝒞        (b' / 2) := by
          rw [← 𝓂           ]; congr 1; ring
        linarith
      have ht2 : |𝒞        (a' / 2) * (tent (b' - ell) - tent (a' - ell))| ≤
          2 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) := by
        rw [abs_mul, abs_of_pos (𝒰            (a' / 2))]
        exact le_trans (mul_le_mul_of_nonneg_left htent (le_of_lt (𝒰            (a' / 2)))) hexp_mul
      calc |((𝒞        (b' / 2) - 𝒞        (a' / 2)) * tent (b' - ell)) +
            𝒞        (a' / 2) * (tent (b' - ell) - tent (a' - ell))|
          ≤ |(𝒞        (b' / 2) - 𝒞        (a' / 2)) * tent (b' - ell)| +
            |𝒞        (a' / 2) * (tent (b' - ell) - tent (a' - ell))| := abs_add_le _ _
        _ = |𝒞        (b' / 2) - 𝒞        (a' / 2)| * |tent (b' - ell)| +
            |𝒞        (a' / 2) * (tent (b' - ell) - tent (a' - ell))| := by rw [abs_mul]
        _ ≤ 3 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) := by linarith
    have hsq : (psi b' - psi a') ^ 2 ≤ 9 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) ^ 2 := by
      have hnn : 0 ≤ 3 * (𝒞        (b' / 2) - 𝒞        (a' / 2)) :=
        le_trans (abs_nonneg _) hlip
      have hsq1 : (psi b' - psi a') ^ 2 ≤ (3 * (𝒞        (b' / 2) - 𝒞        (a' / 2))) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact hlip)
      linarith
    have hhalf := sq_sub_exp_half_le (le_of_lt hlt)
    have hmax : max 0 (b' - a') = b' - a' := max_eq_right (by linarith)
    rw [hmax]
    have hexp_mono : 𝒞        b' - 𝒞        a' ≤ 𝒞        b - 𝒞        a := by
      have h1 := 𝓉.mpr               hb_le
      have h2 := 𝓉.mpr               ha_le
      linarith
    have hba'_pos : 0 ≤ b' - a' := by linarith
    nlinarith

/-- Uniform u-grid counting lemma on [ell - 1, ell + 2]. -/
lemma u_grid_count (ell a b : ℝ) (_hab : a ≤ b) {K : ℕ} (hK : 0 < K) :
    max 0 (min b (ell + 2) - max a (ell - 1)) ≤
      (3 / (K : ℝ)) * (∑ j ∈ 𝒢            K,
        if a < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
           ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b then (1 : ℝ) else 0) +
      3 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := 𝓆.mpr            hK
  set a' := max a (ell - 1)
  set b' := min b (ell + 2)
  rcases le_or_gt b' a' with hle | hlt
  · rw [max_eq_left (by linarith)]
    have hsum_nn : 0 ≤ ∑ j ∈ 𝒢            K,
        if a < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
           ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b then (1 : ℝ) else 0 :=
      𝒯                 fun j _ => by split_ifs <;> norm_num
    positivity
  · rw [max_eq_right (by linarith)]
    set L := (a' - (ell - 1)) * (K : ℝ) / 3 - 1 / 2
    set R := (b' - (ell - 1)) * (K : ℝ) / 3 - 1 / 2
    have hL_ge : -(1 / 2 : ℝ) ≤ L := by
      have h1 : 0 ≤ a' - (ell - 1) := by dsimp only [a']; linarith [le_max_right a (ell - 1)]
      dsimp only [L]; nlinarith [div_nonneg (mul_nonneg h1 (le_of_lt hKpos)) (by norm_num : (0 : ℝ) ≤ 3)]
    have hR_le : R ≤ (K : ℝ) - 1 / 2 := by
      have h1 : b' - (ell - 1) ≤ 3 := by dsimp only [b']; linarith [min_le_right b (ell + 2)]
      dsimp only [R]; nlinarith
    by_cases hsmall : R - L ≤ 1
    · have hba : b' - a' ≤ 3 / (K : ℝ) := by
        dsimp only [L, R] at hsmall
        rw [le_div_iff₀ hKpos]; linarith
      have hsum_nn : 0 ≤ ∑ j ∈ 𝒢            K,
          if a < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
             ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b then (1 : ℝ) else 0 :=
        𝒯                 fun j _ => by split_ifs <;> norm_num
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hKpos)]
    · push Not at hsmall
      set j_lo : ℕ := ⌊L + 1⌋₊
      set j_hi : ℕ := ⌊R⌋₊
      have hj_lo_gt : L < (j_lo : ℝ) := by have := 𝓮                    (L + 1); linarith
      have hj_lo_le : (j_lo : ℝ) ≤ L + 1 := 𝔅            (by linarith)
      have hj_hi_le : (j_hi : ℝ) ≤ R := 𝔅            (by linarith)
      have hj_hi_gt : R - 1 < (j_hi : ℝ) := by have := 𝓮                    R; linarith
      have hj_hi_ltK : j_hi < K := by
        have : (j_hi : ℝ) < (K : ℝ) := by linarith
        exact_mod_cast this
      have hsub : 𝒵          j_lo j_hi ⊆ 𝒢            K := by
        intro j hj; rw [𝓐             ] at hj; rw [𝒲               ]; omega
      have hmem : ∀ j ∈ 𝒵          j_lo j_hi,
          a < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
          ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b := by
        intro j hj; rw [𝓐             ] at hj
        have hj1 : L < (j : ℝ) := lt_of_lt_of_le hj_lo_gt (𝔙.mpr           hj.1)
        have hj2 : (j : ℝ) ≤ R := le_trans (𝔙.mpr           hj.2) hj_hi_le
        have ha'1 : a ≤ a' := le_max_left _ _
        have hb'1 : b' ≤ b := min_le_left _ _
        constructor
        · dsimp only [L] at hj1
          have : a' - (ell - 1) < 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) := (lt_div_iff₀ hKpos).mpr (by linarith)
          linarith
        · dsimp only [R] at hj2
          have : 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b' - (ell - 1) := (div_le_iff₀ hKpos).mpr (by linarith)
          linarith
      have hcard : ((j_hi + 1 - j_lo : ℕ) : ℝ) ≤
          ∑ j ∈ 𝒢            K,
            if a < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
               ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b then (1 : ℝ) else 0 := by
        rw [← Nat.card_Icc j_lo j_hi]
        calc ((𝒵          j_lo j_hi).card : ℝ)
            = ∑ _j ∈ 𝒵          j_lo j_hi, (1 : ℝ) := by simp
          _ = ∑ j ∈ 𝒵          j_lo j_hi,
                if a < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
                   ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ b then (1 : ℝ) else 0 := by
              apply 𝒦                rfl; intro j hj; rw [if_pos (hmem j hj)]
          _ ≤ _ := 𝓼                                     hsub fun j _ _ => by split_ifs <;> norm_num
      have hj_le : j_lo ≤ j_hi := by
        have : (j_lo : ℝ) < (j_hi : ℝ) + 1 := by linarith
        have : j_lo < j_hi + 1 := by exact_mod_cast this
        omega
      have hcast : ((j_hi + 1 - j_lo : ℕ) : ℝ) = (j_hi : ℝ) + 1 - (j_lo : ℝ) := by
        rw [𝓷            (by omega), 𝔦           , 𝓸           ]
      have hRL : R - L - 1 ≤ ((j_hi + 1 - j_lo : ℕ) : ℝ) := by rw [hcast]; linarith
      have hba_eq : b' - a' = (3 / (K : ℝ)) * (R - L) := by
        dsimp only [L, R]; field_simp [ne_of_gt hKpos]; ring
      rw [hba_eq]
      have h3K : 0 ≤ 3 / (K : ℝ) := by positivity
      nlinarith

/-- Size-biased logarithmic profile A_t((a, b]). -/
noncomputable def prof {n : ℕ} (f : Cube n → ℝ) (t a b : ℝ) : ℝ :=
  E (fun x => if a < 𝒩        (P t f x) ∧ 𝒩        (P t f x) ≤ b then P t f x else 0)

lemma prof_fixed_t_grid {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {t ell : ℝ} (ht : 0 < t) (hell : 2 ≤ ell) {K : ℕ} (hK : 0 < K) :
    prof f t ell (ell + 1) ≤
      (54 / (ell * (K : ℝ))) *
        ∑ j ∈ 𝒢            K,
          dirichlet (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then 1 else 0)
                    (P t f) +
      (54 * (n : ℝ) * (2 : ℝ) ^ n) / (ell * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := 𝓆.mpr            hK
  have hell0 : 0 < ell := by linarith
  have hPt_pos : ∀ x, 0 < P t f x := fun x => P_pos ht hf x
  let h_fn : Cube n → ℝ := fun x => P t f x * tent (𝒩        (P t f x) - ell) ^ 2
  have hh_nn : ∀ x, 0 ≤ h_fn x := fun x => mul_nonneg (le_of_lt (hPt_pos x)) (sq_nonneg _)
  have hEh_le1 : E h_fn ≤ 1 := by
    calc E h_fn ≤ E (P t f) := E_mono fun x => by
          dsimp only [h_fn]
          have h1 := tent_nonneg (𝒩        (P t f x) - ell)
          have h2 := tent_le_one (𝒩        (P t f x) - ell)
          have hsq : tent (𝒩        (P t f x) - ell) ^ 2 ≤ 1 := by nlinarith
          nlinarith [hPt_pos x]
      _ = 1 := by rw [E_P, hf1]
  -- Step A: (ell / 2) * prof <= ent h_fn <= 4 * dirichlet (sqrt h_fn)
  let isE : Cube n → Prop := fun x => ell < 𝒩        (P t f x) ∧ 𝒩        (P t f x) ≤ ell + 1
  classical
  let muE : ℝ := E (fun x => if isE x then (1 : ℝ) else 0)
  have hmuE_nn : 0 ≤ muE := E_nonneg fun x => by split_ifs <;> norm_num
  have hmuE_le : muE ≤ 𝒞        (-ell) * prof f t ell (ell + 1) := by
    unfold muE prof
    rw [← E_mul_const]
    apply E_mono; intro x
    split_ifs with hx
    · have h1 : 𝒞        ell < P t f x := (𝔒                      (hPt_pos x)).mp hx.1
      have h2 : 𝒞        (-ell) * 𝒞        ell = 1 := by rw [← 𝓂           ]; simp
      nlinarith [𝒰            (-ell)]
    · simp
  have hden_pos : 0 < 1 + (𝒞        ell - 1) * muE := by
    have := 𝔈               (by linarith : (0 : ℝ) ≤ ell); nlinarith
  let phi : Cube n → ℝ := fun x =>
    (if isE x then ell else 0) - 𝒩        (1 + (𝒞        ell - 1) * muE)
  have hEexp_phi : E (fun x => 𝒞        (phi x)) = 1 := by
    have hpoint : ∀ x, 𝒞        (phi x) =
        (1 + (𝒞        ell - 1) * muE)⁻¹ * (1 + (𝒞        ell - 1) * (if isE x then (1 : ℝ) else 0)) := by
      intro x; dsimp only [phi]
      rw [𝔤           , 𝓔            hden_pos, div_eq_inv_mul]
      split_ifs <;> simp
    simp_rw [hpoint, E_mul_const, E_add, E_const, E_mul_const]
    exact inv_mul_cancel₀ (ne_of_gt hden_pos)
  have hvar := ent_variational_ge hh_nn (le_of_eq hEexp_phi)
  have hprof_dir : prof f t ell (ell + 1) ≤
      (8 / ell) * dirichlet (fun x => 𝒜         (h_fn x)) (fun x => 𝒜         (h_fn x)) := by
    have h1 : E (fun x => h_fn x * phi x) =
        ell * prof f t ell (ell + 1) - 𝒩        (1 + (𝒞        ell - 1) * muE) * E h_fn := by
      have hp : (fun x => h_fn x * phi x) =
          fun x => ell * (if isE x then h_fn x else 0) -
            𝒩        (1 + (𝒞        ell - 1) * muE) * h_fn x := by
        ext x; dsimp only [phi]; split_ifs <;> ring
      rw [hp, E_sub, E_mul_const, E_mul_const]
      congr 2; unfold prof; congr 1; ext x; split_ifs with hx
      · dsimp only [h_fn]; rw [tent_eq_one (by linarith [hx.1]) (by linarith [hx.2])]; ring
      · rfl
    have hlog_nn : 0 ≤ 𝒩        (1 + (𝒞        ell - 1) * muE) :=
      𝔞               (by have := 𝔈               (by linarith : (0 : ℝ) ≤ ell); nlinarith)
    have hlog_le : 𝒩        (1 + (𝒞        ell - 1) * muE) ≤ prof f t ell (ell + 1) := by
      have hstep1 := 𝓈                          hden_pos
      have hstep2 : (𝒞        ell - 1) * muE ≤ 𝒞        ell * (𝒞        (-ell) * prof f t ell (ell + 1)) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) hmuE_nn)
                 (mul_le_mul_of_nonneg_left hmuE_le (le_of_lt (𝒰            ell)))
      have hcancel : 𝒞        ell * (𝒞        (-ell) * prof f t ell (ell + 1)) = prof f t ell (ell + 1) := by
        rw [← mul_assoc, ← 𝓂           ]; simp
      linarith
    have hprof_nn : 0 ≤ prof f t ell (ell + 1) := E_nonneg fun x => by split_ifs <;> linarith [hPt_pos x]
    have hEhphi : (ell / 2) * prof f t ell (ell + 1) ≤ E (fun x => h_fn x * phi x) := by rw [h1]; nlinarith
    have hlsi := boolean_lsi n h_fn hh_nn
    rw [div_mul_eq_mul_div, le_div_iff₀ hell0]; linarith
  -- Step B: edgewise coarea + u_grid_count
  have hsqrt_eq : ∀ x, 𝒜         (h_fn x) =
      𝒞        (𝒩        (P t f x) / 2) * tent (𝒩        (P t f x) - ell) := by
    intro x; dsimp only [h_fn]
    rw [𝓲             (le_of_lt (hPt_pos x)), 𝓍            (tent_nonneg _)]
    congr 1
    have hsq : 𝒞        (𝒩        (P t f x) / 2) ^ 2 = P t f x := by
      rw [sq, ← 𝓂           , add_halves, 𝓔            (hPt_pos x)]
    conv_lhs => rw [← hsq]
    exact 𝓍            (le_of_lt (𝒰            _))
  have hedge_sym : ∀ u v : ℝ, 0 < u → 0 < v → u ≤ v →
      (𝒞        (𝒩        v / 2) * tent (𝒩        v - ell) -
       𝒞        (𝒩        u / 2) * tent (𝒩        u - ell)) ^ 2 ≤
      (27 / (4 * (K : ℝ))) *
        (∑ j ∈ 𝒢            K,
          ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ v then (1 : ℝ) else 0) -
           (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ u then (1 : ℝ) else 0)) *
          (v - u)) +
      (27 / (4 * (K : ℝ))) * (v - u) := by
    intro u v hu hv huv
    have hlog : 𝒩        u ≤ 𝒩        v := 𝓣               hu huv
    have hco := coarea_pointwise ell (𝒩        u) (𝒩        v) hlog
    rw [𝓔            hv, 𝓔            hu] at hco
    have hg := u_grid_count ell (𝒩        u) (𝒩        v) hlog hK
    have hvu : 0 ≤ v - u := by linarith
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 9 / 4)) hvu
    have hmatch : ∀ j : ℕ,
        (if 𝒩        u < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
            ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ 𝒩        v then (1 : ℝ) else 0) =
        (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ v then (1 : ℝ) else 0) -
        (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ u then (1 : ℝ) else 0) := by
      intro j
      set c := ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)
      have h1' : 𝒩        u < c ↔ ¬ (𝒞        c ≤ u) := by rw [not_le, 𝕌                      hu]
      have h2' : c ≤ 𝒩        v ↔ 𝒞        c ≤ v := 𝓵                      hv
      by_cases hcv : 𝒞        c ≤ v <;> by_cases hcu : 𝒞        c ≤ u
      · have : ¬ (𝒩        u < c ∧ c ≤ 𝒩        v) := fun h => (h1'.mp h.1) hcu
        simp [hcv, hcu, this]
      · have : 𝒩        u < c ∧ c ≤ 𝒩        v := ⟨h1'.mpr hcu, h2'.mpr hcv⟩
        simp [hcv, hcu, this]
      · exfalso; exact hcv (le_trans hcu huv)
      · have : ¬ (𝒩        u < c ∧ c ≤ 𝒩        v) := fun h => hcv (h2'.mp h.2)
        simp [hcv, hcu, this]
    have hrew : (9 / 4 : ℝ) * ((3 / (K : ℝ)) *
        (∑ j ∈ 𝒢            K,
          if 𝒩        u < ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ∧
             ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ 𝒩        v then (1 : ℝ) else 0) +
        3 / (K : ℝ)) * (v - u) =
        (27 / (4 * (K : ℝ))) *
          (∑ j ∈ 𝒢            K,
            ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ v then (1 : ℝ) else 0) -
             (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ u then (1 : ℝ) else 0)) *
            (v - u)) +
        (27 / (4 * (K : ℝ))) * (v - u) := by
      have hc1 : (9 / 4 : ℝ) * (3 / (K : ℝ)) = 27 / (4 * (K : ℝ)) := by ring
      rw [mul_add, add_mul, ← mul_assoc (9 / 4 : ℝ), hc1, mul_assoc (27 / (4 * (K : ℝ))),
          𝓀             ]
      congr 1
      congr 1; apply 𝒦                rfl; intro j _; rw [hmatch j]
    exact le_trans hco (hrew ▸ h1)
  have hedge : ∀ (x : Cube n) (i : Fin n),
      (𝒜         (h_fn (flip i x)) - 𝒜         (h_fn x)) ^ 2 ≤
        (27 / (4 * (K : ℝ))) *
          (∑ j ∈ 𝒢            K,
            ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f (flip i x) then (1 : ℝ) else 0) -
             (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then (1 : ℝ) else 0)) *
            (P t f (flip i x) - P t f x)) +
        (27 / (4 * (K : ℝ))) * |P t f (flip i x) - P t f x| := by
    intro x i
    rw [hsqrt_eq (flip i x), hsqrt_eq x]
    rcases le_total (P t f x) (P t f (flip i x)) with hpq | hqp
    · rw [abs_of_nonneg (by linarith)]
      exact hedge_sym _ _ (hPt_pos x) (hPt_pos (flip i x)) hpq
    · rw [abs_of_nonpos (by linarith)]
      have h := hedge_sym _ _ (hPt_pos (flip i x)) (hPt_pos x) hqp
      have hsq : (𝒞        (𝒩        (P t f (flip i x)) / 2) * tent (𝒩        (P t f (flip i x)) - ell) -
          𝒞        (𝒩        (P t f x) / 2) * tent (𝒩        (P t f x) - ell)) ^ 2 =
          (𝒞        (𝒩        (P t f x) / 2) * tent (𝒩        (P t f x) - ell) -
          𝒞        (𝒩        (P t f (flip i x)) / 2) * tent (𝒩        (P t f (flip i x)) - ell)) ^ 2 := by ring
      rw [hsq]
      refine le_trans h (le_of_eq ?_)
      congr 1
      · congr 1; apply 𝒦                rfl; intro j _; ring
      · ring
  have hdir_le : dirichlet (fun x => 𝒜         (h_fn x)) (fun x => 𝒜         (h_fn x)) ≤
      (27 / (4 * (K : ℝ))) *
        ∑ j ∈ 𝒢            K,
          dirichlet (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then 1 else 0)
                    (P t f) +
      (27 / (4 * (K : ℝ))) * ((1 / 4 : ℝ) * E (fun x => ∑ i : Fin n, |P t f (flip i x) - P t f x|)) := by
    unfold dirichlet
    have hE_le := E_mono fun x => 𝒪                 (s := 𝒳          ) fun i _ => hedge x i
    simp_rw [← sq]
    have hrew :
        E (fun x => ∑ i : Fin n,
          ((27 / (4 * (K : ℝ))) *
            (∑ j ∈ 𝒢            K,
              ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f (flip i x) then (1 : ℝ) else 0) -
               (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then (1 : ℝ) else 0)) *
              (P t f (flip i x) - P t f x)) +
           (27 / (4 * (K : ℝ))) * |P t f (flip i x) - P t f x|)) =
        (27 / (4 * (K : ℝ))) *
          ∑ j ∈ 𝒢            K,
            E (fun x => ∑ i : Fin n,
              ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f (flip i x) then (1 : ℝ) else 0) -
               (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then (1 : ℝ) else 0)) *
              (P t f (flip i x) - P t f x)) +
        (27 / (4 * (K : ℝ))) * E (fun x => ∑ i : Fin n, |P t f (flip i x) - P t f x|) := by
      simp_rw [𝒬                     , ← 𝒥             ]
      rw [E_add, E_mul_const, E_mul_const]
      congr 1; congr 1
      unfold E
      calc (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, ∑ i : Fin n, ∑ j ∈ 𝒢            K,
              ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f (flip i x) then (1 : ℝ) else 0) -
               (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then (1 : ℝ) else 0)) *
              (P t f (flip i x) - P t f x)
          = (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, ∑ j ∈ 𝒢            K, ∑ i : Fin n,
              ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f (flip i x) then (1 : ℝ) else 0) -
               (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then (1 : ℝ) else 0)) *
              (P t f (flip i x) - P t f x) := by
              congr 1; apply 𝒦                rfl; intro x _; exact 𝒶              
        _ = (2 : ℝ) ^ (-(n : ℤ)) * ∑ j ∈ 𝒢            K, ∑ x : Cube n, ∑ i : Fin n,
              ((if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f (flip i x) then (1 : ℝ) else 0) -
               (if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then (1 : ℝ) else 0)) *
              (P t f (flip i x) - P t f x) := by congr 1; exact 𝒶              
        _ = _ := 𝒥              _ _ _
    rw [hrew] at hE_le
    have h1 := mul_le_mul_of_nonneg_left hE_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine le_trans h1 (le_of_eq ?_)
    rw [mul_add, ← mul_assoc, mul_comm (1 / 4 : ℝ) (27 / (4 * (K : ℝ))), mul_assoc, 𝒥             ]
    ring
  have hrem_bound : E (fun x => ∑ i : Fin n, |P t f (flip i x) - P t f x|) ≤ 2 * (n : ℝ) * (2 : ℝ) ^ n := by
    have h1 : ∀ x : Cube n, ∑ i : Fin n, |P t f (flip i x) - P t f x| ≤
        ∑ i : Fin n, (P t f (flip i x) + P t f x) := by
      intro x; apply 𝒪                ; intro i _
      have := abs_sub (P t f (flip i x)) (P t f x)
      rw [abs_of_pos (hPt_pos _), abs_of_pos (hPt_pos _)] at this
      exact this
    have h2 : E (fun x => ∑ i : Fin n, (P t f (flip i x) + P t f x)) = 2 * (n : ℝ) := by
      unfold E
      rw [𝒶              , 𝒥             ]
      have hi : ∀ i : Fin n, (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, (P t f (flip i x) + P t f x) = 2 := by
        intro i
        change E (fun x => P t f (flip i x) + P t f x) = 2
        rw [E_add, E_flip, E_P, hf1]; norm_num
      simp_rw [hi, 𝓇               , 𝓜               , 𝓛               , nsmul_eq_mul]
      ring
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hE_le := E_mono h1
    nlinarith
  have hstep1 := le_trans hprof_dir (mul_le_mul_of_nonneg_left hdir_le (by positivity))
  have hstep2 : (8 / ell) * ((27 / (4 * (K : ℝ))) *
      ∑ j ∈ 𝒢            K,
        dirichlet (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then 1 else 0) (P t f) +
      (27 / (4 * (K : ℝ))) * ((1 / 4 : ℝ) * E (fun x => ∑ i : Fin n, |P t f (flip i x) - P t f x|))) ≤
      (54 / (ell * (K : ℝ))) *
        ∑ j ∈ 𝒢            K,
          dirichlet (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤ P t f x then 1 else 0) (P t f) +
      (54 * (n : ℝ) * (2 : ℝ) ^ n) / (ell * (K : ℝ)) := by
    rw [mul_add]
    apply add_le_add
    · apply le_of_eq; rw [← mul_assoc]; congr 1
      field_simp [ne_of_gt hell0, ne_of_gt hKpos]; ring
    · have hmul := mul_le_mul_of_nonneg_left hrem_bound
        (by positivity : 0 ≤ (8 / ell) * (27 / (4 * (K : ℝ))) * (1 / 4 : ℝ))
      have htop : (8 / ell) * (27 / (4 * (K : ℝ))) * (1 / 4 : ℝ) * (2 * (n : ℝ) * (2 : ℝ) ^ n) ≤
          (54 * (n : ℝ) * (2 : ℝ) ^ n) / (ell * (K : ℝ)) := by
        have heq : (8 / ell) * (27 / (4 * (K : ℝ))) * (1 / 4 : ℝ) * (2 * (n : ℝ) * (2 : ℝ) ^ n) =
            (1 / 2 : ℝ) * ((54 * (n : ℝ) * (2 : ℝ) ^ n) / (ell * (K : ℝ))) := by
          field_simp [ne_of_gt hell0, ne_of_gt hKpos]; ring
        rw [heq]
        have hnn : 0 ≤ (54 * (n : ℝ) * (2 : ℝ) ^ n) / (ell * (K : ℝ)) := by positivity
        linarith
      calc (8 / ell) * ((27 / (4 * (K : ℝ))) * ((1 / 4 : ℝ) * E (fun x => ∑ i : Fin n, |P t f (flip i x) - P t f x|)))
          = (8 / ell) * (27 / (4 * (K : ℝ))) * (1 / 4 : ℝ) * E (fun x => ∑ i : Fin n, |P t f (flip i x) - P t f x|) := by ring
        _ ≤ _ := le_trans hmul htop
  exact le_trans hstep1 hstep2

lemma P_taylor_uniform {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {s0 : ℝ} (hs0 : 0 < s0) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (t h : ℝ) (x : Cube n),
      s0 ≤ t → t + h ≤ s0 + 2 → 0 ≤ h →
      |P t f x - P (t + h) f x + h * lap (P (t + h) f) x| ≤ C2 * h ^ 2 := by
  refine ⟨2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n, by positivity, ?_⟩
  intro t h x ht hth hh
  have hbound : ∀ u : ℝ, s0 ≤ u → ∀ y : Cube n, |P u f y| ≤ (2 : ℝ) ^ n := by
    intro u hu y
    have hpos : 0 < P u f y := P_pos (by linarith) hf y
    rw [abs_of_pos hpos]
    have hE1 : E (P u f) = 1 := by rw [E_P, hf1]
    unfold E at hE1
    have hle : P u f y ≤ ∑ z : Cube n, P u f z :=
      𝓅                    (fun z _ => le_of_lt (P_pos (by linarith) hf z)) (𝒽               y)
    have hsum : ∑ z : Cube n, P u f z = (2 : ℝ) ^ n := by
      have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      have hcast : ((2 : ℝ) ^ n) = (2 : ℝ) ^ (n : ℤ) := by norm_cast
      rw [hcast]; nlinarith [hE1, h2]
    linarith
  have hlap_bound : ∀ g : Cube n → ℝ, ∀ B : ℝ, 0 ≤ B → (∀ y, |g y| ≤ B) →
      ∀ y, |lap g y| ≤ (n : ℝ) * B := by
    intro g B hB hg y
    unfold lap
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |∑ i : Fin n, (g (flip i y) - g y)| ≤ ∑ i : Fin n, |g (flip i y) - g y| :=
      𝒸                         _ _
    have h2 : ∑ i : Fin n, |g (flip i y) - g y| ≤ ∑ _i : Fin n, (2 * B) := by
      apply 𝒪                ; intro i _
      calc |g (flip i y) - g y| ≤ |g (flip i y)| + |g y| := abs_sub _ _
        _ ≤ B + B := add_le_add (hg _) (hg _)
        _ = 2 * B := by ring
    simp only [𝓇               , 𝓜               , 𝓛               , nsmul_eq_mul] at h2
    linarith
  have hd2 : ∀ u : ℝ, HasDerivAt (fun w => lap (P w f) x) (lap (lap (P u f)) x) u := by
    intro u
    have hsum : HasDerivAt (fun w => ∑ i : Fin n, (P w f (flip i x) - P w f x))
        (∑ i : Fin n, (lap (P u f) (flip i x) - lap (P u f) x)) u :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_P f (flip i x) u).fun_sub (hasDerivAt_P f x u)
    exact hsum.const_mul (1 / 2 : ℝ)
  have hb2 : ∀ u ∈ Set.Icc s0 (s0 + 2), |lap (lap (P u f)) x| ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    intro u hu
    have h1 := hlap_bound (P u f) ((2 : ℝ) ^ n) (by positivity) (hbound u hu.1)
    have h2 := hlap_bound (lap (P u f)) ((n : ℝ) * (2 : ℝ) ^ n) (by positivity) h1 x
    linarith
  have hfwd : |P (t + h) f x - P t f x - h * lap (P t f) x| ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n * h ^ 2 :=
    taylor_err_of_C2 (fun u _ => hasDerivAt_P f x u) (fun u _ => hd2 u) hb2
      ⟨ht, by linarith⟩ ⟨by linarith, hth⟩ hh
  have hdiff_lap : |lap (P (t + h) f) x - lap (P t f) x| ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n * h := by
    rcases hh.eq_or_lt with rfl | hpos
    · simp
    have hsub : Set.Icc t (t + h) ⊆ Set.Icc s0 (s0 + 2) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun w => lap (P w f) x) (fun w => lap (lap (P w f)) x)
      (a := t) (b := t + h) (by linarith)
      (fun u _ => (hd2 u).continuousAt.continuousWithinAt)
      (fun u _ => hd2 u)
    have heq : lap (P (t + h) f) x - lap (P t f) x = lap (lap (P c f)) x * h := by
      have := (div_eq_iff (show (t + h) - t ≠ 0 by linarith)).mp hsl.symm
      linarith
    rw [heq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hb2 c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)) hh
  have hsplit : P t f x - P (t + h) f x + h * lap (P (t + h) f) x =
      -(P (t + h) f x - P t f x - h * lap (P t f) x) + h * (lap (P (t + h) f) x - lap (P t f) x) := by ring
  rw [hsplit]
  calc |-(P (t + h) f x - P t f x - h * lap (P t f) x) + h * (lap (P (t + h) f) x - lap (P t f) x)|
      ≤ |-(P (t + h) f x - P t f x - h * lap (P t f) x)| + |h * (lap (P (t + h) f) x - lap (P t f) x)| :=
        abs_add_le _ _
    _ = |P (t + h) f x - P t f x - h * lap (P t f) x| + h * |lap (P (t + h) f) x - lap (P t f) x| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hh]
    _ ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n * h ^ 2 + h * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n * h) :=
        add_le_add hfwd (mul_le_mul_of_nonneg_left hdiff_lap hh)
    _ = 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n * h ^ 2 := by ring

/-- Time-smoothed profile bound on a uniform finite grid s_k = s0 + (k + 1) / M (k = 0..M-1). -/
lemma grid_time_smoothed_profile {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {s0 ell : ℝ} (hs0 : 0 < s0) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 0 < M →
      ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M, prof f (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ell (ell + 1)) ≤
        54 / ell + C / (M : ℝ) := by
  obtain ⟨C2, hC2_nn, hC2⟩ := P_taylor_uniform hf hf1 hs0
  refine ⟨(54 : ℝ) * C2 / ell, by positivity, ?_⟩
  intro M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := 𝓆.mpr            hM
  have hstep_pos : 0 < (1 : ℝ) / (M : ℝ) := by positivity
  have htelescope : ∀ c : ℝ, 0 ≤ c →
      (M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
        dirichlet (fun x => if c ≤ P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f x then (1 : ℝ) else 0)
                  (P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f) ≤
      1 + C2 / (M : ℝ) := by
    intro c hc
    let Fpos : ℝ → ℝ := fun t => E (fun x => max 0 (P t f x - c))
    have hstep : ∀ k ∈ 𝒢            M,
        (M : ℝ)⁻¹ * dirichlet
          (fun x => if c ≤ P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f x then (1 : ℝ) else 0)
          (P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f) ≤
        Fpos (s0 + (k : ℝ) / (M : ℝ)) - Fpos (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) +
        C2 * ((M : ℝ)⁻¹) ^ 2 := by
      intro k hk
      rw [𝒲               ] at hk
      set tk := s0 + (k : ℝ) / (M : ℝ)
      set h := (1 : ℝ) / (M : ℝ)
      have htk1 : s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ) = tk + h := by
        dsimp only [tk, h]; push_cast; ring
      rw [htk1]
      have htk_ge : s0 ≤ tk := by dsimp only [tk]; linarith [div_nonneg (𝓁               k) (le_of_lt hMpos)]
      have htk_le : tk + h ≤ s0 + 2 := by
        dsimp only [tk, h]
        have hk2 : (k : ℝ) + 1 ≤ 2 * (M : ℝ) := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := 𝔙.mpr           (𝓎                 hk)
          push_cast at this
          have : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
          linarith
        have hdiv : ((k : ℝ) + 1) / (M : ℝ) ≤ 2 := (div_le_iff₀ hMpos).mpr hk2
        rw [add_assoc, ← add_div]
        linarith
      have hsubgrad : ∀ x : Cube n,
          (if c ≤ P (tk + h) f x then (1 : ℝ) else 0) * (P tk f x - P (tk + h) f x) ≤
          max 0 (P tk f x - c) - max 0 (P (tk + h) f x - c) := by
        intro x; split_ifs with hcx
        · have hm : max 0 (P (tk + h) f x - c) = P (tk + h) f x - c := max_eq_right (by linarith)
          rw [one_mul, hm]
          linarith [le_max_right (0 : ℝ) (P tk f x - c)]
        · have hm : max 0 (P (tk + h) f x - c) = 0 := max_eq_left (by linarith)
          rw [zero_mul, hm, sub_zero]
          exact le_max_left _ _
      have herr : ∀ x : Cube n,
          (if c ≤ P (tk + h) f x then (1 : ℝ) else 0) * (-h * lap (P (tk + h) f) x) - C2 * h ^ 2 ≤
          (if c ≤ P (tk + h) f x then (1 : ℝ) else 0) * (P tk f x - P (tk + h) f x) := by
        intro x
        have h1 := (abs_le.mp (hC2 tk h x htk_ge htk_le (le_of_lt hstep_pos))).1
        split_ifs
        · linarith
        · simp; positivity
      have hcomb := E_mono fun x => le_trans (herr x) (hsubgrad x)
      rw [E_sub, E_const, E_sub] at hcomb
      have hdir_eq : E (fun x => (if c ≤ P (tk + h) f x then (1 : ℝ) else 0) * (-h * lap (P (tk + h) f) x)) =
          h * dirichlet (fun x => if c ≤ P (tk + h) f x then (1 : ℝ) else 0) (P (tk + h) f) := by
        have : (fun x => (if c ≤ P (tk + h) f x then (1 : ℝ) else 0) * (-h * lap (P (tk + h) f) x)) =
            fun x => (-h) * ((if c ≤ P (tk + h) f x then (1 : ℝ) else 0) * lap (P (tk + h) f) x) := by
          ext x; ring
        rw [this, E_mul_const, E_mul_lap_eq_neg_dirichlet]; ring
      rw [hdir_eq] at hcomb
      dsimp only [Fpos, h] at hcomb ⊢
      have hcomb' : (M : ℝ)⁻¹ * dirichlet (fun x => if c ≤ P (tk + 1 / (M : ℝ)) f x then (1 : ℝ) else 0) (P (tk + 1 / (M : ℝ)) f) -
          C2 * ((M : ℝ)⁻¹) ^ 2 ≤
          (E fun x => max 0 (P tk f x - c)) - E fun x => max 0 (P (tk + 1 / (M : ℝ)) f x - c) := by
        have h1 : (1 : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ := one_div _
        have h2 : (M : ℝ)⁻¹ * dirichlet (fun x => if c ≤ P (tk + 1 / (M : ℝ)) f x then (1 : ℝ) else 0) (P (tk + 1 / (M : ℝ)) f) =
            (1 : ℝ) / (M : ℝ) * dirichlet (fun x => if c ≤ P (tk + 1 / (M : ℝ)) f x then (1 : ℝ) else 0) (P (tk + 1 / (M : ℝ)) f) := by
          congr 1; exact h1.symm
        rw [h2, ← h1]
        exact hcomb
      linarith
    have hsum := 𝒪                 hstep
    rw [← 𝒥             ] at hsum
    have htele : ∑ k ∈ 𝒢            M,
        (Fpos (s0 + (k : ℝ) / (M : ℝ)) - Fpos (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ))) =
        Fpos s0 - Fpos (s0 + 1) := by
      have h := 𝔯                     (fun k => Fpos (s0 + (k : ℝ) / (M : ℝ))) M
      have h0 : Fpos (s0 + ((0 : ℕ) : ℝ) / (M : ℝ)) = Fpos s0 := by simp
      have hM1 : Fpos (s0 + (M : ℝ) / (M : ℝ)) = Fpos (s0 + 1) := by rw [div_self (ne_of_gt hMpos)]
      rwa [h0, hM1] at h
    have hsum_add : ∑ k ∈ 𝒢            M,
        (Fpos (s0 + (k : ℝ) / (M : ℝ)) - Fpos (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) +
         C2 * ((M : ℝ)⁻¹) ^ 2) =
        Fpos s0 - Fpos (s0 + 1) + C2 / (M : ℝ) := by
      rw [𝒬                     , htele, 𝓇               , 𝓙                , nsmul_eq_mul]
      field_simp [ne_of_gt hMpos]
    rw [hsum_add] at hsum
    have hF_le1 : Fpos s0 ≤ 1 := by
      dsimp only [Fpos]
      calc E (fun x => max 0 (P s0 f x - c))
          ≤ E (P s0 f) :=
            E_mono fun x => max_le (le_of_lt (P_pos hs0 hf x)) (by linarith)
        _ = 1 := by rw [E_P, hf1]
    have hF_nn : 0 ≤ Fpos (s0 + 1) := E_nonneg fun x => le_max_left _ _
    linarith
  apply le_of_forall_pos_le_add
  intro eps heps
  set B_K : ℝ := (54 * (n : ℝ) * (2 : ℝ) ^ n) / ell
  have hB_nn : 0 ≤ B_K := by positivity
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (B_K / eps)
  have hKpos_nat : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := 𝓹                      h0
    rw [hK0, 𝓚            ] at hK_gt
    have : 0 ≤ B_K / eps := div_nonneg hB_nn (le_of_lt heps)
    linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := 𝓆.mpr            hKpos_nat
  have herr_K : B_K / (K : ℝ) ≤ eps := by
    rw [div_le_iff₀ hKpos]
    have := (div_lt_iff₀ heps).mp hK_gt
    linarith
  have havg : (M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
      prof f (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ell (ell + 1) ≤
      (54 / (ell * (K : ℝ))) *
        ∑ j ∈ 𝒢            K,
          ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
            dirichlet
              (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤
                P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f x then (1 : ℝ) else 0)
              (P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f)) +
      B_K / (K : ℝ) := by
    have hsum_k : ∑ k ∈ 𝒢            M,
        prof f (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ell (ell + 1) ≤
        ∑ k ∈ 𝒢            M,
          ((54 / (ell * (K : ℝ))) *
            ∑ j ∈ 𝒢            K,
              dirichlet
                (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤
                  P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f x then (1 : ℝ) else 0)
                (P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f) +
          (54 * (n : ℝ) * (2 : ℝ) ^ n) / (ell * (K : ℝ))) := by
      apply 𝒪                ; intro k _
      exact prof_fixed_t_grid hf hf1
        (by linarith [div_nonneg (𝓁               (k + 1)) (le_of_lt hMpos)]) hell hKpos_nat
    have hmul := mul_le_mul_of_nonneg_left hsum_k (le_of_lt (inv_pos.mpr hMpos))
    refine le_trans hmul (le_of_eq ?_)
    rw [𝒬                     , 𝓇               , 𝓙                , nsmul_eq_mul,
        ← 𝒥             , mul_add]
    congr 1
    · rw [𝒶              , ← 𝒥             ]; ring
    · dsimp only [B_K]; field_simp [ne_of_gt hMpos, ne_of_gt hKpos, show ell ≠ 0 by linarith]
  have hsum_j : ∑ j ∈ 𝒢            K,
      ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
        dirichlet
          (fun x => if 𝒞        (ell - 1 + 3 * ((j : ℝ) + 1 / 2) / (K : ℝ)) ≤
            P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f x then (1 : ℝ) else 0)
          (P (s0 + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) f)) ≤
      (K : ℝ) * (1 + C2 / (M : ℝ)) := by
    calc _ ≤ ∑ _j ∈ 𝒢            K, (1 + C2 / (M : ℝ)) :=
          𝒪                 fun j _ => htelescope _ (le_of_lt (𝒰            _))
      _ = (K : ℝ) * (1 + C2 / (M : ℝ)) := by simp; ring
  have hmul_j := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 54 / (ell * (K : ℝ)))
  have hsimp : (54 / (ell * (K : ℝ))) * ((K : ℝ) * (1 + C2 / (M : ℝ))) =
      54 / ell + 54 * C2 / ell / (M : ℝ) := by
    field_simp [ne_of_gt hKpos, show ell ≠ 0 by linarith, ne_of_gt hMpos]
  linarith

/-! ### Stage 2A: Multilinear Extension, Parseval, and Reverse Boolean Bridge Identities -/

/-- Multilinear extension of a Boolean function on Cube n to R^n. -/
noncomputable def mlext {n : ℕ} (phi : Cube n → ℝ) (z : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * ∑ w : Cube n, phi w * ∏ i : Fin n, (1 + sgn (w i) * z i)

/-- Partial derivative of the multilinear extension along coordinate i. -/
noncomputable def mldiff {n : ℕ} (phi : Cube n → ℝ) (i : Fin n) (z : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * ∑ w : Cube n, phi w * sgn (w i) *
    ∏ j ∈ 𝒳.erase           i, (1 + sgn (w j) * z j)

lemma mlext_bounds {n : ℕ} {phi : Cube n → ℝ} (hphi : ∀ w, 0 ≤ phi w ∧ phi w ≤ 1)
    {z : Fin n → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    0 ≤ mlext phi z ∧ mlext phi z ≤ 1 := by
  have hfac_nn : ∀ (w : Cube n) (i : Fin n), 0 ≤ 1 + sgn (w i) * z i := by
    intro w i
    have h1 := abs_le.mp (hz i)
    cases w i <;> simp [sgn] <;> linarith
  have hprod_nn : ∀ w : Cube n, 0 ≤ ∏ i : Fin n, (1 + sgn (w i) * z i) :=
    fun w => 𝓿                  fun i _ => hfac_nn w i
  have hsum_one : (2 : ℝ) ^ (-(n : ℤ)) * ∑ w : Cube n, ∏ i : Fin n, (1 + sgn (w i) * z i) = 1 := by
    rw [sum_prod_cube (fun i b => 1 + sgn b * z i)]
    have hterm : ∀ i : Fin n, (1 + sgn true * z i) + (1 + sgn false * z i) = 2 := by
      intro i; simp [sgn]; ring
    simp_rw [hterm, 𝔁                , 𝓜               , 𝓛               ]
    rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) by norm_cast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  constructor
  · unfold mlext
    exact mul_nonneg (by positivity) (𝒯                 fun w _ => mul_nonneg (hphi w).1 (hprod_nn w))
  · unfold mlext
    calc (2 : ℝ) ^ (-(n : ℤ)) * ∑ w : Cube n, phi w * ∏ i : Fin n, (1 + sgn (w i) * z i)
        ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ w : Cube n, ∏ i : Fin n, (1 + sgn (w i) * z i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply 𝒪                ; intro w _
          have := mul_le_mul_of_nonneg_right (hphi w).2 (hprod_nn w)
          linarith
      _ = 1 := hsum_one

lemma mlext_at_sgn {n : ℕ} (phi : Cube n → ℝ) (y : Cube n) :
    mlext phi (fun i => sgn (y i)) = phi y := by
  unfold mlext
  have hterm : ∀ w : Cube n,
      ∏ i : Fin n, (1 + sgn (w i) * sgn (y i)) = if w = y then (2 : ℝ) ^ n else 0 := by
    intro w
    by_cases hw : w = y
    · subst hw; simp only [ite_true, sgn_sq]; norm_num
    · rw [if_neg hw]
      have ⟨i, hi⟩ : ∃ i, w i ≠ y i := by
        by_contra h; push Not at h; exact hw (funext h)
      apply 𝔔                   (𝒽               i)
      cases hwi : w i <;> cases hyi : y i <;> simp_all [sgn]
  simp_rw [hterm, mul_ite, mul_zero, 𝓰                 , 𝒽              , ite_true]
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) by norm_cast, mul_comm (phi y), ← mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

lemma mldiff_congr_ne {n : ℕ} (phi : Cube n → ℝ) (i : Fin n) {z1 z2 : Fin n → ℝ}
    (h : ∀ j, j ≠ i → z1 j = z2 j) :
    mldiff phi i z1 = mldiff phi i z2 := by
  unfold mldiff
  congr 1; apply 𝒦                rfl; intro w _; congr 1
  apply 𝓋                 rfl; intro j hj
  rw [h j (𝓒                      hj)]

lemma mlext_update_sub {n : ℕ} (phi : Cube n → ℝ) (z : Fin n → ℝ) (i : Fin n) (u v : ℝ) :
    mlext phi (𝒻               z i u) - mlext phi (𝒻               z i v) =
      (u - v) * mldiff phi i z := by
  unfold mlext mldiff
  rw [← mul_sub, ← 𝒴                     , ← mul_assoc, mul_comm (u - v), mul_assoc]
  congr 1
  rw [𝒥             ]
  apply 𝒦                rfl; intro w _
  have hsplit : ∀ r : ℝ,
      ∏ j : Fin n, (1 + sgn (w j) * 𝒻               z i r j) =
      (1 + sgn (w i) * r) * ∏ j ∈ 𝒳.erase           i, (1 + sgn (w j) * z j) := by
    intro r
    rw [← 𝓪                     𝒳           _ (𝒽               i)]
    simp only [𝓶                   ]
    congr 1; apply 𝓋                 rfl; intro j hj
    rw [𝓨                     (𝓒                      hj)]
  rw [hsplit u, hsplit v]; ring

lemma hasDerivAt_mlext {n : ℕ} (phi : Cube n → ℝ) {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {t0 : ℝ}
    (hz : ∀ i : Fin n, HasDerivAt (fun t => z t i) (z' i) t0) :
    HasDerivAt (fun t => mlext phi (z t)) (∑ i : Fin n, z' i * mldiff phi i (z t0)) t0 := by
  unfold mlext
  have hterm : ∀ w : Cube n,
      HasDerivAt (fun t => phi w * ∏ i : Fin n, (1 + sgn (w i) * z t i))
        (phi w * ∑ i : Fin n, (∏ j ∈ 𝒳.erase           i, (1 + sgn (w j) * z t0 j)) * (sgn (w i) * z' i)) t0 := by
    intro w
    have hf : ∀ i : Fin n,
        HasDerivAt (fun t => 1 + sgn (w i) * z t i) (sgn (w i) * z' i) t0 := by
      intro i
      exact ((hasDerivAt_const t0 (1 : ℝ)).fun_add ((hz i).const_mul (sgn (w i)))).congr_deriv (by ring)
    have hprod := (HasDerivAt.finsetProd (u := 𝒳          )
      (f := fun i t => 1 + sgn (w i) * z t i)
      (f' := fun i => sgn (w i) * z' i)
      (x := t0) (fun i _ => hf i)).congr_of_eventuallyEq
        (f₁ := fun t => ∏ i : Fin n, (1 + sgn (w i) * z t i))
        (𝓧                           fun t => by simp)
    exact hprod.const_mul (phi w)
  have hsum := (HasDerivAt.fun_sum (u := 𝒳          ) fun w _ => hterm w).const_mul ((2 : ℝ) ^ (-(n : ℤ)))
  refine hsum.congr_deriv ?_
  simp only [mldiff, 𝒥             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro i _
  apply 𝒦                rfl; intro w _; ring

lemma mlext_succ {n : ℕ} (phi : Cube (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :
    mlext phi z =
      ((1 + z 0) / 2) * mlext (fun y => phi (Fin.cons true y)) (fun j => z j.succ) +
      ((1 - z 0) / 2) * mlext (fun y => phi (Fin.cons false y)) (fun j => z j.succ) := by
  unfold mlext
  have hcard : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
    push_cast; rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  rw [hcard]
  have hsum : ∑ w : Cube (n + 1), phi w * ∏ i : Fin (n + 1), (1 + sgn (w i) * z i) =
      (1 + z 0) * ∑ y : Cube n, phi (Fin.cons true y) * ∏ j : Fin n, (1 + sgn (y j) * z j.succ) +
      (1 - z 0) * ∑ y : Cube n, phi (Fin.cons false y) * ∏ j : Fin n, (1 + sgn (y j) * z j.succ) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, 𝔐                    , 𝔃               ]
    rw [𝒥             , 𝒥             ]
    congr 1
    · apply 𝒦                rfl; intro y _
      change phi (Fin.cons true y) * ∏ i : Fin (n + 1), (1 + sgn ((Fin.cons true y : Cube (n + 1)) i) * z i) = _
      rw [Fin.prod_univ_succ]; simp [sgn]; ring
    · apply 𝒦                rfl; intro y _
      change phi (Fin.cons false y) * ∏ i : Fin (n + 1), (1 + sgn ((Fin.cons false y : Cube (n + 1)) i) * z i) = _
      rw [Fin.prod_univ_succ]; simp [sgn]; ring
  rw [hsum]; ring

lemma mldiff_succ_zero {n : ℕ} (phi : Cube (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :
    mldiff phi 0 z =
      (1 / 2 : ℝ) * (mlext (fun y => phi (Fin.cons true y)) (fun j => z j.succ) -
                     mlext (fun y => phi (Fin.cons false y)) (fun j => z j.succ)) := by
  have h := mlext_update_sub phi z 0 1 (-1)
  have h1 : mlext phi (𝒻               z 0 1) =
      mlext (fun y => phi (Fin.cons true y)) (fun j => z j.succ) := by
    rw [mlext_succ]
    simp only [𝓶                   ]
    have hne : (fun j : Fin n => 𝒻               z 0 1 j.succ) = fun j => z j.succ :=
      funext fun j => 𝓨                     (Fin.succ_ne_zero j) 1 z
    rw [hne]; ring
  have h2 : mlext phi (𝒻               z 0 (-1)) =
      mlext (fun y => phi (Fin.cons false y)) (fun j => z j.succ) := by
    rw [mlext_succ]
    simp only [𝓶                   ]
    have hne : (fun j : Fin n => 𝒻               z 0 (-1) j.succ) = fun j => z j.succ :=
      funext fun j => 𝓨                     (Fin.succ_ne_zero j) (-1) z
    rw [hne]; ring
  rw [h1, h2] at h; linarith

lemma mldiff_succ_succ {n : ℕ} (phi : Cube (n + 1) → ℝ) (j : Fin n) (z : Fin (n + 1) → ℝ) :
    mldiff phi j.succ z =
      ((1 + z 0) / 2) * mldiff (fun y => phi (Fin.cons true y)) j (fun k => z k.succ) +
      ((1 - z 0) / 2) * mldiff (fun y => phi (Fin.cons false y)) j (fun k => z k.succ) := by
  have h := mlext_update_sub phi z j.succ 1 0
  have hT := mlext_update_sub (fun y => phi (Fin.cons true y)) (fun k => z k.succ) j 1 0
  have hF := mlext_update_sub (fun y => phi (Fin.cons false y)) (fun k => z k.succ) j 1 0
  have hupd : ∀ r : ℝ,
      mlext phi (𝒻               z j.succ r) =
      ((1 + z 0) / 2) * mlext (fun y => phi (Fin.cons true y)) (𝒻               (fun k => z k.succ) j r) +
      ((1 - z 0) / 2) * mlext (fun y => phi (Fin.cons false y)) (𝒻               (fun k => z k.succ) j r) := by
    intro r
    rw [mlext_succ]
    have h0 : 𝒻               z j.succ r 0 = z 0 := 𝓨                     (Fin.succ_ne_zero j).symm r z
    have hs : (fun k : Fin n => 𝒻               z j.succ r k.succ) = 𝒻               (fun k => z k.succ) j r := by
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [h0, hs]
  rw [hupd 1, hupd 0] at h
  rw [show (1 - 0 : ℝ) = 1 by ring, one_mul] at h hT hF
  linear_combination -h + (1 + z 0) / 2 * hT + (1 - z 0) / 2 * hF

/-- Level-1 Parseval inequality for Boolean functions under product measure with means z. -/
lemma parseval_bool : ∀ (n : ℕ) (phi : Cube n → ℝ), (∀ w, phi w = 0 ∨ phi w = 1) →
    ∀ (z : Fin n → ℝ), (∀ i, |z i| ≤ 1) →
      ∑ i : Fin n, (1 - z i ^ 2) * mldiff phi i z ^ 2 ≤
        mlext phi z - mlext phi z ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro phi hphi z _
    simp only [𝔬                   , 𝔴               ]
    have hval : mlext phi z = phi Fin.elim0 := by
      unfold mlext; simp; exact congrArg phi (Subsingleton.elim _ _)
    rw [hval]
    rcases hphi Fin.elim0 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  | succ n ih =>
    intro phi hphi z hz
    let phiT : Cube n → ℝ := fun y => phi (Fin.cons true y)
    let phiF : Cube n → ℝ := fun y => phi (Fin.cons false y)
    let z' : Fin n → ℝ := fun j => z j.succ
    have hz0 := abs_le.mp (hz 0)
    let p : ℝ := (1 + z 0) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith
    have hp1 : p ≤ 1 := by dsimp only [p]; linarith
    have h1mp : 1 - p = (1 - z 0) / 2 := by dsimp only [p]; ring
    have h1z0 : 1 - z 0 ^ 2 = 4 * p * (1 - p) := by dsimp only [p]; ring
    have hsplit : mlext phi z = p * mlext phiT z' + (1 - p) * mlext phiF z' := by
      rw [mlext_succ, h1mp]
    have hvar : mlext phi z - mlext phi z ^ 2 =
        p * (mlext phiT z' - mlext phiT z' ^ 2) +
        (1 - p) * (mlext phiF z' - mlext phiF z' ^ 2) +
        p * (1 - p) * (mlext phiT z' - mlext phiF z') ^ 2 := by
      rw [hsplit]; ring
    rw [Fin.sum_univ_succ, hvar]
    have hterm0 : (1 - z 0 ^ 2) * mldiff phi 0 z ^ 2 =
        p * (1 - p) * (mlext phiT z' - mlext phiF z') ^ 2 := by
      rw [mldiff_succ_zero, h1z0]; ring
    have hrest : ∑ j : Fin n, (1 - z j.succ ^ 2) * mldiff phi j.succ z ^ 2 ≤
        p * (∑ j : Fin n, (1 - z' j ^ 2) * mldiff phiT j z' ^ 2) +
        (1 - p) * (∑ j : Fin n, (1 - z' j ^ 2) * mldiff phiF j z' ^ 2) := by
      rw [𝒥             , 𝒥             , ← 𝒬                     ]
      apply 𝒪                ; intro j _
      have hj_nn : 0 ≤ 1 - z' j ^ 2 := by
        have := abs_le.mp (hz j.succ); dsimp only [z']; nlinarith
      have hconv : mldiff phi j.succ z ^ 2 ≤
          p * mldiff phiT j z' ^ 2 + (1 - p) * mldiff phiF j z' ^ 2 := by
        rw [mldiff_succ_succ, h1mp]
        have hsq : 0 ≤ p * (1 - p) * (mldiff phiT j z' - mldiff phiF j z') ^ 2 := by
          exact mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)
        dsimp only [phiT, phiF, z']
        nlinarith
      dsimp only [z'] at hj_nn ⊢
      nlinarith
    have ihT := ih phiT (fun y => hphi _) z' (fun j => hz j.succ)
    have ihF := ih phiF (fun y => hphi _) z' (fun j => hz j.succ)
    nlinarith

lemma parseval_bool_le_quarter {n : ℕ} {phi : Cube n → ℝ} (hphi : ∀ w, phi w = 0 ∨ phi w = 1)
    {z : Fin n → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    ∑ i : Fin n, (1 - z i ^ 2) * mldiff phi i z ^ 2 ≤ 1 / 4 := by
  have h1 := parseval_bool n phi hphi z hz
  nlinarith [sq_nonneg (mlext phi z - 1 / 2)]

/-! ### Reverse Heat Semigroup & Bridge Definitions (T_o = 2, T = s + 2) -/

noncomputable def a_param (s : ℝ) : ℝ := 𝒞        (-s)
noncomputable def kap_param (s : ℝ) : ℝ := (1 + a_param s) / (1 - a_param s)
noncomputable def gamma_t (t : ℝ) : ℝ := 𝒞        (t - 2)
noncomputable def rho_t (s t : ℝ) : ℝ := a_param s * gamma_t t
noncomputable def at_fn (s t : ℝ) : ℝ :=
  gamma_t t * (1 - a_param s ^ 2) / (1 - a_param s ^ 2 * gamma_t t ^ 2)
noncomputable def bt_fn (s t : ℝ) : ℝ :=
  a_param s * (1 - gamma_t t ^ 2) / (1 - a_param s ^ 2 * gamma_t t ^ 2)

noncomputable def f_rev {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (x : Cube n) : ℝ := P (s + 2 - t) f x
noncomputable def F_rev {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (x : Cube n) : ℝ := 𝒩        (f_rev f s t x)
noncomputable def Y_rev {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (i : Fin n) (t : ℝ) (x : Cube n) : ℝ :=
  f_rev f s t (flip i x) / f_rev f s t x
noncomputable def S_rev {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (i : Fin n) (t : ℝ) (x : Cube n) : ℝ :=
  (1 - Y_rev f s i t x) / 2

noncomputable def L_rev {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, Y_rev f s i t x * (g (flip i x) - g x)

noncomputable def P_rev {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (x : Cube n) (h : Cube n → ℝ) : ℝ :=
  P (2 - t) (fun z => h z * P s f z) x / f_rev f s t x

noncomputable def H_zeta {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (zeta x : Cube n) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * f zeta * heatKernel (s + 2 - t) x zeta / f_rev f s t x

noncomputable def lam_t {n : ℕ} (s t : ℝ) (zeta x : Cube n) (i : Fin n) : ℝ :=
  (1 - rho_t s t * sgn (x i) * sgn (zeta i)) / (1 + rho_t s t * sgn (x i) * sgn (zeta i))

noncomputable def m_vec {n : ℕ} (s t : ℝ) (x y zeta : Cube n) (i : Fin n) : ℝ :=
  at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)

noncomputable def q_zeta {n : ℕ} (s : ℝ) (phi : Cube n → ℝ) (t : ℝ) (zeta x y : Cube n) : ℝ :=
  mlext phi (m_vec s t x y zeta)

noncomputable def U_bridge {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (phi : Cube n → ℝ) (t : ℝ) (x y : Cube n) : ℝ :=
  ∑ zeta : Cube n, H_zeta f s t zeta x * q_zeta s phi t zeta x y

noncomputable def Q_bridge {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (phi : Cube n → ℝ) (t : ℝ) (x y : Cube n) : ℝ :=
  ∑ zeta : Cube n, H_zeta f s t zeta x * q_zeta s phi t zeta x y ^ 2

noncomputable def L0_sync {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (g : Cube n → Cube n → ℝ) (x y : Cube n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, Y_rev f s i t x * (g (flip i x) (flip i y) - g x y)

noncomputable def L0_cond {n : ℕ} (s t : ℝ) (zeta : Cube n) (g : Cube n → Cube n → ℝ) (x y : Cube n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, lam_t s t zeta x i * (g (flip i x) (flip i y) - g x y)

lemma a_param_pos (s : ℝ) : 0 < a_param s := 𝒰            (-s)

lemma a_param_lt_one {s : ℝ} (hs : 0 < s) : a_param s < 1 :=
  𝓽.mpr                   (by linarith)

lemma kap_param_gt_one {s : ℝ} (hs : 0 < s) : 1 < kap_param s := by
  unfold kap_param
  have ha0 := a_param_pos s
  have ha1 := a_param_lt_one hs
  rw [one_lt_div (by linarith)]; linarith

lemma gamma_t_pos (t : ℝ) : 0 < gamma_t t := 𝒰            (t - 2)

lemma gamma_t_le_one {t : ℝ} (ht : t ≤ 2) : gamma_t t ≤ 1 :=
  𝔚.mpr                   (by linarith)

lemma rho_t_eq_exp (s t : ℝ) : rho_t s t = 𝒞        (-(s + 2 - t)) := by
  unfold rho_t a_param gamma_t
  rw [← 𝓂           ]; congr 1; ring

lemma denom_ag_pos {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2) : 0 < 1 - a_param s ^ 2 * gamma_t t ^ 2 := by
  have ha0 := a_param_pos s
  have ha1 := a_param_lt_one hs
  have hg0 := gamma_t_pos t
  have hg1 := gamma_t_le_one ht
  have ha2 : a_param s ^ 2 < 1 := by nlinarith
  have hg2 : gamma_t t ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma f_rev_pos {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (x : Cube n) : 0 < f_rev f s t x :=
  P_pos (by linarith) hf x

lemma Y_rev_bounds {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (i : Fin n) (x : Cube n) :
    (kap_param s)⁻¹ ≤ Y_rev f s i t x ∧ Y_rev f s i t x ≤ kap_param s := by
  have hpos := f_rev_pos hf hs ht x
  unfold f_rev at hpos
  have hb := heat_ratio_bounds hs hf (r := s + 2 - t) (by linarith) i x
  unfold Y_rev f_rev kap_param a_param
  constructor
  · rw [le_div_iff₀ hpos]; exact hb.1
  · rw [div_le_iff₀ hpos]; exact hb.2

lemma Y_rev_pos {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (i : Fin n) (x : Cube n) : 0 < Y_rev f s i t x :=
  div_pos (f_rev_pos hf hs ht (flip i x)) (f_rev_pos hf hs ht x)

lemma hasDerivAt_f_rev {n : ℕ} (f : Cube n → ℝ) (s t : ℝ) (x : Cube n) :
    HasDerivAt (fun u => f_rev f s u x) (-lap (f_rev f s t) x) t := by
  unfold f_rev
  have h1 : HasDerivAt (fun u => s + 2 - u) (-1) t :=
    ((hasDerivAt_const t (s + 2)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
  exact ((hasDerivAt_P f x (s + 2 - t)).comp t h1).congr_deriv (by ring)

lemma hasDerivAt_F_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (x : Cube n) :
    HasDerivAt (fun u => F_rev f s u x) (∑ i : Fin n, S_rev f s i t x) t := by
  have hpos := f_rev_pos hf hs ht x
  have h := (𝓌                   (ne_of_gt hpos)).comp t (hasDerivAt_f_rev f s t x)
  refine h.congr_deriv ?_
  unfold lap S_rev Y_rev
  rw [mul_neg, ← div_eq_inv_mul, 𝒥             , 𝓏             , ← 𝒷                     ]
  apply 𝒦                rfl; intro i _
  field_simp [ne_of_gt hpos]; ring

/-- Quotient-rule harmonicity: (d_t + L_rev) (P(r - t) g / f_rev t) = 0. -/
lemma hasDerivAt_P_ratio {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (g : Cube n → ℝ) (r : ℝ) (x : Cube n) :
    HasDerivAt (fun u => P (r - u) g x / f_rev f s u x)
      (-L_rev f s t (fun z => P (r - t) g z / f_rev f s t z) x) t := by
  have hpos := f_rev_pos hf hs ht x
  have hnum : HasDerivAt (fun u => P (r - u) g x) (-lap (P (r - t) g) x) t := by
    have h1 : HasDerivAt (fun u => r - u) (-1) t :=
      ((hasDerivAt_const t r).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    exact ((hasDerivAt_P g x (r - t)).comp t h1).congr_deriv (by ring)
  have hden := hasDerivAt_f_rev f s t x
  have hdiv := hnum.fun_div hden (ne_of_gt hpos)
  refine hdiv.congr_deriv ?_
  unfold L_rev lap Y_rev
  have hne : ∀ i : Fin n, f_rev f s t (flip i x) ≠ 0 := fun i => ne_of_gt (f_rev_pos hf hs ht (flip i x))
  have hne0 : f_rev f s t x ≠ 0 := ne_of_gt hpos
  have hrhs : -((1 / 2 : ℝ) * ∑ i : Fin n,
        f_rev f s t (flip i x) / f_rev f s t x *
          (P (r - t) g (flip i x) / f_rev f s t (flip i x) - P (r - t) g x / f_rev f s t x)) =
      (-((1 / 2 : ℝ) * ∑ i : Fin n, (P (r - t) g (flip i x) - P (r - t) g x)) * f_rev f s t x -
        P (r - t) g x * -((1 / 2 : ℝ) * ∑ i : Fin n, (f_rev f s t (flip i x) - f_rev f s t x))) /
      f_rev f s t x ^ 2 := by
    have hL : -((1 / 2 : ℝ) * ∑ i : Fin n,
        f_rev f s t (flip i x) / f_rev f s t x *
          (P (r - t) g (flip i x) / f_rev f s t (flip i x) - P (r - t) g x / f_rev f s t x)) =
        ∑ i : Fin n, -((1 / 2 : ℝ) * (f_rev f s t (flip i x) / f_rev f s t x *
          (P (r - t) g (flip i x) / f_rev f s t (flip i x) - P (r - t) g x / f_rev f s t x))) := by
      rw [𝒥             , ← 𝒷                     ]
    have hR : (-((1 / 2 : ℝ) * ∑ i : Fin n, (P (r - t) g (flip i x) - P (r - t) g x)) * f_rev f s t x -
        P (r - t) g x * -((1 / 2 : ℝ) * ∑ i : Fin n, (f_rev f s t (flip i x) - f_rev f s t x))) /
      f_rev f s t x ^ 2 =
        ∑ i : Fin n, ((-(1 / 2 : ℝ) * (P (r - t) g (flip i x) - P (r - t) g x) * f_rev f s t x) -
          P (r - t) g x * (-(1 / 2 : ℝ) * (f_rev f s t (flip i x) - f_rev f s t x))) /
          f_rev f s t x ^ 2 := by
      rw [← 𝓏             ]
      congr 1
      symm
      rw [𝒴                     ]
      congr 1
      · rw [neg_mul, 𝒥             , 𝓀             , ← 𝒷                     ]
        apply 𝒦                rfl; intro i _; ring
      · rw [mul_neg, 𝒥             , 𝒥             , ← 𝒷                     ]
        apply 𝒦                rfl; intro i _; ring
    rw [hL, hR]
    apply 𝒦                rfl; intro i _
    field_simp [hne i, hne0]; ring
  exact hrhs.symm

lemma hasDerivAt_P_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (h : Cube n → ℝ) (x : Cube n) :
    HasDerivAt (fun u => P_rev f s u x h) (-L_rev f s t (fun z => P_rev f s t z h) x) t :=
  hasDerivAt_P_ratio hf hs ht (fun z => h z * P s f z) 2 x

lemma P_rev_at_two {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s : ℝ} (hs : 0 < s)
    (h : Cube n → ℝ) (x : Cube n) :
    P_rev f s 2 x h = h x := by
  unfold P_rev f_rev
  have h0 : (2 : ℝ) - 2 = 0 := by ring
  have hs0 : s + 2 - 2 = s := by ring
  rw [h0, hs0, P_zero]
  have hpos : P s f x ≠ 0 := ne_of_gt (P_pos hs hf x)
  field_simp [hpos]

lemma P_rev_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    {h : Cube n → ℝ} (hh : ∀ z, 0 ≤ h z) (x : Cube n) :
    0 ≤ P_rev f s t x h := by
  unfold P_rev
  exact div_nonneg (P_nonneg (by linarith) (fun z => mul_nonneg (hh z) (le_of_lt (P_pos hs hf z))) x)
    (le_of_lt (f_rev_pos hf hs ht x))

lemma hasDerivAt_H_zeta {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (zeta x : Cube n) :
    HasDerivAt (fun u => H_zeta f s u zeta x) (-L_rev f s t (H_zeta f s t zeta) x) t := by
  let g : Cube n → ℝ := fun w => if w = zeta then f zeta else 0
  have heq : ∀ u (z : Cube n), H_zeta f s u zeta z = P (s + 2 - u) g z / f_rev f s u z := by
    intro u z
    unfold H_zeta P heatKernel g
    simp only [ite_mul, zero_mul, 𝓰                 , 𝒽              , ite_true]
    congr 1; ring
  have h := hasDerivAt_P_ratio hf hs ht g (s + 2) x
  have h1 := h.congr_of_eventuallyEq (f₁ := fun u => H_zeta f s u zeta x)
    (𝓧                           fun u => heq u x)
  exact h1.congr_deriv (by
    congr 1; unfold L_rev; congr 1; apply 𝒦                rfl; intro i _
    rw [heq t (flip i x), heq t x])

lemma sum_H_zeta {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (x : Cube n) :
    ∑ zeta : Cube n, H_zeta f s t zeta x = 1 := by
  unfold H_zeta
  rw [← 𝓏             ]
  have hnum : ∑ zeta : Cube n, (2 : ℝ) ^ (-(n : ℤ)) * f zeta * heatKernel (s + 2 - t) x zeta =
      f_rev f s t x := by
    unfold f_rev P heatKernel
    rw [𝒥             ]
    apply 𝒦                rfl; intro zeta _; ring
  rw [hnum, div_self (ne_of_gt (f_rev_pos hf hs ht x))]

lemma H_zeta_pos {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (zeta x : Cube n) : 0 < H_zeta f s t zeta x := by
  unfold H_zeta
  exact div_pos (mul_pos (mul_pos (by positivity) (hf zeta)) (heatKernel_pos (by linarith) x zeta))
    (f_rev_pos hf hs ht x)

lemma H_zeta_ratio_mul_Y {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (zeta x : Cube n) (i : Fin n) :
    (H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x) * Y_rev f s i t x = lam_t s t zeta x i := by
  unfold H_zeta Y_rev lam_t
  have hpos1 : f_rev f s t x ≠ 0 := ne_of_gt (f_rev_pos hf hs ht x)
  have hpos2 : f_rev f s t (flip i x) ≠ 0 := ne_of_gt (f_rev_pos hf hs ht (flip i x))
  have hfpos : f zeta ≠ 0 := ne_of_gt (hf zeta)
  have h2ne : (2 : ℝ) ^ (-(n : ℤ)) ≠ 0 := by positivity
  have hsplit : ∀ z : Cube n,
      heatKernel (s + 2 - t) z zeta =
      (1 + rho_t s t * sgn (z i) * sgn (zeta i)) *
        ∏ j ∈ 𝒳.erase           i, (1 + rho_t s t * sgn (z j) * sgn (zeta j)) := by
    intro z; unfold heatKernel; simp_rw [← rho_t_eq_exp s t]
    rw [← 𝓪                     𝒳           _ (𝒽               i)]
  have hrest :
      ∏ j ∈ 𝒳.erase           i, (1 + rho_t s t * sgn (flip i x j) * sgn (zeta j)) =
      ∏ j ∈ 𝒳.erase           i, (1 + rho_t s t * sgn (x j) * sgn (zeta j)) :=
    𝓋                 rfl fun j hj => by rw [flip_sgn_ne (𝓒                      hj)]
  have hr0 : 0 < rho_t s t := mul_pos (a_param_pos s) (gamma_t_pos t)
  have hr1 : rho_t s t < 1 := by
    unfold rho_t
    have := a_param_lt_one hs; have := gamma_t_le_one ht; nlinarith [a_param_pos s, gamma_t_pos t]
  have hprod_ne : ∏ j ∈ 𝒳.erase           i, (1 + rho_t s t * sgn (x j) * sgn (zeta j)) ≠ 0 := by
    apply 𝔷.mpr                      ; intro j _
    cases x j <;> cases zeta j <;> simp [sgn] <;> linarith
  have hfac_ne : 1 + rho_t s t * sgn (x i) * sgn (zeta i) ≠ 0 := by
    cases x i <;> cases zeta i <;> simp [sgn] <;> linarith
  rw [hsplit (flip i x), hsplit x, hrest, flip_sgn_eq]
  field_simp [hpos1, hpos2, hfpos, h2ne, hprod_ne, hfac_ne]
  ring

lemma lam_t_bounds {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2) (zeta x : Cube n) (i : Fin n) :
    (kap_param s)⁻¹ ≤ lam_t s t zeta x i ∧ lam_t s t zeta x i ≤ kap_param s := by
  unfold lam_t kap_param
  have ha0 := a_param_pos s
  have ha1 := a_param_lt_one hs
  have hr0 : 0 < rho_t s t := mul_pos ha0 (gamma_t_pos t)
  have hra : rho_t s t ≤ a_param s := by
    unfold rho_t; nlinarith [gamma_t_le_one ht]
  rw [inv_div]
  cases x i <;> cases zeta i <;> simp only [sgn, 𝒱                 , ite_true, ite_false] <;> constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma m_vec_abs_le_one {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2) (x y zeta : Cube n) (i : Fin n) :
    |m_vec s t x y zeta i| ≤ 1 := by
  have ha0 := a_param_pos s
  have ha1 := a_param_lt_one hs
  have hg0 := gamma_t_pos t
  have hg1 := gamma_t_le_one ht
  have hden := denom_ag_pos hs ht
  have hat_nn : 0 ≤ at_fn s t := div_nonneg (mul_nonneg (le_of_lt hg0) (by nlinarith)) (le_of_lt hden)
  have hbt_nn : 0 ≤ bt_fn s t := div_nonneg (mul_nonneg (le_of_lt ha0) (by nlinarith)) (le_of_lt hden)
  have hsum_le : at_fn s t + bt_fn s t ≤ 1 := by
    unfold at_fn bt_fn
    rw [← add_div, div_le_one hden]
    nlinarith [mul_nonneg (show 0 ≤ 1 - a_param s by linarith) (show 0 ≤ 1 - gamma_t t by linarith)]
  unfold m_vec
  calc |at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)|
      ≤ |at_fn s t * sgn (y i)| + |bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)| := abs_add_le _ _
    _ = at_fn s t + bt_fn s t := by
        simp only [abs_mul, sgn_abs, abs_of_nonneg hat_nn, abs_of_nonneg hbt_nn, mul_one]
    _ ≤ 1 := hsum_le

lemma lam_bt_sq_le {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2) (x y zeta : Cube n) (i : Fin n) :
    lam_t s t zeta x i * bt_fn s t ^ 2 ≤
      (a_param s ^ 2 / (1 - a_param s ^ 2)) * (1 - m_vec s t x y zeta i ^ 2) := by
  have ha0 := a_param_pos s
  have ha1 := a_param_lt_one hs
  have hg0 := gamma_t_pos t
  have hg1 := gamma_t_le_one ht
  have h1a2 : 0 < 1 - a_param s ^ 2 := by nlinarith
  have h1g2 : 0 ≤ 1 - gamma_t t ^ 2 := by nlinarith
  have hden := denom_ag_pos hs ht
  have h1mag : 0 < 1 - a_param s * gamma_t t := by nlinarith
  have h1pag : 0 < 1 + a_param s * gamma_t t := by nlinarith
  have hmag_ne : 1 - a_param s * gamma_t t ≠ 0 := ne_of_gt h1mag
  have hpag_ne : 1 + a_param s * gamma_t t ≠ 0 := ne_of_gt h1pag
  have ha2_ne : 1 - a_param s ^ 2 ≠ 0 := ne_of_gt h1a2
  have hfac : 1 - a_param s ^ 2 * gamma_t t ^ 2 = (1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t) := by ring
  have hm_sq : m_vec s t x y zeta i ^ 2 =
      (at_fn s t + bt_fn s t * (sgn (x i) * sgn (zeta i))) ^ 2 := by
    unfold m_vec
    have hy2 : sgn (y i) ^ 2 = 1 := by rw [sq, sgn_sq]
    calc (at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2
        = sgn (y i) ^ 2 * (at_fn s t + bt_fn s t * (sgn (x i) * sgn (zeta i))) ^ 2 := by ring
      _ = _ := by rw [hy2, one_mul]
  rw [hm_sq]
  have hplus : at_fn s t + bt_fn s t = (gamma_t t + a_param s) / (1 + a_param s * gamma_t t) := by
    unfold at_fn bt_fn
    rw [← add_div, hfac, div_eq_div_iff (ne_of_gt (mul_pos h1mag h1pag)) hpag_ne]
    ring
  have hminus : at_fn s t - bt_fn s t = (gamma_t t - a_param s) / (1 - a_param s * gamma_t t) := by
    unfold at_fn bt_fn
    rw [← sub_div, hfac, div_eq_div_iff (ne_of_gt (mul_pos h1mag h1pag)) hmag_ne]
    ring
  have h1p : 1 - (at_fn s t + bt_fn s t) ^ 2 =
      (1 - a_param s ^ 2) * (1 - gamma_t t ^ 2) / (1 + a_param s * gamma_t t) ^ 2 := by
    rw [hplus, eq_div_iff (pow_ne_zero 2 hpag_ne), sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpag_ne)]; ring
  have h1m : 1 - (at_fn s t - bt_fn s t) ^ 2 =
      (1 - a_param s ^ 2) * (1 - gamma_t t ^ 2) / (1 - a_param s * gamma_t t) ^ 2 := by
    rw [hminus, eq_div_iff (pow_ne_zero 2 hmag_ne), sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hmag_ne)]; ring
  have hbt_eq : bt_fn s t = a_param s * (1 - gamma_t t ^ 2) / ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t)) := by
    unfold bt_fn; rw [hfac]
  have hcase_p :
      (1 - a_param s * gamma_t t) / (1 + a_param s * gamma_t t) * bt_fn s t ^ 2 ≤
        a_param s ^ 2 / (1 - a_param s ^ 2) * (1 - (at_fn s t + bt_fn s t) ^ 2) := by
    rw [h1p, hbt_eq, ← sub_nonneg]
    have heq : a_param s ^ 2 / (1 - a_param s ^ 2) *
        ((1 - a_param s ^ 2) * (1 - gamma_t t ^ 2) / (1 + a_param s * gamma_t t) ^ 2) -
        (1 - a_param s * gamma_t t) / (1 + a_param s * gamma_t t) *
        (a_param s * (1 - gamma_t t ^ 2) / ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t))) ^ 2 =
        a_param s ^ 2 * (1 - gamma_t t ^ 2) * (gamma_t t ^ 2 * (1 - a_param s ^ 2)) /
        ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t) ^ 3) := by
      field_simp; ring
    rw [heq]; positivity
  have hcase_m :
      (1 + a_param s * gamma_t t) / (1 - a_param s * gamma_t t) * bt_fn s t ^ 2 ≤
        a_param s ^ 2 / (1 - a_param s ^ 2) * (1 - (at_fn s t - bt_fn s t) ^ 2) := by
    rw [h1m, hbt_eq, ← sub_nonneg]
    have heq : a_param s ^ 2 / (1 - a_param s ^ 2) *
        ((1 - a_param s ^ 2) * (1 - gamma_t t ^ 2) / (1 - a_param s * gamma_t t) ^ 2) -
        (1 + a_param s * gamma_t t) / (1 - a_param s * gamma_t t) *
        (a_param s * (1 - gamma_t t ^ 2) / ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t))) ^ 2 =
        a_param s ^ 2 * (1 - gamma_t t ^ 2) * (gamma_t t ^ 2 * (1 - a_param s ^ 2)) /
        ((1 - a_param s * gamma_t t) ^ 3 * (1 + a_param s * gamma_t t)) := by
      field_simp; ring
    rw [heq]; positivity
  cases hx : x i <;> cases hz : zeta i
  · have hlam : lam_t s t zeta x i = (1 - a_param s * gamma_t t) / (1 + a_param s * gamma_t t) := by
      unfold lam_t rho_t; simp [hx, hz, sgn]
    rw [hlam]; simp only [sgn, 𝒱                 , ↓reduceIte, mul_neg_one, neg_neg, mul_one]; exact hcase_p
  · have hlam : lam_t s t zeta x i = (1 + a_param s * gamma_t t) / (1 - a_param s * gamma_t t) := by
      unfold lam_t rho_t; simp [hx, hz, sgn]; ring
    rw [hlam]
    have hsub : at_fn s t + bt_fn s t * (sgn false * sgn true) = at_fn s t - bt_fn s t := by simp [sgn]; ring
    rw [hsub]; exact hcase_m
  · have hlam : lam_t s t zeta x i = (1 + a_param s * gamma_t t) / (1 - a_param s * gamma_t t) := by
      unfold lam_t rho_t; simp [hx, hz, sgn]; ring
    rw [hlam]
    have hsub : at_fn s t + bt_fn s t * (sgn true * sgn false) = at_fn s t - bt_fn s t := by simp [sgn]; ring
    rw [hsub]; exact hcase_m
  · have hlam : lam_t s t zeta x i = (1 - a_param s * gamma_t t) / (1 + a_param s * gamma_t t) := by
      unfold lam_t rho_t; simp [hx, hz, sgn]
    rw [hlam]; simp only [sgn, ↓reduceIte, mul_one]; exact hcase_p

lemma q_zeta_flip_y {n : ℕ} (s : ℝ) (phi : Cube n → ℝ) (t : ℝ) (zeta x y : Cube n) (i : Fin n) :
    q_zeta s phi t zeta x (flip i y) - q_zeta s phi t zeta x y =
      -2 * (at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) *
        mldiff phi i (m_vec s t x y zeta) := by
  unfold q_zeta
  have hupd : m_vec s t x (flip i y) zeta =
      𝒻               (m_vec s t x y zeta) i (-m_vec s t x y zeta i) := by
    ext j
    by_cases hj : j = i
    · subst hj; unfold m_vec; simp [flip_sgn_eq]; ring
    · unfold m_vec; simp [flip_sgn_ne hj, hj]
  have hself : m_vec s t x y zeta = 𝒻               (m_vec s t x y zeta) i (m_vec s t x y zeta i) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  conv_lhs => rw [hupd]; arg 2; rw [hself]
  rw [mlext_update_sub]
  unfold m_vec; ring

lemma q_zeta_flip_xy_y {n : ℕ} (s : ℝ) (phi : Cube n → ℝ) (t : ℝ) (zeta x y : Cube n) (i : Fin n) :
    q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta (flip i x) y =
      -2 * (at_fn s t * sgn (y i) - bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) *
        mldiff phi i (m_vec s t x y zeta) := by
  rw [q_zeta_flip_y]
  have hdiff : mldiff phi i (m_vec s t (flip i x) y zeta) = mldiff phi i (m_vec s t x y zeta) :=
    mldiff_congr_ne phi i fun j hj => by unfold m_vec; rw [flip_sgn_ne hj]
  rw [hdiff, flip_sgn_eq]; ring

lemma q_zeta_flip_xy {n : ℕ} (s : ℝ) (phi : Cube n → ℝ) (t : ℝ) (zeta x y : Cube n) (i : Fin n) :
    q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta x y =
      -2 * at_fn s t * sgn (y i) * mldiff phi i (m_vec s t x y zeta) := by
  unfold q_zeta
  have hupd : m_vec s t (flip i x) (flip i y) zeta =
      𝒻               (m_vec s t x y zeta) i
        (-at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) := by
    ext j
    by_cases hj : j = i
    · subst hj; unfold m_vec; simp [flip_sgn_eq]
    · unfold m_vec; simp [flip_sgn_ne hj, hj]
  have hself : m_vec s t x y zeta = 𝒻               (m_vec s t x y zeta) i (m_vec s t x y zeta i) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  conv_lhs => rw [hupd]; arg 2; rw [hself]
  rw [mlext_update_sub]
  unfold m_vec; ring

lemma hasDerivAt_m_vec {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2) (x y zeta : Cube n) (i : Fin n) :
    HasDerivAt (fun u => m_vec s u x y zeta i)
      (lam_t s t zeta x i * at_fn s t * sgn (y i)) t := by
  have hg : HasDerivAt gamma_t (gamma_t t) t := by
    unfold gamma_t
    exact ((𝓃                   (t - 2)).comp t
      ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t (2 : ℝ)))).congr_deriv (by ring)
  have hden := denom_ag_pos hs ht
  have ha0 := a_param_pos s
  have ha1 := a_param_lt_one hs
  have hg0 := gamma_t_pos t
  have hg1 := gamma_t_le_one ht
  have h1mag : 0 < 1 - a_param s * gamma_t t := by nlinarith
  have h1pag : 0 < 1 + a_param s * gamma_t t := by nlinarith
  have hd_den : HasDerivAt (fun u => 1 - a_param s ^ 2 * gamma_t u ^ 2)
      (-2 * a_param s ^ 2 * gamma_t t ^ 2) t := by
    have h1 := (hg.fun_pow 2).const_mul (a_param s ^ 2)
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub h1).congr_deriv (by ring)
  have hd_at : HasDerivAt (at_fn s)
      (gamma_t t * (1 - a_param s ^ 2) * (1 + a_param s ^ 2 * gamma_t t ^ 2) /
        (1 - a_param s ^ 2 * gamma_t t ^ 2) ^ 2) t := by
    unfold at_fn
    have hnum := hg.mul_const (1 - a_param s ^ 2)
    exact (hnum.fun_div hd_den (ne_of_gt hden)).congr_deriv (by
      field_simp [ne_of_gt hden]; ring)
  have hd_bt : HasDerivAt (bt_fn s)
      (-2 * a_param s * gamma_t t ^ 2 * (1 - a_param s ^ 2) /
        (1 - a_param s ^ 2 * gamma_t t ^ 2) ^ 2) t := by
    unfold bt_fn
    have hnum := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hg.fun_pow 2)).const_mul (a_param s)
    exact (hnum.fun_div hd_den (ne_of_gt hden)).congr_deriv (by
      field_simp [ne_of_gt hden]; ring)
  unfold m_vec
  have hcomb := (hd_at.mul_const (sgn (y i))).fun_add
    (((hd_bt.mul_const (sgn (x i))).mul_const (sgn (y i))).mul_const (sgn (zeta i)))
  refine hcomb.congr_deriv ?_
  have hfac : 1 - a_param s ^ 2 * gamma_t t ^ 2 = (1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t) := by ring
  have hmag_ne : 1 - a_param s * gamma_t t ≠ 0 := ne_of_gt h1mag
  have hpag_ne : 1 + a_param s * gamma_t t ≠ 0 := ne_of_gt h1pag
  have hne2 : ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hmag_ne hpag_ne)
  have hcase_p :
      gamma_t t * (1 - a_param s ^ 2) * (1 + a_param s ^ 2 * gamma_t t ^ 2) /
        ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t)) ^ 2 +
      -2 * a_param s * gamma_t t ^ 2 * (1 - a_param s ^ 2) /
        ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t)) ^ 2 =
      (1 - a_param s * gamma_t t) / (1 + a_param s * gamma_t t) *
        (gamma_t t * (1 - a_param s ^ 2) / ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t))) := by
    rw [← add_div, div_mul_div_comm, div_eq_div_iff hne2 (mul_ne_zero hpag_ne (mul_ne_zero hmag_ne hpag_ne))]; ring
  have hcase_m :
      gamma_t t * (1 - a_param s ^ 2) * (1 + a_param s ^ 2 * gamma_t t ^ 2) /
        ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t)) ^ 2 -
      -2 * a_param s * gamma_t t ^ 2 * (1 - a_param s ^ 2) /
        ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t)) ^ 2 =
      (1 + a_param s * gamma_t t) / (1 - a_param s * gamma_t t) *
        (gamma_t t * (1 - a_param s ^ 2) / ((1 - a_param s * gamma_t t) * (1 + a_param s * gamma_t t))) := by
    rw [← sub_div, div_mul_div_comm, div_eq_div_iff hne2 (mul_ne_zero hmag_ne (mul_ne_zero hmag_ne hpag_ne))]; ring
  unfold lam_t at_fn rho_t
  rw [hfac]
  cases hx : x i <;> cases hy : y i <;> cases hz : zeta i <;>
    simp only [sgn, 𝒱                 , ↓reduceIte, mul_one, mul_neg_one, neg_neg] <;>
    (try (rw [show (1 : ℝ) + -(a_param s * gamma_t t) = 1 - a_param s * gamma_t t by ring])) <;>
    (try (rw [show (1 : ℝ) - -(a_param s * gamma_t t) = 1 + a_param s * gamma_t t by ring])) <;>
    (first | linear_combination hcase_p | linear_combination -hcase_p
           | linear_combination hcase_m | linear_combination -hcase_m)

lemma hasDerivAt_q_zeta {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (phi : Cube n → ℝ) (zeta x y : Cube n) :
    HasDerivAt (fun u => q_zeta s phi u zeta x y)
      (-L0_cond s t zeta (q_zeta s phi t zeta) x y) t := by
  have h : HasDerivAt (fun u => q_zeta s phi u zeta x y)
      (∑ i : Fin n, lam_t s t zeta x i * at_fn s t * sgn (y i) * mldiff phi i (m_vec s t x y zeta)) t :=
    hasDerivAt_mlext phi (fun i => hasDerivAt_m_vec hs ht x y zeta i)
  refine h.congr_deriv ?_
  unfold L0_cond
  simp_rw [q_zeta_flip_xy]
  rw [𝒥             , ← 𝒷                     ]
  apply 𝒦                rfl; intro i _; ring

lemma hasDerivAt_q_zeta_sq {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (phi : Cube n → ℝ) (zeta x y : Cube n) :
    HasDerivAt (fun u => q_zeta s phi u zeta x y ^ 2)
      (-L0_cond s t zeta (fun x' y' => q_zeta s phi t zeta x' y' ^ 2) x y +
        2 * at_fn s t ^ 2 * ∑ i : Fin n, lam_t s t zeta x i * mldiff phi i (m_vec s t x y zeta) ^ 2) t := by
  have hq := hasDerivAt_q_zeta hs ht phi zeta x y
  refine (hq.fun_pow 2).congr_deriv ?_
  unfold L0_cond
  simp_rw [𝒥             ]
  rw [← 𝒷                     , ← 𝒷                     , ← 𝒬                     , 𝒥             ]
  apply 𝒦                rfl; intro i _
  have hdiff := q_zeta_flip_xy s phi t zeta x y i
  have hsq : q_zeta s phi t zeta (flip i x) (flip i y) ^ 2 - q_zeta s phi t zeta x y ^ 2 =
      2 * q_zeta s phi t zeta x y * (q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta x y) +
      (q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta x y) ^ 2 := by ring
  rw [hsq, hdiff]
  have hsgn2 : sgn (y i) ^ 2 = 1 := by rw [sq, sgn_sq]
  have : (-2 * at_fn s t * sgn (y i) * mldiff phi i (m_vec s t x y zeta)) ^ 2 =
      4 * at_fn s t ^ 2 * mldiff phi i (m_vec s t x y zeta) ^ 2 := by
    calc _ = 4 * at_fn s t ^ 2 * sgn (y i) ^ 2 * mldiff phi i (m_vec s t x y zeta) ^ 2 := by ring
      _ = _ := by rw [hsgn2]; ring
  rw [this]; ring

/-- Product-rule helper for synchronized generator L0_sync on H_zeta(x) * g(x, y). -/
lemma L0_sync_H_mul {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (zeta x y : Cube n) (g : Cube n → Cube n → ℝ) :
    L0_sync f s t (fun x' y' => H_zeta f s t zeta x' * g x' y') x y =
      g x y * L_rev f s t (H_zeta f s t zeta) x +
      H_zeta f s t zeta x * L0_cond s t zeta g x y := by
  unfold L0_sync L_rev L0_cond
  rw [𝒥             , 𝒥             , 𝒥             , 𝒥             , 𝒥             ,
      ← 𝒬                     ]
  apply 𝒦                rfl; intro i _
  have hHpos : H_zeta f s t zeta x ≠ 0 := ne_of_gt (H_zeta_pos hf hs ht zeta x)
  have hlam := H_zeta_ratio_mul_Y hf hs ht zeta x i
  have hmul : H_zeta f s t zeta (flip i x) * Y_rev f s i t x =
      H_zeta f s t zeta x * lam_t s t zeta x i := by
    rw [← hlam]; field_simp [hHpos]
  calc (1 / 2 : ℝ) * (Y_rev f s i t x * (H_zeta f s t zeta (flip i x) * g (flip i x) (flip i y) - H_zeta f s t zeta x * g x y))
      = (1 / 2 : ℝ) * (g x y * (Y_rev f s i t x * (H_zeta f s t zeta (flip i x) - H_zeta f s t zeta x)) +
          (H_zeta f s t zeta (flip i x) * Y_rev f s i t x) * (g (flip i x) (flip i y) - g x y)) := by ring
    _ = _ := by rw [hmul]; ring

lemma hasDerivAt_U_bridge {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (phi : Cube n → ℝ) (x y : Cube n) :
    HasDerivAt (fun u => U_bridge f s phi u x y) (-L0_sync f s t (U_bridge f s phi t) x y) t := by
  unfold U_bridge
  have hterm : ∀ zeta : Cube n,
      HasDerivAt (fun u => H_zeta f s u zeta x * q_zeta s phi u zeta x y)
        (-L0_sync f s t (fun x' y' => H_zeta f s t zeta x' * q_zeta s phi t zeta x' y') x y) t := by
    intro zeta
    have hH := hasDerivAt_H_zeta hf hs ht zeta x
    have hq := hasDerivAt_q_zeta hs ht phi zeta x y
    refine (hH.fun_mul hq).congr_deriv ?_
    rw [L0_sync_H_mul hf hs ht zeta x y (q_zeta s phi t zeta)]; ring
  refine (HasDerivAt.fun_sum fun zeta _ => hterm zeta).congr_deriv ?_
  unfold L0_sync
  rw [𝒥             , ← 𝒷                     ]
  simp_rw [𝒥             , ← 𝒷                     ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro i _
  rw [← 𝒴                     , 𝒥             , 𝒥             , ← 𝒷                     ]

lemma hasDerivAt_Q_bridge {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (phi : Cube n → ℝ) (x y : Cube n) :
    HasDerivAt (fun u => Q_bridge f s phi u x y)
      (-L0_sync f s t (Q_bridge f s phi t) x y +
        2 * at_fn s t ^ 2 * ∑ zeta : Cube n, H_zeta f s t zeta x *
          ∑ i : Fin n, lam_t s t zeta x i * mldiff phi i (m_vec s t x y zeta) ^ 2) t := by
  unfold Q_bridge
  have hterm : ∀ zeta : Cube n,
      HasDerivAt (fun u => H_zeta f s u zeta x * q_zeta s phi u zeta x y ^ 2)
        (-L0_sync f s t (fun x' y' => H_zeta f s t zeta x' * q_zeta s phi t zeta x' y' ^ 2) x y +
          2 * at_fn s t ^ 2 * (H_zeta f s t zeta x *
            ∑ i : Fin n, lam_t s t zeta x i * mldiff phi i (m_vec s t x y zeta) ^ 2)) t := by
    intro zeta
    have hH := hasDerivAt_H_zeta hf hs ht zeta x
    have hq2 := hasDerivAt_q_zeta_sq hs ht phi zeta x y
    refine (hH.fun_mul hq2).congr_deriv ?_
    rw [L0_sync_H_mul hf hs ht zeta x y (fun x' y' => q_zeta s phi t zeta x' y' ^ 2)]; ring
  refine (HasDerivAt.fun_sum fun zeta _ => hterm zeta).congr_deriv ?_
  rw [𝒬                     , ← 𝒥             ]
  congr 1
  unfold L0_sync
  rw [𝒥             , ← 𝒷                     ]
  simp_rw [𝒥             , ← 𝒷                     ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro i _
  rw [← 𝒴                     , 𝒥             , 𝒥             , ← 𝒷                     ]

lemma U_bridge_at_two {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s : ℝ} (hs : 0 < s)
    (phi : Cube n → ℝ) (x y : Cube n) :
    U_bridge f s phi 2 x y = phi y := by
  unfold U_bridge q_zeta
  have hm : ∀ zeta : Cube n, m_vec s 2 x y zeta = fun i => sgn (y i) := by
    intro zeta; ext i; unfold m_vec at_fn bt_fn gamma_t
    have h1a2 : 1 - a_param s ^ 2 ≠ 0 := by
      have := a_param_pos s; have := a_param_lt_one hs; nlinarith
    simp only [sub_self, 𝔀            , one_pow, mul_one, one_mul, sub_self, mul_zero, zero_div,
      zero_mul, add_zero]
    rw [div_self h1a2, one_mul]
  simp_rw [hm, mlext_at_sgn, ← 𝓀             , sum_H_zeta hf hs (le_refl 2) x, one_mul]

lemma U_bridge_diag {n : ℕ} {f : Cube n → ℝ} (_hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (phi : Cube n → ℝ) (x : Cube n) :
    U_bridge f s phi t x x = P_rev f s t x phi := by
  unfold U_bridge H_zeta q_zeta mlext P_rev P
  have hden := denom_ag_pos hs ht
  have hfac : ∀ (w zeta : Cube n) (i : Fin n),
      (1 + rho_t s t * sgn (x i) * sgn (zeta i)) * (1 + sgn (w i) * m_vec s t x x zeta i) =
      (1 + gamma_t t * sgn (x i) * sgn (w i)) * (1 + a_param s * sgn (w i) * sgn (zeta i)) := by
    intro w zeta i
    unfold m_vec at_fn bt_fn rho_t
    have hx2 : sgn (x i) * sgn (x i) = 1 := sgn_sq _
    cases x i <;> cases w i <;> cases zeta i <;>
      simp only [sgn, 𝒱                 , ite_true, ite_false] <;>
      (field_simp [ne_of_gt hden]; ring)
  have hkern : ∀ w zeta : Cube n,
      heatKernel (s + 2 - t) x zeta * ∏ i : Fin n, (1 + sgn (w i) * m_vec s t x x zeta i) =
      heatKernel (2 - t) x w * heatKernel s w zeta := by
    intro w zeta
    unfold heatKernel
    rw [← 𝓥                      , ← 𝓥                      ]
    apply 𝓋                 rfl; intro i _
    have h1 : 𝒞        (-(s + 2 - t)) = rho_t s t := (rho_t_eq_exp s t).symm
    have h2 : 𝒞        (-(2 - t)) = gamma_t t := by unfold gamma_t; congr 1; ring
    have h3 : 𝒞        (-s) = a_param s := rfl
    rw [h1, h2, h3]
    exact hfac w zeta i
  simp_rw [div_mul_eq_mul_div, ← 𝓏             ]
  congr 1
  simp_rw [𝒥             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro w _
  rw [𝓀             , 𝒥             ]
  apply 𝒦                rfl; intro zeta _
  have := hkern w zeta
  unfold heatKernel at this
  calc (2 : ℝ) ^ (-(n : ℤ)) * f zeta * heatKernel (s + 2 - t) x zeta *
        ((2 : ℝ) ^ (-(n : ℤ)) * (phi w * ∏ i : Fin n, (1 + sgn (w i) * m_vec s t x x zeta i)))
      = (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) * phi w * f zeta *
          ((∏ i : Fin n, (1 + 𝒞        (-(s + 2 - t)) * sgn (x i) * sgn (zeta i))) *
            ∏ i : Fin n, (1 + sgn (w i) * m_vec s t x x zeta i)) := by unfold heatKernel; ring
    _ = (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) * phi w * f zeta *
          ((∏ i : Fin n, (1 + 𝒞        (-(2 - t)) * sgn (x i) * sgn (w i))) *
            ∏ i : Fin n, (1 + 𝒞        (-s) * sgn (w i) * sgn (zeta i))) := by rw [this]
    _ = _ := by ring

/-! ### Stage 2B.1: Elementary Lipschitz Closure & Uniform Taylor Bounds -/

def IsLipOn (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t1 ∈ Set.Icc a b, ∀ t2 ∈ Set.Icc a b, |g t1 - g t2| ≤ L * |t1 - t2|

lemma IsLipOn.const (c a b : ℝ) : IsLipOn (fun _ => c) a b :=
  ⟨0, le_refl 0, fun _ _ _ _ => by simp⟩

lemma IsLipOn.bdd {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : IsLipOn g a b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc a b, |g t| ≤ B := by
  obtain ⟨L, hL, hlip⟩ := hg
  refine ⟨|g a| + L * (b - a), add_nonneg (abs_nonneg _) (mul_nonneg hL (by linarith)), ?_⟩
  intro t ht
  have h1 := hlip t ht a ⟨le_refl a, hab⟩
  have h2 : |t - a| ≤ b - a := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have h3 : |g t| - |g a| ≤ |g t - g a| := abs_sub_abs_le_abs_sub (g t) (g a)
  nlinarith

lemma IsLipOn.add {f g : ℝ → ℝ} {a b : ℝ} (hf : IsLipOn f a b) (hg : IsLipOn g a b) :
    IsLipOn (fun t => f t + g t) a b := by
  obtain ⟨Lf, hLf, hlf⟩ := hf
  obtain ⟨Lg, hLg, hlg⟩ := hg
  refine ⟨Lf + Lg, add_nonneg hLf hLg, fun t1 ht1 t2 ht2 => ?_⟩
  have h1 := hlf t1 ht1 t2 ht2
  have h2 := hlg t1 ht1 t2 ht2
  calc |f t1 + g t1 - (f t2 + g t2)|
      = |(f t1 - f t2) + (g t1 - g t2)| := by ring_nf
    _ ≤ |f t1 - f t2| + |g t1 - g t2| := abs_add_le _ _
    _ ≤ (Lf + Lg) * |t1 - t2| := by linarith

lemma IsLipOn.neg {f : ℝ → ℝ} {a b : ℝ} (hf : IsLipOn f a b) :
    IsLipOn (fun t => -f t) a b := by
  obtain ⟨L, hL, hl⟩ := hf
  refine ⟨L, hL, fun t1 ht1 t2 ht2 => ?_⟩
  rw [show -f t1 - -f t2 = -(f t1 - f t2) by ring, abs_neg]
  exact hl t1 ht1 t2 ht2

lemma IsLipOn.sub {f g : ℝ → ℝ} {a b : ℝ} (hf : IsLipOn f a b) (hg : IsLipOn g a b) :
    IsLipOn (fun t => f t - g t) a b := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsLipOn.const_mul {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hf : IsLipOn f a b) :
    IsLipOn (fun t => c * f t) a b := by
  obtain ⟨L, hL, hl⟩ := hf
  refine ⟨|c| * L, mul_nonneg (abs_nonneg c) hL, fun t1 ht1 t2 ht2 => ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl t1 ht1 t2 ht2) (abs_nonneg c)

lemma IsLipOn.mul {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IsLipOn f a b) (hg : IsLipOn g a b) :
    IsLipOn (fun t => f t * g t) a b := by
  obtain ⟨Bf, hBf, hbf⟩ := IsLipOn.bdd hab hf
  obtain ⟨Bg, hBg, hbg⟩ := IsLipOn.bdd hab hg
  obtain ⟨Lf, hLf, hlf⟩ := hf
  obtain ⟨Lg, hLg, hlg⟩ := hg
  refine ⟨Bf * Lg + Bg * Lf, by positivity, fun t1 ht1 t2 ht2 => ?_⟩
  have h1 := hlf t1 ht1 t2 ht2
  have h2 := hlg t1 ht1 t2 ht2
  have hb1 := hbf t1 ht1
  have hb2 := hbg t2 ht2
  calc |f t1 * g t1 - f t2 * g t2|
      = |f t1 * (g t1 - g t2) + (f t1 - f t2) * g t2| := by ring_nf
    _ ≤ |f t1 * (g t1 - g t2)| + |(f t1 - f t2) * g t2| := abs_add_le _ _
    _ = |f t1| * |g t1 - g t2| + |f t1 - f t2| * |g t2| := by rw [abs_mul, abs_mul]
    _ ≤ Bf * (Lg * |t1 - t2|) + (Lf * |t1 - t2|) * Bg := by
        apply add_le_add
        · exact mul_le_mul hb1 h2 (abs_nonneg _) hBf
        · exact mul_le_mul h1 hb2 (abs_nonneg _) (mul_nonneg hLf (abs_nonneg _))
    _ = (Bf * Lg + Bg * Lf) * |t1 - t2| := by ring

lemma IsLipOn.inv {g : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c) (hge : ∀ t ∈ Set.Icc a b, c ≤ g t)
    (hg : IsLipOn g a b) : IsLipOn (fun t => (g t)⁻¹) a b := by
  obtain ⟨L, hL, hl⟩ := hg
  refine ⟨L / c ^ 2, by positivity, fun t1 ht1 t2 ht2 => ?_⟩
  have h1 : 0 < g t1 := lt_of_lt_of_le hc (hge t1 ht1)
  have h2 : 0 < g t2 := lt_of_lt_of_le hc (hge t2 ht2)
  have hsub : (g t1)⁻¹ - (g t2)⁻¹ = (g t2 - g t1) / (g t1 * g t2) := by
    field_simp [ne_of_gt h1, ne_of_gt h2]
  rw [hsub, abs_div, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
  have hprod : c ^ 2 ≤ g t1 * g t2 := by nlinarith [hge t1 ht1, hge t2 ht2]
  have hnum := hl t1 ht1 t2 ht2
  calc |g t1 - g t2| / (g t1 * g t2)
      ≤ |g t1 - g t2| / c ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    _ ≤ (L * |t1 - t2|) / c ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = L / c ^ 2 * |t1 - t2| := by ring

lemma IsLipOn.div {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hge : ∀ t ∈ Set.Icc a b, c ≤ g t) (hf : IsLipOn f a b) (hg : IsLipOn g a b) :
    IsLipOn (fun t => f t / g t) a b := by
  simpa [div_eq_mul_inv] using hf.mul hab (hg.inv hc hge)

lemma IsLipOn.of_hasDerivAt_bound {g g' : ℝ → ℝ} {a b B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Set.Icc a b, |g' t| ≤ B) : IsLipOn g a b := by
  refine ⟨B, hB, fun t1 ht1 t2 ht2 => ?_⟩
  rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
  · have hsub : Set.Icc t1 t2 ⊆ Set.Icc a b := fun x hx => ⟨le_trans ht1.1 hx.1, le_trans hx.2 ht2.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have heq : g t2 - g t1 = g' c * (t2 - t1) := by
      rw [hsl, div_mul_cancel₀ _ (by linarith)]
    rw [show g t1 - g t2 = -(g t2 - g t1) by ring, abs_neg, heq, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hb c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)) (abs_nonneg _)
  · simp
  · have hsub : Set.Icc t2 t1 ⊆ Set.Icc a b := fun x hx => ⟨le_trans ht2.1 hx.1, le_trans hx.2 ht1.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have heq : g t1 - g t2 = g' c * (t1 - t2) := by
      rw [hsl, div_mul_cancel₀ _ (by linarith)]
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)) (abs_nonneg _)

lemma IsLipOn.exp {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : IsLipOn g a b) :
    IsLipOn (fun t => 𝒞        (g t)) a b := by
  obtain ⟨B, hB, hb⟩ := IsLipOn.bdd hab hg
  obtain ⟨L, hL, hl⟩ := hg
  refine ⟨𝒞        B * L, mul_nonneg (le_of_lt (𝒰            B)) hL, fun t1 ht1 t2 ht2 => ?_⟩
  have hexp_lip : ∀ u v : ℝ, u ≤ B → v ≤ B → |𝒞        u - 𝒞        v| ≤ 𝒞        B * |u - v| := by
    intro u v hu hv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope 𝒞        𝒞        hlt
        (fun x _ => (𝓃                   x).continuousAt.continuousWithinAt)
        (fun x _ => 𝓃                   x)
      have heq : 𝒞        v - 𝒞        u = 𝒞        c * (v - u) := by
        rw [hsl, div_mul_cancel₀ _ (by linarith)]
      rw [show 𝒞        u - 𝒞        v = -(𝒞        v - 𝒞        u) by ring, abs_neg, heq, abs_mul,
          abs_of_pos (𝒰            c), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (𝓉.mpr               (le_trans (le_of_lt hc.2) hv)) (abs_nonneg _)
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope 𝒞        𝒞        hgt
        (fun x _ => (𝓃                   x).continuousAt.continuousWithinAt)
        (fun x _ => 𝓃                   x)
      have heq : 𝒞        u - 𝒞        v = 𝒞        c * (u - v) := by
        rw [hsl, div_mul_cancel₀ _ (by linarith)]
      rw [heq, abs_mul, abs_of_pos (𝒰            c)]
      exact mul_le_mul_of_nonneg_right (𝓉.mpr               (le_trans (le_of_lt hc.2) hu)) (abs_nonneg _)
  have h1 := hexp_lip (g t1) (g t2) (le_trans (le_abs_self _) (hb t1 ht1)) (le_trans (le_abs_self _) (hb t2 ht2))
  rw [mul_assoc]
  exact le_trans h1 (mul_le_mul_of_nonneg_left (hl t1 ht1 t2 ht2) (le_of_lt (𝒰            B)))

lemma IsLipOn.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IsLipOn (f i) a b) :
    IsLipOn (fun t => ∑ i ∈ S, f i t) a b := by
  classical
  induction S using 𝔖                   with
  | empty => simpa using IsLipOn.const 0 a b
  | @insert x s hxs ih =>
    have h1 := hf x (𝔑                      x s)
    have h2 := ih fun i hi => hf i (𝔊                        hi)
    simpa [𝔳                 hxs] using h1.add h2

lemma IsLipOn.prod {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ i ∈ S, IsLipOn (f i) a b) :
    IsLipOn (fun t => ∏ i ∈ S, f i t) a b := by
  classical
  induction S using 𝔖                   with
  | empty => simpa using IsLipOn.const 1 a b
  | @insert x s hxs ih =>
    have h1 := hf x (𝔑                      x s)
    have h2 := ih fun i hi => hf i (𝔊                        hi)
    simpa [𝔹                  hxs] using h1.mul hab h2

lemma taylor_err_of_lip_deriv {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hlip : IsLipOn g' a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t h : ℝ, a ≤ t → t + h ≤ b → 0 ≤ h →
      |g (t + h) - g t - h * g' t| ≤ M * h ^ 2 := by
  obtain ⟨M, hM, hl⟩ := hlip
  exact ⟨M, hM, fun t h ht hth hh => taylor_err_of_deriv_lip hd hl ⟨ht, by linarith⟩ ⟨by linarith, hth⟩ hh⟩

lemma f_rev_ge_const {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (x : Cube n) : (2 : ℝ) ^ (-(n : ℤ)) * f x ≤ f_rev f s t x := by
  unfold f_rev P
  have hterm : f x * 1 ≤ f x * heatKernel (s + 2 - t) x x := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hf x))
    unfold heatKernel
    have h1 : ∀ i : Fin n, (1 : ℝ) ≤ 1 + 𝒞        (-(s + 2 - t)) * sgn (x i) * sgn (x i) := by
      intro i; rw [mul_assoc, sgn_sq, mul_one]; linarith [𝒰            (-(s + 2 - t))]
    calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := 𝔸                   (fun _ _ => by norm_num) (fun i _ => h1 i)
  have hsum : f x * heatKernel (s + 2 - t) x x ≤ ∑ y : Cube n, f y * heatKernel (s + 2 - t) x y :=
    𝓅                    (fun y _ => mul_nonneg (le_of_lt (hf y)) (heatKernel_nonneg (by linarith) x y))
      (𝒽               x)
  have h2 : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  calc (2 : ℝ) ^ (-(n : ℤ)) * f x = (2 : ℝ) ^ (-(n : ℤ)) * (f x * 1) := by ring
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ y : Cube n, f y * heatKernel (s + 2 - t) x y :=
        mul_le_mul_of_nonneg_left (le_trans hterm hsum) h2

lemma isLipOn_P_sub {n : ℕ} (g : Cube n → ℝ) (r theta : ℝ) (htheta : theta ≤ 2) (x : Cube n) :
    IsLipOn (fun t => P (r - t) g x) theta 2 := by
  unfold P
  apply IsLipOn.const_mul
  apply IsLipOn.sum 𝒳          ; intro y _
  apply IsLipOn.const_mul
  apply IsLipOn.prod 𝒳           htheta; intro i _
  have hexp : IsLipOn (fun t => 𝒞        (-(r - t))) theta 2 := by
    have hlin : IsLipOn (fun t => -(r - t)) theta 2 :=
      ⟨1, by norm_num, fun t1 _ t2 _ => by rw [show -(r - t1) - -(r - t2) = t1 - t2 by ring, one_mul]⟩
    exact hlin.exp htheta
  have hmul : IsLipOn (fun t => 𝒞        (-(r - t)) * sgn (x i) * sgn (y i)) theta 2 := by
    have h1 := (hexp.const_mul (sgn (x i) * sgn (y i)))
    convert h1 using 1; ext t; ring
  exact (IsLipOn.const 1 theta 2).add hmul

lemma isLipOn_f_rev {n : ℕ} (f : Cube n → ℝ) (s theta : ℝ) (htheta : theta ≤ 2) (x : Cube n) :
    IsLipOn (fun t => f_rev f s t x) theta 2 :=
  isLipOn_P_sub f (s + 2) theta htheta x

lemma isLipOn_Y_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (htheta : theta ≤ 2) (i : Fin n) (x : Cube n) :
    IsLipOn (fun t => Y_rev f s i t x) theta 2 :=
  (isLipOn_f_rev f s theta htheta (flip i x)).div htheta
    (mul_pos (by positivity) (hf x)) (fun _ ht => f_rev_ge_const hf hs ht.2 x)
    (isLipOn_f_rev f s theta htheta x)

lemma isLipOn_S_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (htheta : theta ≤ 2) (i : Fin n) (x : Cube n) :
    IsLipOn (fun t => S_rev f s i t x) theta 2 := by
  have h1 := ((IsLipOn.const 1 theta 2).sub (isLipOn_Y_rev hf hs htheta i x)).const_mul (1 / 2 : ℝ)
  convert h1 using 1; ext t; unfold S_rev; ring

lemma isLipOn_F_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (_htheta : theta ≤ 2) (x : Cube n) :
    IsLipOn (fun t => F_rev f s t x) theta 2 := by
  apply IsLipOn.of_hasDerivAt_bound (g' := fun t => ∑ i : Fin n, S_rev f s i t x)
    (B := (n : ℝ) * kap_param s) (mul_nonneg (𝓁               n) (by linarith [kap_param_gt_one hs]))
  · intro t ht; exact hasDerivAt_F_rev hf hs ht.2 x
  · intro t ht
    calc |∑ i : Fin n, S_rev f s i t x|
        ≤ ∑ i : Fin n, |S_rev f s i t x| := 𝒸                         _ _
      _ ≤ ∑ _i : Fin n, kap_param s := by
          apply 𝒪                ; intro i _
          have hb := Y_rev_bounds hf hs ht.2 i x
          have hkap := kap_param_gt_one hs
          have h0 : 0 < Y_rev f s i t x := Y_rev_pos hf hs ht.2 i x
          unfold S_rev; rw [abs_le]; constructor <;> linarith
      _ = (n : ℝ) * kap_param s := by simp

lemma isLipOn_P_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (htheta : theta ≤ 2) (h : Cube n → ℝ) (x : Cube n) :
    IsLipOn (fun t => P_rev f s t x h) theta 2 :=
  (isLipOn_P_sub (fun z => h z * P s f z) 2 theta htheta x).div htheta
    (mul_pos (by positivity) (hf x)) (fun _ ht => f_rev_ge_const hf hs ht.2 x)
    (isLipOn_f_rev f s theta htheta x)

lemma isLipOn_H_zeta {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (htheta : theta ≤ 2) (zeta x : Cube n) :
    IsLipOn (fun t => H_zeta f s t zeta x) theta 2 := by
  let g : Cube n → ℝ := fun w => if w = zeta then f zeta else 0
  have heq : (fun t => H_zeta f s t zeta x) = fun t => P (s + 2 - t) g x / f_rev f s t x := by
    ext t; unfold H_zeta P heatKernel g
    simp only [ite_mul, zero_mul, 𝓰                 , 𝒽              , ite_true]
    congr 1; ring
  rw [heq]
  exact (isLipOn_P_sub g (s + 2) theta htheta x).div htheta
    (mul_pos (by positivity) (hf x)) (fun _ ht => f_rev_ge_const hf hs ht.2 x)
    (isLipOn_f_rev f s theta htheta x)

lemma isLipOn_gamma_t (theta : ℝ) (htheta : theta ≤ 2) : IsLipOn gamma_t theta 2 := by
  have hlin : IsLipOn (fun t => t - 2) theta 2 :=
    ⟨1, by norm_num, fun t1 _ t2 _ => by rw [show (t1 - 2) - (t2 - 2) = t1 - t2 by ring, one_mul]⟩
  exact hlin.exp htheta

lemma isLipOn_at_fn {s theta : ℝ} (hs : 0 < s) (htheta : theta ≤ 2) : IsLipOn (at_fn s) theta 2 := by
  have h1a2 : 0 < 1 - a_param s ^ 2 := by have := a_param_pos s; have := a_param_lt_one hs; nlinarith
  have hnum : IsLipOn (fun t => gamma_t t * (1 - a_param s ^ 2)) theta 2 := by
    simpa [mul_comm] using (isLipOn_gamma_t theta htheta).const_mul (1 - a_param s ^ 2)
  have hden : IsLipOn (fun t => 1 - a_param s ^ 2 * gamma_t t ^ 2) theta 2 := by
    have hg2 : IsLipOn (fun t => gamma_t t ^ 2) theta 2 := by
      simpa [sq] using (isLipOn_gamma_t theta htheta).mul htheta (isLipOn_gamma_t theta htheta)
    exact (IsLipOn.const 1 theta 2).sub (hg2.const_mul (a_param s ^ 2))
  exact hnum.div htheta h1a2 (fun t ht => by
    have hg0 := gamma_t_pos t; have hg1 := gamma_t_le_one ht.2
    have hg2 : gamma_t t ^ 2 ≤ 1 := by nlinarith
    have ha2 : 0 ≤ a_param s ^ 2 := sq_nonneg _
    nlinarith) hden

lemma isLipOn_bt_fn {s theta : ℝ} (hs : 0 < s) (htheta : theta ≤ 2) : IsLipOn (bt_fn s) theta 2 := by
  have h1a2 : 0 < 1 - a_param s ^ 2 := by have := a_param_pos s; have := a_param_lt_one hs; nlinarith
  have hg2 : IsLipOn (fun t => gamma_t t ^ 2) theta 2 := by
    simpa [sq] using (isLipOn_gamma_t theta htheta).mul htheta (isLipOn_gamma_t theta htheta)
  have hnum : IsLipOn (fun t => a_param s * (1 - gamma_t t ^ 2)) theta 2 :=
    ((IsLipOn.const 1 theta 2).sub hg2).const_mul (a_param s)
  have hden : IsLipOn (fun t => 1 - a_param s ^ 2 * gamma_t t ^ 2) theta 2 :=
    (IsLipOn.const 1 theta 2).sub (hg2.const_mul (a_param s ^ 2))
  exact hnum.div htheta h1a2 (fun t ht => by
    have hg0 := gamma_t_pos t; have hg1 := gamma_t_le_one ht.2
    have hg2 : gamma_t t ^ 2 ≤ 1 := by nlinarith
    have ha2 : 0 ≤ a_param s ^ 2 := sq_nonneg _
    nlinarith) hden

lemma isLipOn_lam_t {n : ℕ} {s theta : ℝ} (hs : 0 < s) (htheta : theta ≤ 2)
    (zeta x : Cube n) (i : Fin n) : IsLipOn (fun t => lam_t s t zeta x i) theta 2 := by
  have h1a : 0 < 1 - a_param s := by linarith [a_param_lt_one hs]
  have hr : IsLipOn (fun t => rho_t s t * sgn (x i) * sgn (zeta i)) theta 2 := by
    have h1 := (isLipOn_gamma_t theta htheta).const_mul (a_param s * sgn (x i) * sgn (zeta i))
    convert h1 using 1; ext t; unfold rho_t; ring
  exact ((IsLipOn.const 1 theta 2).sub hr).div htheta h1a (fun t ht => by
    have hr0 : 0 < rho_t s t := mul_pos (a_param_pos s) (gamma_t_pos t)
    have hra : rho_t s t ≤ a_param s := by unfold rho_t; nlinarith [a_param_pos s, gamma_t_le_one ht.2]
    cases x i <;> cases zeta i <;> simp [sgn] <;> linarith) ((IsLipOn.const 1 theta 2).add hr)

lemma isLipOn_m_vec {n : ℕ} {s theta : ℝ} (hs : 0 < s) (htheta : theta ≤ 2)
    (x y zeta : Cube n) (i : Fin n) : IsLipOn (fun t => m_vec s t x y zeta i) theta 2 := by
  have h1 : IsLipOn (fun t => at_fn s t * sgn (y i)) theta 2 := by
    simpa [mul_comm] using (isLipOn_at_fn hs htheta).const_mul (sgn (y i))
  have h2 : IsLipOn (fun t => bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) theta 2 := by
    have := (isLipOn_bt_fn hs htheta).const_mul (sgn (x i) * sgn (y i) * sgn (zeta i))
    convert this using 1; ext t; ring
  exact h1.add h2

lemma isLipOn_mldiff {n : ℕ} {s theta : ℝ} (hs : 0 < s) (htheta : theta ≤ 2)
    (phi : Cube n → ℝ) (i : Fin n) (x y zeta : Cube n) :
    IsLipOn (fun t => mldiff phi i (m_vec s t x y zeta)) theta 2 := by
  unfold mldiff
  apply IsLipOn.const_mul
  apply IsLipOn.sum 𝒳          ; intro w _
  apply IsLipOn.const_mul
  apply IsLipOn.prod (𝒳.erase           i) htheta; intro j _
  exact (IsLipOn.const 1 theta 2).add ((isLipOn_m_vec hs htheta x y zeta j).const_mul (sgn (w j)))

lemma isLipOn_q_zeta {n : ℕ} {s theta : ℝ} (hs : 0 < s) (htheta : theta ≤ 2)
    (phi : Cube n → ℝ) (zeta x y : Cube n) :
    IsLipOn (fun t => q_zeta s phi t zeta x y) theta 2 := by
  unfold q_zeta mlext
  apply IsLipOn.const_mul
  apply IsLipOn.sum 𝒳          ; intro w _
  apply IsLipOn.const_mul
  apply IsLipOn.prod 𝒳           htheta; intro i _
  exact (IsLipOn.const 1 theta 2).add ((isLipOn_m_vec hs htheta x y zeta i).const_mul (sgn (w i)))

lemma isLipOn_U_bridge {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (htheta : theta ≤ 2) (phi : Cube n → ℝ) (x y : Cube n) :
    IsLipOn (fun t => U_bridge f s phi t x y) theta 2 :=
  IsLipOn.sum 𝒳           fun zeta _ =>
    (isLipOn_H_zeta hf hs htheta zeta x).mul htheta (isLipOn_q_zeta hs htheta phi zeta x y)

lemma isLipOn_Q_bridge {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ} (hs : 0 < s)
    (htheta : theta ≤ 2) (phi : Cube n → ℝ) (x y : Cube n) :
    IsLipOn (fun t => Q_bridge f s phi t x y) theta 2 := by
  apply IsLipOn.sum 𝒳          ; intro zeta _
  have hq2 : IsLipOn (fun t => q_zeta s phi t zeta x y ^ 2) theta 2 := by
    simpa [sq] using (isLipOn_q_zeta hs htheta phi zeta x y).mul htheta
      (isLipOn_q_zeta hs htheta phi zeta x y)
  exact (isLipOn_H_zeta hf hs htheta zeta x).mul htheta hq2

/-! ### Stage 2B.2: Power Splitting Rates & Coupled Generators -/

abbrev Omega (n : ℕ) := Cube n × Cube n × Bool

noncomputable def rate_xy {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (i : Fin n) (x : Cube n) (b : Bool) : ℝ :=
  if b then Y_rev f s i t x / 2
  else if Y_rev f s i t x < 1 then Y_rev f s i t x / 2
  else Y_rev f s i t x ^ (1 - d) / 2

noncomputable def rate_y {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (i : Fin n) (x : Cube n) (b : Bool) : ℝ :=
  if b then 0
  else if Y_rev f s i t x < 1 then (1 - Y_rev f s i t x ^ d) / 2
  else 0

noncomputable def rate_x {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (i : Fin n) (x : Cube n) (b : Bool) : ℝ :=
  if b then 0
  else if Y_rev f s i t x < 1 then 0
  else (Y_rev f s i t x - Y_rev f s i t x ^ (1 - d)) / 2

noncomputable def delta_pow (d Y : ℝ) : ℝ :=
  if Y < 1 then (1 - Y ^ d) / (1 - Y)
  else if 1 < Y then (Y - Y ^ (1 - d)) / (Y - 1)
  else d

lemma rate_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s d t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (hd0 : 0 ≤ d) (_hd1 : d ≤ 1) (i : Fin n) (x : Cube n) (b : Bool) :
    0 ≤ rate_xy f s d t i x b ∧ 0 ≤ rate_y f s d t i x b ∧ 0 ≤ rate_x f s d t i x b := by
  have hY : 0 < Y_rev f s i t x := Y_rev_pos hf hs ht i x
  unfold rate_xy rate_y rate_x
  cases b
  · simp only [𝒱                 , ↓reduceIte]
    split_ifs with hlt
    · refine ⟨by linarith, ?_, le_refl 0⟩
      have h1 : Y_rev f s i t x ^ d ≤ 1 := 𝔛                (le_of_lt hY) (le_of_lt hlt) hd0
      linarith
    · push Not at hlt
      refine ⟨by positivity, le_refl 0, ?_⟩
      have h1 : Y_rev f s i t x ^ (1 - d) ≤ Y_rev f s i t x ^ (1 : ℝ) :=
        𝔄                                hlt (by linarith)
      rw [𝔍            ] at h1
      linarith
  · simp only [↓reduceIte]
    exact ⟨by linarith, le_refl 0, le_refl 0⟩

lemma rate_xy_add_x {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (i : Fin n) (x : Cube n) (b : Bool) :
    rate_xy f s d t i x b + rate_x f s d t i x b = Y_rev f s i t x / 2 := by
  unfold rate_xy rate_x
  cases b <;> simp only [𝒱                 , ↓reduceIte]
  · split_ifs <;> ring
  · ring

lemma rate_sum_le {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s d t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (_hd0 : 0 ≤ d) (i : Fin n) (x : Cube n) (b : Bool) :
    rate_xy f s d t i x b + rate_y f s d t i x b + rate_x f s d t i x b ≤ kap_param s := by
  have hY := Y_rev_bounds hf hs ht i x
  have hYpos := Y_rev_pos hf hs ht i x
  have hkap := kap_param_gt_one hs
  rw [add_right_comm, rate_xy_add_x]
  unfold rate_y
  cases b <;> simp only [𝒱                 , ↓reduceIte]
  · split_ifs with hlt
    · have h0 : 0 ≤ Y_rev f s i t x ^ d := 𝕃                (le_of_lt hYpos) d
      linarith
    · linarith
  · linarith

/-- Coupled generator G_t on Omega n = Cube n x Cube n x Bool. -/
noncomputable def G_gen {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (G : Omega n → ℝ) (ω : Omega n) : ℝ :=
  ∑ i : Fin n,
    (rate_xy f s d t i ω.1 ω.2.2 * (G (flip i ω.1, flip i ω.2.1, ω.2.2) - G ω) +
     rate_y f s d t i ω.1 ω.2.2 * (G (ω.1, flip i ω.2.1, ω.2.2) - G ω) +
     rate_x f s d t i ω.1 ω.2.2 * (G (flip i ω.1, ω.2.1, ω.2.2) - G ω))

/-- Perturbation generator B_t on Cube n x Cube n. -/
noncomputable def B_gen {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (g : Cube n → Cube n → ℝ) (x y : Cube n) : ℝ :=
  ∑ i : Fin n,
    delta_pow d (Y_rev f s i t x) * S_rev f s i t x *
      (if Y_rev f s i t x < 1 then g x (flip i y) - g x y else g (flip i x) (flip i y) - g (flip i x) y)

/-- Conditioned perturbation generator B_t^zeta on Cube n x Cube n. -/
noncomputable def B_cond {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (zeta : Cube n)
    (g : Cube n → Cube n → ℝ) (x y : Cube n) : ℝ :=
  ∑ i : Fin n,
    delta_pow d (Y_rev f s i t x) * S_rev f s i t x *
      (if Y_rev f s i t x < 1 then g x (flip i y) - g x y
       else (H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x) * (g (flip i x) (flip i y) - g (flip i x) y))

lemma delta_pow_mul_S {d Y : ℝ} :
    delta_pow d Y * ((1 - Y) / 2) =
      if Y < 1 then (1 - Y ^ d) / 2 else -((Y - Y ^ (1 - d)) / 2) := by
  unfold delta_pow
  split_ifs with h1 h2
  · have hne : 1 - Y ≠ 0 := by linarith
    field_simp [hne]
  · have hne : Y - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  · have heq : Y = 1 := by linarith
    subst heq; simp

lemma G_gen_indep_b {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (g : Cube n → Cube n → ℝ)
    (x y : Cube n) (b : Bool) :
    G_gen f s d t (fun ω => g ω.1 ω.2.1) (x, y, b) =
      L0_sync f s t g x y + if b then 0 else B_gen f s d t g x y := by
  unfold G_gen L0_sync B_gen
  rw [𝒥             ]
  cases b
  · simp only [𝒱                 , ↓reduceIte]
    rw [← 𝒬                     ]
    apply 𝒦                rfl; intro i _
    unfold rate_xy rate_y rate_x S_rev
    simp only [𝒱                 , ↓reduceIte]
    rw [delta_pow_mul_S]
    split_ifs <;> ring
  · simp only [↓reduceIte, add_zero]
    apply 𝒦                rfl; intro i _
    unfold rate_xy rate_y rate_x
    simp only [↓reduceIte]; ring

lemma G_gen_only_x {n : ℕ} (f : Cube n → ℝ) (s d t : ℝ) (g : Cube n → ℝ) (ω : Omega n) :
    G_gen f s d t (fun ω' => g ω'.1) ω = L_rev f s t g ω.1 := by
  unfold G_gen L_rev
  rw [𝒥             ]
  apply 𝒦                rfl; intro i _
  have hsum := rate_xy_add_x f s d t i ω.1 ω.2.2
  linear_combination (g (flip i ω.1) - g ω.1) * hsum

lemma B_gen_H_sum {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s d t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (g : Cube n → Cube n → Cube n → ℝ) (x y : Cube n) :
    B_gen f s d t (fun x' y' => ∑ zeta : Cube n, H_zeta f s t zeta x' * g zeta x' y') x y =
      ∑ zeta : Cube n, H_zeta f s t zeta x * B_cond f s d t zeta (g zeta) x y := by
  unfold B_gen B_cond
  simp_rw [𝒥             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro i _
  split_ifs
  · rw [← 𝒴                     , 𝒥             ]
    apply 𝒦                rfl; intro zeta _; ring
  · rw [← 𝒴                     , 𝒥             ]
    apply 𝒦                rfl; intro zeta _
    have hHne : H_zeta f s t zeta x ≠ 0 := ne_of_gt (H_zeta_pos hf hs ht zeta x)
    field_simp [hHne]

/-- Lemma 4.2 power-splitting coefficient bound (simplified with kap^3). -/
lemma cond_pow_coeff_bound {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s d t : ℝ} (hs : 0 < s)
    (ht : t ≤ 2) (hd0 : 0 ≤ d) (zeta x : Cube n) (i : Fin n) :
    (delta_pow d (Y_rev f s i t x) *
      (if Y_rev f s i t x < 1 then (1 : ℝ) else H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x)) ^ 2 ≤
      kap_param s ^ 3 * d ^ 2 * lam_t s t zeta x i := by
  have hkap := kap_param_gt_one hs
  have hY := Y_rev_bounds hf hs ht i x
  have hYpos := Y_rev_pos hf hs ht i x
  have hlam := lam_t_bounds hs ht zeta x i
  have hlam_pos : 0 < lam_t s t zeta x i := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hlam.1
  have hr_eq : H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x = lam_t s t zeta x i / Y_rev f s i t x := by
    have h1 := H_zeta_ratio_mul_Y hf hs ht zeta x i
    rw [eq_div_iff (ne_of_gt hYpos)]; exact h1
  unfold delta_pow
  split_ifs with hlt hgt
  · have h1 : (1 - Y_rev f s i t x ^ d) / (1 - Y_rev f s i t x) ≤ kap_param s * d :=
      power_split_bound_lt hkap hY.1 hlt hd0
    have hnn : 0 ≤ (1 - Y_rev f s i t x ^ d) / (1 - Y_rev f s i t x) :=
      div_nonneg (by linarith [𝔛                (le_of_lt hYpos) (le_of_lt hlt) hd0]) (by linarith)
    rw [mul_one]
    have hsq : ((1 - Y_rev f s i t x ^ d) / (1 - Y_rev f s i t x)) ^ 2 ≤ (kap_param s * d) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    have hklam : 1 ≤ kap_param s * lam_t s t zeta x i := by
      have := mul_le_mul_of_nonneg_left hlam.1 (by linarith : 0 ≤ kap_param s)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    calc ((1 - Y_rev f s i t x ^ d) / (1 - Y_rev f s i t x)) ^ 2
        ≤ (kap_param s * d) ^ 2 * 1 := by linarith
      _ ≤ (kap_param s * d) ^ 2 * (kap_param s * lam_t s t zeta x i) :=
          mul_le_mul_of_nonneg_left hklam (sq_nonneg _)
      _ = kap_param s ^ 3 * d ^ 2 * lam_t s t zeta x i := by ring
  · have hrew : (Y_rev f s i t x - Y_rev f s i t x ^ (1 - d)) / (Y_rev f s i t x - 1) =
        Y_rev f s i t x * ((1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1)) := by
      have hpow : Y_rev f s i t x * Y_rev f s i t x ^ (-d) = Y_rev f s i t x ^ (1 - d) := by
        conv_lhs => arg 1; rw [← 𝔍             (Y_rev f s i t x)]
        rw [← 𝔎             hYpos]; congr 1
      rw [← mul_div_assoc]; congr 1; linarith
    have h1 : (1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1) ≤ d :=
      power_split_bound_gt hgt hd0
    have hnn : 0 ≤ (1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1) := by
      apply div_nonneg _ (by linarith)
      have : Y_rev f s i t x ^ (-d) ≤ Y_rev f s i t x ^ (0 : ℝ) :=
        𝔄                                (le_of_lt hgt) (by linarith)
      rw [𝕂             ] at this; linarith
    rw [hrew, hr_eq]
    have hcancel : Y_rev f s i t x * ((1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1)) *
        (lam_t s t zeta x i / Y_rev f s i t x) =
        ((1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1)) * lam_t s t zeta x i := by
      field_simp [ne_of_gt hYpos]
    rw [hcancel]
    have hprod_le : ((1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1)) * lam_t s t zeta x i ≤
        d * lam_t s t zeta x i := mul_le_mul_of_nonneg_right h1 (le_of_lt hlam_pos)
    have hsq := pow_le_pow_left₀ (mul_nonneg hnn (le_of_lt hlam_pos)) hprod_le 2
    have hkap3 : lam_t s t zeta x i ≤ kap_param s ^ 3 := by
      have h1' : kap_param s ≤ kap_param s ^ 3 := by nlinarith [sq_nonneg (kap_param s - 1)]
      linarith [hlam.2]
    calc (((1 - Y_rev f s i t x ^ (-d)) / (Y_rev f s i t x - 1)) * lam_t s t zeta x i) ^ 2
        ≤ (d * lam_t s t zeta x i) ^ 2 := hsq
      _ = lam_t s t zeta x i * (d ^ 2 * lam_t s t zeta x i) := by ring
      _ ≤ kap_param s ^ 3 * (d ^ 2 * lam_t s t zeta x i) :=
          mul_le_mul_of_nonneg_right hkap3 (mul_nonneg (sq_nonneg d) (le_of_lt hlam_pos))
      _ = kap_param s ^ 3 * d ^ 2 * lam_t s t zeta x i := by ring
  · have hY1 : Y_rev f s i t x = 1 := by linarith
    rw [hr_eq, hY1, div_one]
    have hkap3 : lam_t s t zeta x i ≤ kap_param s ^ 3 := by nlinarith [hlam.2, sq_nonneg (kap_param s - 1)]
    calc (d * lam_t s t zeta x i) ^ 2
        = lam_t s t zeta x i * (d ^ 2 * lam_t s t zeta x i) := by ring
      _ ≤ kap_param s ^ 3 * (d ^ 2 * lam_t s t zeta x i) :=
          mul_le_mul_of_nonneg_right hkap3 (mul_nonneg (sq_nonneg d) (le_of_lt hlam_pos))
      _ = kap_param s ^ 3 * d ^ 2 * lam_t s t zeta x i := by ring

noncomputable def Gamma_fn {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (phi : Cube n → ℝ) (t : ℝ)
    (x y : Cube n) : ℝ :=
  ∑ zeta : Cube n, H_zeta f s t zeta x *
    ∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
      mldiff phi i (m_vec s t x y zeta) ^ 2

lemma Gamma_fn_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s t : ℝ} (hs : 0 < s) (ht : t ≤ 2)
    (phi : Cube n → ℝ) (x y : Cube n) : 0 ≤ Gamma_fn f s phi t x y := by
  unfold Gamma_fn
  apply 𝒯                ; intro zeta _
  apply mul_nonneg (le_of_lt (H_zeta_pos hf hs ht zeta x))
  apply 𝒯                ; intro i _
  have hlam : 0 < lam_t s t zeta x i :=
    lt_of_lt_of_le (inv_pos.mpr (by linarith [kap_param_gt_one hs])) (lam_t_bounds hs ht zeta x i).1
  positivity

/-- Unified Cauchy-Schwarz bound for B_gen on weighted bridge tests (K=1 for U_bridge, K=2 for Q_bridge). -/
lemma B_gen_weighted_bound {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s d t K : ℝ}
    (hs : 0 < s) (ht : t ≤ 2) (hd0 : 0 ≤ d) (hK : 0 ≤ K)
    (phi : Cube n → ℝ) (g : Cube n → Cube n → Cube n → ℝ) (x y : Cube n)
    (hg1 : ∀ zeta i, |g zeta x (flip i y) - g zeta x y| ≤
        K * |q_zeta s phi t zeta x (flip i y) - q_zeta s phi t zeta x y|)
    (hg2 : ∀ zeta i, |g zeta (flip i x) (flip i y) - g zeta (flip i x) y| ≤
        K * |q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta (flip i x) y|) :
    |B_gen f s d t (fun x' y' => ∑ zeta : Cube n, H_zeta f s t zeta x' * g zeta x' y') x y| ≤
      2 * K * 𝒜         (2 * kap_param s ^ 3) *
        𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2) *
        𝒜         (Gamma_fn f s phi t x y) := by
  rw [B_gen_H_sum hf hs ht g x y]
  have hper_zeta : ∀ zeta : Cube n,
      |B_cond f s d t zeta (g zeta) x y| ≤
        2 * K * 𝒜         (2 * kap_param s ^ 3) *
          𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2) *
          𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
            mldiff phi i (m_vec s t x y zeta) ^ 2) := by
    intro zeta
    unfold B_cond
    let u : Fin n → ℝ := fun i => |S_rev f s i t x|
    let v : Fin n → ℝ := fun i =>
      |delta_pow d (Y_rev f s i t x) *
        (if Y_rev f s i t x < 1 then (1 : ℝ) else H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x)| *
      (if Y_rev f s i t x < 1 then |q_zeta s phi t zeta x (flip i y) - q_zeta s phi t zeta x y|
       else |q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta (flip i x) y|)
    have htri : |∑ i : Fin n, delta_pow d (Y_rev f s i t x) * S_rev f s i t x *
        (if Y_rev f s i t x < 1 then g zeta x (flip i y) - g zeta x y
         else (H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x) *
           (g zeta (flip i x) (flip i y) - g zeta (flip i x) y))| ≤
        K * ∑ i : Fin n, u i * v i := by
      calc _ ≤ ∑ i : Fin n, |delta_pow d (Y_rev f s i t x) * S_rev f s i t x *
              (if Y_rev f s i t x < 1 then g zeta x (flip i y) - g zeta x y
               else (H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x) *
                 (g zeta (flip i x) (flip i y) - g zeta (flip i x) y))| := 𝒸                         _ _
        _ ≤ ∑ i : Fin n, K * (u i * v i) := by
            apply 𝒪                ; intro i _
            dsimp only [u, v]
            split_ifs
            · rw [abs_mul, abs_mul, mul_one]
              have hle := hg1 zeta i
              have hnn : 0 ≤ |delta_pow d (Y_rev f s i t x)| * |S_rev f s i t x| := by positivity
              have := mul_le_mul_of_nonneg_left hle hnn
              linarith
            · rw [abs_mul, abs_mul, abs_mul, abs_mul]
              have hle := hg2 zeta i
              have hnn : 0 ≤ |delta_pow d (Y_rev f s i t x)| * |S_rev f s i t x| *
                  |H_zeta f s t zeta (flip i x) / H_zeta f s t zeta x| := by positivity
              have := mul_le_mul_of_nonneg_left hle hnn
              linarith
        _ = K * ∑ i : Fin n, u i * v i := (𝒥              _ _ _).symm
    have hcs_sq := 𝓑                              (𝒳           : Finset (Fin n)) u v
    have hv_sq : ∀ i : Fin n, v i ^ 2 ≤
        8 * kap_param s ^ 3 * d ^ 2 * lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
          mldiff phi i (m_vec s t x y zeta) ^ 2 := by
      intro i
      dsimp only [v]
      rw [mul_pow, sq_abs]
      have hc := cond_pow_coeff_bound hf hs ht hd0 zeta x i
      have hq_sq : (if Y_rev f s i t x < 1 then |q_zeta s phi t zeta x (flip i y) - q_zeta s phi t zeta x y|
          else |q_zeta s phi t zeta (flip i x) (flip i y) - q_zeta s phi t zeta (flip i x) y|) ^ 2 ≤
          8 * (at_fn s t ^ 2 + bt_fn s t ^ 2) * mldiff phi i (m_vec s t x y zeta) ^ 2 := by
        split_ifs
        · rw [sq_abs, q_zeta_flip_y]
          have h1 : (at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 ≤
              2 * (at_fn s t ^ 2 + bt_fn s t ^ 2) := by
            have hsq : 0 ≤ (at_fn s t * sgn (y i) - bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 :=
              sq_nonneg _
            have hx2 : sgn (x i) ^ 2 = 1 := by rw [sq, sgn_sq]
            have hy2 : sgn (y i) ^ 2 = 1 := by rw [sq, sgn_sq]
            have hz2 : sgn (zeta i) ^ 2 = 1 := by rw [sq, sgn_sq]
            have hexp : (at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 +
                (at_fn s t * sgn (y i) - bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 =
                2 * (at_fn s t ^ 2 * sgn (y i) ^ 2 + bt_fn s t ^ 2 * sgn (x i) ^ 2 * sgn (y i) ^ 2 * sgn (zeta i) ^ 2) := by ring
            rw [hx2, hy2, hz2] at hexp; linarith
          have hm2 : 0 ≤ mldiff phi i (m_vec s t x y zeta) ^ 2 := sq_nonneg _
          nlinarith
        · rw [sq_abs, q_zeta_flip_xy_y]
          have h1 : (at_fn s t * sgn (y i) - bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 ≤
              2 * (at_fn s t ^ 2 + bt_fn s t ^ 2) := by
            have hsq : 0 ≤ (at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 :=
              sq_nonneg _
            have hx2 : sgn (x i) ^ 2 = 1 := by rw [sq, sgn_sq]
            have hy2 : sgn (y i) ^ 2 = 1 := by rw [sq, sgn_sq]
            have hz2 : sgn (zeta i) ^ 2 = 1 := by rw [sq, sgn_sq]
            have hexp : (at_fn s t * sgn (y i) + bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 +
                (at_fn s t * sgn (y i) - bt_fn s t * sgn (x i) * sgn (y i) * sgn (zeta i)) ^ 2 =
                2 * (at_fn s t ^ 2 * sgn (y i) ^ 2 + bt_fn s t ^ 2 * sgn (x i) ^ 2 * sgn (y i) ^ 2 * sgn (zeta i) ^ 2) := by ring
            rw [hx2, hy2, hz2] at hexp; linarith
          have hm2 : 0 ≤ mldiff phi i (m_vec s t x y zeta) ^ 2 := sq_nonneg _
          nlinarith
      have hlam_nn : 0 ≤ lam_t s t zeta x i :=
        le_of_lt (lt_of_lt_of_le (inv_pos.mpr (by linarith [kap_param_gt_one hs])) (lam_t_bounds hs ht zeta x i).1)
      have hkap_nn : 0 ≤ kap_param s := by linarith [kap_param_gt_one hs]
      calc _ ≤ (kap_param s ^ 3 * d ^ 2 * lam_t s t zeta x i) *
              (8 * (at_fn s t ^ 2 + bt_fn s t ^ 2) * mldiff phi i (m_vec s t x y zeta) ^ 2) :=
            mul_le_mul hc hq_sq (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum_v : ∑ i : Fin n, v i ^ 2 ≤
        8 * kap_param s ^ 3 * d ^ 2 *
          ∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
            mldiff phi i (m_vec s t x y zeta) ^ 2 := by
      rw [𝒥             ]
      exact 𝒪                 fun i _ => by linarith [hv_sq i]
    have hsum_u : ∑ i : Fin n, u i ^ 2 = ∑ i : Fin n, S_rev f s i t x ^ 2 :=
      𝒦                rfl fun i _ => sq_abs _
    have hprod_sq : (∑ i : Fin n, u i * v i) ^ 2 ≤
        (2 * 𝒜         (2 * kap_param s ^ 3) *
          𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2) *
          𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
            mldiff phi i (m_vec s t x y zeta) ^ 2)) ^ 2 := by
      have hkap0 : 0 ≤ 2 * kap_param s ^ 3 := by have := kap_param_gt_one hs; positivity
      have hS0 : 0 ≤ d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2 :=
        mul_nonneg (sq_nonneg d) (𝒯                 fun i _ => sq_nonneg _)
      have hG0 : 0 ≤ ∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
          mldiff phi i (m_vec s t x y zeta) ^ 2 :=
        𝒯                 fun i _ => by
          have := lt_of_lt_of_le (inv_pos.mpr (by linarith [kap_param_gt_one hs])) (lam_t_bounds hs ht zeta x i).1
          positivity
      rw [mul_pow, mul_pow, mul_pow, 𝒹            hkap0, 𝒹            hS0, 𝒹            hG0]
      rw [hsum_u] at hcs_sq
      have hmul := mul_le_mul_of_nonneg_left hsum_v
        (𝒯                 (s := 𝒳          ) fun i _ => sq_nonneg (S_rev f s i t x))
      linarith
    have hle_sqrt := 𝓫                     hprod_sq
    rw [𝓍            (by positivity)] at hle_sqrt
    calc _ ≤ K * ∑ i : Fin n, u i * v i := htri
      _ ≤ K * (2 * 𝒜         (2 * kap_param s ^ 3) *
            𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2) *
            𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
              mldiff phi i (m_vec s t x y zeta) ^ 2)) := mul_le_mul_of_nonneg_left hle_sqrt hK
      _ = _ := by ring
  -- Second Cauchy-Schwarz over zeta with weights H_zeta (sum_zeta H_zeta = 1)
  have hcs_zeta : ∑ zeta : Cube n, H_zeta f s t zeta x *
      𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
        mldiff phi i (m_vec s t x y zeta) ^ 2) ≤
      𝒜         (Gamma_fn f s phi t x y) := by
    let A : Cube n → ℝ := fun zeta => 𝒜         (H_zeta f s t zeta x)
    let B : Cube n → ℝ := fun zeta => 𝒜         (H_zeta f s t zeta x) *
      𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
        mldiff phi i (m_vec s t x y zeta) ^ 2)
    have hAB : ∑ zeta : Cube n, H_zeta f s t zeta x *
        𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
          mldiff phi i (m_vec s t x y zeta) ^ 2) = ∑ zeta : Cube n, A zeta * B zeta := by
      apply 𝒦                rfl; intro zeta _
      dsimp only [A, B]
      rw [← mul_assoc, 𝓦                  (le_of_lt (H_zeta_pos hf hs ht zeta x))]
    have hA2 : ∑ zeta : Cube n, A zeta ^ 2 = 1 := by
      have : ∑ zeta : Cube n, A zeta ^ 2 = ∑ zeta : Cube n, H_zeta f s t zeta x :=
        𝒦                rfl fun zeta _ => 𝒹            (le_of_lt (H_zeta_pos hf hs ht zeta x))
      rw [this, sum_H_zeta hf hs ht x]
    have hB2 : ∑ zeta : Cube n, B zeta ^ 2 = Gamma_fn f s phi t x y := by
      unfold Gamma_fn
      apply 𝒦                rfl; intro zeta _
      dsimp only [B]; rw [mul_pow, 𝒹            (le_of_lt (H_zeta_pos hf hs ht zeta x)),
        𝒹            (𝒯                 fun i _ => by
          have := lt_of_lt_of_le (inv_pos.mpr (by linarith [kap_param_gt_one hs])) (lam_t_bounds hs ht zeta x i).1
          positivity)]
    rw [hAB]
    have hsq := 𝓑                              (𝒳           : Finset (Cube n)) A B
    rw [hA2, hB2, one_mul] at hsq
    exact 𝓫                     hsq
  calc |∑ zeta : Cube n, H_zeta f s t zeta x * B_cond f s d t zeta (g zeta) x y|
      ≤ ∑ zeta : Cube n, |H_zeta f s t zeta x * B_cond f s d t zeta (g zeta) x y| :=
        𝒸                         _ _
    _ = ∑ zeta : Cube n, H_zeta f s t zeta x * |B_cond f s d t zeta (g zeta) x y| := by
        apply 𝒦                rfl; intro zeta _
        rw [abs_mul, abs_of_pos (H_zeta_pos hf hs ht zeta x)]
    _ ≤ ∑ zeta : Cube n, H_zeta f s t zeta x *
          (2 * K * 𝒜         (2 * kap_param s ^ 3) *
            𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2) *
            𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
              mldiff phi i (m_vec s t x y zeta) ^ 2)) :=
        𝒪                 fun zeta _ => mul_le_mul_of_nonneg_left (hper_zeta zeta)
          (le_of_lt (H_zeta_pos hf hs ht zeta x))
    _ = (2 * K * 𝒜         (2 * kap_param s ^ 3) *
          𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i t x ^ 2)) *
        ∑ zeta : Cube n, H_zeta f s t zeta x *
          𝒜         (∑ i : Fin n, lam_t s t zeta x i * (at_fn s t ^ 2 + bt_fn s t ^ 2) *
            mldiff phi i (m_vec s t x y zeta) ^ 2) := by
        conv_rhs => rw [𝒥             ]
        apply 𝒦                rfl; intro zeta _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs_zeta (by positivity)

/-! ### Stage 2B.3: Discrete-Time Euler Markov Chain & Master Telescoping Lemma -/

noncomputable def euler_mid {n : ℕ} (f : Cube n → ℝ) (s d t h : ℝ) (p : Omega n → ℝ) : Omega n → ℝ :=
  fun ω' =>
    p ω' * (1 - h * ∑ i : Fin n,
      (rate_xy f s d t i ω'.1 ω'.2.2 + rate_y f s d t i ω'.1 ω'.2.2 + rate_x f s d t i ω'.1 ω'.2.2)) +
    ∑ i : Fin n,
      (p (flip i ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_xy f s d t i (flip i ω'.1) ω'.2.2) +
       p (ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_y f s d t i ω'.1 ω'.2.2) +
       p (flip i ω'.1, ω'.2.1, ω'.2.2) * (h * rate_x f s d t i (flip i ω'.1) ω'.2.2))

lemma euler_mid_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s d t h : ℝ}
    (hs : 0 < s) (ht : t ≤ 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hh0 : 0 ≤ h)
    (hh_small : h * (n : ℝ) * kap_param s ≤ 1)
    {p : Omega n → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ω' : Omega n) :
    0 ≤ euler_mid f s d t h p ω' := by
  unfold euler_mid
  have hsum_le : ∑ i : Fin n,
      (rate_xy f s d t i ω'.1 ω'.2.2 + rate_y f s d t i ω'.1 ω'.2.2 + rate_x f s d t i ω'.1 ω'.2.2) ≤
      (n : ℝ) * kap_param s := by
    calc _ ≤ ∑ _i : Fin n, kap_param s :=
          𝒪                 fun i _ => rate_sum_le hf hs ht hd0 i ω'.1 ω'.2.2
      _ = (n : ℝ) * kap_param s := by simp
  have hstay : 0 ≤ 1 - h * ∑ i : Fin n,
      (rate_xy f s d t i ω'.1 ω'.2.2 + rate_y f s d t i ω'.1 ω'.2.2 + rate_x f s d t i ω'.1 ω'.2.2) := by
    have := mul_le_mul_of_nonneg_left hsum_le hh0; linarith
  apply add_nonneg (mul_nonneg (hp ω') hstay)
  apply 𝒯                ; intro i _
  have hr1 := rate_nonneg hf hs ht hd0 hd1 i (flip i ω'.1) ω'.2.2
  have hr2 := rate_nonneg hf hs ht hd0 hd1 i ω'.1 ω'.2.2
  have hp1 := hp (flip i ω'.1, flip i ω'.2.1, ω'.2.2)
  have hp2 := hp (ω'.1, flip i ω'.2.1, ω'.2.2)
  have hp3 := hp (flip i ω'.1, ω'.2.1, ω'.2.2)
  have h1 := hr1.1; have h2 := hr2.2.1; have h3 := hr1.2.2
  positivity

lemma euler_mid_expect {n : ℕ} (f : Cube n → ℝ) (s d t h : ℝ) (p G : Omega n → ℝ) :
    ∑ ω' : Omega n, euler_mid f s d t h p ω' * G ω' =
      ∑ ω : Omega n, p ω * (G ω + h * G_gen f s d t G ω) := by
  unfold euler_mid G_gen
  have hsplit : ∑ ω' : Omega n,
      (p ω' * (1 - h * ∑ i : Fin n,
          (rate_xy f s d t i ω'.1 ω'.2.2 + rate_y f s d t i ω'.1 ω'.2.2 + rate_x f s d t i ω'.1 ω'.2.2)) +
        ∑ i : Fin n,
          (p (flip i ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_xy f s d t i (flip i ω'.1) ω'.2.2) +
           p (ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_y f s d t i ω'.1 ω'.2.2) +
           p (flip i ω'.1, ω'.2.1, ω'.2.2) * (h * rate_x f s d t i (flip i ω'.1) ω'.2.2))) * G ω' =
      (∑ ω' : Omega n, p ω' * (1 - h * ∑ i : Fin n,
          (rate_xy f s d t i ω'.1 ω'.2.2 + rate_y f s d t i ω'.1 ω'.2.2 + rate_x f s d t i ω'.1 ω'.2.2)) * G ω') +
      ∑ ω' : Omega n, (∑ i : Fin n,
          (p (flip i ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_xy f s d t i (flip i ω'.1) ω'.2.2) +
           p (ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_y f s d t i ω'.1 ω'.2.2) +
           p (flip i ω'.1, ω'.2.1, ω'.2.2) * (h * rate_x f s d t i (flip i ω'.1) ω'.2.2))) * G ω' := by
    rw [← 𝒬                     ]; apply 𝒦                rfl; intro ω' _; ring
  rw [hsplit]
  have hsum_in : ∑ ω' : Omega n,
      (∑ i : Fin n,
        (p (flip i ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_xy f s d t i (flip i ω'.1) ω'.2.2) +
         p (ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_y f s d t i ω'.1 ω'.2.2) +
         p (flip i ω'.1, ω'.2.1, ω'.2.2) * (h * rate_x f s d t i (flip i ω'.1) ω'.2.2))) * G ω' =
      ∑ ω : Omega n, p ω * (h * ∑ i : Fin n,
        (rate_xy f s d t i ω.1 ω.2.2 * G (flip i ω.1, flip i ω.2.1, ω.2.2) +
         rate_y f s d t i ω.1 ω.2.2 * G (ω.1, flip i ω.2.1, ω.2.2) +
         rate_x f s d t i ω.1 ω.2.2 * G (flip i ω.1, ω.2.1, ω.2.2))) := by
    simp_rw [𝓀             ]
    rw [𝒶              ]
    have hbij : ∀ i : Fin n,
        ∑ ω' : Omega n,
          (p (flip i ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_xy f s d t i (flip i ω'.1) ω'.2.2) +
           p (ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_y f s d t i ω'.1 ω'.2.2) +
           p (flip i ω'.1, ω'.2.1, ω'.2.2) * (h * rate_x f s d t i (flip i ω'.1) ω'.2.2)) * G ω' =
        ∑ ω : Omega n,
          p ω * h * (rate_xy f s d t i ω.1 ω.2.2 * G (flip i ω.1, flip i ω.2.1, ω.2.2) +
                     rate_y f s d t i ω.1 ω.2.2 * G (ω.1, flip i ω.2.1, ω.2.2) +
                     rate_x f s d t i ω.1 ω.2.2 * G (flip i ω.1, ω.2.1, ω.2.2)) := by
      intro i
      simp_rw [add_mul, 𝒬                     ]
      have h1 : ∑ ω' : Omega n, p (flip i ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_xy f s d t i (flip i ω'.1) ω'.2.2) * G ω' =
          ∑ ω : Omega n, p ω * h * (rate_xy f s d t i ω.1 ω.2.2 * G (flip i ω.1, flip i ω.2.1, ω.2.2)) := by
        let e : Omega n → Omega n := fun ω => (flip i ω.1, flip i ω.2.1, ω.2.2)
        have he_inv : 𝓬                   e := fun ⟨x, y, b⟩ => by simp [e, flip_flip]
        exact 𝓩                     e he_inv.bijective _ _ fun ⟨x, y, b⟩ => by simp [e, flip_flip]; ring
      have h2 : ∑ ω' : Omega n, p (ω'.1, flip i ω'.2.1, ω'.2.2) * (h * rate_y f s d t i ω'.1 ω'.2.2) * G ω' =
          ∑ ω : Omega n, p ω * h * (rate_y f s d t i ω.1 ω.2.2 * G (ω.1, flip i ω.2.1, ω.2.2)) := by
        let e : Omega n → Omega n := fun ω => (ω.1, flip i ω.2.1, ω.2.2)
        have he_inv : 𝓬                   e := fun ⟨x, y, b⟩ => by simp [e, flip_flip]
        exact 𝓩                     e he_inv.bijective _ _ fun ⟨x, y, b⟩ => by simp [e, flip_flip]; ring
      have h3 : ∑ ω' : Omega n, p (flip i ω'.1, ω'.2.1, ω'.2.2) * (h * rate_x f s d t i (flip i ω'.1) ω'.2.2) * G ω' =
          ∑ ω : Omega n, p ω * h * (rate_x f s d t i ω.1 ω.2.2 * G (flip i ω.1, ω.2.1, ω.2.2)) := by
        let e : Omega n → Omega n := fun ω => (flip i ω.1, ω.2.1, ω.2.2)
        have he_inv : 𝓬                   e := fun ⟨x, y, b⟩ => by simp [e, flip_flip]
        exact 𝓩                     e he_inv.bijective _ _ fun ⟨x, y, b⟩ => by simp [e, flip_flip]; ring
      rw [h1, h2, h3, ← 𝒬                     , ← 𝒬                     ]
      apply 𝒦                rfl; intro ω _; ring
    simp_rw [hbij]
    rw [𝒶              ]
    apply 𝒦                rfl; intro ω _
    rw [𝒥             , 𝒥             ]
    apply 𝒦                rfl; intro i _; ring
  rw [hsum_in, ← 𝒬                     ]
  apply 𝒦                rfl; intro ω _
  calc p ω * (1 - h * ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 + rate_y f s d t i ω.1 ω.2.2 + rate_x f s d t i ω.1 ω.2.2)) * G ω +
        p ω * (h * ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 * G (flip i ω.1, flip i ω.2.1, ω.2.2) +
          rate_y f s d t i ω.1 ω.2.2 * G (ω.1, flip i ω.2.1, ω.2.2) +
          rate_x f s d t i ω.1 ω.2.2 * G (flip i ω.1, ω.2.1, ω.2.2)))
      = p ω * G ω + p ω * (h * ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 * G (flip i ω.1, flip i ω.2.1, ω.2.2) +
          rate_y f s d t i ω.1 ω.2.2 * G (ω.1, flip i ω.2.1, ω.2.2) +
          rate_x f s d t i ω.1 ω.2.2 * G (flip i ω.1, ω.2.1, ω.2.2))) -
        p ω * (h * ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 + rate_y f s d t i ω.1 ω.2.2 + rate_x f s d t i ω.1 ω.2.2) * G ω) := by
          rw [← 𝓀             ]; ring
    _ = p ω * G ω + p ω * (h * ∑ i : Fin n,
          (rate_xy f s d t i ω.1 ω.2.2 * (G (flip i ω.1, flip i ω.2.1, ω.2.2) - G ω) +
           rate_y f s d t i ω.1 ω.2.2 * (G (ω.1, flip i ω.2.1, ω.2.2) - G ω) +
           rate_x f s d t i ω.1 ω.2.2 * (G (flip i ω.1, ω.2.1, ω.2.2) - G ω))) := by
          have hdiff :
              ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 * G (flip i ω.1, flip i ω.2.1, ω.2.2) +
                rate_y f s d t i ω.1 ω.2.2 * G (ω.1, flip i ω.2.1, ω.2.2) +
                rate_x f s d t i ω.1 ω.2.2 * G (flip i ω.1, ω.2.1, ω.2.2)) -
              ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 + rate_y f s d t i ω.1 ω.2.2 + rate_x f s d t i ω.1 ω.2.2) * G ω =
              ∑ i : Fin n, (rate_xy f s d t i ω.1 ω.2.2 * (G (flip i ω.1, flip i ω.2.1, ω.2.2) - G ω) +
                rate_y f s d t i ω.1 ω.2.2 * (G (ω.1, flip i ω.2.1, ω.2.2) - G ω) +
                rate_x f s d t i ω.1 ω.2.2 * (G (flip i ω.1, ω.2.1, ω.2.2) - G ω)) := by
            rw [← 𝒴                     ]; apply 𝒦                rfl; intro i _; ring
          linear_combination p ω * h * hdiff
    _ = _ := by ring

noncomputable def switch_state {n : ℕ} (f : Cube n → ℝ) (s ell t : ℝ) (ω : Omega n) : Omega n :=
  (ω.1, ω.2.1, ω.2.2 || decide (ell + 1 ≤ F_rev f s t ω.1))

noncomputable def euler_push {n : ℕ} (f : Cube n → ℝ) (s ell t : ℝ) (q : Omega n → ℝ) : Omega n → ℝ :=
  fun ω'' => ∑ ω' : Omega n, if switch_state f s ell t ω' = ω'' then q ω' else 0

lemma euler_push_nonneg {n : ℕ} (f : Cube n → ℝ) (s ell t : ℝ) {q : Omega n → ℝ}
    (hq : ∀ ω, 0 ≤ q ω) (ω'' : Omega n) : 0 ≤ euler_push f s ell t q ω'' :=
  𝒯                 fun ω' _ => by split_ifs <;> [exact hq ω'; exact le_refl 0]

lemma euler_push_expect {n : ℕ} (f : Cube n → ℝ) (s ell t : ℝ) (q G : Omega n → ℝ) :
    ∑ ω'' : Omega n, euler_push f s ell t q ω'' * G ω'' =
      ∑ ω' : Omega n, q ω' * G (switch_state f s ell t ω') := by
  unfold euler_push
  simp_rw [𝓀             ]
  rw [𝒶              ]
  apply 𝒦                rfl; intro ω' _
  simp [ite_mul]

lemma euler_push_false_lt {n : ℕ} (f : Cube n → ℝ) (s ell t : ℝ) {q : Omega n → ℝ}
    (_hq : ∀ ω, 0 ≤ q ω) {x y : Cube n} (hpos : 0 < euler_push f s ell t q (x, y, false)) :
    F_rev f s t x < ell + 1 := by
  by_contra hge; push Not at hge
  have hzero : euler_push f s ell t q (x, y, false) = 0 := by
    unfold euler_push
    apply 𝔗                 ; intro ω' _
    split_ifs with heq
    · exfalso
      unfold switch_state at heq
      have hx : ω'.1 = x := congrArg Prod.fst heq
      have hb : (ω'.2.2 || decide (ell + 1 ≤ F_rev f s t ω'.1)) = false :=
        congrArg (fun p : Omega n => p.2.2) heq
      rw [hx] at hb
      have hd : decide (ell + 1 ≤ F_rev f s t x) = true := decide_eq_true hge
      rw [hd] at hb; simp at hb
    · rfl
  linarith

noncomputable def euler_chain {n : ℕ} (f : Cube n → ℝ) (s ell d theta : ℝ) (x0 : Cube n) (N : ℕ) :
    ℕ → Omega n → ℝ
  | 0 => fun ω => if ω = (x0, x0, false) then 1 else 0
  | k + 1 =>
    let h := (2 - theta) / (N : ℝ)
    euler_push f s ell (theta + ((k + 1 : ℕ) : ℝ) * h)
      (euler_mid f s d (theta + (k : ℝ) * h) h (euler_chain f s ell d theta x0 N k))

lemma euler_chain_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    (ell : ℝ) {s d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) {N : ℕ} (hN : 0 < N)
    (hh_small : ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1) :
    ∀ k ≤ N, ∀ ω : Omega n, 0 ≤ euler_chain f s ell d theta x0 N k ω := by
  intro k hk
  induction k with
  | zero => intro ω; unfold euler_chain; split_ifs <;> norm_num
  | succ k ih =>
    intro ω
    unfold euler_chain
    have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
    have hh0 : 0 ≤ (2 - theta) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
    have htk : theta + (k : ℝ) * ((2 - theta) / (N : ℝ)) ≤ 2 := by
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (𝓳                 hk)
      have h1 : (k : ℝ) * ((2 - theta) / (N : ℝ)) ≤ (N : ℝ) * ((2 - theta) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le hh0
      rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
    exact euler_push_nonneg f s ell _
      (euler_mid_nonneg hf hs htk hd0 hd1 hh0 hh_small (ih (𝓳                 hk))) ω

lemma euler_chain_sum_one {n : ℕ} (f : Cube n → ℝ) (s ell d theta : ℝ) (x0 : Cube n) (N : ℕ) :
    ∀ k : ℕ, ∑ ω : Omega n, euler_chain f s ell d theta x0 N k ω = 1 := by
  intro k
  induction k with
  | zero => unfold euler_chain; simp
  | succ k ih =>
    unfold euler_chain
    have h1 := euler_push_expect f s ell (theta + ((k + 1 : ℕ) : ℝ) * ((2 - theta) / (N : ℝ)))
      (euler_mid f s d (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) ((2 - theta) / (N : ℝ))
        (euler_chain f s ell d theta x0 N k)) (fun _ => 1)
    simp only [mul_one] at h1
    have h2 := euler_mid_expect f s d (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) ((2 - theta) / (N : ℝ))
      (euler_chain f s ell d theta x0 N k) (fun _ => 1)
    simp only [mul_one, G_gen, sub_self, mul_zero, add_zero, 𝓖                    ] at h2
    rw [h1, h2, ih]

lemma euler_chain_false_lt {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {x0 : Cube n} (hx0 : F_rev f s theta x0 < ell + 1) {N : ℕ} (hN : 0 < N)
    (hh_small : ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1) :
    ∀ k ≤ N, ∀ x y : Cube n, 0 < euler_chain f s ell d theta x0 N k (x, y, false) →
      F_rev f s (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) x < ell + 1 := by
  intro k hk x y hpos
  cases k with
  | zero =>
    unfold euler_chain at hpos
    simp only [𝓚            , zero_mul, add_zero]
    by_cases hxy : (x, y, false) = (x0, x0, false)
    · have hx : x = x0 := congrArg Prod.fst hxy
      rwa [hx]
    · rw [if_neg hxy] at hpos; linarith
  | succ k =>
    unfold euler_chain at hpos
    have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
    have hh0 : 0 ≤ (2 - theta) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
    have htk : theta + (k : ℝ) * ((2 - theta) / (N : ℝ)) ≤ 2 := by
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (𝓳                 hk)
      have h1 : (k : ℝ) * ((2 - theta) / (N : ℝ)) ≤ (N : ℝ) * ((2 - theta) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le hh0
      rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
    have hmid_nn := euler_mid_nonneg hf hs htk hd0 hd1 hh0 hh_small
      (euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small k (𝓳                 hk))
    exact euler_push_false_lt f s ell _ hmid_nn hpos

lemma euler_mid_false_lt {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d t h : ℝ} (hs : 0 < s) (ht : t ≤ 2) (_hd0 : 0 ≤ d) (_hd1 : d ≤ 1) (_hh0 : 0 ≤ h)
    (_hh_small : h * (n : ℝ) * kap_param s ≤ 1)
    {p : Omega n → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hinv : ∀ x y : Cube n, 0 < p (x, y, false) → F_rev f s t x < ell + 1)
    {x' y' : Cube n} (hpos : 0 < euler_mid f s d t h p (x', y', false)) :
    F_rev f s t x' < ell + 1 + 𝒩        (kap_param s) := by
  have hlog_pos : 0 < 𝒩        (kap_param s) := 𝔣            (kap_param_gt_one hs)
  by_cases hstay : 0 < p (x', y', false)
  · linarith [hinv x' y' hstay]
  have hp0 : p (x', y', false) = 0 := le_antisymm (not_lt.mp hstay) (hp _)
  unfold euler_mid at hpos
  rw [hp0, zero_mul, zero_add] at hpos
  have hex : ∃ i : Fin n,
      0 < p (flip i x', flip i y', false) * (h * rate_xy f s d t i (flip i x') false) +
          p (x', flip i y', false) * (h * rate_y f s d t i x' false) +
          p (flip i x', y', false) * (h * rate_x f s d t i (flip i x') false) := by
    by_contra hall; push Not at hall
    have hle : ∑ i : Fin n,
        (p (flip i x', flip i y', false) * (h * rate_xy f s d t i (flip i x') false) +
         p (x', flip i y', false) * (h * rate_y f s d t i x' false) +
         p (flip i x', y', false) * (h * rate_x f s d t i (flip i x') false)) ≤ 0 :=
      𝓘                 fun i _ => hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  have hflip_bound : ∀ z : Cube n, F_rev f s t z < ell + 1 → (z = x' ∨ z = flip i x') →
      F_rev f s t x' < ell + 1 + 𝒩        (kap_param s) := by
    intro z hz hzx
    rcases hzx with rfl | rfl
    · linarith
    · have hb := (Y_rev_bounds hf hs ht i (flip i x')).2
      unfold Y_rev at hb
      rw [flip_flip] at hb
      have hpos1 := f_rev_pos hf hs ht x'
      have hpos2 := f_rev_pos hf hs ht (flip i x')
      have hmul : f_rev f s t x' ≤ kap_param s * f_rev f s t (flip i x') := (div_le_iff₀ hpos2).mp hb
      have hlog := 𝓣               hpos1 hmul
      rw [𝓴            (by linarith [kap_param_gt_one hs]) (ne_of_gt hpos2)] at hlog
      unfold F_rev at hz ⊢; linarith
  by_cases h1 : 0 < p (flip i x', flip i y', false)
  · exact hflip_bound (flip i x') (hinv _ _ h1) (Or.inr rfl)
  by_cases h2 : 0 < p (x', flip i y', false)
  · exact hflip_bound x' (hinv _ _ h2) (Or.inl rfl)
  by_cases h3 : 0 < p (flip i x', y', false)
  · exact hflip_bound (flip i x') (hinv _ _ h3) (Or.inr rfl)
  have hp1 : p (flip i x', flip i y', false) = 0 := le_antisymm (not_lt.mp h1) (hp _)
  have hp2 : p (x', flip i y', false) = 0 := le_antisymm (not_lt.mp h2) (hp _)
  have hp3 : p (flip i x', y', false) = 0 := le_antisymm (not_lt.mp h3) (hp _)
  rw [hp1, hp2, hp3] at hi; simp at hi

/-- Total probability mass switching from false to true across all N steps is at most 1. -/
lemma euler_switch_mass_le_one {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    (ell : ℝ) {s d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) {N : ℕ} (hN : 0 < N)
    (hh_small : ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1) :
    let h := (2 - theta) / (N : ℝ)
    let p := euler_chain f s ell d theta x0 N
    (∑ k ∈ 𝒢            N,
      ∑ ω' : Omega n,
        if ω'.2.2 = false ∧ ell + 1 ≤ F_rev f s (theta + ((k + 1 : ℕ) : ℝ) * h) ω'.1
        then euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' else 0) ≤ 1 := by
  intro h p
  let indT : Omega n → ℝ := fun ω => if ω.2.2 then 1 else 0
  have hstep : ∀ k ∈ 𝒢            N,
      ∑ ω' : Omega n,
        (if ω'.2.2 = false ∧ ell + 1 ≤ F_rev f s (theta + ((k + 1 : ℕ) : ℝ) * h) ω'.1
         then euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' else 0) =
      (∑ ω : Omega n, p (k + 1) ω * indT ω) - (∑ ω : Omega n, p k ω * indT ω) := by
    intro k _
    have hp1 : ∑ ω : Omega n, p (k + 1) ω * indT ω =
        ∑ ω' : Omega n, euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' *
          indT (switch_state f s ell (theta + ((k + 1 : ℕ) : ℝ) * h) ω') :=
      euler_push_expect f s ell _ _ indT
    have hmid : ∑ ω' : Omega n, euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' * indT ω' =
        ∑ ω : Omega n, p k ω * indT ω := by
      have hm := euler_mid_expect f s d (theta + (k : ℝ) * h) h (p k) indT
      have hG0 : ∀ ω : Omega n, G_gen f s d (theta + (k : ℝ) * h) indT ω = 0 := by
        intro ω; unfold G_gen indT; simp
      simpa [hG0] using hm
    rw [hp1, ← hmid, ← 𝒴                     ]
    apply 𝒦                rfl; intro ω' _
    unfold switch_state indT
    cases hb : ω'.2.2
    · simp only [𝔏            , 𝒱                 , ↓reduceIte, mul_zero, sub_zero, true_and]
      by_cases hc : ell + 1 ≤ F_rev f s (theta + ((k + 1 : ℕ) : ℝ) * h) ω'.1
      · simp
      · simp
    · simp
  rw [𝒦                rfl hstep, 𝓻                    (fun k => ∑ ω : Omega n, p k ω * indT ω) N]
  have h0 : ∑ ω : Omega n, p 0 ω * indT ω = 0 := by
    apply 𝔗                 ; intro ω _
    dsimp only [p, euler_chain, indT]
    by_cases h : ω = (x0, x0, false)
    · subst h; simp
    · simp [h]
  have hN_le : ∑ ω : Omega n, p N ω * indT ω ≤ 1 := by
    calc ∑ ω : Omega n, p N ω * indT ω
        ≤ ∑ ω : Omega n, p N ω := 𝒪                 fun ω _ => by
          have hnn := euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small N (le_refl N) ω
          dsimp only [indT]; split_ifs <;> linarith
      _ = 1 := euler_chain_sum_one f s ell d theta x0 N N
  linarith

/-- Master Euler telescoping lemma for any C^{1,Lip} test G(t, ω) on [theta, 2]. -/
lemma euler_telescope {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    (ell : ℝ) {s d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) (G G' : ℝ → Omega n → ℝ)
    (hderiv : ∀ ω : Omega n, ∀ t ∈ Set.Icc theta 2, HasDerivAt (fun u => G u ω) (G' t ω) t)
    (hlip : ∀ ω : Omega n, IsLipOn (fun t => G' t ω) theta 2) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let h := (2 - theta) / (N : ℝ)
      let p := euler_chain f s ell d theta x0 N
      |(∑ ω : Omega n, p N ω * G 2 ω - G theta (x0, x0, false)) -
        (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
            (G' (theta + (k : ℝ) * h) ω + G_gen f s d (theta + (k : ℝ) * h) (G (theta + (k : ℝ) * h)) ω) +
         ∑ k ∈ 𝒢            N, ∑ ω' : Omega n,
            euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' *
              (G (theta + ((k + 1 : ℕ) : ℝ) * h)
                  (switch_state f s ell (theta + ((k + 1 : ℕ) : ℝ) * h) ω') -
               G (theta + ((k + 1 : ℕ) : ℝ) * h) ω'))| ≤ C_err / (N : ℝ) := by
  have hM_all : ∀ ω : Omega n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t h : ℝ, theta ≤ t → t + h ≤ 2 → 0 ≤ h → |G (t + h) ω - G t ω - h * G' t ω| ≤ M * h ^ 2 :=
    fun ω => taylor_err_of_lip_deriv (hderiv ω) (hlip ω)
  have hB_all : ∀ ω : Omega n, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc theta 2, |G' t ω| ≤ B :=
    fun ω => IsLipOn.bdd (le_of_lt htheta) (hlip ω)
  choose Mfn hM_nn hM_le using hM_all
  choose Bfn hB_nn hB_le using hB_all
  let M_max : ℝ := ∑ ω : Omega n, Mfn ω
  let B_max : ℝ := ∑ ω : Omega n, Bfn ω
  have hM_max_nn : 0 ≤ M_max := 𝒯                 fun ω _ => hM_nn ω
  have hB_max_nn : 0 ≤ B_max := 𝒯                 fun ω _ => hB_nn ω
  have hM_unif : ∀ (ω : Omega n) (t h : ℝ), theta ≤ t → t + h ≤ 2 → 0 ≤ h →
      |G (t + h) ω - G t ω - h * G' t ω| ≤ M_max * h ^ 2 := by
    intro ω t h ht hth hh
    have hle : Mfn ω ≤ M_max := 𝓅                    (fun ω' _ => hM_nn ω') (𝒽               ω)
    exact le_trans (hM_le ω t h ht hth hh) (mul_le_mul_of_nonneg_right hle (sq_nonneg h))
  have hB_unif : ∀ (ω : Omega n) (t : ℝ), t ∈ Set.Icc theta 2 → |G' t ω| ≤ B_max := by
    intro ω t ht
    have hle : Bfn ω ≤ B_max := 𝓅                    (fun ω' _ => hB_nn ω') (𝒽               ω)
    exact le_trans (hB_le ω t ht) hle
  let C_step : ℝ := M_max + 2 * (n : ℝ) * kap_param s * B_max
  have hkap_nn : 0 ≤ kap_param s := by linarith [kap_param_gt_one hs]
  have hC_step_nn : 0 ≤ C_step := by positivity
  refine ⟨C_step * (2 - theta) ^ 2, mul_nonneg hC_step_nn (sq_nonneg _), ?_⟩
  intro N hN hh_small h p
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (le_of_lt hNpos)
  have htele : ∑ ω : Omega n, p N ω * G 2 ω - G theta (x0, x0, false) =
      ∑ k ∈ 𝒢            N,
        ((∑ ω : Omega n, p (k + 1) ω * G (theta + ((k + 1 : ℕ) : ℝ) * h) ω) -
         (∑ ω : Omega n, p k ω * G (theta + (k : ℝ) * h) ω)) := by
    rw [𝓻                    (fun k => ∑ ω : Omega n, p k ω * G (theta + (k : ℝ) * h) ω) N]
    have hN2 : theta + (N : ℝ) * h = 2 := by dsimp only [h]; rw [mul_div_cancel₀ _ (ne_of_gt hNpos)]; ring
    have h0 : ∑ ω : Omega n, p 0 ω * G (theta + ((0 : ℕ) : ℝ) * h) ω = G theta (x0, x0, false) := by
      dsimp only [p, euler_chain]; simp
    rw [hN2, h0]
  rw [htele, 𝒥             , ← 𝒬                     , ← 𝒴                     ]
  have hper_k : ∀ k ∈ 𝒢            N,
      |((∑ ω : Omega n, p (k + 1) ω * G (theta + ((k + 1 : ℕ) : ℝ) * h) ω) -
        (∑ ω : Omega n, p k ω * G (theta + (k : ℝ) * h) ω)) -
       (h * ∑ ω : Omega n, p k ω *
           (G' (theta + (k : ℝ) * h) ω + G_gen f s d (theta + (k : ℝ) * h) (G (theta + (k : ℝ) * h)) ω) +
        ∑ ω' : Omega n, euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' *
           (G (theta + ((k + 1 : ℕ) : ℝ) * h)
               (switch_state f s ell (theta + ((k + 1 : ℕ) : ℝ) * h) ω') -
            G (theta + ((k + 1 : ℕ) : ℝ) * h) ω'))| ≤ C_step * h ^ 2 := by
    intro k hk
    rw [𝒲               ] at hk
    set tk := theta + (k : ℝ) * h
    have htk1 : theta + ((k + 1 : ℕ) : ℝ) * h = tk + h := by dsimp only [tk]; push_cast; ring
    rw [htk1]
    have htk_ge : theta ≤ tk := by dsimp only [tk]; linarith [mul_nonneg (𝓁               k) hh0]
    have htk_le : tk + h ≤ 2 := by
      dsimp only [tk, h]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (𝓎                 hk)
      have h1 : ((k + 1 : ℕ) : ℝ) * ((2 - theta) / (N : ℝ)) ≤ (N : ℝ) * ((2 - theta) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk1 hh0
      rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1
      push_cast at h1; linarith
    have hp_nn : ∀ ω, 0 ≤ p k ω := euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small k (le_of_lt hk)
    have htk_le2 : tk ≤ 2 := by linarith
    have hmid_nn : ∀ ω', 0 ≤ euler_mid f s d tk h (p k) ω' :=
      euler_mid_nonneg hf hs htk_le2 hd0 hd1 hh0 hh_small hp_nn
    have hmid_sum1 : ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' = 1 := by
      have hm := euler_mid_expect f s d tk h (p k) (fun _ => 1)
      simp only [mul_one, G_gen, sub_self, mul_zero, add_zero, 𝓖                    ] at hm
      rw [hm, euler_chain_sum_one f s ell d theta x0 N k]
    have hpush := euler_push_expect f s ell (tk + h) (euler_mid f s d tk h (p k)) (G (tk + h))
    have hmid_G := euler_mid_expect f s d tk h (p k) (G tk)
    have hmid_G' := euler_mid_expect f s d tk h (p k) (G' tk)
    have hdiff_eq :
        ((∑ ω : Omega n, p (k + 1) ω * G (tk + h) ω) - (∑ ω : Omega n, p k ω * G tk ω)) -
        (h * ∑ ω : Omega n, p k ω * (G' tk ω + G_gen f s d tk (G tk) ω) +
         ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' *
            (G (tk + h) (switch_state f s ell (tk + h) ω') - G (tk + h) ω')) =
        (∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * (G (tk + h) ω' - G tk ω' - h * G' tk ω')) +
        h ^ 2 * ∑ ω : Omega n, p k ω * G_gen f s d tk (G' tk) ω := by
      have hp1_eq : ∑ ω : Omega n, p (k + 1) ω * G (tk + h) ω =
          ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * G (tk + h) (switch_state f s ell (tk + h) ω') := by
        dsimp only [p, euler_chain]
        change ∑ ω : Omega n, euler_push f s ell (theta + ((k + 1 : ℕ) : ℝ) * h)
          (euler_mid f s d (theta + (k : ℝ) * h) h (p k)) ω * G (tk + h) ω = _
        rw [htk1]
        exact hpush
      rw [hp1_eq]
      have h1 : ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * G (tk + h) (switch_state f s ell (tk + h) ω') -
          ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' *
            (G (tk + h) (switch_state f s ell (tk + h) ω') - G (tk + h) ω') =
          ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * G (tk + h) ω' := by
        rw [← 𝒴                     ]; apply 𝒦                rfl; intro ω' _; ring
      have h2 : ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * (G (tk + h) ω' - G tk ω' - h * G' tk ω') =
          (∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * G (tk + h) ω') -
          (∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * G tk ω') -
          h * ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * G' tk ω' := by
        rw [𝒥             , ← 𝒴                     , ← 𝒴                     ]
        apply 𝒦                rfl; intro ω' _; ring
      have h3 : (∑ ω : Omega n, p k ω * (G tk ω + h * G_gen f s d tk (G tk) ω)) =
          (∑ ω : Omega n, p k ω * G tk ω) + h * ∑ ω : Omega n, p k ω * G_gen f s d tk (G tk) ω := by
        rw [𝒥             , ← 𝒬                     ]; apply 𝒦                rfl; intro ω _; ring
      have h4 : (∑ ω : Omega n, p k ω * (G' tk ω + h * G_gen f s d tk (G' tk) ω)) =
          (∑ ω : Omega n, p k ω * G' tk ω) + h * ∑ ω : Omega n, p k ω * G_gen f s d tk (G' tk) ω := by
        rw [𝒥             , ← 𝒬                     ]; apply 𝒦                rfl; intro ω _; ring
      have h5 : h * ∑ ω : Omega n, p k ω * (G' tk ω + G_gen f s d tk (G tk) ω) =
          h * (∑ ω : Omega n, p k ω * G' tk ω) + h * (∑ ω : Omega n, p k ω * G_gen f s d tk (G tk) ω) := by
        rw [← mul_add, ← 𝒬                     ]; congr 1; apply 𝒦                rfl; intro ω _; ring
      rw [h2, hmid_G, hmid_G', h3, h4, h5]
      linarith
    rw [hdiff_eq]
    have hterm1 : |∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * (G (tk + h) ω' - G tk ω' - h * G' tk ω')| ≤
        M_max * h ^ 2 := by
      calc _ ≤ ∑ ω' : Omega n, |euler_mid f s d tk h (p k) ω' * (G (tk + h) ω' - G tk ω' - h * G' tk ω')| :=
            𝒸                         _ _
        _ ≤ ∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * (M_max * h ^ 2) := by
            apply 𝒪                ; intro ω' _
            rw [abs_mul, abs_of_nonneg (hmid_nn ω')]
            exact mul_le_mul_of_nonneg_left (hM_unif ω' tk h htk_ge htk_le hh0) (hmid_nn ω')
        _ = (∑ ω' : Omega n, euler_mid f s d tk h (p k) ω') * (M_max * h ^ 2) := (𝓀              _ _ _).symm
        _ = M_max * h ^ 2 := by rw [hmid_sum1, one_mul]
    have hgen_bd : ∀ ω : Omega n, |G_gen f s d tk (G' tk) ω| ≤ 2 * (n : ℝ) * kap_param s * B_max := by
      intro ω; unfold G_gen
      calc _ ≤ ∑ i : Fin n,
              |rate_xy f s d tk i ω.1 ω.2.2 * (G' tk (flip i ω.1, flip i ω.2.1, ω.2.2) - G' tk ω) +
               rate_y f s d tk i ω.1 ω.2.2 * (G' tk (ω.1, flip i ω.2.1, ω.2.2) - G' tk ω) +
               rate_x f s d tk i ω.1 ω.2.2 * (G' tk (flip i ω.1, ω.2.1, ω.2.2) - G' tk ω)| :=
            𝒸                         _ _
        _ ≤ ∑ _i : Fin n, (2 * kap_param s * B_max) := by
            apply 𝒪                ; intro i _
            have hr := rate_nonneg hf hs htk_le2 hd0 hd1 i ω.1 ω.2.2
            have hsum := rate_sum_le hf hs htk_le2 hd0 i ω.1 ω.2.2
            have hd1' : |G' tk (flip i ω.1, flip i ω.2.1, ω.2.2) - G' tk ω| ≤ 2 * B_max := by
              have := abs_sub (G' tk (flip i ω.1, flip i ω.2.1, ω.2.2)) (G' tk ω)
              linarith [hB_unif (flip i ω.1, flip i ω.2.1, ω.2.2) tk ⟨htk_ge, htk_le2⟩,
                        hB_unif ω tk ⟨htk_ge, htk_le2⟩]
            have hd2' : |G' tk (ω.1, flip i ω.2.1, ω.2.2) - G' tk ω| ≤ 2 * B_max := by
              have := abs_sub (G' tk (ω.1, flip i ω.2.1, ω.2.2)) (G' tk ω)
              linarith [hB_unif (ω.1, flip i ω.2.1, ω.2.2) tk ⟨htk_ge, htk_le2⟩,
                        hB_unif ω tk ⟨htk_ge, htk_le2⟩]
            have hd3' : |G' tk (flip i ω.1, ω.2.1, ω.2.2) - G' tk ω| ≤ 2 * B_max := by
              have := abs_sub (G' tk (flip i ω.1, ω.2.1, ω.2.2)) (G' tk ω)
              linarith [hB_unif (flip i ω.1, ω.2.1, ω.2.2) tk ⟨htk_ge, htk_le2⟩,
                        hB_unif ω tk ⟨htk_ge, htk_le2⟩]
            have ha1 := abs_add_le
              (rate_xy f s d tk i ω.1 ω.2.2 * (G' tk (flip i ω.1, flip i ω.2.1, ω.2.2) - G' tk ω) +
               rate_y f s d tk i ω.1 ω.2.2 * (G' tk (ω.1, flip i ω.2.1, ω.2.2) - G' tk ω))
              (rate_x f s d tk i ω.1 ω.2.2 * (G' tk (flip i ω.1, ω.2.1, ω.2.2) - G' tk ω))
            have ha2 := abs_add_le
              (rate_xy f s d tk i ω.1 ω.2.2 * (G' tk (flip i ω.1, flip i ω.2.1, ω.2.2) - G' tk ω))
              (rate_y f s d tk i ω.1 ω.2.2 * (G' tk (ω.1, flip i ω.2.1, ω.2.2) - G' tk ω))
            rw [abs_mul, abs_of_nonneg hr.2.2] at ha1
            rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg hr.2.1] at ha2
            nlinarith
        _ = 2 * (n : ℝ) * kap_param s * B_max := by simp; ring
    have hterm2 : |h ^ 2 * ∑ ω : Omega n, p k ω * G_gen f s d tk (G' tk) ω| ≤
        (2 * (n : ℝ) * kap_param s * B_max) * h ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
      have hs_le : |∑ ω : Omega n, p k ω * G_gen f s d tk (G' tk) ω| ≤ 2 * (n : ℝ) * kap_param s * B_max := by
        calc _ ≤ ∑ ω : Omega n, |p k ω * G_gen f s d tk (G' tk) ω| := 𝒸                         _ _
          _ ≤ ∑ ω : Omega n, p k ω * (2 * (n : ℝ) * kap_param s * B_max) := by
              apply 𝒪                ; intro ω _
              rw [abs_mul, abs_of_nonneg (hp_nn ω)]
              exact mul_le_mul_of_nonneg_left (hgen_bd ω) (hp_nn ω)
          _ = (∑ ω : Omega n, p k ω) * (2 * (n : ℝ) * kap_param s * B_max) := (𝓀              _ _ _).symm
          _ = _ := by rw [euler_chain_sum_one f s ell d theta x0 N k, one_mul]
      have := mul_le_mul_of_nonneg_left hs_le (sq_nonneg h); linarith
    have htri := abs_add_le
      (∑ ω' : Omega n, euler_mid f s d tk h (p k) ω' * (G (tk + h) ω' - G tk ω' - h * G' tk ω'))
      (h ^ 2 * ∑ ω : Omega n, p k ω * G_gen f s d tk (G' tk) ω)
    dsimp only [C_step]; linarith
  calc _ ≤ ∑ k ∈ 𝒢            N, (C_step * h ^ 2) :=
        le_trans (𝒸                         _ _) (𝒪                 hper_k)
    _ = (N : ℝ) * (C_step * h ^ 2) := by simp
    _ = C_step * (2 - theta) ^ 2 / (N : ℝ) := by dsimp only [h]; field_simp [ne_of_gt hNpos]

/-! ### Stage 2B.4: Switched Supermartingale, Stopped Score, Localized TV & Pointwise Band Contraction -/

noncomputable def Xi_sw {n : ℕ} (f : Cube n → ℝ) (s ell d theta : ℝ) (x0 : Cube n)
    (t : ℝ) (ω : Omega n) : ℝ :=
  if ω.2.2 then F_rev f s t ω.2.1 - F_rev f s t ω.1 + d * (ell + 1 - F_rev f s theta x0)
  else F_rev f s t ω.2.1 - (1 - d) * F_rev f s t ω.1 - d * F_rev f s theta x0

noncomputable def M_sw {n : ℕ} (f : Cube n → ℝ) (s ell d theta : ℝ) (x0 : Cube n)
    (t : ℝ) (ω : Omega n) : ℝ :=
  𝒞        (Xi_sw f s ell d theta x0 t ω)

/-- Proposition 4.3 (switched supermartingale drift): (d_t + G_t)(M_sw * H_t(y)) <= 0. -/
lemma switched_supermartingale_drift {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta t : ℝ} (hs : 0 < s) (ht : t ≤ 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) {h : Cube n → ℝ} (hh : ∀ z, 0 ≤ h z) (ω : Omega n) :
    let H := fun u y => P_rev f s u y h
    let G := fun u (ω' : Omega n) => M_sw f s ell d theta x0 u ω' * H u ω'.2.1
    ∃ G' : ℝ, HasDerivAt (fun u => G u ω) G' t ∧ G' + G_gen f s d t (G t) ω ≤ 0 := by
  intro H G
  rcases ω with ⟨x, y, b⟩
  have hH_nn : 0 ≤ H t y := P_rev_nonneg hf hs ht hh y
  have hM_pos : 0 < M_sw f s ell d theta x0 t (x, y, b) := 𝒰            _
  have hXi_deriv : HasDerivAt (fun u => Xi_sw f s ell d theta x0 u (x, y, b))
      (∑ i : Fin n, (S_rev f s i t y - (if b then 1 else 1 - d) * S_rev f s i t x)) t := by
    unfold Xi_sw
    cases b
    · simp only [𝒱                 , ↓reduceIte]
      have h1 := hasDerivAt_F_rev hf hs ht y
      have h2 := (hasDerivAt_F_rev hf hs ht x).const_mul (1 - d)
      have h3 := (h1.fun_sub h2).fun_sub (hasDerivAt_const t (d * F_rev f s theta x0))
      refine h3.congr_deriv ?_
      rw [𝒥             , ← 𝒴                     ]; ring
    · simp only [↓reduceIte, one_mul]
      have h1 := hasDerivAt_F_rev hf hs ht y
      have h2 := hasDerivAt_F_rev hf hs ht x
      have h3 := (h1.fun_sub h2).fun_add (hasDerivAt_const t (d * (ell + 1 - F_rev f s theta x0)))
      refine h3.congr_deriv ?_
      rw [← 𝒴                     ]; ring
  have hM_deriv : HasDerivAt (fun u => M_sw f s ell d theta x0 u (x, y, b))
      (M_sw f s ell d theta x0 t (x, y, b) *
        ∑ i : Fin n, (S_rev f s i t y - (if b then 1 else 1 - d) * S_rev f s i t x)) t := by
    unfold M_sw
    exact ((𝓃                   _).comp t hXi_deriv).congr_deriv (by ring)
  have hH_deriv : HasDerivAt (fun u => H u y) (-L_rev f s t (H t) y) t :=
    hasDerivAt_P_rev hf hs ht h y
  refine ⟨_, hM_deriv.fun_mul hH_deriv, ?_⟩
  -- Factor out M_sw > 0 and compute coordinate by coordinate
  have hratio_y : ∀ i : Fin n,
      M_sw f s ell d theta x0 t (x, flip i y, b) =
        M_sw f s ell d theta x0 t (x, y, b) * Y_rev f s i t y := by
    intro i; unfold M_sw Xi_sw
    have hpos1 := f_rev_pos hf hs ht y
    have hpos2 := f_rev_pos hf hs ht (flip i y)
    have hlog : F_rev f s t (flip i y) - F_rev f s t y = 𝒩        (Y_rev f s i t y) := by
      unfold F_rev Y_rev; rw [𝓓            (ne_of_gt hpos2) (ne_of_gt hpos1)]
    cases b <;> simp only [𝒱                 , ↓reduceIte]
    · rw [← 𝓔            (Y_rev_pos hf hs ht i y), ← 𝓂           ]; congr 1; linarith
    · rw [← 𝓔            (Y_rev_pos hf hs ht i y), ← 𝓂           ]; congr 1; linarith
  have hratio_x : ∀ i : Fin n,
      M_sw f s ell d theta x0 t (flip i x, y, b) =
        M_sw f s ell d theta x0 t (x, y, b) * Y_rev f s i t x ^ (-(if b then (1 : ℝ) else 1 - d)) := by
    intro i; unfold M_sw Xi_sw
    have hpos1 := f_rev_pos hf hs ht x
    have hpos2 := f_rev_pos hf hs ht (flip i x)
    have hYpos := Y_rev_pos hf hs ht i x
    have hlog : F_rev f s t (flip i x) - F_rev f s t x = 𝒩        (Y_rev f s i t x) := by
      unfold F_rev Y_rev; rw [𝓓            (ne_of_gt hpos2) (ne_of_gt hpos1)]
    rw [𝓭                    hYpos, ← 𝓂           ]; congr 1
    cases b <;> simp only [𝒱                 , ↓reduceIte]
    · linear_combination -(1 - d) * hlog
    · linear_combination -hlog
  have hratio_xy : ∀ i : Fin n,
      M_sw f s ell d theta x0 t (flip i x, flip i y, b) =
        M_sw f s ell d theta x0 t (x, y, b) * Y_rev f s i t y *
          Y_rev f s i t x ^ (-(if b then (1 : ℝ) else 1 - d)) := by
    intro i; unfold M_sw Xi_sw
    have hpx1 := f_rev_pos hf hs ht x; have hpx2 := f_rev_pos hf hs ht (flip i x)
    have hpy1 := f_rev_pos hf hs ht y; have hpy2 := f_rev_pos hf hs ht (flip i y)
    have hYx := Y_rev_pos hf hs ht i x; have hYy := Y_rev_pos hf hs ht i y
    have hlogx : F_rev f s t (flip i x) - F_rev f s t x = 𝒩        (Y_rev f s i t x) := by
      unfold F_rev Y_rev; rw [𝓓            (ne_of_gt hpx2) (ne_of_gt hpx1)]
    have hlogy : F_rev f s t (flip i y) - F_rev f s t y = 𝒩        (Y_rev f s i t y) := by
      unfold F_rev Y_rev; rw [𝓓            (ne_of_gt hpy2) (ne_of_gt hpy1)]
    rw [𝓭                    hYx, ← 𝓔            hYy, ← 𝓂           , ← 𝓂           ]; congr 1
    cases b <;> simp only [𝒱                 , ↓reduceIte]
    · linear_combination hlogy - (1 - d) * hlogx
    · linear_combination hlogy - hlogx
  -- Sum coordinate contributions
  have hcoord :
      (M_sw f s ell d theta x0 t (x, y, b) *
        ∑ i : Fin n, (S_rev f s i t y - (if b then 1 else 1 - d) * S_rev f s i t x)) * H t y +
      M_sw f s ell d theta x0 t (x, y, b) * -L_rev f s t (H t) y +
      G_gen f s d t (G t) (x, y, b) =
      M_sw f s ell d theta x0 t (x, y, b) * H t y *
        ∑ i : Fin n,
          (if b then (0 : ℝ) else -(1 / 2 : ℝ) * ((1 - d) + d * Y_rev f s i t x - Y_rev f s i t x ^ d)) := by
    unfold G_gen G L_rev
    rw [𝒥             , 𝓀             , 𝒥             , 𝒥             , ← 𝒷                     ,
        𝒥             , ← 𝒬                     , ← 𝒬                     ]
    apply 𝒦                rfl; intro i _
    rw [hratio_xy i, hratio_y i, hratio_x i]
    set M0 := M_sw f s ell d theta x0 t (x, y, b)
    set Yx := Y_rev f s i t x
    set Yy := Y_rev f s i t y
    have hYx_pos : 0 < Yx := Y_rev_pos hf hs ht i x
    unfold rate_xy rate_y rate_x S_rev
    cases b
    · simp only [𝒱                 , ↓reduceIte]
      have hpow1 : Yx * Yx ^ (-(1 - d)) = Yx ^ d := by
        conv_lhs => arg 1; rw [← 𝔍             Yx]
        rw [← 𝔎             hYx_pos]; congr 1; ring
      have hpow2 : Yx ^ (1 - d) * Yx ^ (-(1 - d)) = 1 := by
        rw [← 𝔎             hYx_pos]; simp
      split_ifs
      · calc M0 * ((1 - Yy) / 2 - (1 - d) * ((1 - Yx) / 2)) * H t y +
              M0 * -((1 / 2 : ℝ) * (Yy * (H t (flip i y) - H t y))) +
              (Yx / 2 * (M0 * Yy * Yx ^ (-(1 - d)) * H t (flip i y) - M0 * H t y) +
               (1 - Yx ^ d) / 2 * (M0 * Yy * H t (flip i y) - M0 * H t y) +
               0 * (M0 * Yx ^ (-(1 - d)) * H t y - M0 * H t y))
            = M0 * H t (flip i y) * (Yy / 2) * (Yx * Yx ^ (-(1 - d)) - Yx ^ d) +
              M0 * H t y * (-(1 / 2 : ℝ) * ((1 - d) + d * Yx - Yx ^ d)) := by ring
          _ = _ := by rw [hpow1]; ring
      · calc M0 * ((1 - Yy) / 2 - (1 - d) * ((1 - Yx) / 2)) * H t y +
              M0 * -((1 / 2 : ℝ) * (Yy * (H t (flip i y) - H t y))) +
              (Yx ^ (1 - d) / 2 * (M0 * Yy * Yx ^ (-(1 - d)) * H t (flip i y) - M0 * H t y) +
               0 * (M0 * Yy * H t (flip i y) - M0 * H t y) +
               (Yx - Yx ^ (1 - d)) / 2 * (M0 * Yx ^ (-(1 - d)) * H t y - M0 * H t y))
            = M0 * H t (flip i y) * (Yy / 2) * (Yx ^ (1 - d) * Yx ^ (-(1 - d)) - 1) +
              M0 * H t y * (1 / 2 : ℝ) * ((Yx * Yx ^ (-(1 - d)) - Yx ^ (1 - d) * Yx ^ (-(1 - d))) +
                (1 - (1 - d) * (1 - Yx) - Yx)) := by ring
          _ = _ := by rw [hpow1, hpow2]; ring
    · simp only [↓reduceIte, one_mul]
      have hpow1 : Yx * Yx ^ (-(1 : ℝ)) = 1 := by
        rw [𝕄                ]; exact mul_inv_cancel₀ (ne_of_gt hYx_pos)
      calc M0 * ((1 - Yy) / 2 - (1 - Yx) / 2) * H t y +
            M0 * -((1 / 2 : ℝ) * (Yy * (H t (flip i y) - H t y))) +
            (Yx / 2 * (M0 * Yy * Yx ^ (-(1 : ℝ)) * H t (flip i y) - M0 * H t y) +
             0 * (M0 * Yy * H t (flip i y) - M0 * H t y) +
             0 * (M0 * Yx ^ (-(1 : ℝ)) * H t y - M0 * H t y))
          = M0 * H t (flip i y) * (Yy / 2) * (Yx * Yx ^ (-(1 : ℝ)) - 1) := by ring
        _ = _ := by rw [hpow1]; ring
  rw [hcoord]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hM_pos) hH_nn)
  apply 𝓘                ; intro i _
  cases b
  · simp only [𝒱                 , ↓reduceIte]
    have hle := rpow_le_linear (Y_rev_pos hf hs ht i x) hd0 hd1
    linarith
  · simp

/-- Finite-N Proposition 4.3: E_{p_N}[M_{T_o} h(W_{T_o})] <= P_rev(theta, x0, h) + C / N. -/
lemma euler_prop_4_3 {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) {h_test : Cube n → ℝ} (hh_nn : ∀ z, 0 ≤ h_test z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let p := euler_chain f s ell d theta x0 N
      ∑ ω : Omega n, p N ω * (M_sw f s ell d theta x0 2 ω * h_test ω.2.1) ≤
        P_rev f s theta x0 h_test + C / (N : ℝ) := by
  let G : ℝ → Omega n → ℝ := fun u ω => M_sw f s ell d theta x0 u ω * P_rev f s u ω.2.1 h_test
  let G' : ℝ → Omega n → ℝ := fun u ω =>
    M_sw f s ell d theta x0 u ω *
      (∑ i : Fin n, (S_rev f s i u ω.2.1 - (if ω.2.2 then 1 else 1 - d) * S_rev f s i u ω.1)) *
      P_rev f s u ω.2.1 h_test +
    M_sw f s ell d theta x0 u ω * (-L_rev f s u (fun z => P_rev f s u z h_test) ω.2.1)
  have hderiv : ∀ ω : Omega n, ∀ t ∈ Set.Icc theta 2, HasDerivAt (fun u => G u ω) (G' t ω) t := by
    intro ⟨x, y, b⟩ t ht
    have hXi : HasDerivAt (fun u => Xi_sw f s ell d theta x0 u (x, y, b))
        (∑ i : Fin n, (S_rev f s i t y - (if b then 1 else 1 - d) * S_rev f s i t x)) t := by
      unfold Xi_sw
      cases b
      · simp only [𝒱                 , ↓reduceIte]
        have h1 := hasDerivAt_F_rev hf hs ht.2 y
        have h2 := (hasDerivAt_F_rev hf hs ht.2 x).const_mul (1 - d)
        exact ((h1.fun_sub h2).fun_sub (hasDerivAt_const t (d * F_rev f s theta x0))).congr_deriv
          (by rw [𝒥             , ← 𝒴                     ]; ring)
      · simp only [↓reduceIte, one_mul]
        have h1 := hasDerivAt_F_rev hf hs ht.2 y
        have h2 := hasDerivAt_F_rev hf hs ht.2 x
        exact ((h1.fun_sub h2).fun_add (hasDerivAt_const t (d * (ell + 1 - F_rev f s theta x0)))).congr_deriv
          (by rw [← 𝒴                     ]; ring)
    have hM : HasDerivAt (fun u => M_sw f s ell d theta x0 u (x, y, b))
        (M_sw f s ell d theta x0 t (x, y, b) *
          ∑ i : Fin n, (S_rev f s i t y - (if b then 1 else 1 - d) * S_rev f s i t x)) t := by
      unfold M_sw; exact ((𝓃                   _).comp t hXi).congr_deriv (by ring)
    exact hM.fun_mul (hasDerivAt_P_rev hf hs ht.2 h_test y)
  have hlip : ∀ ω : Omega n, IsLipOn (fun t => G' t ω) theta 2 := by
    intro ⟨x, y, b⟩
    have hle := le_of_lt htheta
    have hM_lip : IsLipOn (fun u => M_sw f s ell d theta x0 u (x, y, b)) theta 2 := by
      unfold M_sw Xi_sw
      cases b
      · simp only [𝒱                 , ↓reduceIte]
        exact (((isLipOn_F_rev hf hs hle y).sub ((isLipOn_F_rev hf hs hle x).const_mul (1 - d))).sub
          (IsLipOn.const _ theta 2)).exp hle
      · simp only [↓reduceIte]
        exact (((isLipOn_F_rev hf hs hle y).sub (isLipOn_F_rev hf hs hle x)).add
          (IsLipOn.const _ theta 2)).exp hle
    have hS_lip : IsLipOn (fun u => ∑ i : Fin n,
        (S_rev f s i u y - (if b then 1 else 1 - d) * S_rev f s i u x)) theta 2 :=
      IsLipOn.sum 𝒳           fun i _ =>
        (isLipOn_S_rev hf hs hle i y).sub ((isLipOn_S_rev hf hs hle i x).const_mul _)
    have hL_lip : IsLipOn (fun u => -L_rev f s u (fun z => P_rev f s u z h_test) y) theta 2 := by
      unfold L_rev
      exact (IsLipOn.const_mul (1 / 2 : ℝ) (IsLipOn.sum 𝒳           fun i _ =>
        (isLipOn_Y_rev hf hs hle i y).mul hle
          ((isLipOn_P_rev hf hs hle h_test (flip i y)).sub (isLipOn_P_rev hf hs hle h_test y)))).neg
    exact ((hM_lip.mul hle hS_lip).mul hle (isLipOn_P_rev hf hs hle h_test y)).add (hM_lip.mul hle hL_lip)
  obtain ⟨C_err, hC_nn, htele⟩ := euler_telescope hf ell hs htheta hd0 hd1 x0 G G' hderiv hlip
  refine ⟨C_err, hC_nn, ?_⟩
  intro N hN hh_small p
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
  have hh0 : 0 ≤ (2 - theta) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hNpos)
  have hbound := (abs_le.mp (htele N hN hh_small)).2
  -- G 2 ω = M_sw 2 ω * h_test ω.2.1, G theta (x0, x0, false) = P_rev theta x0 h_test
  have hG2 : ∀ ω : Omega n, G 2 ω = M_sw f s ell d theta x0 2 ω * h_test ω.2.1 := fun ω => by
    dsimp only [G]; rw [P_rev_at_two hf hs h_test ω.2.1]
  have hG0 : G theta (x0, x0, false) = P_rev f s theta x0 h_test := by
    dsimp only [G]; unfold M_sw Xi_sw; simp only [𝒱                 , ↓reduceIte]
    have : F_rev f s theta x0 - (1 - d) * F_rev f s theta x0 - d * F_rev f s theta x0 = 0 := by ring
    rw [this, 𝔀            , one_mul]
  -- Drift <= 0 at every step k
  have hdrift_le : ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
      p k ω * (G' (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) ω +
        G_gen f s d (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) (G (theta + (k : ℝ) * ((2 - theta) / (N : ℝ)))) ω) ≤ 0 := by
    apply 𝓘                ; intro k hk
    rw [𝒲               ] at hk
    set tk := theta + (k : ℝ) * ((2 - theta) / (N : ℝ))
    have htk_le : tk ≤ 2 := by
      dsimp only [tk]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hk)
      have h1 : (k : ℝ) * ((2 - theta) / (N : ℝ)) ≤ (N : ℝ) * ((2 - theta) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le hh0
      rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
    have htk_ge : theta ≤ tk := by dsimp only [tk]; linarith [mul_nonneg (𝓁               k) hh0]
    apply 𝓘                ; intro ω _
    have hp_nn := euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small k (le_of_lt hk) ω
    obtain ⟨G'_val, hdv, hle0⟩ := switched_supermartingale_drift hf hs htk_le hd0 hd1 x0 hh_nn ω
    have huniq : G'_val = G' tk ω := hdv.unique (hderiv ω tk ⟨htk_ge, htk_le⟩)
    rw [← huniq]
    exact mul_nonpos_of_nonneg_of_nonpos hp_nn hle0
  -- Switch term <= 0 at every step k (switching false -> true multiplies M_sw by exp(d*(ell+1 - F)) <= 1!)
  have hswitch_le : ∑ k ∈ 𝒢            N, ∑ ω' : Omega n,
      euler_mid f s d (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) ((2 - theta) / (N : ℝ)) (p k) ω' *
        (G (theta + ((k + 1 : ℕ) : ℝ) * ((2 - theta) / (N : ℝ)))
            (switch_state f s ell (theta + ((k + 1 : ℕ) : ℝ) * ((2 - theta) / (N : ℝ))) ω') -
         G (theta + ((k + 1 : ℕ) : ℝ) * ((2 - theta) / (N : ℝ))) ω') ≤ 0 := by
    apply 𝓘                ; intro k hk
    rw [𝒲               ] at hk
    set hstep := (2 - theta) / (N : ℝ)
    set tk := theta + (k : ℝ) * hstep
    set tk1 := theta + ((k + 1 : ℕ) : ℝ) * hstep
    have htk1_le : tk1 ≤ 2 := by
      dsimp only [tk1, hstep]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (𝓎                 hk)
      have h1 : ((k + 1 : ℕ) : ℝ) * ((2 - theta) / (N : ℝ)) ≤ (N : ℝ) * ((2 - theta) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk1 hh0
      rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
    have htk_le : tk ≤ 2 := by
      have : tk ≤ tk1 := by dsimp only [tk, tk1]; push_cast; linarith [hh0]
      linarith
    have hmid_nn := euler_mid_nonneg hf hs htk_le hd0 hd1 hh0 hh_small
      (euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small k (le_of_lt hk))
    apply 𝓘                ; intro ⟨x', y', b'⟩ _
    apply mul_nonpos_of_nonneg_of_nonpos (hmid_nn _)
    dsimp only [G, switch_state]
    cases b'
    · simp only [𝔏            ]
      by_cases hge : ell + 1 ≤ F_rev f s tk1 x'
      · simp only [decide_eq_true_eq.mpr hge]
        have hH := P_rev_nonneg hf hs htk1_le hh_nn y'
        have hM_le : M_sw f s ell d theta x0 tk1 (x', y', true) ≤ M_sw f s ell d theta x0 tk1 (x', y', false) := by
          unfold M_sw Xi_sw; simp only [↓reduceIte, 𝒱                 ]
          apply 𝓉.mpr              ; nlinarith
        nlinarith
      · simp [hge]
    · simp
  simp_rw [hG2] at hbound
  rw [hG0] at hbound
  have hmul_le : ((2 - theta) / (N : ℝ)) * _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh0 hdrift_le
  linarith

/-- Finite-N reverse marginal approximation: |E_{p_N}[h(V_{T_o})] - P_rev(theta, x0, h)| <= C / N. -/
lemma euler_V_marginal {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    (ell : ℝ) {s d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) (h_test : Cube n → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let p := euler_chain f s ell d theta x0 N
      |(∑ ω : Omega n, p N ω * h_test ω.1) - P_rev f s theta x0 h_test| ≤ C / (N : ℝ) := by
  let G : ℝ → Omega n → ℝ := fun u ω => P_rev f s u ω.1 h_test
  let G' : ℝ → Omega n → ℝ := fun u ω => -L_rev f s u (fun z => P_rev f s u z h_test) ω.1
  have hderiv : ∀ ω : Omega n, ∀ t ∈ Set.Icc theta 2, HasDerivAt (fun u => G u ω) (G' t ω) t :=
    fun ω t ht => hasDerivAt_P_rev hf hs ht.2 h_test ω.1
  have hlip : ∀ ω : Omega n, IsLipOn (fun t => G' t ω) theta 2 := by
    intro ω; have hle := le_of_lt htheta
    unfold G' L_rev
    exact (IsLipOn.const_mul (1 / 2 : ℝ) (IsLipOn.sum 𝒳           fun i _ =>
      (isLipOn_Y_rev hf hs hle i ω.1).mul hle
        ((isLipOn_P_rev hf hs hle h_test (flip i ω.1)).sub (isLipOn_P_rev hf hs hle h_test ω.1)))).neg
  obtain ⟨C, hC_nn, htele⟩ := euler_telescope hf ell hs htheta hd0 hd1 x0 G G' hderiv hlip
  refine ⟨C, hC_nn, fun N hN hh_small => ?_⟩
  have hb := htele N hN hh_small
  have hG2 : ∀ ω : Omega n, G 2 ω = h_test ω.1 := fun ω => P_rev_at_two hf hs h_test ω.1
  have hdrift0 : ∀ t ω, G' t ω + G_gen f s d t (G t) ω = 0 := fun t ω => by
    dsimp only [G, G']
    rw [G_gen_only_x f s d t (fun z => P_rev f s t z h_test) ω]; ring
  have hsw0 : ∀ t ω', G t (switch_state f s ell t ω') - G t ω' = 0 := fun t ω' => by
    dsimp only [G, switch_state]; ring
  simpa [hG2, hdrift0, hsw0, G] using hb

/-- Finite-N Lemma 3.4 (stopped score energy). -/
lemma euler_score_energy {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta : ℝ} (hs : 0 < s) (htheta : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {x0 : Cube n} (hx0 : F_rev f s theta x0 < ell + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let h := (2 - theta) / (N : ℝ)
      let p := euler_chain f s ell d theta x0 N
      h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        (if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) ≤
        kap_param s * (ell - F_rev f s theta x0 + 1 + 𝒩        (kap_param s)) + C / (N : ℝ) := by
  let cap : ℝ := ell + 1 + 𝒩        (kap_param s)
  let G : ℝ → Omega n → ℝ := fun u ω => if ω.2.2 then cap else F_rev f s u ω.1
  let G' : ℝ → Omega n → ℝ := fun u ω => if ω.2.2 then 0 else ∑ i : Fin n, S_rev f s i u ω.1
  have hderiv : ∀ ω : Omega n, ∀ t ∈ Set.Icc theta 2, HasDerivAt (fun u => G u ω) (G' t ω) t := by
    intro ⟨x, y, b⟩ t ht
    cases b
    · simpa [G, G'] using hasDerivAt_F_rev hf hs ht.2 x
    · simpa [G, G'] using hasDerivAt_const t cap
  have hlip : ∀ ω : Omega n, IsLipOn (fun t => G' t ω) theta 2 := by
    intro ⟨x, y, b⟩; have hle := le_of_lt htheta
    cases b
    · simpa [G'] using IsLipOn.sum 𝒳           fun i _ => isLipOn_S_rev hf hs hle i x
    · simpa [G'] using IsLipOn.const 0 theta 2
  obtain ⟨C_err, hC_nn, htele⟩ := euler_telescope hf ell hs htheta hd0 hd1 x0 G G' hderiv hlip
  have hkap := kap_param_gt_one hs
  have hkap_pos : 0 < kap_param s := by linarith
  let C_F : ℝ := (n : ℝ) * kap_param s
  refine ⟨kap_param s * (C_err + C_F * (2 - theta)), by positivity, ?_⟩
  intro N hN hh_small h p
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (le_of_lt hNpos)
  have hbound := (abs_le.mp (htele N hN hh_small)).1
  have hG0 : G theta (x0, x0, false) = F_rev f s theta x0 := by simp [G]
  have hGN_le : ∑ ω : Omega n, p N ω * G 2 ω ≤ cap := by
    have hlog_pos : 0 < 𝒩        (kap_param s) := 𝔣            hkap
    calc ∑ ω : Omega n, p N ω * G 2 ω
        ≤ ∑ ω : Omega n, p N ω * cap := by
          apply 𝒪                ; intro ⟨x, y, b⟩ _
          have hp_nn := euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small N (le_refl N) (x, y, b)
          cases b
          · by_cases hp0 : p N (x, y, false) = 0
            · rw [hp0]; simp
            · have hp_pos : 0 < p N (x, y, false) := lt_of_le_of_ne hp_nn (Ne.symm hp0)
              have hlt := euler_chain_false_lt hf hs htheta hd0 hd1 hx0 hN hh_small N (le_refl N) x y hp_pos
              have hN2 : theta + (N : ℝ) * h = 2 := by
                dsimp only [h]; rw [mul_div_cancel₀ _ (ne_of_gt hNpos)]; ring
              rw [hN2] at hlt
              dsimp only [G]; simp only [𝒱                 , ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (by dsimp only [cap]; linarith) hp_nn
          · simp [G]
      _ = (∑ ω : Omega n, p N ω) * cap := (𝓀              _ _ _).symm
      _ = cap := by rw [euler_chain_sum_one f s ell d theta x0 N N, one_mul]
  -- Lower bound drift >= (1/kap) * sum_i S_i^2 when b = false, 0 when b = true
  have hdrift_ge : ∀ k ∈ 𝒢            N, ∀ ω : Omega n,
      (if ω.2.2 then 0 else p k ω * ((1 / kap_param s) * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2)) ≤
      p k ω * (G' (theta + (k : ℝ) * h) ω + G_gen f s d (theta + (k : ℝ) * h) (G (theta + (k : ℝ) * h)) ω) := by
    intro k hk ⟨x, y, b⟩
    rw [𝒲               ] at hk
    set tk := theta + (k : ℝ) * h
    have htk_le : tk ≤ 2 := by
      dsimp only [tk, h]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hk)
      have h1 : (k : ℝ) * ((2 - theta) / (N : ℝ)) ≤ (N : ℝ) * ((2 - theta) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le hh0
      rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
    cases b
    · simp only [𝒱                 , ↓reduceIte]
      have hp_nn := euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small k (le_of_lt hk) (x, y, false)
      apply mul_le_mul_of_nonneg_left _ hp_nn
      have hgen : G_gen f s d tk (G tk) (x, y, false) = L_rev f s tk (F_rev f s tk) x := by
        unfold G_gen G L_rev; rw [𝒥             ]
        apply 𝒦                rfl; intro i _
        simp only [𝒱                 , ↓reduceIte]
        have hr := rate_xy_add_x f s d tk i x false
        linear_combination (F_rev f s tk (flip i x) - F_rev f s tk x) * hr
      rw [hgen]; dsimp only [G']; simp only [𝒱                 , ↓reduceIte]
      unfold L_rev
      rw [𝒥             , 𝒥             , ← 𝒬                     ]
      apply 𝒪                ; intro i _
      have hb := Y_rev_bounds hf hs htk_le i x
      have hlog : F_rev f s tk (flip i x) - F_rev f s tk x = 𝒩        (Y_rev f s i tk x) := by
        unfold F_rev Y_rev
        rw [𝓓            (ne_of_gt (f_rev_pos hf hs htk_le (flip i x))) (ne_of_gt (f_rev_pos hf hs htk_le x))]
      rw [hlog]
      have hsc := log_ineq_score hkap hb.1 hb.2
      unfold S_rev; linarith
    · simp only [↓reduceIte]
      have hgen0 : G_gen f s d tk (G tk) (x, y, true) = 0 := by unfold G_gen G; simp
      rw [hgen0]; simp [G']
  -- Lower bound switch sum >= -C_F * h
  have hF_step : ∀ (t1 t2 : ℝ) (x : Cube n), theta ≤ t1 → t1 ≤ t2 → t2 ≤ 2 →
      |F_rev f s t2 x - F_rev f s t1 x| ≤ C_F * (t2 - t1) := by
    intro t1 t2 x ht1 ht12 ht2
    have hlipF : ∀ u1 ∈ Set.Icc theta 2, ∀ u2 ∈ Set.Icc theta 2, |F_rev f s u1 x - F_rev f s u2 x| ≤ C_F * |u1 - u2| := by
      intro u1 hu1 u2 hu2
      rcases lt_trichotomy u1 u2 with hlt | rfl | hgt
      · have hsub : Set.Icc u1 u2 ⊆ Set.Icc theta 2 := fun z hz => ⟨le_trans hu1.1 hz.1, le_trans hz.2 hu2.2⟩
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => F_rev f s u x)
          (fun u => ∑ i : Fin n, S_rev f s i u x) hlt
          (fun z hz => (hasDerivAt_F_rev hf hs (hsub hz).2 x).continuousAt.continuousWithinAt)
          (fun z hz => hasDerivAt_F_rev hf hs (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩).2 x)
        have heq : F_rev f s u2 x - F_rev f s u1 x = (∑ i : Fin n, S_rev f s i c x) * (u2 - u1) := by
          rw [hsl, div_mul_cancel₀ _ (by linarith)]
        rw [show F_rev f s u1 x - F_rev f s u2 x = -(F_rev f s u2 x - F_rev f s u1 x) by ring,
            abs_neg, heq, abs_mul, abs_sub_comm]
        have hcb : |∑ i : Fin n, S_rev f s i c x| ≤ C_F := by
          calc _ ≤ ∑ i : Fin n, |S_rev f s i c x| := 𝒸                         _ _
            _ ≤ ∑ _i : Fin n, kap_param s := 𝒪                 fun i _ => by
                have hc2 := (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩).2
                have hb := Y_rev_bounds hf hs hc2 i x; have h0 := Y_rev_pos hf hs hc2 i x
                unfold S_rev; rw [abs_le]; constructor <;> linarith
            _ = C_F := by simp [C_F]
        exact mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
      · simp
      · have hsub : Set.Icc u2 u1 ⊆ Set.Icc theta 2 := fun z hz => ⟨le_trans hu2.1 hz.1, le_trans hz.2 hu1.2⟩
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun u => F_rev f s u x)
          (fun u => ∑ i : Fin n, S_rev f s i u x) hgt
          (fun z hz => (hasDerivAt_F_rev hf hs (hsub hz).2 x).continuousAt.continuousWithinAt)
          (fun z hz => hasDerivAt_F_rev hf hs (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩).2 x)
        have heq : F_rev f s u1 x - F_rev f s u2 x = (∑ i : Fin n, S_rev f s i c x) * (u1 - u2) := by
          rw [hsl, div_mul_cancel₀ _ (by linarith)]
        rw [heq, abs_mul]
        have hcb : |∑ i : Fin n, S_rev f s i c x| ≤ C_F := by
          calc _ ≤ ∑ i : Fin n, |S_rev f s i c x| := 𝒸                         _ _
            _ ≤ ∑ _i : Fin n, kap_param s := 𝒪                 fun i _ => by
                have hc2 := (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩).2
                have hb := Y_rev_bounds hf hs hc2 i x; have h0 := Y_rev_pos hf hs hc2 i x
                unfold S_rev; rw [abs_le]; constructor <;> linarith
            _ = C_F := by simp [C_F]
        exact mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
    have := hlipF t2 ⟨le_trans ht1 ht12, ht2⟩ t1 ⟨ht1, le_trans ht12 ht2⟩
    rwa [show |t2 - t1| = t2 - t1 from abs_of_nonneg (by linarith)] at this
  have hswitch_ge : -(C_F * h) ≤
      ∑ k ∈ 𝒢            N, ∑ ω' : Omega n,
        euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' *
          (G (theta + ((k + 1 : ℕ) : ℝ) * h)
              (switch_state f s ell (theta + ((k + 1 : ℕ) : ℝ) * h) ω') -
           G (theta + ((k + 1 : ℕ) : ℝ) * h) ω') := by
    have hmass := euler_switch_mass_le_one hf ell hs htheta hd0 hd1 x0 hN hh_small
    have hper : ∀ k ∈ 𝒢            N, ∀ ω' : Omega n,
        -(C_F * h) * (if ω'.2.2 = false ∧ ell + 1 ≤ F_rev f s (theta + ((k + 1 : ℕ) : ℝ) * h) ω'.1
            then euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' else 0) ≤
        euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' *
          (G (theta + ((k + 1 : ℕ) : ℝ) * h)
              (switch_state f s ell (theta + ((k + 1 : ℕ) : ℝ) * h) ω') -
           G (theta + ((k + 1 : ℕ) : ℝ) * h) ω') := by
      intro k hk ⟨x', y', b'⟩
      rw [𝒲               ] at hk
      set tk := theta + (k : ℝ) * h
      set tk1 := theta + ((k + 1 : ℕ) : ℝ) * h
      have htk1_eq : tk1 = tk + h := by dsimp only [tk, tk1]; push_cast; ring
      have htk_ge : theta ≤ tk := by dsimp only [tk]; linarith [mul_nonneg (𝓁               k) hh0]
      have htk1_le : tk1 ≤ 2 := by
        dsimp only [tk1, h]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (𝓎                 hk)
        have h1 := mul_le_mul_of_nonneg_right hk1 hh0
        rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
      have htk_le : tk ≤ 2 := by linarith
      cases b'
      · by_cases hge : ell + 1 ≤ F_rev f s tk1 x'
        · simp only [true_and, hge, ↓reduceIte, G, switch_state, 𝔏            , decide_true, 𝒱                 ]
          have hp_nn := euler_chain_nonneg hf ell hs htheta hd0 hd1 x0 hN hh_small k (le_of_lt hk)
          have hmid_nn := euler_mid_nonneg hf hs htk_le hd0 hd1 hh0 hh_small hp_nn (x', y', false)
          by_cases hmid0 : euler_mid f s d tk h (p k) (x', y', false) = 0
          · rw [hmid0]; simp
          · have hmid_pos : 0 < euler_mid f s d tk h (p k) (x', y', false) :=
              lt_of_le_of_ne hmid_nn (Ne.symm hmid0)
            have hinv := euler_chain_false_lt hf hs htheta hd0 hd1 hx0 hN hh_small k (le_of_lt hk)
            have hF_tk := euler_mid_false_lt hf hs htk_le hd0 hd1 hh0 hh_small hp_nn hinv hmid_pos
            have hF_diff := (abs_le.mp (hF_step tk tk1 x' htk_ge (by linarith) htk1_le)).2
            have hsub_eq : tk1 - tk = h := by rw [htk1_eq]; ring
            rw [hsub_eq] at hF_diff
            have hcap_le : -(C_F * h) ≤ cap - F_rev f s tk1 x' := by dsimp only [cap]; linarith
            have hmul := mul_le_mul_of_nonneg_left hcap_le hmid_nn
            linarith
        · simp [G, switch_state, hge]
      · simp [G, switch_state]
    calc -(C_F * h)
        = -(C_F * h) * 1 := by ring
      _ ≤ -(C_F * h) * ∑ k ∈ 𝒢            N, ∑ ω' : Omega n,
            (if ω'.2.2 = false ∧ ell + 1 ≤ F_rev f s (theta + ((k + 1 : ℕ) : ℝ) * h) ω'.1
             then euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' else 0) := by
          have hCFh : 0 ≤ C_F * h := by positivity
          nlinarith [hmass]
      _ = ∑ k ∈ 𝒢            N, ∑ ω' : Omega n,
            -(C_F * h) * (if ω'.2.2 = false ∧ ell + 1 ≤ F_rev f s (theta + ((k + 1 : ℕ) : ℝ) * h) ω'.1
              then euler_mid f s d (theta + (k : ℝ) * h) h (p k) ω' else 0) := by
          rw [𝒥             ]; apply 𝒦                rfl; intro k _; rw [𝒥             ]
      _ ≤ _ := 𝒪                 fun k hk => 𝒪                 fun ω' _ => hper k hk ω'
  have hsum_drift : (1 / kap_param s) * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) ≤
      h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (G' (theta + (k : ℝ) * h) ω + G_gen f s d (theta + (k : ℝ) * h) (G (theta + (k : ℝ) * h)) ω) := by
    have hrew : (1 / kap_param s) * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) =
        h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          if ω.2.2 then 0 else p k ω * ((1 / kap_param s) * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) := by
      rw [mul_left_comm, 𝒥             ]
      congr 1; apply 𝒦                rfl; intro k _
      rw [𝒥             ]; apply 𝒦                rfl; intro ω _
      split_ifs <;> ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (𝒪                 fun k hk => 𝒪                 fun ω _ => hdrift_ge k hk ω) hh0
  rw [hG0] at hbound
  have hcomb : (1 / kap_param s) * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) ≤
      (cap - F_rev f s theta x0) + (C_err + C_F * (2 - theta)) / (N : ℝ) := by
    have hCF_eq : C_F * h = C_F * (2 - theta) / (N : ℝ) := by dsimp only [h]; ring
    rw [add_div]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hkap_pos)
  have hcancel : kap_param s * ((1 / kap_param s) *
      (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2)) =
      h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2 := by
    field_simp [ne_of_gt hkap_pos]
  rw [hcancel] at hmul
  have hrhs : kap_param s * ((cap - F_rev f s theta x0) + (C_err + C_F * (2 - theta)) / (N : ℝ)) =
      kap_param s * (ell - F_rev f s theta x0 + 1 + 𝒩        (kap_param s)) +
      kap_param s * (C_err + C_F * (2 - theta)) / (N : ℝ) := by
    dsimp only [cap]; ring
  linarith

/-- Explicit TV constant C_TV(s) > 0 depending only on s. -/
noncomputable def A_const (s : ℝ) : ℝ := 25 * kap_param s * (1 + 𝒩        (kap_param s))
noncomputable def B_const (s : ℝ) : ℝ := 2 * kap_param s + 1 + 8 * kap_param s ^ 3 * A_const s
noncomputable def C_TV (s : ℝ) : ℝ := 2 * 𝒜         (2 * kap_param s ^ 3 * A_const s * B_const s)

lemma C_TV_nonneg (s : ℝ) : 0 ≤ C_TV s := by unfold C_TV; positivity

/-- Helper 1 for euler_pointwise_TV: telescoping U_bridge along the Euler chain. -/
lemma euler_U_bridge_tele {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta : ℝ} (hs : 0 < s) (h2 : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) (phi : Cube n → ℝ) :
    ∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let h := (2 - theta) / (N : ℝ)
      let p := euler_chain f s ell d theta x0 N
      |(∑ ω : Omega n, p N ω * phi ω.2.1) - P_rev f s theta x0 phi -
        h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
          (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (U_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
        C_U / (N : ℝ) := by
  let GU : ℝ → Omega n → ℝ := fun u ω => U_bridge f s phi u ω.1 ω.2.1
  let GU' : ℝ → Omega n → ℝ := fun u ω => -L0_sync f s u (U_bridge f s phi u) ω.1 ω.2.1
  have hU_deriv : ∀ ω : Omega n, ∀ t ∈ Set.Icc theta 2, HasDerivAt (fun u => GU u ω) (GU' t ω) t :=
    fun ω t ht => hasDerivAt_U_bridge hf hs ht.2 phi ω.1 ω.2.1
  have hU_lip : ∀ ω : Omega n, IsLipOn (fun t => GU' t ω) theta 2 := by
    intro ω; have hle := le_of_lt h2
    unfold GU' L0_sync
    exact (IsLipOn.const_mul (1 / 2 : ℝ) (IsLipOn.sum 𝒳           fun i _ =>
      (isLipOn_Y_rev hf hs hle i ω.1).mul hle
        ((isLipOn_U_bridge hf hs hle phi (flip i ω.1) (flip i ω.2.1)).sub
         (isLipOn_U_bridge hf hs hle phi ω.1 ω.2.1)))).neg
  obtain ⟨C_U, hCU_nn, hU_tele⟩ := euler_telescope hf ell hs h2 hd0 hd1 x0 GU GU' hU_deriv hU_lip
  refine ⟨C_U, hCU_nn, fun N hN hh_small => ?_⟩
  have htele := hU_tele N hN hh_small
  have hGU2 : ∀ ω : Omega n, GU 2 ω = phi ω.2.1 := fun ω => U_bridge_at_two hf hs phi ω.1 ω.2.1
  have hGU0 : GU theta (x0, x0, false) = P_rev f s theta x0 phi := U_bridge_diag hf hs (le_of_lt h2) phi x0
  have hsw0 : ∀ t ω', GU t (switch_state f s ell t ω') - GU t ω' = 0 := fun t ω' => by
    dsimp only [GU, switch_state]; ring
  have hdrift : ∀ t ω, GU' t ω + G_gen f s d t (GU t) ω =
      if ω.2.2 then 0 else B_gen f s d t (U_bridge f s phi t) ω.1 ω.2.1 := by
    intro t ⟨x, y, b⟩
    dsimp only [GU, GU']; rw [G_gen_indep_b]; ring
  simpa only [hGU2, hGU0, hsw0, hdrift, mul_zero, 𝓖                    , add_zero] using htele

/-- Helper 2 for euler_pointwise_TV: telescoping Q_bridge along the Euler chain. -/
lemma euler_Q_bridge_tele {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta : ℝ} (hs : 0 < s) (h2 : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x0 : Cube n) {phi : Cube n → ℝ} (hphi01 : ∀ w, 0 ≤ phi w ∧ phi w ≤ 1) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let h := (2 - theta) / (N : ℝ)
      let p := euler_chain f s ell d theta x0 N
      2 * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
        (at_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
          ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
            mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2)) +
      h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
        (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1) ≤
        1 + C_Q / (N : ℝ) := by
  let GQ : ℝ → Omega n → ℝ := fun u ω => Q_bridge f s phi u ω.1 ω.2.1
  let GQ' : ℝ → Omega n → ℝ := fun u ω =>
    -L0_sync f s u (Q_bridge f s phi u) ω.1 ω.2.1 +
    2 * at_fn s u ^ 2 * ∑ zeta : Cube n, H_zeta f s u zeta ω.1 *
      ∑ i : Fin n, lam_t s u zeta ω.1 i * mldiff phi i (m_vec s u ω.1 ω.2.1 zeta) ^ 2
  have hQ_deriv : ∀ ω : Omega n, ∀ t ∈ Set.Icc theta 2, HasDerivAt (fun u => GQ u ω) (GQ' t ω) t :=
    fun ω t ht => hasDerivAt_Q_bridge hf hs ht.2 phi ω.1 ω.2.1
  have hQ_lip : ∀ ω : Omega n, IsLipOn (fun t => GQ' t ω) theta 2 := by
    intro ω; have hle := le_of_lt h2
    have hL : IsLipOn (fun u => -L0_sync f s u (Q_bridge f s phi u) ω.1 ω.2.1) theta 2 := by
      unfold L0_sync
      exact (IsLipOn.const_mul (1 / 2 : ℝ) (IsLipOn.sum 𝒳           fun i _ =>
        (isLipOn_Y_rev hf hs hle i ω.1).mul hle
          ((isLipOn_Q_bridge hf hs hle phi (flip i ω.1) (flip i ω.2.1)).sub
           (isLipOn_Q_bridge hf hs hle phi ω.1 ω.2.1)))).neg
    have hat2 : IsLipOn (fun u => 2 * at_fn s u ^ 2) theta 2 := by
      have h1 : IsLipOn (fun u => at_fn s u ^ 2) theta 2 := by
        simpa [sq] using (isLipOn_at_fn hs hle).mul hle (isLipOn_at_fn hs hle)
      exact h1.const_mul 2
    have hsum : IsLipOn (fun u => ∑ zeta : Cube n, H_zeta f s u zeta ω.1 *
        ∑ i : Fin n, lam_t s u zeta ω.1 i * mldiff phi i (m_vec s u ω.1 ω.2.1 zeta) ^ 2) theta 2 := by
      apply IsLipOn.sum 𝒳          ; intro zeta _
      apply (isLipOn_H_zeta hf hs hle zeta ω.1).mul hle
      apply IsLipOn.sum 𝒳          ; intro i _
      have hm2 : IsLipOn (fun u => mldiff phi i (m_vec s u ω.1 ω.2.1 zeta) ^ 2) theta 2 := by
        simpa [sq] using (isLipOn_mldiff hs hle phi i ω.1 ω.2.1 zeta).mul hle
          (isLipOn_mldiff hs hle phi i ω.1 ω.2.1 zeta)
      exact (isLipOn_lam_t hs hle zeta ω.1 i).mul hle hm2
    exact hL.add (hat2.mul hle hsum)
  obtain ⟨C_Q, hCQ_nn, hQ_tele⟩ := euler_telescope hf ell hs h2 hd0 hd1 x0 GQ GQ' hQ_deriv hQ_lip
  refine ⟨C_Q, hCQ_nn, fun N hN hh_small => ?_⟩
  intro h p
  have htele := (abs_le.mp (hQ_tele N hN hh_small)).1
  have hsw0 : ∀ t ω', GQ t (switch_state f s ell t ω') - GQ t ω' = 0 := fun t ω' => by
    dsimp only [GQ, switch_state]; ring
  have hdrift : ∀ t ω, GQ' t ω + G_gen f s d t (GQ t) ω =
      2 * at_fn s t ^ 2 * ∑ zeta : Cube n, H_zeta f s t zeta ω.1 *
        ∑ i : Fin n, lam_t s t zeta ω.1 i * mldiff phi i (m_vec s t ω.1 ω.2.1 zeta) ^ 2 +
      (if ω.2.2 then 0 else B_gen f s d t (Q_bridge f s phi t) ω.1 ω.2.1) := by
    intro t ⟨x, y, b⟩
    dsimp only [GQ, GQ']; rw [G_gen_indep_b]; ring
  simp_rw [hsw0, hdrift, mul_zero, 𝓖                    , add_zero] at htele
  have hQ_01 : ∀ t ≤ 2, ∀ ω : Omega n, 0 ≤ GQ t ω ∧ GQ t ω ≤ 1 := by
    intro t ht ω; dsimp only [GQ]; unfold Q_bridge
    have hq01 : ∀ zeta : Cube n, 0 ≤ q_zeta s phi t zeta ω.1 ω.2.1 ^ 2 ∧ q_zeta s phi t zeta ω.1 ω.2.1 ^ 2 ≤ 1 := by
      intro zeta
      have hb := mlext_bounds hphi01 (fun i => m_vec_abs_le_one hs ht ω.1 ω.2.1 zeta i)
      exact ⟨sq_nonneg _, by rw [sq]; exact mul_le_one₀ hb.2 hb.1 hb.2⟩
    constructor
    · exact 𝒯                 fun zeta _ => mul_nonneg (le_of_lt (H_zeta_pos hf hs ht zeta ω.1)) (hq01 zeta).1
    · calc ∑ zeta : Cube n, H_zeta f s t zeta ω.1 * q_zeta s phi t zeta ω.1 ω.2.1 ^ 2
          ≤ ∑ zeta : Cube n, H_zeta f s t zeta ω.1 :=
            𝒪                 fun zeta _ => by
              have hH := le_of_lt (H_zeta_pos hf hs ht zeta ω.1)
              have hmul := mul_le_mul_of_nonneg_left (hq01 zeta).2 hH
              linarith only [hmul]
        _ = 1 := sum_H_zeta hf hs ht ω.1
  have hQdiff : ∑ ω : Omega n, p N ω * GQ 2 ω - GQ theta (x0, x0, false) ≤ 1 := by
    have hN1' : ∑ ω : Omega n, p N ω * GQ 2 ω ≤ 1 := by
      calc _ ≤ ∑ ω : Omega n, p N ω := 𝒪                 fun ω _ => by
            have hnn : 0 ≤ p N ω := euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small N (le_refl N) ω
            have hle := (hQ_01 2 (le_refl 2) ω).2
            have hmul := mul_le_mul_of_nonneg_left hle hnn
            linarith only [hmul]
        _ = 1 := euler_chain_sum_one f s ell d theta x0 N N
    linarith only [hN1', (hQ_01 theta (le_of_lt h2) (x0, x0, false)).1]
  have hsplit : h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
      p k ω * (2 * at_fn s (theta + (k : ℝ) * h) ^ 2 *
        ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
          ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
            mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2 +
        if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1) =
      2 * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
        (at_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
          ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
            mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2)) +
      h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1) := by
    have hinner : ∀ k ∈ 𝒢            N,
        ∑ ω : Omega n, p k ω * (2 * at_fn s (theta + (k : ℝ) * h) ^ 2 *
          ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
            ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
              mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2 +
          if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1) =
        2 * ∑ ω : Omega n, p k ω * (at_fn s (theta + (k : ℝ) * h) ^ 2 *
          ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
            ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
              mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2) +
        ∑ ω : Omega n, p k ω *
          (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1) := by
      intro k _
      simp_rw [mul_add, 𝒬                     ]
      congr 1; rw [𝒥             ]; apply 𝒦                rfl; intro ω _; ring
    rw [𝒦                rfl hinner, 𝒬                     , ← 𝒥             , mul_add]
    congr 1; ring
  have htele' : -(C_Q / (N : ℝ)) ≤
      (∑ ω : Omega n, p N ω * GQ 2 ω - GQ theta (x0, x0, false)) -
      (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (2 * at_fn s (theta + (k : ℝ) * h) ^ 2 *
          ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
            ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
              mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2 +
          if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)) := htele
  rw [hsplit] at htele'
  linarith only [htele', hQdiff]

lemma sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    𝒜         (a + b) ≤ 𝒜         a + 𝒜         b := by
  apply 𝕁.mpr               
  refine ⟨by positivity, ?_⟩
  have h1 := 𝒹            ha
  have h2 := 𝒹            hb
  have h3 := mul_nonneg (𝓊                a) (𝓊                b)
  nlinarith only [h1, h2, h3]

/-- Helper 3 for euler_pointwise_TV: Parseval bound on Psi_b <= kap_param s. -/
lemma euler_Psib_le {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta : ℝ} (hs : 0 < s) (h1 : 1 ≤ theta) (h2 : theta < 2)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (x0 : Cube n)
    {phi : Cube n → ℝ} (hphi : ∀ w, phi w = 0 ∨ phi w = 1)
    {N : ℕ} (hN : 0 < N) (hh_small : ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1) :
    let h := (2 - theta) / (N : ℝ)
    let p := euler_chain f s ell d theta x0 N
    h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
      (bt_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
        ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
          mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2) ≤
      kap_param s := by
  intro h p
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (le_of_lt hNpos)
  have hkap_pos : 0 < kap_param s := by linarith [kap_param_gt_one hs]
  have htk_le : ∀ k ∈ 𝒢            N, theta + (k : ℝ) * h ≤ 2 := by
    intro k hk; rw [𝒲               ] at hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hk)
    have h1' := mul_le_mul_of_nonneg_right hk_le hh0
    dsimp only [h] at h1' ⊢; rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1'; linarith
  have hper : ∀ k ∈ 𝒢            N, ∀ ω : Omega n,
      bt_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
        ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
          mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2 ≤ kap_param s := by
    intro k hk ω
    set tk := theta + (k : ℝ) * h
    have htk := htk_le k hk
    have ha0 := a_param_pos s; have ha1 := a_param_lt_one hs
    have h1a2 : 0 < 1 - a_param s ^ 2 := by nlinarith
    have hkap_ge : a_param s ^ 2 / (1 - a_param s ^ 2) * (1 / 4 : ℝ) ≤ kap_param s := by
      unfold kap_param
      have h1a : 0 < 1 - a_param s := by linarith
      have h1pa : 0 < 1 + a_param s := by linarith
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) h1a]
      have ha2_lt : a_param s ^ 2 ≤ 4 * (1 + a_param s) ^ 2 := by nlinarith
      have hfac : (1 + a_param s) * ((1 - a_param s ^ 2) * 4) = 4 * (1 + a_param s) ^ 2 * (1 - a_param s) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right ha2_lt (le_of_lt h1a)
    calc bt_fn s tk ^ 2 * ∑ zeta : Cube n, H_zeta f s tk zeta ω.1 *
            ∑ i : Fin n, lam_t s tk zeta ω.1 i * mldiff phi i (m_vec s tk ω.1 ω.2.1 zeta) ^ 2
        = ∑ zeta : Cube n, H_zeta f s tk zeta ω.1 *
            ∑ i : Fin n, (lam_t s tk zeta ω.1 i * bt_fn s tk ^ 2) * mldiff phi i (m_vec s tk ω.1 ω.2.1 zeta) ^ 2 := by
          rw [𝒥             ]; apply 𝒦                rfl; intro zeta _
          rw [mul_left_comm, 𝒥             ]; congr 1; apply 𝒦                rfl; intro i _; ring
      _ ≤ ∑ zeta : Cube n, H_zeta f s tk zeta ω.1 * (a_param s ^ 2 / (1 - a_param s ^ 2) * (1 / 4 : ℝ)) := by
          apply 𝒪                ; intro zeta _
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (H_zeta_pos hf hs htk zeta ω.1))
          calc ∑ i : Fin n, (lam_t s tk zeta ω.1 i * bt_fn s tk ^ 2) * mldiff phi i (m_vec s tk ω.1 ω.2.1 zeta) ^ 2
              ≤ ∑ i : Fin n, (a_param s ^ 2 / (1 - a_param s ^ 2) * (1 - m_vec s tk ω.1 ω.2.1 zeta i ^ 2)) *
                  mldiff phi i (m_vec s tk ω.1 ω.2.1 zeta) ^ 2 :=
                𝒪                 fun i _ => mul_le_mul_of_nonneg_right
                  (lam_bt_sq_le hs htk ω.1 ω.2.1 zeta i) (sq_nonneg _)
            _ = a_param s ^ 2 / (1 - a_param s ^ 2) *
                  ∑ i : Fin n, (1 - m_vec s tk ω.1 ω.2.1 zeta i ^ 2) * mldiff phi i (m_vec s tk ω.1 ω.2.1 zeta) ^ 2 := by
                rw [𝒥             ]; apply 𝒦                rfl; intro i _; ring
            _ ≤ a_param s ^ 2 / (1 - a_param s ^ 2) * (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (parseval_bool_le_quarter hphi (fun i => m_vec_abs_le_one hs htk ω.1 ω.2.1 zeta i))
                  (by positivity)
      _ = a_param s ^ 2 / (1 - a_param s ^ 2) * (1 / 4 : ℝ) := by
          rw [← 𝓀             , sum_H_zeta hf hs htk ω.1, one_mul]
      _ ≤ kap_param s := hkap_ge
  calc h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
          (bt_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
            ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
              mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2)
      ≤ h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω * kap_param s := by
        apply mul_le_mul_of_nonneg_left _ hh0
        apply 𝒪                ; intro k hk
        apply 𝒪                ; intro ω _
        exact mul_le_mul_of_nonneg_left (hper k hk ω)
          (euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω)
    _ = h * (N : ℝ) * kap_param s := by
        have hsum1 : ∀ k, ∑ ω : Omega n, p k ω * kap_param s = kap_param s := fun k => by
          rw [← 𝓀             , euler_chain_sum_one f s ell d theta x0 N k, one_mul]
        simp_rw [hsum1, 𝓇               , 𝓙                , nsmul_eq_mul]; ring
    _ = (2 - theta) * kap_param s := by dsimp only [h]; rw [div_mul_cancel₀ _ (ne_of_gt hNpos)]
    _ ≤ kap_param s := by nlinarith

/-- Helper 4 for euler_pointwise_TV: space-time Cauchy-Schwarz bound for B_gen sums. -/
lemma euler_B_gen_sum_le {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell d theta K : ℝ} (hs : 0 < s) (h2 : theta < 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hK : 0 ≤ K)
    (x0 : Cube n) (phi : Cube n → ℝ) (F_test : ℝ → Cube n → Cube n → ℝ)
    {N : ℕ} (hN : 0 < N) (hh_small : ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1)
    (hF_bd : ∀ k ∈ 𝒢            N, ∀ x y : Cube n,
      |B_gen f s d (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) (F_test (theta + (k : ℝ) * ((2 - theta) / (N : ℝ)))) x y| ≤
      2 * K * 𝒜         (2 * kap_param s ^ 3) *
        𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) x ^ 2) *
        𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * ((2 - theta) / (N : ℝ))) x y)) :
    let h := (2 - theta) / (N : ℝ)
    let p := euler_chain f s ell d theta x0 N
    let S_N := d ^ 2 * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
      if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2)
    let Y_N := h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
      p k ω * Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1
    |h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (F_test (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
      2 * K * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) := by
  intro h p S_N Y_N
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (le_of_lt hNpos)
  have htk_le : ∀ k ∈ 𝒢            N, theta + (k : ℝ) * h ≤ 2 := by
    intro k hk; rw [𝒲               ] at hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hk)
    have h1' := mul_le_mul_of_nonneg_right hk_le hh0
    dsimp only [h] at h1' ⊢; rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1'; linarith
  have hCS : h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
      (if ω.2.2 then 0 else p k ω *
        𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
        𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1)) ≤
      𝒜         (S_N * Y_N) := by
    let idx := 𝒢            N ×ˢ (𝒳           : Finset (Omega n))
    let U : ℕ × Omega n → ℝ := fun kw =>
      if kw.2.2.2 then 0 else 𝒜         (h * p kw.1 kw.2) *
        𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (kw.1 : ℝ) * h) kw.2.1 ^ 2)
    let V : ℕ × Omega n → ℝ := fun kw =>
      𝒜         (h * p kw.1 kw.2) *
        𝒜         (Gamma_fn f s phi (theta + (kw.1 : ℝ) * h) kw.2.1 kw.2.2.1)
    have hUV : h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        (if ω.2.2 then 0 else p k ω *
          𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
          𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1)) =
        ∑ kw ∈ idx, U kw * V kw := by
      dsimp only [idx]; rw [𝓾                 , 𝒥             ]
      apply 𝒦                rfl; intro k hk
      rw [𝒥             ]; apply 𝒦                rfl; intro ω _
      dsimp only [U, V]
      have hp_nn : 0 ≤ p k ω := euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω
      split_ifs
      · ring
      · have hsq := 𝓦                  (mul_nonneg hh0 hp_nn)
        calc h * (p k ω * 𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
              𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1))
            = (h * p k ω) * 𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
              𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1) := by ring
          _ = (𝒜         (h * p k ω) * 𝒜         (h * p k ω)) *
              𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
              𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1) := by rw [hsq]
          _ = _ := by ring
    have hU2 : ∑ kw ∈ idx, U kw ^ 2 = S_N := by
      dsimp only [idx, S_N]; rw [𝓾                 , 𝒥             , 𝒥             ]
      apply 𝒦                rfl; intro k hk
      rw [𝒥             , 𝒥             ]; apply 𝒦                rfl; intro ω _
      dsimp only [U]
      have hp_nn : 0 ≤ p k ω := euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω
      split_ifs
      · simp
      · rw [mul_pow, 𝒹            (mul_nonneg hh0 hp_nn),
            𝒹            (mul_nonneg (sq_nonneg d) (𝒯                 fun i _ => sq_nonneg _))]
        ring
    have hV2 : ∑ kw ∈ idx, V kw ^ 2 = Y_N := by
      dsimp only [idx, Y_N]; rw [𝓾                 , 𝒥             ]
      apply 𝒦                rfl; intro k hk
      rw [𝒥             ]; apply 𝒦                rfl; intro ω _
      dsimp only [V]
      have hp_nn : 0 ≤ p k ω := euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω
      rw [mul_pow, 𝒹            (mul_nonneg hh0 hp_nn),
          𝒹            (Gamma_fn_nonneg hf hs (htk_le k hk) phi ω.1 ω.2.1)]
      ring
    rw [hUV]
    have hsq := 𝓑                              idx U V
    rw [hU2, hV2] at hsq
    exact 𝓫                     hsq
  rw [abs_mul, abs_of_nonneg hh0]
  calc h * |∑ k ∈ 𝒢            N, ∑ ω : Omega n, _|
      ≤ h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          |p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (F_test (theta + (k : ℝ) * h)) ω.1 ω.2.1)| := by
        apply mul_le_mul_of_nonneg_left _ hh0
        exact le_trans (𝒸                         _ _)
          (𝒪                 fun k _ => 𝒸                         _ _)
    _ ≤ h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          (2 * K * 𝒜         (2 * kap_param s ^ 3)) *
            (if ω.2.2 then 0 else p k ω *
              𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
              𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1)) := by
        apply mul_le_mul_of_nonneg_left _ hh0
        apply 𝒪                ; intro k hk
        apply 𝒪                ; intro ω _
        have hp_nn : 0 ≤ p k ω := euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω
        cases hb : ω.2.2
        · simp only [𝒱                 , ↓reduceIte, abs_mul, abs_of_nonneg hp_nn]
          have hle := mul_le_mul_of_nonneg_left (hF_bd k hk ω.1 ω.2.1) hp_nn
          linarith only [hle]
        · simp
    _ = (2 * K * 𝒜         (2 * kap_param s ^ 3)) * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          if ω.2.2 then 0 else p k ω *
            𝒜         (d ^ 2 * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2) *
            𝒜         (Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1)) := by
        simp_rw [← 𝒥             ]; ring
    _ ≤ 2 * K * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)

/-- Finite-N Lemma 3.2 (localized pointwise TV bound for any {0,1}-valued test phi). -/
lemma euler_pointwise_TV {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s ell theta : ℝ} (hs : 0 < s) (h1 : 1 ≤ theta) (h2 : theta < 2)
    {x0 : Cube n} (hx0 : F_rev f s theta x0 ≤ ell - 10)
    {phi : Cube n → ℝ} (hphi : ∀ w, phi w = 0 ∨ phi w = 1) :
    let d := 5 / (ell - F_rev f s theta x0 + 1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let p := euler_chain f s ell d theta x0 N
      |(∑ ω : Omega n, p N ω * phi ω.2.1) - P_rev f s theta x0 phi| ≤
        C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) + C / 𝒜         (N : ℝ) := by
  intro d
  set R0 := ell - F_rev f s theta x0
  have hR0 : 10 ≤ R0 := by dsimp only [R0]; linarith
  have hR1 : 11 ≤ R0 + 1 := by linarith
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := by dsimp only [d]; rw [div_le_one (by linarith)]; linarith
  have hkap := kap_param_gt_one hs
  have hkap_pos : 0 < kap_param s := by linarith
  have hlog_nn : 0 ≤ 𝒩        (kap_param s) := 𝔞               (le_of_lt hkap)
  have hA_pos : 0 < A_const s := by unfold A_const; positivity
  have hB_pos : 0 < B_const s := by unfold B_const; positivity
  have hphi01 : ∀ w, 0 ≤ phi w ∧ phi w ≤ 1 := fun w => by
    rcases hphi w with h0 | h0 <;> rw [h0] <;> norm_num
  -- 1. Score energy, U_bridge, and Q_bridge bounds at finite N
  obtain ⟨C_sc, hCsc_nn, hscore⟩ := euler_score_energy hf hs h2 hd0 hd1 (by linarith : F_rev f s theta x0 < ell + 1)
  obtain ⟨C_U, hCU_nn, hU_tele⟩ := euler_U_bridge_tele (ell := ell) hf hs h2 hd0 hd1 x0 phi
  obtain ⟨C_Q, hCQ_nn, hQ_tele⟩ := euler_Q_bridge_tele (ell := ell) hf hs h2 hd0 hd1 x0 hphi01
  -- Combine constants cleanly
  let C_S : ℝ := d ^ 2 * C_sc
  let C_Y : ℝ := 8 * kap_param s ^ 3 * C_S + C_Q
  let C_prod : ℝ := A_const s * C_Y + B_const s * C_S + C_S * C_Y
  have hCS_nn : 0 ≤ C_S := by positivity
  have hCY_nn : 0 ≤ C_Y := by positivity
  have hCprod_nn : 0 ≤ C_prod := by positivity
  refine ⟨2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         C_prod + C_U, by positivity, ?_⟩
  intro N hN hh_small p
  set h := (2 - theta) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (le_of_lt hNpos)
  let S_N : ℝ := d ^ 2 * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
    if ω.2.2 then 0 else p k ω * ∑ i : Fin n, S_rev f s i (theta + (k : ℝ) * h) ω.1 ^ 2)
  let Psi_a : ℝ := h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
    (at_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
      ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
        mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2)
  let Psi_b : ℝ := h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
    (bt_fn s (theta + (k : ℝ) * h) ^ 2 * ∑ zeta : Cube n, H_zeta f s (theta + (k : ℝ) * h) zeta ω.1 *
      ∑ i : Fin n, lam_t s (theta + (k : ℝ) * h) zeta ω.1 i *
        mldiff phi i (m_vec s (theta + (k : ℝ) * h) ω.1 ω.2.1 zeta) ^ 2)
  let Y_N : ℝ := Psi_a + Psi_b
  have htk_le : ∀ k ∈ 𝒢            N, theta + (k : ℝ) * h ≤ 2 := by
    intro k hk; rw [𝒲               ] at hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hk)
    have h1 := mul_le_mul_of_nonneg_right hk_le hh0
    dsimp only [h] at h1 ⊢; rw [mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1; linarith
  have hSN_nn : 0 ≤ S_N := by
    apply mul_nonneg (sq_nonneg d)
    apply mul_nonneg hh0
    apply 𝒯                ; intro k hk
    apply 𝒯                ; intro ω _
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω)
        (𝒯                 fun i _ => sq_nonneg _)
  have hYN_eq : Y_N = h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
      p k ω * Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1 := by
    dsimp only [Y_N, Psi_a, Psi_b, Gamma_fn]
    rw [← mul_add, ← 𝒬                     ]
    congr 1; apply 𝒦                rfl; intro k _
    rw [← 𝒬                     ]; apply 𝒦                rfl; intro ω _
    rw [← mul_add]; congr 1
    rw [𝒥             , 𝒥             , ← 𝒬                     ]
    apply 𝒦                rfl; intro zeta _
    rw [mul_left_comm (at_fn s _ ^ 2), mul_left_comm (bt_fn s _ ^ 2), ← mul_add,
        𝒥             , 𝒥             , ← 𝒬                     ]
    congr 1; apply 𝒦                rfl; intro i _; ring
  have hYN_nn : 0 ≤ Y_N := by
    rw [hYN_eq]
    apply mul_nonneg hh0
    apply 𝒯                ; intro k hk
    apply 𝒯                ; intro ω _
    exact mul_nonneg (euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hN hh_small k (le_of_lt (𝒲.mp                hk)) ω)
      (Gamma_fn_nonneg hf hs (htk_le k hk) phi ω.1 ω.2.1)
  -- A. Score bound on S_N
  have hSN_le : S_N ≤ A_const s / (R0 + 1) + C_S / (N : ℝ) := by
    have hsc := mul_le_mul_of_nonneg_left (hscore N hN hh_small) (sq_nonneg d)
    have hd2 : d ^ 2 * (kap_param s * (R0 + 1 + 𝒩        (kap_param s))) ≤ A_const s / (R0 + 1) := by
      dsimp only [d, A_const]
      have hR1_pos : 0 < R0 + 1 := by linarith
      have hlog_div : 𝒩        (kap_param s) / (R0 + 1) ≤ 𝒩        (kap_param s) :=
        div_le_self hlog_nn (by linarith)
      have heq : (5 / (R0 + 1)) ^ 2 * (kap_param s * (R0 + 1 + 𝒩        (kap_param s))) =
          25 * kap_param s * (1 + 𝒩        (kap_param s) / (R0 + 1)) / (R0 + 1) := by
        field_simp [ne_of_gt hR1_pos]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hR1_pos)
    have hrew : d ^ 2 * (kap_param s * (R0 + 1 + 𝒩        (kap_param s)) + C_sc / (N : ℝ)) =
        d ^ 2 * (kap_param s * (R0 + 1 + 𝒩        (kap_param s))) + C_S / (N : ℝ) := by
      dsimp only [C_S]; ring
    dsimp only [S_N]; linarith
  -- B. Parseval bound on Psi_b <= kap
  have hPsib_le : Psi_b ≤ kap_param s :=
    euler_Psib_le hf hs h1 h2 hd0 hd1 x0 hphi hN hh_small
  -- D. Bound |E_{p_N}[phi(y)] - P_rev(theta, x0, phi)| via U_bridge
  have hTV_U : |(∑ ω : Omega n, p N ω * phi ω.2.1) - P_rev f s theta x0 phi| ≤
      2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) + C_U / (N : ℝ) := by
    have htele : |(∑ ω : Omega n, p N ω * phi ω.2.1) - P_rev f s theta x0 phi -
        h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
          (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (U_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
        C_U / (N : ℝ) := hU_tele N hN hh_small
    have hB_le : |h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (U_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
        2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) := by
      have hraw : |h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (U_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
          2 * 1 * 𝒜         (2 * kap_param s ^ 3) *
            𝒜         (S_N * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
              p k ω * Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1)) :=
        euler_B_gen_sum_le (ell := ell) hf hs h2 hd0 hd1 (by norm_num : (0 : ℝ) ≤ 1) x0 phi
          (fun t => U_bridge f s phi t) hN hh_small (fun k hk x y =>
            B_gen_weighted_bound hf hs (htk_le k hk) hd0 (by norm_num : (0 : ℝ) ≤ 1)
              phi (fun zeta x' y' => q_zeta s phi (theta + (k : ℝ) * h) zeta x' y') x y
              (fun zeta i => by simp) (fun zeta i => by simp))
      rw [← hYN_eq] at hraw
      simpa only [mul_one] using hraw
    have htri := abs_sub_abs_le_abs_sub
      ((∑ ω : Omega n, p N ω * phi ω.2.1) - P_rev f s theta x0 phi)
      (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (U_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1))
    linarith only [htele, hB_le, htri]
  -- E. Bound 2 * Psi_a via Q_bridge
  have hPsia_le : 2 * Psi_a ≤ 1 + 4 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) + C_Q / (N : ℝ) := by
    have htele : 2 * Psi_a + h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n, p k ω *
        (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1) ≤
        1 + C_Q / (N : ℝ) := hQ_tele N hN hh_small
    have hq_lip2 : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u ^ 2 - v ^ 2| ≤ 2 * |u - v| := by
      intro u v hu0 hu1 hv0 hv1
      rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul, abs_of_nonneg (by linarith only [hu0, hv0])]
      exact mul_le_mul_of_nonneg_right (by linarith only [hu1, hv1]) (abs_nonneg _)
    have hBQ_le : |h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
        p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
        4 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) := by
      have hraw : |h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
          p k ω * (if ω.2.2 then 0 else B_gen f s d (theta + (k : ℝ) * h) (Q_bridge f s phi (theta + (k : ℝ) * h)) ω.1 ω.2.1)| ≤
          2 * 2 * 𝒜         (2 * kap_param s ^ 3) *
            𝒜         (S_N * (h * ∑ k ∈ 𝒢            N, ∑ ω : Omega n,
              p k ω * Gamma_fn f s phi (theta + (k : ℝ) * h) ω.1 ω.2.1)) :=
        euler_B_gen_sum_le (ell := ell) hf hs h2 hd0 hd1 (by norm_num : (0 : ℝ) ≤ 2) x0 phi
          (fun t => Q_bridge f s phi t) hN hh_small (fun k hk x y =>
            B_gen_weighted_bound hf hs (htk_le k hk) hd0 (by norm_num : (0 : ℝ) ≤ 2)
              phi (fun zeta x' y' => q_zeta s phi (theta + (k : ℝ) * h) zeta x' y' ^ 2) x y
              (fun zeta i => by
                have hb1 := mlext_bounds hphi01 (fun j => m_vec_abs_le_one hs (htk_le k hk) x (flip i y) zeta j)
                have hb2 := mlext_bounds hphi01 (fun j => m_vec_abs_le_one hs (htk_le k hk) x y zeta j)
                exact hq_lip2 _ _ hb1.1 hb1.2 hb2.1 hb2.2)
              (fun zeta i => by
                have hb1 := mlext_bounds hphi01 (fun j => m_vec_abs_le_one hs (htk_le k hk) (flip i x) (flip i y) zeta j)
                have hb2 := mlext_bounds hphi01 (fun j => m_vec_abs_le_one hs (htk_le k hk) (flip i x) y zeta j)
                exact hq_lip2 _ _ hb1.1 hb1.2 hb2.1 hb2.2))
      rw [← hYN_eq] at hraw
      linarith only [hraw, show (2 : ℝ) * 2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) =
        4 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) by ring]
    have hneg := (abs_le.mp hBQ_le).1
    linarith only [htele, hneg]
  -- F. Young's inequality to bound Y_N, then S_N * Y_N, then final TV bound
  have hYoung : 2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) ≤
      (1 / 2 : ℝ) * Y_N + 4 * kap_param s ^ 3 * S_N := by
    have hsq := sq_nonneg (𝒜         (Y_N / 2) - 𝒜         (4 * kap_param s ^ 3 * S_N))
    have h1 : 𝒜         (Y_N / 2) ^ 2 = Y_N / 2 := 𝒹            (by linarith only [hYN_nn])
    have h2 : 𝒜         (4 * kap_param s ^ 3 * S_N) ^ 2 = 4 * kap_param s ^ 3 * S_N :=
      𝒹            (by positivity)
    have h3 : 𝒜         (Y_N / 2) * 𝒜         (4 * kap_param s ^ 3 * S_N) =
        𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) := by
      rw [← 𝓲             (by linarith only [hYN_nn]), ← 𝓲             (by positivity)]
      congr 1; ring
    have hexp : (𝒜         (Y_N / 2) - 𝒜         (4 * kap_param s ^ 3 * S_N)) ^ 2 =
        𝒜         (Y_N / 2) ^ 2 - 2 * (𝒜         (Y_N / 2) * 𝒜         (4 * kap_param s ^ 3 * S_N)) +
        𝒜         (4 * kap_param s ^ 3 * S_N) ^ 2 := by ring
    have hhalf : (1 / 2 : ℝ) * Y_N = Y_N / 2 := by ring
    have hmul2 : 2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N) =
        2 * (𝒜         (2 * kap_param s ^ 3) * 𝒜         (S_N * Y_N)) := by ring
    linarith only [hsq, h1, h2, h3, hexp, hhalf, hmul2]
  have hYN_le : Y_N ≤ B_const s + C_Y / (N : ℝ) := by
    have hY1 : Y_N ≤ 2 * kap_param s + 1 + 8 * kap_param s ^ 3 * S_N + C_Q / (N : ℝ) := by
      dsimp only [Y_N]; linarith only [hPsib_le, hPsia_le, hYoung]
    have hS_leA : A_const s / (R0 + 1) ≤ A_const s := div_le_self (le_of_lt hA_pos) (by linarith only [hR1])
    have hY2 : 8 * kap_param s ^ 3 * S_N ≤ 8 * kap_param s ^ 3 * A_const s + 8 * kap_param s ^ 3 * C_S / (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left (le_trans hSN_le (by linarith only [hS_leA] : A_const s / (R0 + 1) + C_S / (N : ℝ) ≤ A_const s + C_S / (N : ℝ)))
        (by positivity : 0 ≤ 8 * kap_param s ^ 3)
      have heq : 8 * kap_param s ^ 3 * (A_const s + C_S / (N : ℝ)) =
          8 * kap_param s ^ 3 * A_const s + 8 * kap_param s ^ 3 * C_S / (N : ℝ) := by ring
      linarith only [this, heq]
    dsimp only [B_const, C_Y]; rw [add_div]; linarith only [hY1, hY2]
  have hprod_le : S_N * Y_N ≤ A_const s * B_const s / (R0 + 1) + C_prod / (N : ℝ) := by
    have hmul := mul_le_mul hSN_le hYN_le hYN_nn (by positivity)
    have hN2 : (1 : ℝ) / ((N : ℝ) * (N : ℝ)) ≤ 1 / (N : ℝ) := by
      rw [one_div_le_one_div (by positivity) hNpos]; nlinarith only [hN1]
    have hcross : C_S / (N : ℝ) * (C_Y / (N : ℝ)) ≤ C_S * C_Y / (N : ℝ) := by
      have heq : C_S / (N : ℝ) * (C_Y / (N : ℝ)) = C_S * C_Y * (1 / ((N : ℝ) * (N : ℝ))) := by ring
      have heq2 : C_S * C_Y / (N : ℝ) = C_S * C_Y * (1 / (N : ℝ)) := by ring
      rw [heq, heq2]; exact mul_le_mul_of_nonneg_left hN2 (by positivity)
    have hterm1 : A_const s / (R0 + 1) * (C_Y / (N : ℝ)) ≤ A_const s * C_Y / (N : ℝ) := by
      have h1 : A_const s / (R0 + 1) ≤ A_const s := div_le_self (le_of_lt hA_pos) (by linarith only [hR1])
      have := mul_le_mul_of_nonneg_right h1 (div_nonneg hCY_nn (le_of_lt hNpos))
      linarith only [this, show A_const s * (C_Y / (N : ℝ)) = A_const s * C_Y / (N : ℝ) by ring]
    dsimp only [C_prod]
    have hexp : (A_const s / (R0 + 1) + C_S / (N : ℝ)) * (B_const s + C_Y / (N : ℝ)) =
        A_const s * B_const s / (R0 + 1) + A_const s / (R0 + 1) * (C_Y / (N : ℝ)) +
        B_const s * C_S / (N : ℝ) + C_S / (N : ℝ) * (C_Y / (N : ℝ)) := by ring
    rw [hexp] at hmul
    have hrhs : (A_const s * C_Y + B_const s * C_S + C_S * C_Y) / (N : ℝ) =
        A_const s * C_Y / (N : ℝ) + B_const s * C_S / (N : ℝ) + C_S * C_Y / (N : ℝ) := by ring
    linarith only [hmul, hterm1, hcross, hrhs]
  have hsqrt_prod : 𝒜         (S_N * Y_N) ≤
      𝒜         (A_const s * B_const s) / 𝒜         (R0 + 1) + 𝒜         C_prod / 𝒜         (N : ℝ) := by
    calc 𝒜         (S_N * Y_N)
        ≤ 𝒜         (A_const s * B_const s / (R0 + 1) + C_prod / (N : ℝ)) := 𝒾                 hprod_le
      _ ≤ 𝒜         (A_const s * B_const s / (R0 + 1)) + 𝒜         (C_prod / (N : ℝ)) :=
          sqrt_add_le_aux (by positivity) (by positivity)
      _ = 𝒜         (A_const s * B_const s) / 𝒜         (R0 + 1) + 𝒜         C_prod / 𝒜         (N : ℝ) := by
          rw [𝔡             (by positivity), 𝔡             hCprod_nn]
  have hinv_N : C_U / (N : ℝ) ≤ C_U / 𝒜         (N : ℝ) := by
    have hsqN : 𝒜         (N : ℝ) ≤ (N : ℝ) := by
      have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
      calc 𝒜         (N : ℝ) ≤ 𝒜         ((N : ℝ) ^ 2) := 𝒾                 this
        _ = (N : ℝ) := 𝓍            (le_of_lt hNpos)
    exact div_le_div_of_nonneg_left hCU_nn (𝓗.mpr             hNpos) hsqN
  have hCTV_eq : 2 * 𝒜         (2 * kap_param s ^ 3) * (𝒜         (A_const s * B_const s) / 𝒜         (R0 + 1)) =
      C_TV s / 𝒜         (R0 + 1) := by
    unfold C_TV
    rw [mul_div_assoc', mul_assoc 2, ← 𝓲             (by positivity)]
    congr 1; congr 1; congr 1; ring
  have hmul_sqrt := mul_le_mul_of_nonneg_left hsqrt_prod (by positivity : 0 ≤ 2 * 𝒜         (2 * kap_param s ^ 3))
  rw [mul_add (2 * 𝒜         (2 * kap_param s ^ 3)), hCTV_eq] at hmul_sqrt
  have hsum_err : (2 * 𝒜         (2 * kap_param s ^ 3) * 𝒜         C_prod + C_U) / 𝒜         (N : ℝ) =
      2 * 𝒜         (2 * kap_param s ^ 3) * (𝒜         C_prod / 𝒜         (N : ℝ)) + C_U / 𝒜         (N : ℝ) := by ring
  linarith only [hTV_U, hmul_sqrt, hinv_N, hsum_err]

noncomputable def inBand {n : ℕ} (f : Cube n → ℝ) (s r : ℝ) (z : Cube n) : ℝ :=
  if r < F_rev f s 2 z ∧ F_rev f s 2 z ≤ r + 1 then 1 else 0

/-- Stage 2B final deliverable: Pointwise Band Contraction (sending Euler step count N -> infinity). -/
lemma pointwise_band_contraction {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x)
    {s theta ell : ℝ} (hs : 0 < s) (h1 : 1 ≤ theta) (h2 : theta < 2)
    {x0 : Cube n} (hx0 : F_rev f s theta x0 ≤ ell - 10)
    {J : ℕ} (hJ : ∀ z : Cube n, F_rev f s 2 z ≤ ell + (J : ℝ) + 1) :
    (1 - 𝒞        (-4)) * P_rev f s theta x0 (inBand f s ell) ≤
      𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) +
      2 * C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) := by
  let R0 := ell - F_rev f s theta x0
  have hR0 : 10 ≤ R0 := by dsimp only [R0]; linarith
  let d := 5 / (R0 + 1)
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := by dsimp only [d]; rw [div_le_one (by linarith)]; linarith
  have hd_eq : d * (R0 + 1) = 5 := by dsimp only [d]; field_simp [show R0 + 1 ≠ 0 by linarith]
  let phi1 : Cube n → ℝ := inBand f s ell
  let phi2 : Cube n → ℝ := fun z => if ell + 1 < F_rev f s 2 z then 1 else 0
  have hphi1 : ∀ w, phi1 w = 0 ∨ phi1 w = 1 := fun w => by dsimp only [phi1, inBand]; split_ifs <;> simp
  have hphi2 : ∀ w, phi2 w = 0 ∨ phi2 w = 1 := fun w => by dsimp only [phi2]; split_ifs <;> simp
  obtain ⟨C_tv1, hCtv1_nn, htv1⟩ := euler_pointwise_TV hf hs h1 h2 hx0 hphi1
  obtain ⟨C_tv2, hCtv2_nn, htv2⟩ := euler_pointwise_TV hf hs h1 h2 hx0 hphi2
  obtain ⟨C_vm, hCvm_nn, hvm⟩ := euler_V_marginal hf ell hs h2 hd0 hd1 x0 phi2
  have hprop_all : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 →
      let p := euler_chain f s ell d theta x0 N
      ∑ ω : Omega n, p N ω * (M_sw f s ell d theta x0 2 ω * inBand f s (ell + (j : ℝ)) ω.2.1) ≤
        P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) + C / (N : ℝ) :=
    fun j => euler_prop_4_3 hf hs h2 hd0 hd1 x0 (fun z => by unfold inBand; split_ifs <;> norm_num)
  choose C_p hCp_nn hprop using hprop_all
  let C_tot : ℝ := C_tv1 + C_tv2 + C_vm + 𝒞        (-4) * C_p 0 +
    𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * C_p j
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot]
    have hCp0 := hCp_nn 0
    have hsum_nn : 0 ≤ ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * C_p j :=
      𝒯                 fun j _ => mul_nonneg (le_of_lt (𝒰            _)) (hCp_nn j)
    positivity
  apply le_of_forall_pos_le_add
  intro eps heps
  have hkap_pos : 0 < kap_param s := by linarith [kap_param_gt_one hs]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max ((2 - theta) * (n : ℝ) * kap_param s + 1) ((C_tot / eps) ^ 2 + 1))
  have hNpos_nat : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := 𝓹                      h0
    rw [hN0, 𝓚            ] at hN_gt
    have h1' : 0 < (2 - theta) * (n : ℝ) * kap_param s + 1 := by
      have : 0 ≤ (2 - theta) * (n : ℝ) * kap_param s := by
        exact mul_nonneg (mul_nonneg (by linarith) (𝓁               n)) (le_of_lt hkap_pos)
      linarith
    have : 0 < max ((2 - theta) * (n : ℝ) * kap_param s + 1) ((C_tot / eps) ^ 2 + 1) :=
      lt_of_lt_of_le h1' (le_max_left _ _)
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓆.mpr            hNpos_nat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos_nat
  have hh_small : ((2 - theta) / (N : ℝ)) * (n : ℝ) * kap_param s ≤ 1 := by
    have h1' : (2 - theta) * (n : ℝ) * kap_param s ≤ (N : ℝ) := by
      have := lt_of_le_of_lt (le_max_left _ _) hN_gt; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hNpos]; exact h1'
  have hC_eps : C_tot / 𝒜         (N : ℝ) ≤ eps := by
    have h1' : (C_tot / eps) ^ 2 < (N : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hN_gt; linarith
    have h2' : C_tot / eps ≤ 𝒜         (N : ℝ) := by
      rw [← 𝓍            (div_nonneg hCtot_nn (le_of_lt heps))]
      exact 𝒾                 (le_of_lt h1')
    rw [div_le_iff₀ (𝓗.mpr             hNpos)]
    have := (div_le_iff₀ heps).mp h2'; linarith
  have hinv_le : ∀ C : ℝ, 0 ≤ C → C / (N : ℝ) ≤ C / 𝒜         (N : ℝ) := fun C hC =>
    div_le_div_of_nonneg_left hC (𝓗.mpr             hNpos) (by
      calc 𝒜         (N : ℝ) ≤ 𝒜         ((N : ℝ) ^ 2) := 𝒾                 (by nlinarith)
        _ = (N : ℝ) := 𝓍            (le_of_lt hNpos))
  set p := euler_chain f s ell d theta x0 N
  have hp_nn : ∀ ω, 0 ≤ p N ω := euler_chain_nonneg hf ell hs h2 hd0 hd1 x0 hNpos_nat hh_small N (le_refl N)
  -- Lower bound M_sw 2 ω >= exp(4 + j) on {F_2(y) in (ell+j, ell+j+1]} cap {F_2(x) <= ell+1}
  have hband_bound : ∀ j : ℕ,
      ∑ ω : Omega n, (if F_rev f s 2 ω.1 ≤ ell + 1 then p N ω * inBand f s (ell + (j : ℝ)) ω.2.1 else 0) ≤
      𝒞        (-4) * 𝒞        (-(j : ℝ)) * P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) +
      𝒞        (-4) * 𝒞        (-(j : ℝ)) * C_p j / (N : ℝ) := by
    intro j
    have hM_ge : ∀ ω : Omega n,
        (if F_rev f s 2 ω.1 ≤ ell + 1 then p N ω * inBand f s (ell + (j : ℝ)) ω.2.1 else 0) * 𝒞        (4 + (j : ℝ)) ≤
        p N ω * (M_sw f s ell d theta x0 2 ω * inBand f s (ell + (j : ℝ)) ω.2.1) := by
      intro ⟨x, y, b⟩
      by_cases hx : F_rev f s 2 x ≤ ell + 1
      · simp only [hx, ↓reduceIte]
        by_cases hy : ell + (j : ℝ) < F_rev f s 2 y ∧ F_rev f s 2 y ≤ ell + (j : ℝ) + 1
        · have hin : inBand f s (ell + (j : ℝ)) y = 1 := if_pos hy
          rw [hin, mul_one, mul_one]
          have hXi_ge : 4 + (j : ℝ) ≤ Xi_sw f s ell d theta x0 2 (x, y, b) := by
            unfold Xi_sw
            cases b <;> simp only [𝒱                 , ↓reduceIte]
            · have h1' : (1 - d) * F_rev f s 2 x ≤ (1 - d) * (ell + 1) :=
                mul_le_mul_of_nonneg_left hx (by linarith)
              have h2' : d * F_rev f s theta x0 = d * (ell - R0) := by dsimp only [R0]; ring
              linarith [hy.1, hd_eq]
            · have h2' : d * (ell + 1 - F_rev f s theta x0) = 5 := by
                have : ell + 1 - F_rev f s theta x0 = R0 + 1 := by dsimp only [R0]; ring
                rw [this, hd_eq]
              linarith [hy.1, hx]
          have hM := 𝓉.mpr               hXi_ge
          unfold M_sw; exact mul_le_mul_of_nonneg_left hM (hp_nn (x, y, b))
        · have hin : inBand f s (ell + (j : ℝ)) y = 0 := if_neg hy
          rw [hin]; simp
      · simp only [hx, ↓reduceIte, zero_mul]
        have hin_nn : 0 ≤ inBand f s (ell + (j : ℝ)) y := by unfold inBand; split_ifs <;> norm_num
        exact mul_nonneg (hp_nn _) (mul_nonneg (le_of_lt (𝒰            _)) hin_nn)
    have hsum_le := 𝒪                 (s := 𝒳          ) fun ω _ => hM_ge ω
    rw [← 𝓀             ] at hsum_le
    have hpj := hprop j N hNpos_nat hh_small
    have hcomb := le_trans hsum_le hpj
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (𝒰            (-(4 + (j : ℝ)))))
    have hcancel : 𝒞        (4 + (j : ℝ)) * 𝒞        (-(4 + (j : ℝ))) = 1 := by rw [← 𝓂           ]; simp
    have hsplit : 𝒞        (-(4 + (j : ℝ))) = 𝒞        (-4) * 𝒞        (-(j : ℝ)) := by
      rw [← 𝓂           ]; congr 1; ring
    rw [mul_assoc, hcancel, mul_one, hsplit] at hmul
    linarith [show (P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) + C_p j / (N : ℝ)) *
        (𝒞        (-4) * 𝒞        (-(j : ℝ))) =
        𝒞        (-4) * 𝒞        (-(j : ℝ)) * P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) +
        𝒞        (-4) * 𝒞        (-(j : ℝ)) * C_p j / (N : ℝ) by ring]
  -- Pointwise decomposition at k = N
  have hdecomp0 : ∑ ω : Omega n, p N ω * phi1 ω.2.1 ≤
      (∑ ω : Omega n, if F_rev f s 2 ω.1 ≤ ell + 1 then p N ω * inBand f s ell ω.2.1 else 0) +
      (∑ ω : Omega n, if ell + 1 < F_rev f s 2 ω.1 ∧ F_rev f s 2 ω.2.1 ≤ ell + 1 then p N ω else 0) := by
    rw [← 𝒬                     ]
    apply 𝒪                ; intro ⟨x, y, b⟩ _
    by_cases hx : F_rev f s 2 x ≤ ell + 1
    · have hnx : ¬ (ell + 1 < F_rev f s 2 x) := not_lt.mpr hx
      simp only [hx, hnx, false_and, ↓reduceIte, add_zero, phi1]; exact le_refl _
    · have hgt : ell + 1 < F_rev f s 2 x := not_le.mp hx
      simp only [hx, hgt, true_and, ↓reduceIte, zero_add, phi1, inBand]
      split_ifs with h1' h2'
      · linarith
      · exfalso; exact h2' h1'.2
      · simp [hp_nn]
      · simp
  have hswap : (∑ ω : Omega n, if ell + 1 < F_rev f s 2 ω.1 ∧ F_rev f s 2 ω.2.1 ≤ ell + 1 then p N ω else 0) =
      (∑ ω : Omega n, if ell + 1 < F_rev f s 2 ω.2.1 ∧ F_rev f s 2 ω.1 ≤ ell + 1 then p N ω else 0) +
      ((∑ ω : Omega n, p N ω * phi2 ω.1) - (∑ ω : Omega n, p N ω * phi2 ω.2.1)) := by
    rw [← 𝒴                     , ← 𝒬                     ]
    apply 𝒦                rfl; intro ⟨x, y, b⟩ _
    dsimp only [phi2]
    by_cases hx : ell + 1 < F_rev f s 2 x <;> by_cases hy : ell + 1 < F_rev f s 2 y
    · have hnx : ¬ (F_rev f s 2 x ≤ ell + 1) := not_le.mpr hx
      have hny : ¬ (F_rev f s 2 y ≤ ell + 1) := not_le.mpr hy
      simp [hx, hy, hnx, hny]
    · have hnx : ¬ (F_rev f s 2 x ≤ ell + 1) := not_le.mpr hx
      have hle : F_rev f s 2 y ≤ ell + 1 := not_lt.mp hy
      simp [hx, hy, hnx, hle]
    · have hle : F_rev f s 2 x ≤ ell + 1 := not_lt.mp hx
      have hny : ¬ (F_rev f s 2 y ≤ ell + 1) := not_le.mpr hy
      simp [hx, hy, hle, hny]
    · have hle1 : F_rev f s 2 x ≤ ell + 1 := not_lt.mp hx
      have hle2 : F_rev f s 2 y ≤ ell + 1 := not_lt.mp hy
      simp [hx, hy, hle1, hle2]
  have hcover : (∑ ω : Omega n, if ell + 1 < F_rev f s 2 ω.2.1 ∧ F_rev f s 2 ω.1 ≤ ell + 1 then p N ω else 0) ≤
      ∑ j ∈ 𝒵          1 J,
        ∑ ω : Omega n, if F_rev f s 2 ω.1 ≤ ell + 1 then p N ω * inBand f s (ell + (j : ℝ)) ω.2.1 else 0 := by
    rw [𝒶              ]
    apply 𝒪                ; intro ⟨x, y, b⟩ _
    by_cases hcond : ell + 1 < F_rev f s 2 y ∧ F_rev f s 2 x ≤ ell + 1
    · rw [if_pos hcond]
      -- Find unique integer j in [1, J] such that ell + j < F_2(y) <= ell + j + 1
      have hpos_diff : 0 < F_rev f s 2 y - (ell + 1) := by linarith [hcond.1]
      set j0 : ℕ := 𝓱        (F_rev f s 2 y - (ell + 1))
      have hj0_pos : 1 ≤ j0 := by
        by_contra h0; have : j0 = 0 := by omega
        have hle0 : F_rev f s 2 y - (ell + 1) ≤ (j0 : ℝ) := 𝓠           _
        rw [this, 𝓚            ] at hle0; linarith
      have hj0_le : j0 ≤ J := 𝔘.mpr           (by linarith [hJ y])
      have hj0_mem : j0 ∈ 𝒵          1 J := 𝓐.mpr              ⟨hj0_pos, hj0_le⟩
      have hj0_in : inBand f s (ell + (j0 : ℝ)) y = 1 := by
        unfold inBand; apply if_pos; constructor
        · have hlt := 𝓯                   (le_of_lt hpos_diff)
          have : (j0 : ℝ) < F_rev f s 2 y - (ell + 1) + 1 := hlt
          linarith
        · have hle := 𝓠           (F_rev f s 2 y - (ell + 1))
          have : F_rev f s 2 y - (ell + 1) ≤ (j0 : ℝ) := hle
          linarith
      have hsingle := 𝓅                   
        (f := fun j : ℕ => if F_rev f s 2 x ≤ ell + 1 then p N (x, y, b) * inBand f s (ell + (j : ℝ)) y else 0)
        (fun j _ => by
          split_ifs
          · exact mul_nonneg (hp_nn _) (by unfold inBand; split_ifs <;> norm_num)
          · exact le_refl 0)
        hj0_mem
      rw [if_pos hcond.2, hj0_in, mul_one] at hsingle
      exact hsingle
    · rw [if_neg hcond]
      exact 𝒯                 fun j _ => by
        split_ifs
        · exact mul_nonneg (hp_nn _) (by unfold inBand; split_ifs <;> norm_num)
        · exact le_refl 0
  have hb0 := hband_bound 0
  simp only [𝓚            , neg_zero, 𝔀            , mul_one, add_zero] at hb0
  have hb_sum : ∑ j ∈ 𝒵          1 J,
      ∑ ω : Omega n, (if F_rev f s 2 ω.1 ≤ ell + 1 then p N ω * inBand f s (ell + (j : ℝ)) ω.2.1 else 0) ≤
      𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) +
      (𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * C_p j) / (N : ℝ) := by
    calc _ ≤ ∑ j ∈ 𝒵          1 J,
            (𝒞        (-4) * 𝒞        (-(j : ℝ)) * P_rev f s theta x0 (inBand f s (ell + (j : ℝ))) +
             𝒞        (-4) * 𝒞        (-(j : ℝ)) * C_p j / (N : ℝ)) :=
          𝒪                 fun j _ => hband_bound j
      _ = _ := by
          rw [𝒬                     , 𝒥             , 𝒥             , 𝓏             ]
          congr 1
          · apply 𝒦                rfl; intro j _; ring
          · apply 𝒦                rfl; intro j _; ring
  have htv1' : -(C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) + C_tv1 / 𝒜         (N : ℝ)) ≤
      (∑ ω : Omega n, p N ω * inBand f s ell ω.2.1) - P_rev f s theta x0 (inBand f s ell) :=
    (abs_le.mp (htv1 N hNpos_nat hh_small)).1
  have htv2' : -(C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) + C_tv2 / 𝒜         (N : ℝ)) ≤
      (∑ ω : Omega n, p N ω * phi2 ω.2.1) - P_rev f s theta x0 phi2 :=
    (abs_le.mp (htv2 N hNpos_nat hh_small)).1
  have hvm' : (∑ ω : Omega n, p N ω * phi2 ω.1) - P_rev f s theta x0 phi2 ≤ C_vm / (N : ℝ) :=
    (abs_le.mp (hvm N hNpos_nat hh_small)).2
  have he1 := hinv_le C_vm hCvm_nn
  have he2 := hinv_le (𝒞        (-4) * C_p 0) (mul_nonneg (le_of_lt (𝒰            _)) (hCp_nn 0))
  have he3 := hinv_le (𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * C_p j)
    (mul_nonneg (le_of_lt (𝒰            _)) (𝒯                 fun j _ => mul_nonneg (le_of_lt (𝒰            _)) (hCp_nn j)))
  have hCtot_split : C_tot / 𝒜         (N : ℝ) =
      C_tv1 / 𝒜         (N : ℝ) + C_tv2 / 𝒜         (N : ℝ) + C_vm / 𝒜         (N : ℝ) +
      𝒞        (-4) * C_p 0 / 𝒜         (N : ℝ) +
      (𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * C_p j) / 𝒜         (N : ℝ) := by
    dsimp only [C_tot]; ring
  have h2C : 2 * C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) =
      C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) +
      C_TV s / 𝒜         (ell - F_rev f s theta x0 + 1) := by ring
  have h1m : (1 - 𝒞        (-4)) * P_rev f s theta x0 (inBand f s ell) =
      P_rev f s theta x0 (inBand f s ell) - 𝒞        (-4) * P_rev f s theta x0 (inBand f s ell) := by ring
  dsimp only [phi1] at hdecomp0
  linarith only [hdecomp0, hswap, hcover, hb0, hb_sum, htv1', htv2', hvm', he1, he2, he3, hCtot_split, hC_eps, h2C, h1m]

/-! ### Stage 3: Profile Recurrence, Finite-Sup Closure, and Talagrand's Convolution Conjecture -/

lemma E_f_rev_mul_P_rev {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ}
    (hs : 0 < s) (ht : theta ≤ 2) (h : Cube n → ℝ) :
    E (fun x => f_rev f s theta x * P_rev f s theta x h) = E (fun z => h z * P s f z) := by
  have hpt : (fun x => f_rev f s theta x * P_rev f s theta x h) =
      P (2 - theta) (fun z => h z * P s f z) := by
    ext x; unfold P_rev; exact mul_div_cancel₀ _ (ne_of_gt (f_rev_pos hf hs ht x))
  rw [hpt, E_P]

lemma F_rev_at_two {n : ℕ} (f : Cube n → ℝ) (s : ℝ) (z : Cube n) :
    F_rev f s 2 z = 𝒩        (P s f z) := by
  unfold F_rev f_rev; simp

lemma E_f_rev_mul_P_rev_inBand {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta r : ℝ}
    (hs : 0 < s) (ht : theta ≤ 2) :
    E (fun x => f_rev f s theta x * P_rev f s theta x (inBand f s r)) = prof f s r (r + 1) := by
  rw [E_f_rev_mul_P_rev hf hs ht]
  unfold prof inBand
  congr 1; ext z
  rw [F_rev_at_two]
  split_ifs <;> simp

lemma P_rev_le_one {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta : ℝ}
    (hs : 0 < s) (ht : theta ≤ 2) {h : Cube n → ℝ} (hh : ∀ z, h z ≤ 1) (x : Cube n) :
    P_rev f s theta x h ≤ 1 := by
  unfold P_rev
  have hpos := f_rev_pos hf hs ht x
  rw [div_le_one hpos]
  calc P (2 - theta) (fun z => h z * P s f z) x
      ≤ P (2 - theta) (P s f) x := P_mono (by linarith) (fun z => by
        have hP := le_of_lt (P_pos hs hf z)
        have hmul := mul_le_mul_of_nonneg_right (hh z) hP
        linarith only [hmul]) x
    _ = P (2 - theta + s) f x := P_add_time (2 - theta) s f x
    _ = f_rev f s theta x := by unfold f_rev; congr 1; ring

lemma P_rev_inBand_high {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {s theta ell : ℝ}
    (hs : 0 < s) (ht : theta ≤ 2) (x : Cube n) :
    P_rev f s theta x (inBand f s ell) ≤ 𝒞        (ell + 1 - F_rev f s theta x) := by
  unfold P_rev
  have hpos := f_rev_pos hf hs ht x
  have hpt : ∀ z : Cube n, inBand f s ell z * P s f z ≤ 𝒞        (ell + 1) := by
    intro z; unfold inBand; rw [F_rev_at_two]
    split_ifs with hz
    · rw [one_mul]; exact (𝕍                      (P_pos hs hf z)).mp hz.2
    · rw [zero_mul]; exact le_of_lt (𝒰            _)
  have hnum : P (2 - theta) (fun z => inBand f s ell z * P s f z) x ≤ 𝒞        (ell + 1) := by
    calc P (2 - theta) (fun z => inBand f s ell z * P s f z) x
        ≤ P (2 - theta) (fun _ => 𝒞        (ell + 1)) x := P_mono (by linarith) hpt x
      _ = 𝒞        (ell + 1) := P_const (2 - theta) _ x
  calc P (2 - theta) (fun z => inBand f s ell z * P s f z) x / f_rev f s theta x
      ≤ 𝒞        (ell + 1) / f_rev f s theta x := div_le_div_of_nonneg_right hnum (le_of_lt hpos)
    _ = 𝒞        (ell + 1) / 𝒞        (F_rev f s theta x) := by unfold F_rev; rw [𝓔            hpos]
    _ = 𝒞        (ell + 1 - F_rev f s theta x) := (𝔤            _ _).symm

lemma prof_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) {t a b : ℝ} (ht : 0 < t) :
    0 ≤ prof f t a b := by
  unfold prof
  exact E_nonneg fun x => by split_ifs; exact le_of_lt (P_pos ht hf x); exact le_refl 0

lemma prof_le_one {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {t a b : ℝ} (ht : 0 < t) : prof f t a b ≤ 1 := by
  unfold prof
  calc E (fun x => if a < 𝒩        (P t f x) ∧ 𝒩        (P t f x) ≤ b then P t f x else 0)
      ≤ E (P t f) := E_mono fun x => by split_ifs; exact le_refl _; exact le_of_lt (P_pos ht hf x)
    _ = 1 := by rw [E_P, hf1]

lemma P_le_two_pow {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {t : ℝ} (ht : 0 < t) (x : Cube n) : P t f x ≤ (2 : ℝ) ^ n := by
  have hE1 : E (P t f) = 1 := by rw [E_P, hf1]
  unfold E at hE1
  have hle : P t f x ≤ ∑ z : Cube n, P t f z :=
    𝓅                    (fun z _ => le_of_lt (P_pos ht hf z)) (𝒽               x)
  have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hcast : ((2 : ℝ) ^ n) = (2 : ℝ) ^ (n : ℤ) := by norm_cast
  rw [hcast]; nlinarith [hE1, h2, hpos]

lemma inv_sqrt_sum_le (m : ℕ) :
    ∑ r ∈ 𝒢            m, 1 / 𝒜         ((r : ℝ) + 1) ≤ 2 * 𝒜         (m : ℝ) := by
  have hterm : ∀ r ∈ 𝒢            m,
      1 / 𝒜         ((r : ℝ) + 1) ≤ 2 * (𝒜         (((r + 1 : ℕ) : ℝ)) - 𝒜         (r : ℝ)) := by
    intro r _
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := 𝓁               r
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hsq_pos : 0 < 𝒜         ((r : ℝ) + 1) := 𝓗.mpr             hr1
    rw [div_le_iff₀ hsq_pos, 𝔦           , 𝓸           ]
    have hprod_sq : (𝒜         ((r : ℝ) + 1) * 𝒜         (r : ℝ)) ^ 2 ≤ ((r : ℝ) + 1 / 2) ^ 2 := by
      rw [mul_pow, 𝒹            (le_of_lt hr1), 𝒹            hr0]; nlinarith
    have hprod_le : 𝒜         ((r : ℝ) + 1) * 𝒜         (r : ℝ) ≤ (r : ℝ) + 1 / 2 := by
      nlinarith [𝓊                ((r : ℝ) + 1), 𝓊                (r : ℝ)]
    have hmul : 2 * (𝒜         ((r : ℝ) + 1) - 𝒜         (r : ℝ)) * 𝒜         ((r : ℝ) + 1) =
        2 * (𝒜         ((r : ℝ) + 1) ^ 2 - 𝒜         ((r : ℝ) + 1) * 𝒜         (r : ℝ)) := by ring
    rw [hmul, 𝒹            (le_of_lt hr1)]
    linarith
  calc ∑ r ∈ 𝒢            m, 1 / 𝒜         ((r : ℝ) + 1)
      ≤ ∑ r ∈ 𝒢            m, 2 * (𝒜         (((r + 1 : ℕ) : ℝ)) - 𝒜         (r : ℝ)) :=
        𝒪                 hterm
    _ = 2 * ∑ r ∈ 𝒢            m, (𝒜         (((r + 1 : ℕ) : ℝ)) - 𝒜         (r : ℝ)) :=
        (𝒥              _ _ _).symm
    _ = 2 * (𝒜         (m : ℝ) - 𝒜         ((0 : ℕ) : ℝ)) := by
        rw [𝓻                    (fun r : ℕ => 𝒜         (r : ℝ)) m]
    _ = 2 * 𝒜         (m : ℝ) := by simp

lemma geom_exp_sum_le (K : ℕ) : ∑ k ∈ 𝒢            K, 𝒞        (-(k : ℝ) - 1) ≤ 1 := by
  have he2 : (2 : ℝ) ≤ 𝒞        1 := by linarith [𝓢                   (1 : ℝ)]
  have hem1 : 𝒞        (-1) ≤ 1 / 2 := by
    rw [𝔥           , inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he2
  have hhalf : ∀ m : ℕ, ∑ k ∈ 𝒢            m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [𝔮                    , ih]; ring
  calc ∑ k ∈ 𝒢            K, 𝒞        (-(k : ℝ) - 1)
      = ∑ k ∈ 𝒢            K, 𝒞        (-1) ^ (k + 1) := by
        apply 𝒦                rfl; intro k _
        rw [← 𝔇               ]; congr 1; push_cast; ring
    _ ≤ ∑ k ∈ 𝒢            K, (1 / 2 : ℝ) ^ (k + 1) :=
        𝒪                 fun k _ => pow_le_pow_left₀ (le_of_lt (𝒰            _)) hem1 (k + 1)
    _ = 1 - (1 / 2 : ℝ) ^ K := hhalf K
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

lemma geom_exp_Icc_le (J : ℕ) : ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) ≤ 1 := by
  have hbij : ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) =
      ∑ k ∈ 𝒢            J, 𝒞        (-(k : ℝ) - 1) := by
    refine 𝔵              (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [𝓐             ] at hj; rw [𝒲               ]; omega
    · intro j1 hj1 j2 hj2 heq; rw [𝓐             ] at hj1 hj2; omega
    · intro k hk; rw [𝒲               ] at hk
      exact ⟨k + 1, 𝓐.mpr              ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [𝓐             ] at hj
      congr 1; rw [𝓷            hj.1, 𝓸           ]; ring
  rw [hbij]; exact geom_exp_sum_le J

lemma exp_neg_four_bounds :
    0 < 1 - 𝒞        (-4) ∧ (1 / 2 : ℝ) ≤ 1 - 𝒞        (-4) ∧
    𝒞        (-4) / (1 - 𝒞        (-4)) ≤ 1 / 2 := by
  have he2 : (2 : ℝ) ≤ 𝒞        1 := by linarith [𝓢                   (1 : ℝ)]
  have he4 : (16 : ℝ) ≤ 𝒞        4 := by
    have h1 : (2 : ℝ) ^ 4 ≤ 𝒞        1 ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
    rw [← 𝔇               ] at h1; norm_num at h1; exact h1
  have hem4 : 𝒞        (-4) ≤ 1 / 16 := by
    rw [𝔥           , inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he4
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

/-- Explicit step constant C_step(s) depending only on s. -/
noncomputable def C_step (s : ℝ) : ℝ := 872 * C_TV s + 1350

lemma C_step_pos (s : ℝ) : 0 < C_step s := by
  unfold C_step; have := C_TV_nonneg s; linarith

/-- Stage 3A helper: one-step profile inequality at a single reverse time theta in [1, 2). -/
lemma prof_recurrence_at_theta {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {s ell theta : ℝ} (hs : 0 < s) (hell : 30 ≤ ell) (hth1 : 1 ≤ theta) (hth2 : theta < 2)
    {J : ℕ} (hJ : ∀ z : Cube n, F_rev f s 2 z ≤ ell + (J : ℝ) + 1)
    {K_hi : ℕ} (hK_cap : ∀ x : Cube n, F_rev f s theta x ≤ ell + 2 + (K_hi : ℝ)) :
    let m : ℕ := 𝔜         (ell / 2)
    let tk : ℝ := s + 2 - theta
    prof f s ell (ell + 1) ≤
      (𝒞        (-4) / (1 - 𝒞        (-4))) *
        ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * prof f s (ell + (j : ℝ)) (ell + (j : ℝ) + 1) +
      8 * C_TV s / 𝒜         ell +
      4 * C_TV s * ∑ r ∈ 𝒿          10 m,
        (1 / 𝒜         ((r : ℝ) + 1)) * prof f tk (ell - (r : ℝ) - 1) (ell - (r : ℝ)) +
      ∑ q ∈ 𝒢            12, prof f tk (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1) +
      ∑ j ∈ 𝒢            K_hi,
        𝒞        (-(j : ℝ) - 1) * prof f tk (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1) := by
  intro m tk
  have hell0 : 0 < ell := by linarith
  have hCTV_nn : 0 ≤ C_TV s := C_TV_nonneg s
  have he4 := exp_neg_four_bounds
  have hm_gt : ell / 2 < (m : ℝ) + 1 := 𝓮                    (ell / 2)
  have hth_le2 : theta ≤ 2 := le_of_lt hth2
  have hpt : ∀ x : Cube n,
      f_rev f s theta x * P_rev f s theta x (inBand f s ell) ≤
        f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
          ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ)))) +
        (8 * C_TV s / 𝒜         ell) * f_rev f s theta x +
        4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) *
          (if ell - (r : ℝ) - 1 < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - (r : ℝ)
           then f_rev f s theta x else 0) +
        ∑ q ∈ 𝒢            12,
          (if ell - 10 + (q : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - 10 + (q : ℝ) + 1
           then f_rev f s theta x else 0) +
        ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) *
          (if ell + 2 + (j : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell + 2 + (j : ℝ) + 1
           then f_rev f s theta x else 0) := by
    intro x
    have hfx_pos : 0 < f_rev f s theta x := f_rev_pos hf hs hth_le2 x
    have hfx_nn : 0 ≤ f_rev f s theta x := le_of_lt hfx_pos
    have ht1_nn : 0 ≤ f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
        ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ)))) := by
      apply mul_nonneg hfx_nn
      apply mul_nonneg (div_nonneg (le_of_lt (𝒰            _)) (le_of_lt he4.1))
      exact 𝒯                 fun j _ => mul_nonneg (le_of_lt (𝒰            _))
        (P_rev_nonneg hf hs hth_le2 (fun z => by unfold inBand; split_ifs <;> norm_num) x)
    have ht2_nn : 0 ≤ (8 * C_TV s / 𝒜         ell) * f_rev f s theta x := by positivity
    have ht3_nn : 0 ≤ 4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) *
        (if ell - (r : ℝ) - 1 < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - (r : ℝ)
         then f_rev f s theta x else 0) :=
      mul_nonneg (by positivity) (𝒯                 fun r _ =>
        mul_nonneg (by positivity) (by split_ifs <;> linarith))
    have ht4_nn : 0 ≤ ∑ q ∈ 𝒢            12,
        (if ell - 10 + (q : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - 10 + (q : ℝ) + 1
         then f_rev f s theta x else 0) :=
      𝒯                 fun q _ => by split_ifs <;> linarith
    have ht5_nn : 0 ≤ ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) *
        (if ell + 2 + (j : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell + 2 + (j : ℝ) + 1
         then f_rev f s theta x else 0) :=
      𝒯                 fun j _ => mul_nonneg (le_of_lt (𝒰            _)) (by split_ifs <;> linarith)
    by_cases hact : F_rev f s theta x ≤ ell - 10
    · have hbc := pointwise_band_contraction hf hs hth1 hth2 hact hJ
      have hP_le : P_rev f s theta x (inBand f s ell) ≤
          (𝒞        (-4) / (1 - 𝒞        (-4))) *
            ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))) +
          4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1) := by
        have hdiv := (le_div_iff₀' he4.1).mpr hbc
        have h2 : (2 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) / (1 - 𝒞        (-4)) ≤
            4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1) := by
          rw [div_le_iff₀ he4.1]
          have hnn : 0 ≤ C_TV s / 𝒜         (ell - F_rev f s theta x + 1) := by positivity
          have hrew : 2 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1) =
              2 * (C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) := by ring
          have hrew2 : 4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1) =
              4 * (C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) := by ring
          rw [hrew, hrew2]; nlinarith [he4.2.1]
        have hadd_div : (𝒞        (-4) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))) +
            2 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) / (1 - 𝒞        (-4)) =
            (𝒞        (-4) / (1 - 𝒞        (-4))) * ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))) +
            (2 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) / (1 - 𝒞        (-4)) := by ring
        linarith only [hdiv, h2, hadd_div]
      have hmul_fx := mul_le_mul_of_nonneg_left hP_le hfx_nn
      by_cases hdeep : F_rev f s theta x ≤ ell - (m : ℝ)
      · have hge_half : ell / 2 ≤ ell - F_rev f s theta x + 1 := by linarith
        have hsq2 : 𝒜         ell / 2 ≤ 𝒜         (ell - F_rev f s theta x + 1) := by
          have h1 : (𝒜         ell / 2) ^ 2 ≤ ell - F_rev f s theta x + 1 := by
            rw [div_pow, 𝒹            (le_of_lt hell0)]; norm_num; linarith
          calc 𝒜         ell / 2 = 𝒜         ((𝒜         ell / 2) ^ 2) := (𝓍            (by positivity)).symm
            _ ≤ 𝒜         (ell - F_rev f s theta x + 1) := 𝒾                 h1
        have hfrac : 4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1) ≤ 8 * C_TV s / 𝒜         ell := by
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * C_TV s) (by positivity : 0 < 𝒜         ell / 2) hsq2
          have heq : 4 * C_TV s / (𝒜         ell / 2) = 8 * C_TV s / 𝒜         ell := by ring
          linarith only [h1, heq]
        have hmul2 := mul_le_mul_of_nonneg_left hfrac hfx_nn
        have hrw : f_rev f s theta x * (8 * C_TV s / 𝒜         ell) = (8 * C_TV s / 𝒜         ell) * f_rev f s theta x := by ring
        linarith only [hmul_fx, hmul2, hrw, ht3_nn, ht4_nn, ht5_nn,
          show f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
            ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))) +
            4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) =
          f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
            ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ)))) +
          f_rev f s theta x * (4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) by ring]
      · push Not at hdeep
        set r0 : ℕ := 𝔜         (ell - F_rev f s theta x)
        have hr0_ge : 10 ≤ r0 := Nat.le_floor (by push_cast; linarith)
        have hr0_le : (r0 : ℝ) ≤ ell - F_rev f s theta x := 𝔅            (by linarith)
        have hr0_gt : ell - F_rev f s theta x < (r0 : ℝ) + 1 := 𝓮                    _
        have hr0_lt : r0 < m := by
          have : (r0 : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast this
        have hr0_mem : r0 ∈ 𝒿          10 m := 𝓺.mpr              ⟨hr0_ge, hr0_lt⟩
        have hr0_in : ell - (r0 : ℝ) - 1 < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - (r0 : ℝ) :=
          ⟨by linarith, by linarith⟩
        have hsq_le : 𝒜         ((r0 : ℝ) + 1) ≤ 𝒜         (ell - F_rev f s theta x + 1) :=
          𝒾                 (by linarith)
        have hfrac : 1 / 𝒜         (ell - F_rev f s theta x + 1) ≤ 1 / 𝒜         ((r0 : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (𝓗.mpr             (by positivity)) hsq_le
        have hsingle := 𝓅                   
          (f := fun r : ℕ => (1 / 𝒜         ((r : ℝ) + 1)) *
            (if ell - (r : ℝ) - 1 < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - (r : ℝ)
             then f_rev f s theta x else 0))
          (fun r _ => mul_nonneg (by positivity) (by split_ifs <;> linarith))
          hr0_mem
        rw [if_pos hr0_in] at hsingle
        have h4mul := mul_le_mul_of_nonneg_left hsingle (by positivity : 0 ≤ 4 * C_TV s)
        have hterm_le : f_rev f s theta x * (4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) ≤
            4 * C_TV s * ((1 / 𝒜         ((r0 : ℝ) + 1)) * f_rev f s theta x) := by
          have h1 := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 4 * C_TV s * f_rev f s theta x)
          have heq1 : 4 * C_TV s * f_rev f s theta x * (1 / 𝒜         (ell - F_rev f s theta x + 1)) =
              f_rev f s theta x * (4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) := by ring
          have heq2 : 4 * C_TV s * f_rev f s theta x * (1 / 𝒜         ((r0 : ℝ) + 1)) =
              4 * C_TV s * ((1 / 𝒜         ((r0 : ℝ) + 1)) * f_rev f s theta x) := by ring
          linarith only [h1, heq1, heq2]
        linarith only [hmul_fx, hterm_le, h4mul, ht2_nn, ht4_nn, ht5_nn,
          show f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
            ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))) +
            4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) =
          f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
            ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ)))) +
          f_rev f s theta x * (4 * C_TV s / 𝒜         (ell - F_rev f s theta x + 1)) by ring]
    · push Not at hact
      by_cases hnear : F_rev f s theta x ≤ ell + 2
      · have hP1 : P_rev f s theta x (inBand f s ell) ≤ 1 :=
          P_rev_le_one hf hs hth_le2 (fun z => by unfold inBand; split_ifs <;> norm_num) x
        have hpos_d : 0 < F_rev f s theta x - (ell - 10) := by linarith
        set c : ℕ := 𝓱        (F_rev f s theta x - (ell - 10))
        have hc_ge1 : 1 ≤ c := by
          by_contra h0; have hc0 : c = 0 := by omega
          have hle : F_rev f s theta x - (ell - 10) ≤ (c : ℝ) := 𝓠           _
          rw [hc0, 𝓚            ] at hle; linarith
        have hc_le12 : c ≤ 12 := 𝔘.mpr           (by push_cast; linarith)
        set q0 : ℕ := c - 1
        have hq0_mem : q0 ∈ 𝒢            12 := 𝒲.mpr                (by omega)
        have hq0_cast : (q0 : ℝ) + 1 = (c : ℝ) := by
          dsimp only [q0]; rw [𝓷            hc_ge1, 𝓸           ]; ring
        have hq0_in : ell - 10 + (q0 : ℝ) < F_rev f s theta x ∧
            F_rev f s theta x ≤ ell - 10 + (q0 : ℝ) + 1 := by
          have hle : F_rev f s theta x - (ell - 10) ≤ (c : ℝ) := 𝓠           _
          have hlt : (c : ℝ) < F_rev f s theta x - (ell - 10) + 1 := 𝓯                   (le_of_lt hpos_d)
          constructor <;> linarith
        have hsingle := 𝓅                   
          (f := fun q : ℕ =>
            if ell - 10 + (q : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - 10 + (q : ℝ) + 1
            then f_rev f s theta x else 0)
          (fun q _ => by split_ifs <;> linarith)
          hq0_mem
        rw [if_pos hq0_in] at hsingle
        have hmul1 := mul_le_mul_of_nonneg_left hP1 hfx_nn
        linarith only [hmul1, hsingle, ht1_nn, ht2_nn, ht3_nn, ht5_nn]
      · push Not at hnear
        have hF_cap : F_rev f s theta x ≤ ell + 2 + (K_hi : ℝ) := hK_cap x
        have hpos_d : 0 < F_rev f s theta x - (ell + 2) := by linarith
        set c : ℕ := 𝓱        (F_rev f s theta x - (ell + 2))
        have hc_ge1 : 1 ≤ c := by
          by_contra h0; have hc0 : c = 0 := by omega
          have hle : F_rev f s theta x - (ell + 2) ≤ (c : ℝ) := 𝓠           _
          rw [hc0, 𝓚            ] at hle; linarith
        have hc_leK : c ≤ K_hi := 𝔘.mpr           (by linarith)
        set j0 : ℕ := c - 1
        have hj0_mem : j0 ∈ 𝒢            K_hi := 𝒲.mpr                (by omega)
        have hj0_cast : (j0 : ℝ) + 1 = (c : ℝ) := by
          dsimp only [j0]; rw [𝓷            hc_ge1, 𝓸           ]; ring
        have hj0_in : ell + 2 + (j0 : ℝ) < F_rev f s theta x ∧
            F_rev f s theta x ≤ ell + 2 + (j0 : ℝ) + 1 := by
          have hle : F_rev f s theta x - (ell + 2) ≤ (c : ℝ) := 𝓠           _
          have hlt : (c : ℝ) < F_rev f s theta x - (ell + 2) + 1 := 𝓯                   (le_of_lt hpos_d)
          constructor <;> linarith
        have hP_hi : P_rev f s theta x (inBand f s ell) ≤ 𝒞        (-(j0 : ℝ) - 1) :=
          le_trans (P_rev_inBand_high hf hs hth_le2 x)
            (𝓉.mpr               (by linarith [hj0_in.1]))
        have hsingle := 𝓅                   
          (f := fun j : ℕ => 𝒞        (-(j : ℝ) - 1) *
            (if ell + 2 + (j : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell + 2 + (j : ℝ) + 1
             then f_rev f s theta x else 0))
          (fun j _ => mul_nonneg (le_of_lt (𝒰            _)) (by split_ifs <;> linarith))
          hj0_mem
        rw [if_pos hj0_in] at hsingle
        have hmul1 := mul_le_mul_of_nonneg_left hP_hi hfx_nn
        have hcomm : f_rev f s theta x * 𝒞        (-(j0 : ℝ) - 1) =
            𝒞        (-(j0 : ℝ) - 1) * f_rev f s theta x := by ring
        linarith only [hmul1, hcomm, hsingle, ht1_nn, ht2_nn, ht3_nn, ht4_nn]
  have hE := E_mono hpt
  rw [E_f_rev_mul_P_rev_inBand hf hs hth_le2, E_add, E_add, E_add, E_add] at hE
  have hE1 : E (fun x => f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
      ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))))) =
      (𝒞        (-4) / (1 - 𝒞        (-4))) *
        ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * prof f s (ell + (j : ℝ)) (ell + (j : ℝ) + 1) := by
    have hrew : (fun x => f_rev f s theta x * ((𝒞        (-4) / (1 - 𝒞        (-4))) *
        ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * P_rev f s theta x (inBand f s (ell + (j : ℝ))))) =
        fun x => (𝒞        (-4) / (1 - 𝒞        (-4))) *
          ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) *
            (f_rev f s theta x * P_rev f s theta x (inBand f s (ell + (j : ℝ)))) := by
      ext x; rw [← mul_assoc, mul_comm (f_rev f s theta x), mul_assoc, 𝒥             ]
      congr 1; apply 𝒦                rfl; intro j _; ring
    rw [hrew, E_mul_const]
    congr 1; unfold E
    rw [𝒶              , 𝒥             ]
    apply 𝒦                rfl; intro j _
    rw [← 𝒥             , ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
    congr 1; exact E_f_rev_mul_P_rev_inBand hf hs hth_le2
  have hE2 : E (fun x => (8 * C_TV s / 𝒜         ell) * f_rev f s theta x) =
      8 * C_TV s / 𝒜         ell := by
    rw [E_mul_const]; unfold f_rev; rw [E_P, hf1, mul_one]
  have hE3 : E (fun x => 4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) *
      (if ell - (r : ℝ) - 1 < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - (r : ℝ)
       then f_rev f s theta x else 0)) =
      4 * C_TV s * ∑ r ∈ 𝒿          10 m,
        (1 / 𝒜         ((r : ℝ) + 1)) * prof f tk (ell - (r : ℝ) - 1) (ell - (r : ℝ)) := by
    rw [E_mul_const]; congr 1
    unfold E; rw [𝒶              , 𝒥             ]
    apply 𝒦                rfl; intro r _
    rw [← 𝒥             , ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
    rfl
  have hE4 : E (fun x => ∑ q ∈ 𝒢            12,
      (if ell - 10 + (q : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell - 10 + (q : ℝ) + 1
       then f_rev f s theta x else 0)) =
      ∑ q ∈ 𝒢            12, prof f tk (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1) := by
    unfold E; rw [𝒶              , 𝒥             ]
    apply 𝒦                rfl; intro q _
    rfl
  have hE5 : E (fun x => ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) *
      (if ell + 2 + (j : ℝ) < F_rev f s theta x ∧ F_rev f s theta x ≤ ell + 2 + (j : ℝ) + 1
       then f_rev f s theta x else 0)) =
      ∑ j ∈ 𝒢            K_hi,
        𝒞        (-(j : ℝ) - 1) * prof f tk (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1) := by
    unfold E; rw [𝒶              , 𝒥             ]
    apply 𝒦                rfl; intro j _
    rw [← 𝒥             , ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
    rfl
  rw [hE1, hE2, hE3, hE4, hE5] at hE
  exact hE

/-- Stage 3A: One-step profile recurrence averaged over the time grid theta_k = 2 - (k + 1) / M. -/
lemma prof_recurrence {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {s ell : ℝ} (hs : 0 < s) (hell : 30 ≤ ell)
    {J : ℕ} (hJ : ∀ z : Cube n, F_rev f s 2 z ≤ ell + (J : ℝ) + 1) :
    prof f s ell (ell + 1) ≤
      C_step s / 𝒜         ell +
      (𝒞        (-4) / (1 - 𝒞        (-4))) *
        ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * prof f s (ell + (j : ℝ)) (ell + (j : ℝ) + 1) := by
  have hell0 : 0 < ell := by linarith
  have hsqrt_ell_pos : 0 < 𝒜         ell := 𝓗.mpr             hell0
  have hCTV_nn : 0 ≤ C_TV s := C_TV_nonneg s
  set m : ℕ := 𝔜         (ell / 2)
  have hm_le : (m : ℝ) ≤ ell / 2 := 𝔅            (by linarith)
  set K_hi : ℕ := 𝓱        (max 0 (𝒩        ((2 : ℝ) ^ n) - (ell + 2)))
  have hlog_cap : ∀ t : ℝ, 0 < t → ∀ x : Cube n, 𝒩        (P t f x) ≤ ell + 2 + (K_hi : ℝ) := by
    intro t ht x
    have hP_le := P_le_two_pow hf hf1 ht x
    have hlog_le : 𝒩        (P t f x) ≤ 𝒩        ((2 : ℝ) ^ n) :=
      𝓣               (P_pos ht hf x) hP_le
    have hK_le : 𝒩        ((2 : ℝ) ^ n) - (ell + 2) ≤ (K_hi : ℝ) :=
      le_trans (le_max_right _ _) (𝓠           _)
    linarith
  -- Collect grid_time_smoothed_profile constants for mid, near, and high bands
  have hgrid_mid_ex : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (r ∈ 𝒿          10 m → ∀ (M : ℕ), 0 < M →
        (M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
          prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - (r : ℝ) - 1) (ell - (r : ℝ)) ≤
        54 / (ell - (r : ℝ) - 1) + C / (M : ℝ)) := by
    intro r
    by_cases hr : r ∈ 𝒿          10 m
    · have hr_lt : r < m := (𝓺.mp              hr).2
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (𝓎                 hr_lt)
      have h2le : 2 ≤ ell - (r : ℝ) - 1 := by push_cast at hr1; linarith
      obtain ⟨C, hC_nn, hC_bd⟩ := grid_time_smoothed_profile hf hf1 hs h2le
      refine ⟨C, hC_nn, fun _ M hM => ?_⟩
      simpa [sub_add_cancel] using hC_bd M hM
    · exact ⟨0, le_refl 0, fun h => absurd h hr⟩
  choose C_mid hCmid_nn hmid_bd using hgrid_mid_ex
  have hgrid_near_ex : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (q ∈ 𝒢            12 → ∀ (M : ℕ), 0 < M →
        (M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
          prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1) ≤
        54 / (ell - 10 + (q : ℝ)) + C / (M : ℝ)) := by
    intro q
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := 𝓁               q
    have h2le : 2 ≤ ell - 10 + (q : ℝ) := by linarith
    obtain ⟨C, hC_nn, hC_bd⟩ := grid_time_smoothed_profile hf hf1 hs h2le
    exact ⟨C, hC_nn, fun _ => hC_bd⟩
  choose C_near hCnear_nn hnear_bd using hgrid_near_ex
  have hgrid_hi_ex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (j ∈ 𝒢            K_hi → ∀ (M : ℕ), 0 < M →
        (M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
          prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1) ≤
        54 / (ell + 2 + (j : ℝ)) + C / (M : ℝ)) := by
    intro j
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := 𝓁               j
    have h2le : 2 ≤ ell + 2 + (j : ℝ) := by linarith
    obtain ⟨C, hC_nn, hC_bd⟩ := grid_time_smoothed_profile hf hf1 hs h2le
    exact ⟨C, hC_nn, fun _ => hC_bd⟩
  choose C_hi hChi_nn hhi_bd using hgrid_hi_ex
  let C_tot : ℝ :=
    4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) * C_mid r +
    ∑ q ∈ 𝒢            12, C_near q +
    ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * C_hi j
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot]
    have h1 : 0 ≤ ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) * C_mid r :=
      𝒯                 fun r _ => mul_nonneg (by positivity) (hCmid_nn r)
    have h2 : 0 ≤ ∑ q ∈ 𝒢            12, C_near q :=
      𝒯                 fun q _ => hCnear_nn q
    have h3 : 0 ≤ ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * C_hi j :=
      𝒯                 fun j _ => mul_nonneg (le_of_lt (𝒰            _)) (hChi_nn j)
    positivity
  apply le_of_forall_pos_le_add
  intro eps heps
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (C_tot / eps + 1)
  have hMpos_nat : 0 < M := by
    by_contra h0; have hM0 : M = 0 := 𝓹                      h0
    rw [hM0, 𝓚            ] at hM_gt
    have : 0 ≤ C_tot / eps := div_nonneg hCtot_nn (le_of_lt heps)
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := 𝓆.mpr            hMpos_nat
  have hC_eps : C_tot / (M : ℝ) ≤ eps := by
    rw [div_le_iff₀ hMpos]
    have h1 : C_tot / eps < (M : ℝ) := by linarith
    have h2 := (div_lt_iff₀ heps).mp h1
    linarith
  -- Per-grid-point inequality for k in range M via prof_recurrence_at_theta
  have hper_k : ∀ k ∈ 𝒢            M,
      let tk := s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)
      prof f s ell (ell + 1) ≤
        (𝒞        (-4) / (1 - 𝒞        (-4))) *
          ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * prof f s (ell + (j : ℝ)) (ell + (j : ℝ) + 1) +
        8 * C_TV s / 𝒜         ell +
        4 * C_TV s * ∑ r ∈ 𝒿          10 m,
          (1 / 𝒜         ((r : ℝ) + 1)) * prof f tk (ell - (r : ℝ) - 1) (ell - (r : ℝ)) +
        ∑ q ∈ 𝒢            12, prof f tk (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1) +
        ∑ j ∈ 𝒢            K_hi,
          𝒞        (-(j : ℝ) - 1) * prof f tk (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1) := by
    intro k hk tk
    rw [𝒲               ] at hk
    set theta_k : ℝ := 2 - ((k + 1 : ℕ) : ℝ) / (M : ℝ)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
    have hk1_le1 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast (𝓎                 hk)
    have hth1 : 1 ≤ theta_k := by dsimp only [theta_k]; linarith
    have hth2 : theta_k < 2 := by dsimp only [theta_k]; linarith
    have htime_eq : s + 2 - theta_k = tk := by dsimp only [theta_k, tk]; ring
    have hK_cap : ∀ x : Cube n, F_rev f s theta_k x ≤ ell + 2 + (K_hi : ℝ) := fun x => by
      unfold F_rev f_rev; rw [htime_eq]; exact hlog_cap tk (by dsimp only [tk]; linarith) x
    simpa only [htime_eq] using prof_recurrence_at_theta hf hf1 hs hell hth1 hth2 hJ hK_cap
  -- Average hper_k over k in range M
  have havg := mul_le_mul_of_nonneg_left (𝒪                 hper_k) (le_of_lt (inv_pos.mpr hMpos))
  have hlhs : (M : ℝ)⁻¹ * ∑ _k ∈ 𝒢            M, prof f s ell (ell + 1) = prof f s ell (ell + 1) := by
    rw [𝓇               , 𝓙                , nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpos), one_mul]
  rw [hlhs] at havg
  -- Split RHS average into its 5 pieces
  have hrhs_eq : (M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
      ((𝒞        (-4) / (1 - 𝒞        (-4))) *
          ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * prof f s (ell + (j : ℝ)) (ell + (j : ℝ) + 1) +
        8 * C_TV s / 𝒜         ell +
        4 * C_TV s * ∑ r ∈ 𝒿          10 m,
          (1 / 𝒜         ((r : ℝ) + 1)) * prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - (r : ℝ) - 1) (ell - (r : ℝ)) +
        ∑ q ∈ 𝒢            12,
          prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1) +
        ∑ j ∈ 𝒢            K_hi,
          𝒞        (-(j : ℝ) - 1) *
            prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1)) =
      (𝒞        (-4) / (1 - 𝒞        (-4))) *
          ∑ j ∈ 𝒵          1 J, 𝒞        (-(j : ℝ)) * prof f s (ell + (j : ℝ)) (ell + (j : ℝ) + 1) +
      8 * C_TV s / 𝒜         ell +
      4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) *
          ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
            prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - (r : ℝ) - 1) (ell - (r : ℝ))) +
      ∑ q ∈ 𝒢            12,
          ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
            prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1)) +
      ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) *
          ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
            prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1)) := by
    simp_rw [𝒬                     , mul_add]
    have hconst : ∀ c : ℝ, (M : ℝ)⁻¹ * ∑ _k ∈ 𝒢            M, c = c := fun c => by
      rw [𝓇               , 𝓙                , nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpos), one_mul]
    rw [hconst, hconst]
    congr 1; congr 1; congr 1
    · rw [← 𝒥             , 𝒶              , ← mul_assoc, mul_comm (M : ℝ)⁻¹, mul_assoc, 𝒥             ]
      congr 1; apply 𝒦                rfl; intro r _
      rw [← 𝒥             , ← mul_assoc, mul_comm (M : ℝ)⁻¹, mul_assoc]
    · rw [𝒶              , 𝒥             ]
    · rw [𝒶              , 𝒥             ]
      apply 𝒦                rfl; intro j _
      rw [← 𝒥             , ← mul_assoc, mul_comm (M : ℝ)⁻¹, mul_assoc]
  rw [hrhs_eq] at havg
  -- Bound the 3 grid-smoothed sums
  have hS_mid : 4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) *
      ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
        prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - (r : ℝ) - 1) (ell - (r : ℝ))) ≤
      864 * C_TV s / 𝒜         ell +
      (4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) * C_mid r) / (M : ℝ) := by
    have hsum : ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) *
        ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
          prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - (r : ℝ) - 1) (ell - (r : ℝ))) ≤
        (108 / ell) * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) +
        (∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) * C_mid r) / (M : ℝ) := by
      calc _ ≤ ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) * (108 / ell + C_mid r / (M : ℝ)) := by
            apply 𝒪                ; intro r hr
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hbd := hmid_bd r hr M hMpos_nat
            have hr_lt : r < m := (𝓺.mp              hr).2
            have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (𝓎                 hr_lt)
            have hden : ell / 2 ≤ ell - (r : ℝ) - 1 := by push_cast at hr1; linarith
            have h54 : 54 / (ell - (r : ℝ) - 1) ≤ 108 / ell := by
              have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 54) (by linarith : 0 < ell / 2) hden
              linarith [show (54 : ℝ) / (ell / 2) = 108 / ell by ring]
            linarith
        _ = _ := by
            simp_rw [mul_add, 𝒬                     , 𝒥             , 𝓏             ]
            congr 1
            · apply 𝒦                rfl; intro r _; ring
            · apply 𝒦                rfl; intro r _; ring
    have hsub : 𝒿          10 m ⊆ 𝒢            m := fun r hr => 𝒲.mpr                (𝓺.mp              hr).2
    have hinv_le : ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) ≤ 2 * 𝒜         ell := by
      calc ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1))
          ≤ ∑ r ∈ 𝒢            m, (1 / 𝒜         ((r : ℝ) + 1)) :=
            𝓼                                     hsub fun r _ _ => by positivity
        _ ≤ 2 * 𝒜         (m : ℝ) := inv_sqrt_sum_le m
        _ ≤ 2 * 𝒜         ell :=
            mul_le_mul_of_nonneg_left (𝒾                 (by linarith)) (by norm_num)
    have h108 : (108 / ell) * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) ≤ 216 / 𝒜         ell := by
      calc (108 / ell) * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1))
          ≤ (108 / ell) * (2 * 𝒜         ell) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 216 / 𝒜         ell := by
            have hsq : 𝒜         ell * 𝒜         ell = ell := 𝓦                  (le_of_lt hell0)
            field_simp [ne_of_gt hsqrt_ell_pos, ne_of_gt hell0]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum (add_le_add h108 (le_refl _))) (by positivity : 0 ≤ 4 * C_TV s)
    refine le_trans hmul (le_of_eq ?_); ring
  have hS_near : ∑ q ∈ 𝒢            12,
      ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
        prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell - 10 + (q : ℝ)) (ell - 10 + (q : ℝ) + 1)) ≤
      1296 / 𝒜         ell + (∑ q ∈ 𝒢            12, C_near q) / (M : ℝ) := by
    have h1le_sq : 1 ≤ 𝒜         ell := by
      rw [← 𝔟            ]; exact 𝒾                 (by linarith)
    have h108_sq : 108 / ell ≤ 108 / 𝒜         ell := by
      apply div_le_div_of_nonneg_left (by norm_num) hsqrt_ell_pos
      have hsq : 𝒜         ell * 𝒜         ell = ell := 𝓦                  (le_of_lt hell0)
      nlinarith
    calc _ ≤ ∑ q ∈ 𝒢            12, (108 / 𝒜         ell + C_near q / (M : ℝ)) := by
          apply 𝒪                ; intro q hq
          have hbd := hnear_bd q hq M hMpos_nat
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := 𝓁               q
          have hden : ell / 2 ≤ ell - 10 + (q : ℝ) := by linarith
          have h54 : 54 / (ell - 10 + (q : ℝ)) ≤ 108 / ell := by
            have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 54) (by linarith : 0 < ell / 2) hden
            linarith [show (54 : ℝ) / (ell / 2) = 108 / ell by ring]
          linarith
      _ = 1296 / 𝒜         ell + (∑ q ∈ 𝒢            12, C_near q) / (M : ℝ) := by
          rw [𝒬                     , 𝓇               , 𝓙                , nsmul_eq_mul, 𝓏             ]; ring
  have hS_hi : ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) *
      ((M : ℝ)⁻¹ * ∑ k ∈ 𝒢            M,
        prof f (s + ((k + 1 : ℕ) : ℝ) / (M : ℝ)) (ell + 2 + (j : ℝ)) (ell + 2 + (j : ℝ) + 1)) ≤
      54 / 𝒜         ell + (∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * C_hi j) / (M : ℝ) := by
    have h1le_sq : 1 ≤ 𝒜         ell := by
      rw [← 𝔟            ]; exact 𝒾                 (by linarith)
    have h54_sq : 54 / ell ≤ 54 / 𝒜         ell := by
      apply div_le_div_of_nonneg_left (by norm_num) hsqrt_ell_pos
      have hsq : 𝒜         ell * 𝒜         ell = ell := 𝓦                  (le_of_lt hell0)
      nlinarith
    calc _ ≤ ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * (54 / 𝒜         ell + C_hi j / (M : ℝ)) := by
          apply 𝒪                ; intro j hj
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (𝒰            _))
          have hbd := hhi_bd j hj M hMpos_nat
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := 𝓁               j
          have h54 : 54 / (ell + 2 + (j : ℝ)) ≤ 54 / ell :=
            div_le_div_of_nonneg_left (by norm_num) hell0 (by linarith)
          linarith
      _ = (54 / 𝒜         ell) * ∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) +
          (∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * C_hi j) / (M : ℝ) := by
          simp_rw [mul_add, 𝒬                     , 𝒥             , 𝓏             ]
          congr 1
          · apply 𝒦                rfl; intro j _; ring
          · apply 𝒦                rfl; intro j _; ring
      _ ≤ (54 / 𝒜         ell) * 1 +
          (∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * C_hi j) / (M : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (geom_exp_sum_le K_hi) (by positivity)) (le_refl _)
      _ = _ := by rw [mul_one]
  have hCstep_split : C_step s / 𝒜         ell =
      8 * C_TV s / 𝒜         ell + 864 * C_TV s / 𝒜         ell +
      1296 / 𝒜         ell + 54 / 𝒜         ell := by
    unfold C_step; ring
  have hCtot_split : C_tot / (M : ℝ) =
      (4 * C_TV s * ∑ r ∈ 𝒿          10 m, (1 / 𝒜         ((r : ℝ) + 1)) * C_mid r) / (M : ℝ) +
      (∑ q ∈ 𝒢            12, C_near q) / (M : ℝ) +
      (∑ j ∈ 𝒢            K_hi, 𝒞        (-(j : ℝ) - 1) * C_hi j) / (M : ℝ) := by
    dsimp only [C_tot]; ring
  linarith only [havg, hS_mid, hS_near, hS_hi, hCstep_split, hCtot_split, hC_eps]

/-- Stage 3B: Uniform O(1 / sqrt ell) profile bound via finite-sup closure. -/
lemma prof_bound {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {s ell : ℝ} (hs : 0 < s) (hell : 0 < ell) :
    prof f s ell (ell + 1) ≤ (2 * C_step s + 6) / 𝒜         ell := by
  have hCs_pos := C_step_pos s
  have hsq_pos : 0 < 𝒜         ell := 𝓗.mpr             hell
  by_cases h30 : 30 ≤ ell
  · set L_max : ℕ := 𝓱        (max 0 (𝒩        ((2 : ℝ) ^ n) - ell))
    have hlog_cap : ∀ z : Cube n, F_rev f s 2 z ≤ ell + (L_max : ℝ) := by
      intro z
      rw [F_rev_at_two]
      have h1 : 𝒩        (P s f z) ≤ 𝒩        ((2 : ℝ) ^ n) :=
        𝓣               (P_pos hs hf z) (P_le_two_pow hf hf1 hs z)
      have h2 : 𝒩        ((2 : ℝ) ^ n) - ell ≤ (L_max : ℝ) :=
        le_trans (le_max_right _ _) (𝓠           _)
      linarith
    let S_idx : Finset ℕ := 𝒢            (L_max + 1)
    have hS_ne : S_idx.Nonempty := ⟨0, 𝒲.mpr                (𝔓            L_max)⟩
    let g_prof : ℕ → ℝ := fun k =>
      𝒜         (ell + (k : ℝ)) * prof f s (ell + (k : ℝ)) (ell + (k : ℝ) + 1)
    let M_sup : ℝ := S_idx.sup' hS_ne g_prof
    have hM_nn : 0 ≤ M_sup := by
      have h0_mem : 0 ∈ S_idx := 𝒲.mpr                (𝔓            L_max)
      have h0_nn : 0 ≤ g_prof 0 := mul_nonneg (𝓊                _) (prof_nonneg hf hs)
      exact le_trans h0_nn (𝔉              g_prof h0_mem)
    have hM_le : M_sup ≤ C_step s + (1 / 2 : ℝ) * M_sup := by
      apply 𝔭              hS_ne
      intro k hk
      have hk_le : k ≤ L_max := Nat.lt_succ_iff.mp (𝒲.mp                hk)
      have hJk : ∀ z : Cube n, F_rev f s 2 z ≤ (ell + (k : ℝ)) + ((L_max - k : ℕ) : ℝ) + 1 := by
        intro z
        have hcast : ((L_max - k : ℕ) : ℝ) = (L_max : ℝ) - (k : ℝ) := 𝓷            hk_le
        rw [hcast]; linarith [hlog_cap z]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := 𝓁               k
      have hrec := prof_recurrence hf hf1 hs (by linarith : 30 ≤ ell + (k : ℝ)) hJk
      have hsqk_pos : 0 < 𝒜         (ell + (k : ℝ)) := 𝓗.mpr             (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hrec (le_of_lt hsqk_pos)
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hsqk_pos)] at hmul
      have hsum_le : 𝒜         (ell + (k : ℝ)) *
          ((𝒞        (-4) / (1 - 𝒞        (-4))) *
            ∑ j ∈ 𝒵          1 (L_max - k),
              𝒞        (-(j : ℝ)) * prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1)) ≤
          (1 / 2 : ℝ) * M_sup := by
        have h1 : 𝒜         (ell + (k : ℝ)) *
            ∑ j ∈ 𝒵          1 (L_max - k),
              𝒞        (-(j : ℝ)) * prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1) ≤
            ∑ j ∈ 𝒵          1 (L_max - k), 𝒞        (-(j : ℝ)) * M_sup := by
          rw [𝒥             ]
          apply 𝒪                ; intro j hj
          have hj_le : j ≤ L_max - k := (𝓐.mp              hj).2
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := 𝓁               j
          have hkj_mem : k + j ∈ S_idx := 𝒲.mpr                (by omega)
          have hle_M : g_prof (k + j) ≤ M_sup := 𝔉              g_prof hkj_mem
          have hsq_le : 𝒜         (ell + (k : ℝ)) ≤ 𝒜         (ell + ((k + j : ℕ) : ℝ)) :=
            𝒾                 (by push_cast; linarith)
          have hprof_eq : prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1) =
              prof f s (ell + ((k + j : ℕ) : ℝ)) (ell + ((k + j : ℕ) : ℝ) + 1) := by
            push_cast; congr 1 <;> ring
          have hprod_le : 𝒜         (ell + (k : ℝ)) *
              prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1) ≤ M_sup := by
            rw [hprof_eq]
            exact le_trans (mul_le_mul_of_nonneg_right hsq_le (prof_nonneg hf hs)) hle_M
          calc 𝒜         (ell + (k : ℝ)) *
                (𝒞        (-(j : ℝ)) * prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1))
              = 𝒞        (-(j : ℝ)) * (𝒜         (ell + (k : ℝ)) *
                  prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1)) := by ring
            _ ≤ 𝒞        (-(j : ℝ)) * M_sup :=
                mul_le_mul_of_nonneg_left hprod_le (le_of_lt (𝒰            _))
        have h2 : ∑ j ∈ 𝒵          1 (L_max - k), 𝒞        (-(j : ℝ)) * M_sup ≤ M_sup := by
          rw [← 𝓀             ]
          calc (∑ j ∈ 𝒵          1 (L_max - k), 𝒞        (-(j : ℝ))) * M_sup
              ≤ 1 * M_sup := mul_le_mul_of_nonneg_right (geom_exp_Icc_le _) hM_nn
            _ = M_sup := one_mul _
        have hsum_nn : 0 ≤ 𝒜         (ell + (k : ℝ)) *
            ∑ j ∈ 𝒵          1 (L_max - k),
              𝒞        (-(j : ℝ)) * prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1) :=
          mul_nonneg (le_of_lt hsqk_pos)
            (𝒯                 fun j _ => mul_nonneg (le_of_lt (𝒰            _)) (prof_nonneg hf hs))
        calc 𝒜         (ell + (k : ℝ)) *
              ((𝒞        (-4) / (1 - 𝒞        (-4))) *
                ∑ j ∈ 𝒵          1 (L_max - k),
                  𝒞        (-(j : ℝ)) * prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1))
            = (𝒞        (-4) / (1 - 𝒞        (-4))) *
              (𝒜         (ell + (k : ℝ)) *
                ∑ j ∈ 𝒵          1 (L_max - k),
                  𝒞        (-(j : ℝ)) * prof f s (ell + (k : ℝ) + (j : ℝ)) (ell + (k : ℝ) + (j : ℝ) + 1)) := by ring
          _ ≤ (1 / 2 : ℝ) * M_sup :=
              mul_le_mul exp_neg_four_bounds.2.2 (le_trans h1 h2) hsum_nn (by norm_num)
      exact le_trans hmul (add_le_add (le_refl _) hsum_le)
    have hM_2C : M_sup ≤ 2 * C_step s := by linarith
    have h0_le : 𝒜         ell * prof f s ell (ell + 1) ≤ M_sup := by
      have h0_mem : 0 ∈ S_idx := 𝒲.mpr                (𝔓            L_max)
      simpa [g_prof] using 𝔉              g_prof h0_mem
    rw [le_div_iff₀ hsq_pos]
    linarith
  · push Not at h30
    have hsq_le6 : 𝒜         ell ≤ 6 := by
      calc 𝒜         ell ≤ 𝒜         36 := 𝒾                 (by linarith)
        _ = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, 𝓍            (by norm_num)]
    have hp1 := prof_le_one hf hf1 hs (a := ell) (b := ell + 1)
    rw [le_div_iff₀ hsq_pos]
    nlinarith

/-- Explicit constant C_pos(s) > 0 for the O(1 / sqrt(log u)) tail bound on positive densities. -/
noncomputable def C_pos (s : ℝ) : ℝ := 18 * (2 * C_step s + 6)

lemma C_pos_pos (s : ℝ) : 0 < C_pos s := by
  unfold C_pos; have := C_step_pos s; linarith

/-- Stage 3C: Quantitative Talagrand tail bound for strictly positive densities f > 0. -/
lemma tailProb_pos_bound {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 < f x) (hf1 : E f = 1)
    {s u : ℝ} (hs : 0 < s) (hu : 𝒞        4 ≤ u) :
    u * tailProb s f u ≤ C_pos s / 𝒜         (𝒩        u) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (𝒰            4) hu
  have hlogu_ge4 : 4 ≤ 𝒩        u := by
    rw [𝓵                      hu_pos]; exact hu
  have hlogu_pos : 0 < 𝒩        u := by linarith
  set B : ℕ := 𝓱        (max 0 (𝒩        ((2 : ℝ) ^ n) - 𝒩        u)) + 1
  have htail_eq : u * tailProb s f u = E (fun x => if u ≤ P s f x then u else 0) := by
    unfold tailProb E
    classical
    rw [← mul_assoc, mul_comm u, mul_assoc]
    congr 1
    rw [𝔲             , 𝓖                    , add_zero, 𝓇               , nsmul_eq_mul, mul_comm]
  -- Pointwise cover of {u <= P s f x} by unit bands k in range B
  have hpt : ∀ x : Cube n,
      (if u ≤ P s f x then u else 0) ≤
        ∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ)) *
          (if 𝒩        u - 1 + (k : ℝ) < 𝒩        (P s f x) ∧
              𝒩        (P s f x) ≤ 𝒩        u - 1 + (k : ℝ) + 1
           then P s f x else 0) := by
    intro x
    by_cases hux : u ≤ P s f x
    · rw [if_pos hux]
      have hlog_ge : 𝒩        u ≤ 𝒩        (P s f x) := 𝓣               hu_pos hux
      have hlog_le : 𝒩        (P s f x) ≤ 𝒩        ((2 : ℝ) ^ n) :=
        𝓣               (P_pos hs hf x) (P_le_two_pow hf hf1 hs x)
      set k0 : ℕ := 𝓱        (𝒩        (P s f x) - 𝒩        u)
      have hk0_lt : k0 < B := by
        dsimp only [B, k0]
        have hle : 𝓱        (𝒩        (P s f x) - 𝒩        u) ≤
            𝓱        (max 0 (𝒩        ((2 : ℝ) ^ n) - 𝒩        u)) :=
          Nat.ceil_mono (le_trans (by linarith) (le_max_right _ _))
        omega
      have hk0_mem : k0 ∈ 𝒢            B := 𝒲.mpr                hk0_lt
      have hk0_in : 𝒩        u - 1 + (k0 : ℝ) < 𝒩        (P s f x) ∧
          𝒩        (P s f x) ≤ 𝒩        u - 1 + (k0 : ℝ) + 1 := by
        have h1 : 𝒩        (P s f x) - 𝒩        u ≤ (k0 : ℝ) := 𝓠           _
        have h2 : (k0 : ℝ) < 𝒩        (P s f x) - 𝒩        u + 1 := 𝓯                   (by linarith)
        constructor <;> linarith
      have hu_le_term : u ≤ 𝒞        (1 - (k0 : ℝ)) * P s f x := by
        have hexp_lt : 𝒞        (𝒩        u - 1 + (k0 : ℝ)) < P s f x :=
          (𝔒                      (P_pos hs hf x)).mp hk0_in.1
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hexp_lt) (le_of_lt (𝒰            (1 - (k0 : ℝ))))
        have hcancel : 𝒞        (1 - (k0 : ℝ)) * 𝒞        (𝒩        u - 1 + (k0 : ℝ)) = u := by
          rw [← 𝓂           , show (1 - (k0 : ℝ)) + (𝒩        u - 1 + (k0 : ℝ)) = 𝒩        u by ring,
              𝓔            hu_pos]
        linarith
      have hsingle := 𝓅                   
        (f := fun k : ℕ => 𝒞        (1 - (k : ℝ)) *
          (if 𝒩        u - 1 + (k : ℝ) < 𝒩        (P s f x) ∧
              𝒩        (P s f x) ≤ 𝒩        u - 1 + (k : ℝ) + 1
           then P s f x else 0))
        (fun k _ => mul_nonneg (le_of_lt (𝒰            _))
          (by split_ifs; exact le_of_lt (P_pos hs hf x); exact le_refl 0))
        hk0_mem
      rw [if_pos hk0_in] at hsingle
      exact le_trans hu_le_term hsingle
    · rw [if_neg hux]
      exact 𝒯                 fun k _ => mul_nonneg (le_of_lt (𝒰            _))
        (by split_ifs; exact le_of_lt (P_pos hs hf x); exact le_refl 0)
  have hE := E_mono hpt
  rw [← htail_eq] at hE
  have hE_rhs : E (fun x => ∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ)) *
      (if 𝒩        u - 1 + (k : ℝ) < 𝒩        (P s f x) ∧
          𝒩        (P s f x) ≤ 𝒩        u - 1 + (k : ℝ) + 1
       then P s f x else 0)) =
      ∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ)) *
        prof f s (𝒩        u - 1 + (k : ℝ)) (𝒩        u - 1 + (k : ℝ) + 1) := by
    unfold E; rw [𝒶              , 𝒥             ]
    apply 𝒦                rfl; intro k _
    rw [← 𝒥             , ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
    rfl
  rw [hE_rhs] at hE
  have hsq_half : 𝒜         (𝒩        u) / 2 ≤ 𝒜         (𝒩        u - 1) := by
    have h1 : (𝒜         (𝒩        u) / 2) ^ 2 ≤ 𝒩        u - 1 := by
      rw [div_pow, 𝒹            (le_of_lt hlogu_pos)]; norm_num; linarith
    calc 𝒜         (𝒩        u) / 2 = 𝒜         ((𝒜         (𝒩        u) / 2) ^ 2) :=
          (𝓍            (by positivity)).symm
      _ ≤ 𝒜         (𝒩        u - 1) := 𝒾                 h1
  have hprof_unif : ∀ k ∈ 𝒢            B,
      prof f s (𝒩        u - 1 + (k : ℝ)) (𝒩        u - 1 + (k : ℝ) + 1) ≤
        2 * (2 * C_step s + 6) / 𝒜         (𝒩        u) := by
    intro k _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := 𝓁               k
    have hk_pos : 0 < 𝒩        u - 1 + (k : ℝ) := by linarith
    have hpb := prof_bound hf hf1 hs hk_pos
    have hsq_ge : 𝒜         (𝒩        u) / 2 ≤ 𝒜         (𝒩        u - 1 + (k : ℝ)) :=
      le_trans hsq_half (𝒾                 (by linarith))
    have hdiv := div_le_div_of_nonneg_left (by have := C_step_pos s; linarith : 0 ≤ 2 * C_step s + 6)
      (by positivity : 0 < 𝒜         (𝒩        u) / 2) hsq_ge
    have heq : (2 * C_step s + 6) / (𝒜         (𝒩        u) / 2) =
        2 * (2 * C_step s + 6) / 𝒜         (𝒩        u) := by ring
    linarith
  have hsum_exp : ∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ)) ≤ 9 := by
    have he3 : 𝒞        1 ≤ 3 := by linarith [𝕒                 ]
    have he2_9 : 𝒞        2 ≤ 9 := by
      have h1 : 𝒞        1 ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt (𝒰            1)) he3 2
      rw [← 𝔇               ] at h1; norm_num at h1; exact h1
    calc ∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ))
        = 𝒞        2 * ∑ k ∈ 𝒢            B, 𝒞        (-(k : ℝ) - 1) := by
          rw [𝒥             ]; apply 𝒦                rfl; intro k _
          rw [← 𝓂           ]; congr 1; ring
      _ ≤ 𝒞        2 * 1 := mul_le_mul_of_nonneg_left (geom_exp_sum_le B) (le_of_lt (𝒰            2))
      _ ≤ 9 := by linarith
  calc u * tailProb s f u
      ≤ ∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ)) *
          (2 * (2 * C_step s + 6) / 𝒜         (𝒩        u)) :=
        le_trans hE (𝒪                 fun k hk =>
          mul_le_mul_of_nonneg_left (hprof_unif k hk) (le_of_lt (𝒰            _)))
    _ = (∑ k ∈ 𝒢            B, 𝒞        (1 - (k : ℝ))) *
          (2 * (2 * C_step s + 6) / 𝒜         (𝒩        u)) := (𝓀              _ _ _).symm
    _ ≤ 9 * (2 * (2 * C_step s + 6) / 𝒜         (𝒩        u)) :=
        mul_le_mul_of_nonneg_right hsum_exp (by have := C_step_pos s; positivity)
    _ = C_pos s / 𝒜         (𝒩        u) := by unfold C_pos; ring

/-- Stage 3D: Reduction from nonnegative f >= 0 to f_1 = (f + 1) / 2 > 0. -/
lemma talagrand_main_proof :
    ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      ∀ (n : ℕ) (f : Cube n → ℝ), (∀ σ, 0 ≤ f σ) →
        (2 : ℝ) ^ (-(n : ℤ)) * ∑ σ, f σ = 1 →
          t * tailProb s f t ≤ ε := by
  intro s hs ε hε
  refine ⟨max (2 * 𝒞        4) (2 * 𝒞        ((2 * C_pos s / ε) ^ 2 + 1)), ?_⟩
  intro t ht n f hf_nn hf_sum
  have hCp_pos := C_pos_pos s
  let u : ℝ := (t + 1) / 2
  have ht_ge1 : 2 * 𝒞        4 ≤ t := le_trans (le_max_left _ _) ht
  have ht_ge2 : 2 * 𝒞        ((2 * C_pos s / ε) ^ 2 + 1) ≤ t := le_trans (le_max_right _ _) ht
  have hu_ge4 : 𝒞        4 ≤ u := by dsimp only [u]; linarith
  have hu_ge_eps : 𝒞        ((2 * C_pos s / ε) ^ 2 + 1) ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (𝒰            4) hu_ge4
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge1
  let f1 : Cube n → ℝ := fun x => (f x + 1) / 2
  have hf1_pos : ∀ x, 0 < f1 x := fun x => by dsimp only [f1]; linarith [hf_nn x]
  have hf1_E : E f1 = 1 := by
    have hf_E : E f = 1 := hf_sum
    have hrew : f1 = fun x => (1 / 2 : ℝ) * (f x + 1) := by ext x; dsimp only [f1]; ring
    rw [hrew, E_mul_const, E_add, E_const, hf_E]; norm_num
  have hP_f1 : ∀ x : Cube n, P s f1 x = (P s f x + 1) / 2 := by
    intro x
    have hrew : f1 = fun y => (1 / 2 : ℝ) * (f y + (fun _ => (1 : ℝ)) y) := by ext y; dsimp only [f1]; ring
    rw [hrew, P_mul_const, P_add, P_const]; ring
  have htail_le : tailProb s f t ≤ tailProb s f1 u := by
    unfold tailProb
    classical
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast 𝕀                   (fun x hx => by
      simp only [𝔾                , 𝒽              , true_and] at hx ⊢
      rw [hP_f1]; dsimp only [u]; linarith)
  have hbound := tailProb_pos_bound hf1_pos hf1_E hs hu_ge4
  have hlog_ge : (2 * C_pos s / ε) ^ 2 + 1 ≤ 𝒩        u := by
    rw [𝓵                      hu_pos]; exact hu_ge_eps
  have hsq_ge : 2 * C_pos s / ε ≤ 𝒜         (𝒩        u) := by
    rw [← 𝓍            (by positivity : 0 ≤ 2 * C_pos s / ε)]
    exact 𝒾                 (by linarith)
  have hfinal : 2 * (C_pos s / 𝒜         (𝒩        u)) ≤ ε := by
    have hsq_pos : 0 < 𝒜         (𝒩        u) := lt_of_lt_of_le (by positivity) hsq_ge
    rw [mul_div_assoc', div_le_iff₀ hsq_pos]
    have h1 := (div_le_iff₀ hε).mp hsq_ge
    linarith
  have ht_le_2u : t ≤ 2 * u := by dsimp only [u]; linarith
  have htail_nn : 0 ≤ tailProb s f1 u := by unfold tailProb; positivity
  calc t * tailProb s f t
      ≤ t * tailProb s f1 u := mul_le_mul_of_nonneg_left htail_le (le_of_lt ht_pos)
    _ ≤ (2 * u) * tailProb s f1 u := mul_le_mul_of_nonneg_right ht_le_2u htail_nn
    _ = 2 * (u * tailProb s f1 u) := by ring
    _ ≤ 2 * (C_pos s / 𝒜         (𝒩        u)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ ε := hfinal

end TalagrandConv

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10896.main :=
  TalagrandConv.talagrand_main_proof
