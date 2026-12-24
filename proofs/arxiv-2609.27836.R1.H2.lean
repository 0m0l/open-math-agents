import OMAReductions.R_arxiv_2609_27836_R1
open Filter renaming Tendsto → 𝒱,atTop → 𝒵
open Filter.Tendsto renaming atTop_add → 𝔙
open Finset renaming range → 𝒜,sum_congr → 𝒞,mem_range → 𝒥,mul_sum → 𝒦,sum_add_distrib → 𝒩,sum_eq_single → 𝒪,Ico → 𝒬,mem_univ → 𝒯,mem_Ico → 𝒰,sum_comm → 𝒴,sum_mul → 𝒶,sum_sub_distrib → 𝒻,mem_filter → 𝒾,sum_le_sum → 𝒿,sum_range_succ → 𝓁,mem_sigma → 𝓂,sum_nonneg → 𝓃,mem_Icc → 𝓅,sum_le_sum_of_subset_of_nonneg → 𝓈,prod_congr → 𝓋,sum_eq_zero → 𝓌,sum_range_succ' → 𝓎,univ → 𝓑,add_sum_erase → 𝓒,Icc → 𝓔,sum_bij → 𝓘,disjoint_left → 𝓠,mem_union → 𝓥,mem_singleton → 𝓫,sum_sigma → 𝓬,sum_Ico_succ_top → 𝓱,sum_insert → 𝓳,sum_filter → 𝓴,mem_insert → 𝓵,univ_eq_empty → 𝓹,Ico_subset_Ico_right → 𝓼,range_mono → 𝓿,prod_empty → 𝔀,mem_of_mem_erase → 𝔄,ne_of_mem_erase → 𝔇,mul_prod_erase → 𝔈,sum_singleton → 𝔐,prod_nonneg → 𝔔,card_filter → 𝔖,prod_union → 𝔘,sum_image → 𝔜,sum_div → 𝔣,mem_coe → 𝔤,prod_pow_eq_pow_sum → 𝔥,prod_mul_distrib → 𝔨,mem_product → 𝔯,sum_subset → 𝔴,prod_const → 𝔵,card_range → 𝔶,sum_union → 𝔷,sum_const → 𝔸,mem_image → 𝔹,mem_erase → 𝔾,sum_pos' → 𝕃,sum_product → 𝕘,sum_empty → 𝕙,sum_const_zero → 𝕚,subset_univ → 𝕛,prod_singleton → 𝕜,prod_le_one → 𝕝,min'_mem → 𝕞,min'_le → 𝕟,filter_eq_empty_iff → 𝕠,filter_empty → 𝕡,card_union_of_disjoint → 𝕢,card_filter_le → 𝕣,card_eq_zero → 𝕤,card_empty → 𝕥,card_bij → 𝕦,abs_sum_le_sum_abs → 𝕧,Ico_self → 𝕨
open Fintype renaming sum_prod_type → 𝓀,prod_sum → 𝔳
open Function renaming update → 𝒢,update_of_ne → 𝒽,update_self → 𝓩,Involutive → 𝔪,comp_apply → 𝕓,Injective → 𝕔
open List renaming getD_eq_getElem?_getD → 𝒳,length_singleton → 𝒹,length_set → 𝓆,dropLast_append_getLast → 𝓇,length_append → 𝓉,getElem_set_self → 𝓐,getElem_cons_zero → 𝓖,getElem_set_of_ne → 𝓚,sum_cons → 𝓛,sum_singleton → 𝓜,length_pos_of_ne_nil → 𝓢,getElem_cons_succ → 𝓦,sum_append → 𝓧,length_cons → 𝓭,take_append_drop → 𝓸,drop_succ_cons → 𝓾,getElem_append_right → 𝔁,getElem_append_left → 𝔃,getElem_mem → 𝔅,mem_append → 𝔏,length → 𝔑,dropLast_subset → 𝔒,getElem_of_mem → 𝔓,mem_singleton → 𝔗,drop_zero → 𝔦,mem_of_mem_take → 𝔭,mem_of_mem_drop → 𝔮,getD_cons_zero → 𝔲,length_take → 𝕆,getLast_mem → 𝕊,length_nil → 𝕍,take_zero → 𝕎,sum_nil → 𝕏,take_succ_cons → 𝕭,take_left → 𝕮,tail → 𝕯,sum → 𝕰,set_set → 𝕱,set_getElem_self → 𝕲,set_cons_zero → 𝕳,set_cons_succ → 𝕴,prod_cons → 𝕵,prod_append → 𝕶,mem_cons → 𝕷,map_cons → 𝕸,map_append → 𝕹,length_drop → 𝕺,getLast?_singleton → 𝕻,getLast?_append_of_ne_nil → 𝕼,getElem?_eq_getElem → 𝕽,getElem?_drop → 𝕾,ext_getElem → 𝕿,drop_left → 𝖀,drop_drop → 𝖁,cons_ne_nil → 𝖂,append_left_inj → 𝖃,append_inj → 𝖄
open Matrix renaming cons_val_zero → 𝒲,cons_val_one → 𝒸,mul_smul → 𝓯,smul_apply → 𝓲,sub_apply → 𝔂,one_apply → 𝔚,mul_apply → 𝔛,mul_sub → 𝔡,mul_one → 𝔢,ext → 𝕗
open Nat renaming choose_eq_zero_of_lt → 𝒷,strong_induction_on → 𝓊,add_sub_cancel → 𝓍,dist → 𝓗,exists_eq_add_of_le → 𝓙,lt_succ_of_le → 𝓣,cast_nonneg → 𝓨,lt_succ_of_lt → 𝓪,sub_self → 𝓮,sub_zero → 𝓶,cast_pos → 𝓷,succ_ne_zero → 𝓺,cast_zero → 𝓻,zero_lt_one → 𝓽,succ_pos → 𝔉,cast_sub → 𝔊,card_Ico → 𝔍,add_comm → 𝔎,cast_one → 𝔞,le_of_not_lt → 𝔟,dist_eq_sub_of_le_right → 𝔧,choose_succ_right_eq → 𝔩,dist_eq_sub_of_le → 𝔬,choose_succ_succ → 𝔰,choose_le_choose → 𝔱,sub_lt → 𝕀,pos_of_ne_zero → 𝕂,le_add_right → 𝕌,cast_add → 𝕐
open Polynomial renaming finsetSum_coeff → 𝓓,ext → 𝓰
open Real renaming sqrt → 𝓏,sq_sqrt → 𝔫,sqrt_le_sqrt → 𝕁,sqrt_sq → 𝕩,sqrt_one → 𝕪,sqrt_nonneg → 𝕫,sqrt_mul → 𝕬


-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

open scoped BigOperators
open OMA.S_arxiv_2609_27836 Polynomial

namespace OMA.P_arxiv_2609_27836_H2

private abbrev BinPath (n : ℕ) := OMA.S_arxiv_2609_27836.Path 2 n

/-! ### Stage 1: Two-state parameterization, baseGap, path weights, and matrix generating functions -/

private def mkKernel (b c : ℝ) : StateKernel 2 :=
  ![![1 - b, b], ![c, 1 - c]]

private noncomputable def mkPi (b c : ℝ) : Fin 2 → ℝ :=
  ![c / (b + c), b / (b + c)]

private lemma kernel_params {P : StateKernel 2} {π : Fin 2 → ℝ} (hP : ReversibleKernel P π) :
    let b := P 0 1
    let c := P 1 0
    0 < b ∧ b ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ P = mkKernel b c ∧ π = mkPi b c := by
  rcases hP with ⟨hπpos, hπsum, hPnn, hProw, hdb, hirr⟩
  have hπ0 : 0 < π 0 := hπpos 0
  have hπ1 : 0 < π 1 := hπpos 1
  have hπs : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπsum
  have hr0 : P 0 0 + P 0 1 = 1 := by simpa [Fin.sum_univ_two] using hProw 0
  have hr1 : P 1 0 + P 1 1 = 1 := by simpa [Fin.sum_univ_two] using hProw 1
  have hdb01 : π 0 * P 0 1 = π 1 * P 1 0 := hdb 0 1
  have hb_pos : 0 < P 0 1 := by
    by_contra hle
    have hb0 : P 0 1 = 0 := le_antisymm (not_lt.mp hle) (hPnn 0 1)
    have hp00 : P 0 0 = 1 := by linarith
    have hpow : ∀ k : ℕ, (P ^ k) 0 1 = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', 𝔛               , Fin.sum_univ_two, hp00, hb0]
        simpa using ih
    obtain ⟨k, hk⟩ := hirr 0 1
    linarith [hpow k]
  have hc_pos : 0 < P 1 0 := by
    nlinarith [hπ0, hπ1, hb_pos, hdb01]
  have hb_le : P 0 1 ≤ 1 := by linarith [hPnn 0 0]
  have hc_le : P 1 0 ≤ 1 := by linarith [hPnn 1 1]
  have hγ : 0 < P 0 1 + P 1 0 := by linarith
  refine ⟨hb_pos, hb_le, hc_pos, hc_le, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mkKernel] <;> linarith
  · ext i
    fin_cases i
    · change π 0 = P 1 0 / (P 0 1 + P 1 0)
      rw [eq_div_iff hγ.ne']; nlinarith
    · change π 1 = P 0 1 / (P 0 1 + P 1 0)
      rw [eq_div_iff hγ.ne']; nlinarith

private lemma mkKernel_reversible {b c : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hc0 : 0 < c) (hc1 : c ≤ 1) : ReversibleKernel (mkKernel b c) (mkPi b c) := by
  have hγ : 0 < b + c := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [mkPi] <;> positivity
  · simp [Fin.sum_univ_two, mkPi]; field_simp [hγ.ne']; ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [mkKernel] <;> linarith
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two, mkKernel]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [mkKernel, mkPi] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [pow_one]; simp [mkKernel, hb0]⟩
    · exact ⟨1, by rw [pow_one]; simp [mkKernel, hc0]⟩
    · exact ⟨0, by simp⟩

private lemma variance_fin2 {π f : Fin 2 → ℝ} (hsum : π 0 + π 1 = 1) :
    variance π f = π 0 * π 1 * (f 0 - f 1) ^ 2 := by
  unfold variance
  simp only [Fin.sum_univ_two]
  have h1 : f 0 - (π 0 * f 0 + π 1 * f 1) = π 1 * (f 0 - f 1) := by
    calc f 0 - (π 0 * f 0 + π 1 * f 1) = (1 - π 0) * f 0 - π 1 * f 1 := by ring
      _ = π 1 * (f 0 - f 1) := by rw [show 1 - π 0 = π 1 by linarith]; ring
  have h2 : f 1 - (π 0 * f 0 + π 1 * f 1) = -π 0 * (f 0 - f 1) := by
    calc f 1 - (π 0 * f 0 + π 1 * f 1) = (1 - π 1) * f 1 - π 0 * f 0 := by ring
      _ = -π 0 * (f 0 - f 1) := by rw [show 1 - π 1 = π 0 by linarith]; ring
  rw [h1, h2]
  calc π 0 * (π 1 * (f 0 - f 1)) ^ 2 + π 1 * (-π 0 * (f 0 - f 1)) ^ 2
      = π 0 * π 1 * (π 0 + π 1) * (f 0 - f 1) ^ 2 := by ring
    _ = π 0 * π 1 * (f 0 - f 1) ^ 2 := by rw [hsum]; ring

private lemma baseGap_mkKernel {b c : ℝ} (hb0 : 0 < b) (hc0 : 0 < c) :
    baseGap (mkKernel b c) (mkPi b c) = b + c := by
  have hγ : 0 < b + c := by linarith
  have hπsum : mkPi b c 0 + mkPi b c 1 = 1 := by
    simp [mkPi]; field_simp [hγ.ne']; ring
  have hset : {a : ℝ | ∃ f : Fin 2 → ℝ, 0 < variance (mkPi b c) f ∧
      a = (∑ i, ∑ j, mkPi b c i * mkKernel b c i j * (f i - f j) ^ 2) /
        (2 * variance (mkPi b c) f)} = {b + c} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hv, rfl⟩
      rw [variance_fin2 hπsum] at hv ⊢
      have hnum : (∑ i : Fin 2, ∑ j : Fin 2,
          mkPi b c i * mkKernel b c i j * (f i - f j) ^ 2) =
          (b + c) * (2 * (mkPi b c 0 * mkPi b c 1 * (f 0 - f 1) ^ 2)) := by
        simp only [Fin.sum_univ_two, mkKernel, mkPi, 𝒲                   , 𝒸                  ,
          sub_self, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
        field_simp [hγ.ne']
        ring
      rw [hnum, mul_div_cancel_right₀ _ (by linarith)]
    · rintro rfl
      refine ⟨![0, 1], ?_, ?_⟩
      · rw [variance_fin2 hπsum]
        simp only [mkPi, 𝒲                   , 𝒸                  ]
        positivity
      · rw [variance_fin2 hπsum]
        simp only [Fin.sum_univ_two, mkKernel, mkPi, 𝒲                   , 𝒸                  ,
          sub_self, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
        field_simp [hγ.ne']
        ring
  unfold baseGap
  rw [hset, csInf_singleton]

/-! ### Path combinatorics: counts, marginalization, reversal -/

private def count1 {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (𝓑.filter           fun i => x i = 1).card

private lemma count1_eq_sum {n : ℕ} (x : Fin n → Fin 2) :
    count1 x = ∑ i : Fin n, if x i = 1 then 1 else 0 := by
  rw [count1, 𝔖                 ]

private lemma count1_le {n : ℕ} (x : Fin n → Fin 2) : count1 x ≤ n := by
  calc count1 x ≤ (𝓑           : Finset (Fin n)).card := 𝕣                     _ _
    _ = n := by simp

private def mkCounts (n k : ℕ) : Counts 2 :=
  fun i => if i = 0 then n - k else k

private lemma occupation_eq_mkCounts {n : ℕ} (x : Fin n → Fin 2) :
    occupation x = mkCounts n (count1 x) := by
  have hsum : (𝓑.filter           fun i : Fin n => x i = 0).card + count1 x = n := by
    rw [𝔖                 , count1_eq_sum, ← 𝒩                     ]
    have h1 : ∀ i : Fin n, (if x i = 0 then 1 else 0) + (if x i = 1 then 1 else 0) = 1 := by
      intro i; generalize x i = a; fin_cases a <;> decide
    simp [h1]
  ext i
  fin_cases i
  · change (𝓑.filter           fun j : Fin n => x j = 0).card = n - count1 x
    omega
  · simp [occupation, mkCounts, count1]

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private def snocPath {n : ℕ} (w : BinPath n) (a : Fin 2) : BinPath (n + 1) :=
  Fin.snoc (α := fun _ => Fin 2) w a

@[simp] private lemma snocPath_castSucc {n : ℕ} (w : BinPath n) (a : Fin 2) (i : Fin (n + 1)) :
    snocPath w a i.castSucc = w i :=
  Fin.snoc_castSucc (α := fun _ => Fin 2) a w i

@[simp] private lemma snocPath_last {n : ℕ} (w : BinPath n) (a : Fin 2) :
    snocPath w a (Fin.last (n + 1)) = a :=
  Fin.snoc_last (α := fun _ => Fin 2) a w

@[simp] private lemma snocPath_zero {n : ℕ} (w : BinPath n) (a : Fin 2) :
    snocPath w a 0 = w 0 :=
  snocPath_castSucc w a 0

private def pathSnocEquiv (n : ℕ) : (BinPath n × Fin 2) ≃ BinPath (n + 1) where
  toFun p := snocPath p.1 p.2
  invFun w := (Fin.init w, w (Fin.last (n + 1)))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; simp [Fin.init]
    · simp
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init]

private def pathRevEquiv (n : ℕ) : BinPath n ≃ BinPath n where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

private lemma pathWeight_snoc {n : ℕ} (P : StateKernel 2) (π : Fin 2 → ℝ)
    (w : BinPath n) (a : Fin 2) :
    pathWeight P π (snocPath w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc, snocPath_zero, snocPath_castSucc]
  have hlast2 : snocPath w a (Fin.last n).succ = a := snocPath_last w a
  have hprod : (∏ i : Fin n, P (snocPath w a i.castSucc.castSucc) (snocPath w a i.castSucc.succ)) =
      ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
    refine 𝓋                 rfl fun i _ => ?_
    rw [snocPath_castSucc, ← Fin.castSucc_succ, snocPath_castSucc]
  rw [hlast2, hprod, mul_assoc]

private lemma pathWeight_cons {n : ℕ} (P : StateKernel 2) (π : Fin 2 → ℝ)
    (a : Fin 2) (w : BinPath n) :
    pathWeight P π (Fin.cons a w) = π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, mul_assoc]

private lemma pathWeight_nonneg {n : ℕ} {P : StateKernel 2} {π : Fin 2 → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hP : ∀ i j, 0 ≤ P i j) (w : BinPath n) :
    0 ≤ pathWeight P π w :=
  mul_nonneg (hπ _) (𝔔                  fun _ _ => hP _ _)

private lemma sum_pathWeight_eq_one {n : ℕ} {P : StateKernel 2} {π : Fin 2 → ℝ}
    (hπ : ∑ i, π i = 1) (hP : ∀ i, ∑ j, P i j = 1) :
    ∑ w : BinPath n, pathWeight P π w = 1 := by
  induction n with
  | zero =>
    unfold pathWeight
    simp only [𝓹                   , 𝔀                , mul_one]
    exact (Equiv.funUnique (Fin 1) (Fin 2)).sum_comp π |>.trans hπ
  | succ n ih =>
    rw [← (pathSnocEquiv n).sum_comp]
    simp only [pathSnocEquiv, Equiv.coe_fn_mk, pathWeight_snoc]
    rw [𝓀                    ]
    simp_rw [← 𝒦             , hP, mul_one]
    exact ih

private lemma pathWeight_rev {n : ℕ} {P : StateKernel 2} {π : Fin 2 → ℝ}
    (hdb : ∀ i j, π i * P i j = π j * P j i) (w : BinPath n) :
    pathWeight P π (pathRevEquiv n w) = pathWeight P π w := by
  induction n with
  | zero =>
    unfold pathWeight pathRevEquiv
    simp
  | succ n ih =>
    have hstep : pathRevEquiv (n + 1) w = Fin.cons (w (Fin.last (n + 1))) (pathRevEquiv n (Fin.init w)) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [pathRevEquiv, Fin.rev_zero]
      · intro j
        simp only [pathRevEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Fin.init, Fin.rev_succ]
    rw [hstep, pathWeight_cons]
    have h0 : pathRevEquiv n (Fin.init w) 0 = w (Fin.last n).castSucc := by
      simp [pathRevEquiv, Fin.init, Fin.rev_zero]
    rw [h0, hdb (w (Fin.last (n + 1))) (w (Fin.last n).castSucc)]
    have hprod_rev :
        π (w (Fin.last n).castSucc) * ∏ i : Fin n,
          P (pathRevEquiv n (Fin.init w) i.castSucc) (pathRevEquiv n (Fin.init w) i.succ) =
        pathWeight P π (pathRevEquiv n (Fin.init w)) := by
      unfold pathWeight; rw [h0]
    have h1 : π (w (Fin.last n).castSucc) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) *
        ∏ i : Fin n, P (pathRevEquiv n (Fin.init w) i.castSucc) (pathRevEquiv n (Fin.init w) i.succ) =
        pathWeight P π (pathRevEquiv n (Fin.init w)) * P (w (Fin.last n).castSucc) (w (Fin.last (n + 1))) := by
      rw [← hprod_rev]; ring
    rw [h1, ih (Fin.init w)]
    have hsnoc : w = snocPath (Fin.init w) (w (Fin.last (n + 1))) :=
      ((pathSnocEquiv n).right_inv w).symm
    conv_rhs => rw [hsnoc]
    rw [pathWeight_snoc]
    rfl

private def nu (n : ℕ) (P : StateKernel 2) (π : Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ w : BinPath n, if count1 (fun i : Fin n => w i.castSucc) = k then pathWeight P π w else 0

private def condC (n : ℕ) (P : StateKernel 2) (π : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  ∑ w : BinPath n,
    if count1 (fun i : Fin n => w i.castSucc) = j ∧ w 0 = 0 ∧ w (Fin.last n) = 1
    then pathWeight P π w else 0

private lemma nu_nonneg {n : ℕ} {P : StateKernel 2} {π : Fin 2 → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) : 0 ≤ nu n P π k :=
  𝓃                 fun w _ => by split_ifs <;> [exact pathWeight_nonneg hπ hP w; exact le_rfl]

private lemma sum_nu_eq_one {n : ℕ} {P : StateKernel 2} {π : Fin 2 → ℝ}
    (hπ : ∑ i, π i = 1) (hP : ∀ i, ∑ j, P i j = 1) :
    ∑ k : Fin (n + 1), nu n P π k = 1 := by
  unfold nu
  rw [𝒴              ]
  have hinner : ∀ w : BinPath n,
      (∑ k : Fin (n + 1), if count1 (fun i : Fin n => w i.castSucc) = (k : ℕ)
        then pathWeight P π w else 0) = pathWeight P π w := by
    intro w
    have hlt : count1 (fun i : Fin n => w i.castSucc) < n + 1 := 𝓣                 (count1_le _)
    rw [𝒪                    ⟨count1 (fun i : Fin n => w i.castSucc), hlt⟩]
    · simp
    · intro k _ hk
      simp only [ite_eq_right_iff]
      intro heq
      exact absurd (Fin.ext heq.symm) hk
    · intro h; exact absurd (𝒯               _) h
  simp_rw [hinner]
  exact sum_pathWeight_eq_one hπ hP

private lemma windowVariance_eq {n : ℕ} (P : StateKernel 2) (π : Fin 2 → ℝ) (f : Counts 2 → ℝ) :
    windowVariance n P π f =
      variance (fun k : Fin (n + 1) => nu n P π k) (fun k => f (mkCounts n k)) := by
  unfold windowVariance variance
  have hsum_push : ∀ g : ℕ → ℝ,
      (∑ w : BinPath n, pathWeight P π w * g (count1 (fun i : Fin n => w i.castSucc))) =
      ∑ k : Fin (n + 1), nu n P π k * g k := by
    intro g
    simp_rw [nu, 𝒶             ]
    rw [𝒴              ]
    refine 𝒞                rfl fun w _ => ?_
    have hlt : count1 (fun i : Fin n => w i.castSucc) < n + 1 := 𝓣                 (count1_le _)
    rw [𝒪                    ⟨count1 (fun i : Fin n => w i.castSucc), hlt⟩]
    · simp
    · intro k _ hk
      simp only [ite_mul, zero_mul, ite_eq_right_iff]
      intro heq
      exact absurd (Fin.ext heq.symm) hk
    · intro h; exact absurd (𝒯               _) h
  simp_rw [occupation_eq_mkCounts]
  rw [hsum_push (fun k => f (mkCounts n k))]
  exact hsum_push (fun k => (f (mkCounts n k) - ∑ x : Fin (n + 1), nu n P π x * f (mkCounts n x)) ^ 2)

private lemma count1_succ_add_zero {n : ℕ} (w : BinPath n) :
    count1 (fun i : Fin n => w i.castSucc) + (if w (Fin.last n) = 1 then 1 else 0) =
      (if w 0 = 1 then 1 else 0) + count1 (fun i : Fin n => w i.succ) := by
  simp only [count1_eq_sum]
  have h1 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => if w i = 1 then 1 else 0)
  have h2 := Fin.sum_univ_succ (fun i : Fin (n + 1) => if w i = 1 then 1 else 0)
  linarith

private lemma windowEnergy_eq {n : ℕ} {P : StateKernel 2} {π : Fin 2 → ℝ}
    (hdb : ∀ i j, π i * P i j = π j * P j i) (f : Counts 2 → ℝ) :
    windowEnergy n P π f =
      ∑ j ∈ 𝒜            n, condC n P π j * (f (mkCounts n (j + 1)) - f (mkCounts n j)) ^ 2 := by
  unfold windowEnergy
  simp_rw [occupation_eq_mkCounts]
  let N0 : BinPath n → ℕ := fun w => count1 (fun i : Fin n => w i.castSucc)
  let N1 : BinPath n → ℕ := fun w => count1 (fun i : Fin n => w i.succ)
  let φ : ℕ → ℝ := fun k => f (mkCounts n k)
  have hsplit : ∀ w : BinPath n,
      pathWeight P π w * (φ (N0 w) - φ (N1 w)) ^ 2 =
      (if w 0 = 0 ∧ w (Fin.last n) = 1 then pathWeight P π w * (φ (N0 w + 1) - φ (N0 w)) ^ 2 else 0) +
      (if w 0 = 1 ∧ w (Fin.last n) = 0 then pathWeight P π w * (φ (N1 w + 1) - φ (N1 w)) ^ 2 else 0) := by
    intro w
    have hrel := count1_succ_add_zero w
    change N0 w + (if w (Fin.last n) = 1 then 1 else 0) = (if w 0 = 1 then 1 else 0) + N1 w at hrel
    rcases fin2_cases (w 0) with h0 | h0 <;> rcases fin2_cases (w (Fin.last n)) with h1 | h1
    · rw [h0, h1] at hrel ⊢
      simp only [Fin.zero_ne_one, ↓reduceIte, add_zero, zero_add] at hrel
      simp only [Fin.zero_ne_one, and_false, false_and, ↓reduceIte, add_zero, hrel, sub_self,
        zero_pow two_ne_zero, mul_zero]
    · rw [h0, h1] at hrel ⊢
      simp only [Fin.zero_ne_one, ↓reduceIte, zero_add] at hrel
      simp only [Fin.zero_ne_one, and_self, false_and, ↓reduceIte, add_zero, ← hrel]
      ring
    · rw [h0, h1] at hrel ⊢
      simp only [Fin.zero_ne_one, ↓reduceIte, add_zero] at hrel
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, Fin.zero_ne_one, and_self, ↓reduceIte, zero_add, hrel]
      ring
    · rw [h0, h1] at hrel ⊢
      simp only [↓reduceIte] at hrel
      have heq : N0 w = N1 w := by omega
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, and_false, false_and, ↓reduceIte, add_zero, heq, sub_self,
        zero_pow two_ne_zero, mul_zero]
  rw [𝒞                rfl fun w _ => hsplit w, 𝒩                     ]
  have hrev_eq :
      (∑ w : BinPath n, if w 0 = 1 ∧ w (Fin.last n) = 0
        then pathWeight P π w * (φ (N1 w + 1) - φ (N1 w)) ^ 2 else 0) =
      (∑ w : BinPath n, if w 0 = 0 ∧ w (Fin.last n) = 1
        then pathWeight P π w * (φ (N0 w + 1) - φ (N0 w)) ^ 2 else 0) := by
    rw [← (pathRevEquiv n).sum_comp]
    refine 𝒞                rfl fun w _ => ?_
    have h0r : pathRevEquiv n w 0 = w (Fin.last n) := by simp [pathRevEquiv, Fin.rev_zero]
    have hlr : pathRevEquiv n w (Fin.last n) = w 0 := by simp [pathRevEquiv, Fin.rev_last]
    have hN1r : N1 (pathRevEquiv n w) = N0 w := by
      simp only [N1, N0, count1_eq_sum, pathRevEquiv, Equiv.coe_fn_mk]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine 𝒞                rfl fun i _ => ?_
      have hidx : (Fin.revPerm i).succ.rev = i.castSucc := by
        apply Fin.ext
        change (n + 1) - ((n - (i : ℕ) - 1) + 1) - 1 = (i : ℕ)
        omega
      simp only [hidx]
    simp only [h0r, hlr, hN1r, pathWeight_rev hdb w, and_comm]
  rw [hrev_eq, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  simp_rw [condC, 𝒶             ]
  rw [𝒴              ]
  refine 𝒞                rfl fun w _ => ?_
  by_cases hcond : w 0 = 0 ∧ w (Fin.last n) = 1
  · have hN0_lt : N0 w < n := by
      have hrel := count1_succ_add_zero w
      change N0 w + (if w (Fin.last n) = 1 then 1 else 0) = (if w 0 = 1 then 1 else 0) + N1 w at hrel
      rw [hcond.1, hcond.2] at hrel
      simp only [Fin.zero_ne_one, ↓reduceIte, zero_add] at hrel
      have hle : N1 w ≤ n := count1_le _
      omega
    rw [if_pos hcond, 𝒪                    (N0 w)]
    · simp only [N0, φ, hcond, and_self, ↓reduceIte]
    · intro j _ hj
      simp only [ite_mul, zero_mul, ite_eq_right_iff]
      intro h; exact absurd h.1.symm hj
    · intro hmem; exact absurd (𝒥.mpr                hN0_lt) hmem
  · rw [if_neg hcond]
    symm
    refine 𝓌                  fun j _ => ?_
    rw [if_neg (fun h => hcond h.2), zero_mul]

/-! ### Matrix generating functions and Palm polynomials -/

private noncomputable def PD (b c : ℝ) : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  ![![C (1 - b), C b * X], ![C c, C (1 - c) * X]]

private lemma PD_cayley_hamilton (b c : ℝ) :
    PD b c ^ 2 = (C (1 - b) + C (1 - c) * X) • PD b c - (C (1 - b - c) * X) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) := by
  apply 𝕗         ; intro i j
  rw [sq, 𝔂               , 𝔛               , 𝓲                , 𝓲                ]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [PD, 𝔚               , Fin.sum_univ_two, 𝒲                   , 𝒸                  ,
      smul_eq_mul, Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      mul_one, mul_zero, sub_zero, map_sub, map_one] <;>
    ring

private lemma PD_pow_eq_path_sum (b c : ℝ) : ∀ (m : ℕ) (a e : Fin 2),
    (PD b c ^ m) a e =
      ∑ w : BinPath m,
        if w 0 = a ∧ w (Fin.last m) = e then
          C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
            X ^ count1 (fun i : Fin m => w i.succ)
        else 0 := by
  intro m
  induction m with
  | zero =>
    intro a e
    simp only [pow_zero, 𝓹                   , 𝔀                , map_one, one_mul,
      count1, 𝕡                  , 𝕥                ]
    have hsum : (∑ w : BinPath 0, if w 0 = a ∧ w (Fin.last 0) = e then (1 : Polynomial ℝ) else 0) =
        if a = e then 1 else 0 := by
      let eq0 : Fin 2 ≃ BinPath 0 := (Equiv.funUnique (Fin 1) (Fin 2)).symm
      rw [← eq0.sum_comp]
      simp only [eq0, Equiv.funUnique_symm_apply, Fin.last_zero]
      rw [𝒪                    a]
      · simp
      · intro x _ hxa; simp [hxa]
      · intro h; exact absurd (𝒯               a) h
    rw [hsum]
    simp [𝔚               ]
  | succ m ih =>
    intro a e
    rw [pow_succ, 𝔛               ]
    simp_rw [ih]
    rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    have hPD_entry : ∀ d e : Fin 2,
        PD b c d e = C (mkKernel b c d e) * X ^ (if e = 1 then 1 else 0) := by
      intro d e; fin_cases d <;> fin_cases e <;> simp [PD, mkKernel]
    simp_rw [hPD_entry, 𝒶             ]
    rw [𝒴              ]
    refine 𝒞                rfl fun w _ => ?_
    rw [𝒪                    (w (Fin.last m))]
    · rw [𝒪                    e]
      · simp only [pathSnocEquiv, Equiv.coe_fn_mk, snocPath_last, snocPath_zero, and_true]
        by_cases hwa : w 0 = a
        · rw [if_pos hwa, if_pos hwa]
          have hprod : (∏ i : Fin (m + 1), mkKernel b c (snocPath w e i.castSucc) (snocPath w e i.succ)) =
              (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) * mkKernel b c (w (Fin.last m)) e := by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine 𝓋                 rfl fun i _ => ?_
              rw [snocPath_castSucc, ← Fin.castSucc_succ, snocPath_castSucc]
            · rw [snocPath_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from rfl, snocPath_last]
          have hcnt : count1 (fun i : Fin (m + 1) => snocPath w e i.succ) =
              count1 (fun i : Fin m => w i.succ) + (if e = 1 then 1 else 0) := by
            simp only [count1_eq_sum]
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine 𝒞                rfl fun i _ => ?_
              rw [← Fin.castSucc_succ, snocPath_castSucc]
            · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, snocPath_last]
          rw [hprod, hcnt, map_mul, pow_add]
          ring
        · rw [if_neg hwa, if_neg hwa, zero_mul]
      · intro x _ hxe
        simp [pathSnocEquiv, hxe]
      · intro h; exact absurd (𝒯               e) h
    · intro d _ hdw
      simp [hdw.symm]
    · intro h; exact absurd (𝒯               _) h

private noncomputable def Hpoly (α δ ρ : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => (C α + C δ * X) * Hpoly α δ ρ (m + 1) - C ρ * X * Hpoly α δ ρ m

private noncomputable def Vpoly (b c : ℝ) (m : ℕ) : Polynomial ℝ :=
  Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) -
    C (1 - b - c) * (C (b / (b + c)) + C (c / (b + c)) * X) * Hpoly (1 - b) (1 - c) (1 - b - c) m

private lemma condC_gen_eq {b c : ℝ} (hγ : b + c ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ 𝒜            n, C (condC n (mkKernel b c) (mkPi b c) j) * X ^ j) =
      C ((b + c) * mkPi b c 0 * mkPi b c 1) * Hpoly (1 - b) (1 - c) (1 - b - c) n := by
  let L : ℕ → Polynomial ℝ := fun m =>
    C (mkPi b c 0) * ∑ d : Fin 2, (PD b c ^ m) 0 d * C (mkKernel b c d 1)
  have hLHS : ∀ m : ℕ,
      (∑ j ∈ 𝒜            (m + 1), C (condC (m + 1) (mkKernel b c) (mkPi b c) j) * X ^ j) = L m := by
    intro m
    simp only [L, PD_pow_eq_path_sum, 𝒶             , 𝒦             ]
    rw [𝒴              ]
    simp_rw [condC, map_sum, apply_ite C, map_zero, 𝒶             ]
    rw [𝒴              ]
    rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    refine 𝒞                rfl fun w _ => ?_
    rw [𝒪                    (1 : Fin 2)]
    · rw [𝒪                    (w (Fin.last m))]
      · by_cases hw0 : w 0 = 0
        · have hcnt : count1 (fun i : Fin (m + 1) => snocPath w 1 i.castSucc) =
              count1 (fun i : Fin m => w i.succ) := by
            have h1 : (fun i : Fin (m + 1) => snocPath w 1 i.castSucc) = w :=
              funext fun i => snocPath_castSucc w 1 i
            rw [h1]
            simp only [count1_eq_sum]
            rw [Fin.sum_univ_succ, hw0]
            simp
          have hlt : count1 (fun i : Fin m => w i.succ) < m + 1 := 𝓣                 (count1_le _)
          rw [𝒪                    (count1 (fun i : Fin m => w i.succ))]
          · simp only [pathSnocEquiv, Equiv.coe_fn_mk, snocPath_zero, snocPath_last, and_true, hw0, hcnt, ↓reduceIte]
            rw [pathWeight_snoc]
            unfold pathWeight
            rw [hw0]
            simp only [map_mul]
            ring
          · intro j _ hj
            simp only [pathSnocEquiv, Equiv.coe_fn_mk, hcnt, ite_mul, zero_mul]
            rw [if_neg (fun h => hj h.1.symm)]
          · intro hmem; exact absurd (𝒥.mpr                hlt) hmem
        · rw [if_neg (fun h => hw0 h.1)]
          simp only [zero_mul, mul_zero]
          refine 𝓌                  fun j _ => ?_
          simp only [pathSnocEquiv, Equiv.coe_fn_mk, snocPath_zero, snocPath_last, ite_mul, zero_mul]
          rw [if_neg (fun h => hw0 h.2.1)]
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (𝒯               _) h
    · intro a _ ha
      refine 𝓌                  fun j _ => ?_
      simp only [pathSnocEquiv, Equiv.coe_fn_mk, snocPath_last, ite_mul, zero_mul]
      rw [if_neg (fun h => ha h.2.2)]
    · intro h; exact absurd (𝒯               _) h
  have hrec : ∀ m : ℕ, L m = C ((b + c) * mkPi b c 0 * mkPi b c 1) * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) := by
    intro m
    induction m using 𝓊                       with
    | h m ih =>
      match m with
      | 0 =>
        simp only [L, pow_zero, 𝔚               , Fin.sum_univ_two, ↓reduceIte, one_mul,
          Fin.zero_ne_one, zero_mul, add_zero, Hpoly, mul_one, mkKernel, mkPi,
          𝒲                   , 𝒸                  ]
        rw [← map_mul]; congr 1; field_simp [hγ]
      | 1 =>
        dsimp only [L]; rw [pow_one]
        apply 𝓰             ; intro k
        rcases k with _ | _ | k
        · simp [Fin.sum_univ_two, PD, Hpoly, mkKernel, mkPi, add_mul, mul_add, sub_mul, mul_sub,
            mul_assoc, coeff_add, coeff_sub, coeff_X]
          field_simp [hγ]
        · simp [Fin.sum_univ_two, PD, Hpoly, mkKernel, mkPi, add_mul, mul_add, sub_mul, mul_sub,
            mul_assoc, coeff_add, coeff_sub, coeff_C_mul]
          field_simp [hγ]
        · simp [Fin.sum_univ_two, PD, Hpoly, mkKernel, mkPi, add_mul, mul_add, sub_mul, mul_sub,
            mul_assoc, coeff_add, coeff_sub, coeff_C_mul]
      | m + 2 =>
        have hCH : PD b c ^ (m + 2) =
            (C (1 - b) + C (1 - c) * X) • PD b c ^ (m + 1) -
            (C (1 - b - c) * X) • PD b c ^ m := by
          rw [pow_add, PD_cayley_hamilton, 𝔡             ,
            𝓯              , 𝓯              , 𝔢             , ← pow_succ]
        have hLstep : L (m + 2) =
            (C (1 - b) + C (1 - c) * X) * L (m + 1) - C (1 - b - c) * X * L m := by
          simp only [L, hCH, 𝔂               , 𝓲                , smul_eq_mul, sub_mul,
            𝒻                     , mul_sub]
          congr 1 <;>
          · simp only [𝒦             ]
            refine 𝒞                rfl fun d _ => by ring
        rw [hLstep, ih (m + 1) (by omega), ih m (by omega)]
        simp only [Hpoly]
        ring
  obtain ⟨m, rfl⟩ := 𝓙                       hn
  rw [𝔎            1 m]
  exact (hLHS m).trans (hrec m)

private lemma Vpoly_gen_eq {b c : ℝ} (hγ : b + c ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ 𝒜            (n + 1), C (nu n (mkKernel b c) (mkPi b c) k) * X ^ k) =
      Vpoly b c n := by
  let L : ℕ → Polynomial ℝ := fun m =>
    ∑ a : Fin 2, C (mkPi b c a) * X ^ (if a = 1 then 1 else 0) * ∑ e : Fin 2, (PD b c ^ m) a e
  have hLHS : ∀ m : ℕ,
      (∑ k ∈ 𝒜            (m + 2), C (nu (m + 1) (mkKernel b c) (mkPi b c) k) * X ^ k) = L m := by
    intro m
    have hProw : ∀ i : Fin 2, ∑ j : Fin 2, mkKernel b c i j = 1 := by
      intro i; fin_cases i <;> simp [Fin.sum_univ_two, mkKernel]
    simp_rw [nu, map_sum, apply_ite C, map_zero, 𝒶             ]
    rw [𝒴              ]
    rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    have hinner : ∀ w : BinPath m,
        (∑ a : Fin 2, ∑ k ∈ 𝒜            (m + 2),
          (if count1 (fun i : Fin (m + 1) => snocPath w a i.castSucc) = k
            then C (pathWeight (mkKernel b c) (mkPi b c) (snocPath w a)) else 0) * X ^ k) =
        C (pathWeight (mkKernel b c) (mkPi b c) w) * X ^ count1 w := by
      intro w
      have hw : ∀ a : Fin 2, (fun i : Fin (m + 1) => snocPath w a i.castSucc) = w :=
        fun a => funext fun i => snocPath_castSucc w a i
      simp_rw [hw, pathWeight_snoc, map_mul]
      have hlt : count1 w < m + 2 := 𝓣                 (count1_le w)
      have hsumk : ∀ a : Fin 2,
          (∑ k ∈ 𝒜            (m + 2),
            (if count1 w = k then C (pathWeight (mkKernel b c) (mkPi b c) w) * C (mkKernel b c (w (Fin.last m)) a) else 0) * X ^ k) =
          C (pathWeight (mkKernel b c) (mkPi b c) w) * C (mkKernel b c (w (Fin.last m)) a) * X ^ count1 w := by
        intro a
        rw [𝒪                    (count1 w)]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hmem; exact absurd (𝒥.mpr                hlt) hmem
      simp_rw [hsumk, ← 𝒶             , ← 𝒦             , ← map_sum, hProw, map_one, mul_one]
    have hstep_sum : (∑ w : BinPath m, ∑ a : Fin 2, ∑ k ∈ 𝒜            (m + 2),
          (if count1 (fun i : Fin (m + 1) => (pathSnocEquiv m) (w, a) i.castSucc) = k
            then C (pathWeight (mkKernel b c) (mkPi b c) ((pathSnocEquiv m) (w, a))) else 0) * X ^ k) =
        ∑ w : BinPath m, C (pathWeight (mkKernel b c) (mkPi b c) w) * X ^ count1 w :=
      𝒞                rfl fun w _ => hinner w
    rw [hstep_sum]
    simp only [L, PD_pow_eq_path_sum, 𝒦             ]
    have hswap : (∑ a : Fin 2, ∑ e : Fin 2, ∑ w : BinPath m,
          C (mkPi b c a) * X ^ (if a = 1 then 1 else 0) *
            if w 0 = a ∧ w (Fin.last m) = e then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ)
            else 0) =
        ∑ w : BinPath m, ∑ a : Fin 2, ∑ e : Fin 2,
          C (mkPi b c a) * X ^ (if a = 1 then 1 else 0) *
            if w 0 = a ∧ w (Fin.last m) = e then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ)
            else 0 := by
      trans ∑ a : Fin 2, ∑ w : BinPath m, ∑ e : Fin 2,
          C (mkPi b c a) * X ^ (if a = 1 then 1 else 0) *
            if w 0 = a ∧ w (Fin.last m) = e then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ)
            else 0
      · exact 𝒞                rfl fun _ _ => 𝒴              
      · exact 𝒴              
    rw [hswap]
    refine 𝒞                rfl fun w _ => ?_
    rw [𝒪                    (w 0)]
    · rw [𝒪                    (w (Fin.last m))]
      · rw [show (if w 0 = w 0 ∧ w (Fin.last m) = w (Fin.last m) then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ)
            else 0) =
            C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
              X ^ count1 (fun i : Fin m => w i.succ) from if_pos ⟨rfl, rfl⟩]
        have hcnt : count1 w = (if w 0 = 1 then 1 else 0) + count1 (fun i : Fin m => w i.succ) := by
          simp only [count1_eq_sum]
          exact Fin.sum_univ_succ (fun i : Fin (m + 1) => if w i = 1 then 1 else 0)
        unfold pathWeight
        rw [hcnt, map_mul, pow_add]
        ring
      · intro e _ he
        rw [show (if w 0 = w 0 ∧ w (Fin.last m) = e then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ)
            else 0) = 0 from if_neg (fun h => he h.2.symm), mul_zero]
      · intro h; exact absurd (𝒯               _) h
    · intro a _ ha
      refine 𝓌                  fun e _ => ?_
      rw [show (if w 0 = a ∧ w (Fin.last m) = e then
            C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
              X ^ count1 (fun i : Fin m => w i.succ)
          else 0) = 0 from if_neg (fun h => ha h.1.symm), mul_zero]
    · intro h; exact absurd (𝒯               _) h
  have hrec : ∀ m : ℕ, L m = Vpoly b c (m + 1) := by
    intro m
    induction m using 𝓊                       with
    | h m ih =>
      match m with
      | 0 =>
        dsimp only [L]; rw [pow_zero]
        apply 𝓰             ; intro k
        rcases k with _ | _ | k <;>
          (simp [Vpoly, Hpoly, mkPi, Fin.sum_univ_two, mul_add, sub_mul,
            mul_assoc, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_one]
           try (field_simp [hγ]; ring))
      | 1 =>
        dsimp only [L]; rw [pow_one]
        apply 𝓰             ; intro k
        rcases k with _ | _ | _ | k <;>
          (simp [Vpoly, Hpoly, PD, mkPi, Fin.sum_univ_two, add_mul, mul_add, sub_mul, mul_sub,
            mul_assoc, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X, coeff_one]
           try (field_simp [hγ]; ring))
      | m + 2 =>
        have hCH : PD b c ^ (m + 2) =
            (C (1 - b) + C (1 - c) * X) • PD b c ^ (m + 1) -
            (C (1 - b - c) * X) • PD b c ^ m := by
          rw [pow_add, PD_cayley_hamilton, 𝔡             ,
            𝓯              , 𝓯              , 𝔢             , ← pow_succ]
        have hLstep : L (m + 2) =
            (C (1 - b) + C (1 - c) * X) * L (m + 1) - C (1 - b - c) * X * L m := by
          simp only [L, hCH, 𝔂               , 𝓲                , smul_eq_mul,
            𝒻                     , mul_sub]
          congr 1 <;>
          · simp only [𝒦             ]
            refine 𝒞                rfl fun a _ => 𝒞                rfl fun e _ => by ring
        rw [hLstep, ih (m + 1) (by omega), ih m (by omega)]
        simp only [Vpoly, Hpoly]
        ring
  obtain ⟨m, rfl⟩ := 𝓙                       hn
  rw [𝔎            1 m]
  exact (hLHS m).trans (hrec m)

/-! ### Explicit binomial representation `qClosed` of `Hpoly` coefficients (A.14) -/

private def Qbin (α δ β χ : ℝ) (r s : ℕ) : ℝ :=
  ∑ h ∈ 𝒜            (min r s + 1),
    (r.choose h : ℝ) * (s.choose h : ℝ) * α ^ (r - h) * δ ^ (s - h) * (β * χ) ^ h

private lemma Qbin_zero_left (α δ β χ : ℝ) (s : ℕ) : Qbin α δ β χ 0 s = δ ^ s := by
  simp [Qbin]

private lemma Qbin_zero_right (α δ β χ : ℝ) (r : ℕ) : Qbin α δ β χ r 0 = α ^ r := by
  simp [Qbin]

private lemma Qbin_succ_succ (α δ β χ : ℝ) (r s : ℕ) :
    Qbin α δ β χ (r + 1) (s + 1) =
      α * Qbin α δ β χ r (s + 1) + δ * Qbin α δ β χ (r + 1) s -
        (α * δ - β * χ) * Qbin α δ β χ r s := by
  let M := min r s + 1
  have hQ_ext : ∀ a b : ℕ, min a b + 1 ≤ M + 1 →
      Qbin α δ β χ a b = ∑ h ∈ 𝒜            (M + 1),
        (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * δ ^ (b - h) * (β * χ) ^ h := by
    intro a b hle
    unfold Qbin
    refine 𝔴                 (𝓿                 hle) fun h _ hnot => ?_
    have hgt : min a b < h := by
      simp only [𝒥               , not_lt] at hnot; omega
    rcases lt_or_ge a h with ha | ha
    · simp [𝒷                        ha]
    · have hb : b < h := by omega
      simp [𝒷                        hb]
  have h1 : Qbin α δ β χ (r + 1) (s + 1) =
      ∑ h ∈ 𝒜            (M + 1),
        ((r + 1).choose h : ℝ) * ((s + 1).choose h : ℝ) * α ^ (r + 1 - h) * δ ^ (s + 1 - h) * (β * χ) ^ h :=
    hQ_ext _ _ (by omega)
  have h2 : Qbin α δ β χ r (s + 1) =
      ∑ h ∈ 𝒜            (M + 1),
        (r.choose h : ℝ) * ((s + 1).choose h : ℝ) * α ^ (r - h) * δ ^ (s + 1 - h) * (β * χ) ^ h :=
    hQ_ext _ _ (by omega)
  have h3 : Qbin α δ β χ (r + 1) s =
      ∑ h ∈ 𝒜            (M + 1),
        ((r + 1).choose h : ℝ) * (s.choose h : ℝ) * α ^ (r + 1 - h) * δ ^ (s - h) * (β * χ) ^ h :=
    hQ_ext _ _ (by omega)
  have h4 : Qbin α δ β χ r s =
      ∑ h ∈ 𝒜            (M + 1),
        (r.choose h : ℝ) * (s.choose h : ℝ) * α ^ (r - h) * δ ^ (s - h) * (β * χ) ^ h :=
    hQ_ext _ _ (by omega)
  have hstep : Qbin α δ β χ (r + 1) (s + 1) - α * Qbin α δ β χ r (s + 1) -
      δ * Qbin α δ β χ (r + 1) s + α * δ * Qbin α δ β χ r s =
      β * χ * Qbin α δ β χ r s := by
    conv_lhs => rw [h1, h2, h3, h4]
    simp only [𝒦             , ← 𝒻                     , ← 𝒩                     ]
    rw [𝓎                     ]
    have hzero : ((r + 1).choose 0 : ℝ) * ((s + 1).choose 0 : ℝ) * α ^ (r + 1 - 0) * δ ^ (s + 1 - 0) * (β * χ) ^ 0 -
        α * ((r.choose 0 : ℝ) * ((s + 1).choose 0 : ℝ) * α ^ (r - 0) * δ ^ (s + 1 - 0) * (β * χ) ^ 0) -
        δ * (((r + 1).choose 0 : ℝ) * (s.choose 0 : ℝ) * α ^ (r + 1 - 0) * δ ^ (s - 0) * (β * χ) ^ 0) +
        α * δ * ((r.choose 0 : ℝ) * (s.choose 0 : ℝ) * α ^ (r - 0) * δ ^ (s - 0) * (β * χ) ^ 0) = 0 := by
      simp [pow_succ]; ring
    rw [hzero, add_zero]
    rw [show Qbin α δ β χ r s = ∑ h ∈ 𝒜            M,
        (r.choose h : ℝ) * (s.choose h : ℝ) * α ^ (r - h) * δ ^ (s - h) * (β * χ) ^ h from rfl]
    rw [𝒦             ]
    refine 𝒞                rfl fun h _ => ?_
    by_cases hle : h ≤ min r s
    · have hr : h ≤ r := le_trans hle (min_le_left _ _)
      have hs : h ≤ s := le_trans hle (min_le_right _ _)
      have hr1 : r + 1 - (h + 1) = r - h := by omega
      have hs1 : s + 1 - (h + 1) = s - h := by omega
      have hcr : ((r + 1).choose (h + 1) : ℝ) = (r.choose h : ℝ) + (r.choose (h + 1) : ℝ) := by
        exact_mod_cast 𝔰                    r h
      have hcs : ((s + 1).choose (h + 1) : ℝ) = (s.choose h : ℝ) + (s.choose (h + 1) : ℝ) := by
        exact_mod_cast 𝔰                    s h
      have hpr : α * α ^ (r - (h + 1)) = α ^ (r - h) ∨ r.choose (h + 1) = 0 := by
        rcases eq_or_lt_of_le hr with rfl | hlt
        · right; exact 𝒷                        (by omega)
        · left; rw [← pow_succ', show r - (h + 1) + 1 = r - h by omega]
      have hps : δ * δ ^ (s - (h + 1)) = δ ^ (s - h) ∨ s.choose (h + 1) = 0 := by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · right; exact 𝒷                        (by omega)
        · left; rw [← pow_succ', show s - (h + 1) + 1 = s - h by omega]
      rw [hr1, hs1, hcr, hcs, pow_succ]
      rcases hpr with hpr | hzr <;> rcases hps with hps | hzs
      · linear_combination
          -((r.choose (h + 1) : ℝ) * (s.choose h + s.choose (h + 1)) * δ ^ (s - h) * ((β * χ) ^ h * (β * χ))) * hpr
          - ((r.choose h + r.choose (h + 1)) * (s.choose (h + 1) : ℝ) * α ^ (r - h) * ((β * χ) ^ h * (β * χ))) * hps
          + ((r.choose (h + 1) : ℝ) * (s.choose (h + 1) : ℝ) * ((β * χ) ^ h * (β * χ))) *
              (by rw [← hpr, ← hps]; ring : α * δ * (α ^ (r - (h + 1)) * δ ^ (s - (h + 1))) - α ^ (r - h) * δ ^ (s - h) = 0)
      · rw [hzs]; simp only [𝓻            , add_zero, mul_zero, zero_mul, sub_zero]
        linear_combination -((r.choose (h + 1) : ℝ) * (s.choose h : ℝ) * δ ^ (s - h) * ((β * χ) ^ h * (β * χ))) * hpr
      · rw [hzr]; simp only [𝓻            , add_zero, mul_zero, zero_mul, sub_zero]
        linear_combination -((r.choose h : ℝ) * (s.choose (h + 1) : ℝ) * α ^ (r - h) * ((β * χ) ^ h * (β * χ))) * hps
      · rw [hzr, hzs]; simp; ring
    · have hgt : min r s < h := not_le.mp hle
      have hzero1 : (r.choose h : ℝ) * (s.choose h : ℝ) = 0 := by
        rcases lt_or_ge r h with hr | hr
        · simp [𝒷                        hr]
        · simp [𝒷                        (by omega : s < h)]
      have hzero2 : ((r + 1).choose (h + 1) : ℝ) * ((s + 1).choose (h + 1) : ℝ) = 0 := by
        rcases lt_or_ge r h with hr | hr
        · simp [𝒷                        (by omega : r + 1 < h + 1)]
        · simp [𝒷                        (by omega : s + 1 < h + 1)]
      have hzero3 : (r.choose (h + 1) : ℝ) * ((s + 1).choose (h + 1) : ℝ) = 0 := by
        rcases lt_or_ge r h with hr | hr
        · simp [𝒷                        (by omega : r < h + 1)]
        · simp [𝒷                        (by omega : s + 1 < h + 1)]
      have hzero4 : ((r + 1).choose (h + 1) : ℝ) * (s.choose (h + 1) : ℝ) = 0 := by
        rcases lt_or_ge r h with hr | hr
        · simp [𝒷                        (by omega : r + 1 < h + 1)]
        · simp [𝒷                        (by omega : s < h + 1)]
      have hzero5 : (r.choose (h + 1) : ℝ) * (s.choose (h + 1) : ℝ) = 0 := by
        rcases lt_or_ge r h with hr | hr
        · simp [𝒷                        (by omega : r < h + 1)]
        · simp [𝒷                        (by omega : s < h + 1)]
      simp only [hzero1, hzero2, hzero3, hzero4, hzero5, zero_mul, mul_zero, sub_zero, add_zero]
  linarith

private def qClosed (α δ β χ : ℝ) (m j : ℕ) : ℝ :=
  if j < m then Qbin α δ β χ (m - 1 - j) j else 0

private lemma Hpoly_coeff_eq_qClosed (α δ β χ : ℝ) (m j : ℕ) :
    (Hpoly α δ (α * δ - β * χ) m).coeff j = qClosed α δ β χ m j := by
  induction m using 𝓊                       generalizing j with
  | h m ih =>
    match m with
    | 0 => simp [Hpoly, qClosed]
    | 1 =>
      simp only [Hpoly, coeff_one, qClosed]
      cases j with
      | zero => simp [Qbin]
      | succ j => simp
    | m + 2 =>
      simp only [Hpoly, coeff_sub, add_mul, coeff_add, mul_assoc, coeff_C_mul]
      cases j with
      | zero =>
        simp only [coeff_X_mul_zero, mul_zero, add_zero, sub_zero]
        rw [ih (m + 1) (by omega) 0]
        simp only [qClosed, Nat.zero_lt_succ, ↓reduceIte, 𝓍                 , 𝓶           ,
          Qbin_zero_right]
        rw [show m + 2 - 1 = m + 1 by omega, pow_succ']
      | succ j =>
        simp only [coeff_X_mul]
        rw [ih (m + 1) (by omega) (j + 1), ih (m + 1) (by omega) j, ih m (by omega) j]
        unfold qClosed
        by_cases hjm : j < m
        · have h1 : j + 1 < m + 2 := by omega
          have h2 : j + 1 < m + 1 := by omega
          have h3 : j < m + 1 := by omega
          simp only [h1, h2, h3, hjm, ↓reduceIte]
          have hr1 : m + 2 - 1 - (j + 1) = (m - 1 - j) + 1 := by omega
          have hr2 : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
          have hr3 : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hr1, hr2, hr3]
          exact (Qbin_succ_succ α δ β χ (m - 1 - j) j).symm
        · by_cases hje : j = m
          · subst hje
            simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, 𝓍                 ,
              𝓮           , Qbin_zero_left, mul_zero, zero_add, sub_zero]
            rw [show j + 2 - 1 - (j + 1) = 0 by omega, Qbin_zero_left, pow_succ']
          · have h1 : ¬ (j + 1 < m + 2) := by omega
            have h2 : ¬ (j + 1 < m + 1) := by omega
            have h3 : ¬ (j < m + 1) := by omega
            simp [h1, h2, h3, hjm]

/-! ### Stage 2: Antipersistent regime (`1 ≤ b + c < 2`, Appendix A.6) -/

private lemma variance_eq_half_double_sum {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) :
    2 * variance p f = ∑ x, ∑ y, p x * p y * (f y - f x) ^ 2 := by
  unfold variance
  set m := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - m) = 0 := by
    simp_rw [mul_sub, 𝒻                     , ← 𝒶             , hp, one_mul]
    exact sub_self m
  have hexp : ∀ x y, p x * p y * (f y - f x) ^ 2 =
      p x * (p y * (f y - m) ^ 2) + p y * (p x * (f x - m) ^ 2) -
        2 * (p x * (f x - m)) * (p y * (f y - m)) := fun x y => by ring
  simp_rw [hexp, 𝒻                     , 𝒩                     ]
  have h1 : (∑ x, ∑ y, p x * (p y * (f y - m) ^ 2)) = ∑ y, p y * (f y - m) ^ 2 := by
    simp_rw [← 𝒦             , ← 𝒶             , hp, one_mul]
  have h2 : (∑ x, ∑ y, p y * (p x * (f x - m) ^ 2)) = ∑ x, p x * (f x - m) ^ 2 := by
    rw [𝒴              ]
    simp_rw [← 𝒦             , ← 𝒶             , hp, one_mul]
  have h3 : (∑ x, ∑ y, 2 * (p x * (f x - m)) * (p y * (f y - m))) = 0 := by
    simp_rw [← 𝒦             , hzero, mul_zero, 𝕚                    ]
  rw [h1, h2, h3]
  ring

private lemma sum_Ico_sub_succ (φ : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ 𝒬          a b, (φ (j + 1) - φ j) = φ b - φ a := by
  obtain ⟨k, rfl⟩ := 𝓙                       h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      𝓱                       (by omega : a ≤ a + k), ih (by omega)]
    ring

private def steinA (n : ℕ) (ν : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  let kbar := ∑ k : Fin (n + 1), (k : ℝ) * ν k
  ∑ r : Fin (n + 1), if (r : ℕ) ≤ j then (kbar - (r : ℝ)) * ν r else 0

private lemma variance_le_stein {n : ℕ} {ν : Fin (n + 1) → ℝ}
    (hνnn : ∀ k, 0 ≤ ν k) (hνsum : ∑ k, ν k = 1) (φ : ℕ → ℝ) :
    variance ν (fun k => φ k) ≤
      ∑ j ∈ 𝒜            n, steinA n ν j * (φ (j + 1) - φ j) ^ 2 := by
  have hvar : variance ν (fun k => φ k) =
      ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if (x : ℕ) < (y : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0 := by
    have h2 := variance_eq_half_double_sum (f := fun k : Fin (n + 1) => φ k) hνsum
    have hsplit : ∀ x y : Fin (n + 1),
        ν x * ν y * (φ y - φ x) ^ 2 =
        (if (x : ℕ) < (y : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0) +
        (if (y : ℕ) < (x : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0) := by
      intro x y
      rcases lt_trichotomy (x : ℕ) (y : ℕ) with h | h | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      · rw [if_neg (by omega), if_neg (by omega), h, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
      · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    rw [𝒞                rfl fun x _ => 𝒞                rfl fun y _ => hsplit x y] at h2
    simp_rw [𝒩                     ] at h2
    have hsym : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          if (y : ℕ) < (x : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0) =
        (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          if (x : ℕ) < (y : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0) := by
      rw [𝒴              ]
      refine 𝒞                rfl fun x _ => 𝒞                rfl fun y _ => ?_
      by_cases hxy : (x : ℕ) < (y : ℕ)
      · rw [if_pos hxy, if_pos hxy]; ring
      · rw [if_neg hxy, if_neg hxy]
    rw [hsym] at h2
    linarith
  rw [hvar]
  have hcs : ∀ x y : Fin (n + 1),
      (if (x : ℕ) < (y : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0) ≤
      ∑ j ∈ 𝒜            n,
        if (x : ℕ) ≤ j ∧ j < (y : ℕ) then
          ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2
        else 0 := by
    intro x y
    by_cases hxy : (x : ℕ) < (y : ℕ)
    · rw [if_pos hxy]
      have htel : φ y - φ x = ∑ j ∈ 𝒬          (x : ℕ) (y : ℕ), (φ (j + 1) - φ j) :=
        (sum_Ico_sub_succ φ hxy.le).symm
      have hsq : (φ y - φ x) ^ 2 ≤
          ((y : ℝ) - (x : ℝ)) * ∑ j ∈ 𝒬          (x : ℕ) (y : ℕ), (φ (j + 1) - φ j) ^ 2 := by
        rw [htel]
        have h := sq_sum_le_card_mul_sum_sq (s := 𝒬          (x : ℕ) (y : ℕ))
          (f := fun j => φ (j + 1) - φ j)
        rw [𝔍           , 𝔊            hxy.le] at h
        exact h
      have hmul : ν x * ν y * (φ y - φ x) ^ 2 ≤
          ∑ j ∈ 𝒬          (x : ℕ) (y : ℕ),
            ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2 := by
        calc ν x * ν y * (φ y - φ x) ^ 2
            ≤ ν x * ν y * (((y : ℝ) - (x : ℝ)) *
                ∑ j ∈ 𝒬          (x : ℕ) (y : ℕ), (φ (j + 1) - φ j) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg (hνnn x) (hνnn y))
          _ = ∑ j ∈ 𝒬          (x : ℕ) (y : ℕ),
                ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2 := by
              rw [← mul_assoc, 𝒦             ]
      refine hmul.trans_eq ?_
      rw [← 𝓴                ]
      refine 𝒞                ?_ fun _ _ => rfl
      ext j
      simp only [𝒰             , 𝒾                , 𝒥               ]
      have hy : (y : ℕ) ≤ n := Nat.lt_succ_iff.mp y.2
      omega
    · rw [if_neg hxy]
      refine 𝓃                 fun j _ => ?_
      split_ifs with h
      · exfalso; omega
      · exact le_rfl
  calc (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          if (x : ℕ) < (y : ℕ) then ν x * ν y * (φ y - φ x) ^ 2 else 0)
      ≤ ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ j ∈ 𝒜            n,
          if (x : ℕ) ≤ j ∧ j < (y : ℕ) then
            ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2
          else 0 :=
        𝒿                 fun x _ => 𝒿                 fun y _ => hcs x y
    _ = ∑ j ∈ 𝒜            n,
          (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
            if (x : ℕ) ≤ j ∧ j < (y : ℕ) then ν x * ν y * ((y : ℝ) - (x : ℝ)) else 0) *
          (φ (j + 1) - φ j) ^ 2 := by
        calc (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ j ∈ 𝒜            n,
                if (x : ℕ) ≤ j ∧ j < (y : ℕ) then
                  ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2
                else 0)
            = ∑ x : Fin (n + 1), ∑ j ∈ 𝒜            n, ∑ y : Fin (n + 1),
                if (x : ℕ) ≤ j ∧ j < (y : ℕ) then
                  ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2
                else 0 :=
              𝒞                rfl fun x _ => 𝒴              
          _ = ∑ j ∈ 𝒜            n, ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
                if (x : ℕ) ≤ j ∧ j < (y : ℕ) then
                  ν x * ν y * ((y : ℝ) - (x : ℝ)) * (φ (j + 1) - φ j) ^ 2
                else 0 :=
              𝒴              
          _ = _ := by
              refine 𝒞                rfl fun j _ => ?_
              simp_rw [𝒶             ]
              refine 𝒞                rfl fun x _ => 𝒞                rfl fun y _ => ?_
              split_ifs <;> ring
    _ = ∑ j ∈ 𝒜            n, steinA n ν j * (φ (j + 1) - φ j) ^ 2 := by
        refine 𝒞                rfl fun j _ => ?_
        congr 1
        set kbar := ∑ k : Fin (n + 1), (k : ℝ) * ν k
        set F := ∑ x : Fin (n + 1), if (x : ℕ) ≤ j then ν x else 0
        set L := ∑ x : Fin (n + 1), if (x : ℕ) ≤ j then (x : ℝ) * ν x else 0
        have h1mF : (∑ y : Fin (n + 1), if j < (y : ℕ) then ν y else 0) = 1 - F := by
          have hadd : (∑ y : Fin (n + 1), if (y : ℕ) ≤ j then ν y else 0) +
              (∑ y : Fin (n + 1), if j < (y : ℕ) then ν y else 0) = ∑ y : Fin (n + 1), ν y := by
            rw [← 𝒩                     ]
            refine 𝒞                rfl fun y _ => ?_
            rcases le_or_gt (y : ℕ) j with h | h
            · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
            · rw [if_neg (not_le.mpr h), if_pos h, zero_add]
          linarith [hνsum]
        have hkmL : (∑ y : Fin (n + 1), if j < (y : ℕ) then (y : ℝ) * ν y else 0) = kbar - L := by
          have hadd : (∑ y : Fin (n + 1), if (y : ℕ) ≤ j then (y : ℝ) * ν y else 0) +
              (∑ y : Fin (n + 1), if j < (y : ℕ) then (y : ℝ) * ν y else 0) =
              ∑ y : Fin (n + 1), (y : ℝ) * ν y := by
            rw [← 𝒩                     ]
            refine 𝒞                rfl fun y _ => ?_
            rcases le_or_gt (y : ℕ) j with h | h
            · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
            · rw [if_neg (not_le.mpr h), if_pos h, zero_add]
          linarith
        have hterm : ∀ x y : Fin (n + 1),
            (if (x : ℕ) ≤ j ∧ j < (y : ℕ) then ν x * ν y * ((y : ℝ) - (x : ℝ)) else 0) =
            (if (x : ℕ) ≤ j then ν x else 0) * (if j < (y : ℕ) then (y : ℝ) * ν y else 0) -
            (if (x : ℕ) ≤ j then (x : ℝ) * ν x else 0) * (if j < (y : ℕ) then ν y else 0) := by
          intro x y
          by_cases hx : (x : ℕ) ≤ j <;> by_cases hy : j < (y : ℕ)
          · simp [hx, hy]; ring
          · simp [hx, hy]
          · simp [hx, hy]
          · simp [hx, hy]
        rw [𝒞                rfl fun x _ => 𝒞                rfl fun y _ => hterm x y]
        simp_rw [𝒻                     , ← 𝒦             , ← 𝒶             , h1mF, hkmL]
        have hA : steinA n ν j = F * kbar - L := by
          unfold steinA
          dsimp only
          change (∑ r : Fin (n + 1), if (r : ℕ) ≤ j then (kbar - (r : ℝ)) * ν r else 0) = F * kbar - L
          have hsub : ∀ r : Fin (n + 1),
              (if (r : ℕ) ≤ j then (kbar - (r : ℝ)) * ν r else 0) =
              (if (r : ℕ) ≤ j then ν r else 0) * kbar - (if (r : ℕ) ≤ j then (r : ℝ) * ν r else 0) := by
            intro r; by_cases hr : (r : ℕ) ≤ j
            · simp [hr]; ring
            · simp [hr]
          simp_rw [hsub, 𝒻                     , ← 𝒶             ]
          rfl
        rw [hA]; ring

private lemma marg_eq_pi {b c : ℝ} (hγ : b + c ≠ 0) :
    ∀ (m : ℕ) (i : Fin (m + 1)) (a : Fin 2),
      (∑ w : BinPath m, if w i = a then pathWeight (mkKernel b c) (mkPi b c) w else 0) =
        mkPi b c a := by
  have hProw : ∀ i : Fin 2, ∑ j : Fin 2, mkKernel b c i j = 1 := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_two, mkKernel]
  have hstat : ∀ a : Fin 2, ∑ d : Fin 2, mkPi b c d * mkKernel b c d a = mkPi b c a := by
    intro a; fin_cases a <;> simp [Fin.sum_univ_two, mkKernel, mkPi] <;> field_simp [hγ] <;> ring
  intro m
  induction m with
  | zero =>
    intro i a
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    let eq0 : Fin 2 ≃ BinPath 0 := (Equiv.funUnique (Fin 1) (Fin 2)).symm
    rw [← eq0.sum_comp]
    simp only [eq0, Equiv.funUnique_symm_apply, pathWeight, 𝓹                   , 𝔀                , mul_one]
    rw [𝒪                    a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro h; exact absurd (𝒯               a) h
  | succ m ih =>
    intro i a
    rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    refine Fin.lastCases ?_ ?_ i
    · simp only [pathSnocEquiv, Equiv.coe_fn_mk, snocPath_last, pathWeight_snoc]
      have hinner : ∀ w : BinPath m,
          (∑ e : Fin 2, if e = a then pathWeight (mkKernel b c) (mkPi b c) w *
            mkKernel b c (w (Fin.last m)) e else 0) =
          pathWeight (mkKernel b c) (mkPi b c) w * mkKernel b c (w (Fin.last m)) a := by
        intro w
        rw [𝒪                    a]
        · simp
        · intro e _ hea; simp [hea]
        · intro h; exact absurd (𝒯               a) h
      simp_rw [hinner]
      have hsplit : ∀ w : BinPath m,
          pathWeight (mkKernel b c) (mkPi b c) w * mkKernel b c (w (Fin.last m)) a =
          ∑ d : Fin 2, (if w (Fin.last m) = d then pathWeight (mkKernel b c) (mkPi b c) w else 0) *
            mkKernel b c d a := by
        intro w
        rw [𝒪                    (w (Fin.last m))]
        · simp
        · intro d _ hd; simp [hd.symm]
        · intro h; exact absurd (𝒯               _) h
      simp_rw [hsplit]
      rw [𝒴              ]
      simp_rw [← 𝒶             , ih (Fin.last m)]
      exact hstat a
    · intro j
      simp only [pathSnocEquiv, Equiv.coe_fn_mk, snocPath_castSucc, pathWeight_snoc]
      have hinner : ∀ w : BinPath m,
          (∑ e : Fin 2, if w j = a then pathWeight (mkKernel b c) (mkPi b c) w *
            mkKernel b c (w (Fin.last m)) e else 0) =
          if w j = a then pathWeight (mkKernel b c) (mkPi b c) w else 0 := by
        intro w
        split_ifs with h
        · rw [← 𝒦             , hProw, mul_one]
        · simp
      simp_rw [hinner]
      exact ih j a

private lemma mean_nu_eq {b c : ℝ} (hγ : b + c ≠ 0) (n : ℕ) :
    ∑ k : Fin (n + 1), (k : ℝ) * nu n (mkKernel b c) (mkPi b c) k = (n : ℝ) * mkPi b c 1 := by
  simp_rw [nu, 𝒦             ]
  rw [𝒴              ]
  have hinner : ∀ w : BinPath n,
      (∑ k : Fin (n + 1), (k : ℝ) *
        if count1 (fun i : Fin n => w i.castSucc) = (k : ℕ)
          then pathWeight (mkKernel b c) (mkPi b c) w else 0) =
      (count1 (fun i : Fin n => w i.castSucc) : ℝ) * pathWeight (mkKernel b c) (mkPi b c) w := by
    intro w
    have hlt : count1 (fun i : Fin n => w i.castSucc) < n + 1 := 𝓣                 (count1_le _)
    rw [𝒪                    ⟨count1 (fun i : Fin n => w i.castSucc), hlt⟩]
    · simp
    · intro k _ hk
      have hne : count1 (fun i : Fin n => w i.castSucc) ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (𝒯               _) h
  simp_rw [hinner, count1_eq_sum, Nat.cast_sum, 𝒶             ]
  rw [𝒴              ]
  have hcoord : ∀ i : Fin n,
      (∑ w : BinPath n, ((if w i.castSucc = 1 then 1 else 0 : ℕ) : ℝ) *
        pathWeight (mkKernel b c) (mkPi b c) w) = mkPi b c 1 := by
    intro i
    have hrewrite : ∀ w : BinPath n,
        ((if w i.castSucc = 1 then 1 else 0 : ℕ) : ℝ) * pathWeight (mkKernel b c) (mkPi b c) w =
        if w i.castSucc = 1 then pathWeight (mkKernel b c) (mkPi b c) w else 0 := by
      intro w; split_ifs <;> simp
    simp_rw [hrewrite]
    exact marg_eq_pi hγ n i.castSucc 1
  calc (∑ i : Fin n, ∑ w : BinPath n, ((if w i.castSucc = 1 then 1 else 0 : ℕ) : ℝ) *
          pathWeight (mkKernel b c) (mkPi b c) w)
      = ∑ _i : Fin n, mkPi b c 1 := 𝒞                rfl fun i _ => hcoord i
    _ = (n : ℝ) * mkPi b c 1 := by simp

private def pStart (m : ℕ) (P : StateKernel 2) (π : Fin 2 → ℝ) (a : Fin 2) (k : ℕ) : ℝ :=
  ∑ x : BinPath m, if count1 x = k ∧ x 0 = a then pathWeight P π x else 0

private lemma nu_succ_eq_path {b c : ℝ} (m k : ℕ) :
    nu (m + 1) (mkKernel b c) (mkPi b c) k =
      ∑ x : BinPath m, if count1 x = k then pathWeight (mkKernel b c) (mkPi b c) x else 0 := by
  have hProw : ∀ i : Fin 2, ∑ j : Fin 2, mkKernel b c i j = 1 := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_two, mkKernel]
  unfold nu
  rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
  refine 𝒞                rfl fun x _ => ?_
  have hcast : ∀ e : Fin 2, (fun i : Fin (m + 1) => snocPath x e i.castSucc) = x :=
    fun e => funext fun i => snocPath_castSucc x e i
  simp only [pathSnocEquiv, Equiv.coe_fn_mk, hcast, pathWeight_snoc]
  split_ifs with hk
  · rw [← 𝒦             , hProw, mul_one]
  · simp

private lemma condC_sub_prev {b c : ℝ} (hγ : b + c ≠ 0) (m j : ℕ) :
    condC (m + 1) (mkKernel b c) (mkPi b c) j -
      (if j = 0 then 0 else condC (m + 1) (mkKernel b c) (mkPi b c) (j - 1)) =
    (b + c) * (mkPi b c 1 * nu (m + 1) (mkKernel b c) (mkPi b c) j -
      pStart m (mkKernel b c) (mkPi b c) 1 j) := by
  let P := mkKernel b c
  let π := mkPi b c
  have hdb : ∀ i j, π i * P i j = π j * P j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [P, π, mkKernel, mkPi] <;> ring
  have hCj : condC (m + 1) P π j =
      b * pStart m P π 0 j +
      (1 - (b + c)) * ∑ x : BinPath m,
        if count1 x = j ∧ x 0 = 0 ∧ x (Fin.last m) = 1 then pathWeight P π x else 0 := by
    unfold condC
    rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    have hcast : ∀ (x : BinPath m) (e : Fin 2), (fun i : Fin (m + 1) => snocPath x e i.castSucc) = x :=
      fun x e => funext fun i => snocPath_castSucc x e i
    have hinner : ∀ x : BinPath m,
        (∑ e : Fin 2, if count1 x = j ∧ x 0 = 0 ∧ e = 1
          then pathWeight P π x * P (x (Fin.last m)) e else 0) =
        b * (if count1 x = j ∧ x 0 = 0 then pathWeight P π x else 0) +
        (1 - (b + c)) * (if count1 x = j ∧ x 0 = 0 ∧ x (Fin.last m) = 1 then pathWeight P π x else 0) := by
      intro x
      rw [𝒪                    (1 : Fin 2)]
      · have hP1 : P (x (Fin.last m)) 1 = b + (1 - (b + c)) * (if x (Fin.last m) = 1 then 1 else 0) := by
          generalize x (Fin.last m) = d; fin_cases d
          · simp [P, mkKernel]
          · simp [P, mkKernel]; ring
        rw [hP1]
        by_cases h1 : count1 x = j ∧ x 0 = 0 <;> by_cases h2 : x (Fin.last m) = 1 <;>
          (simp [h1, h2]; try ring)
      · intro e _ he; simp [he]
      · intro h; exact absurd (𝒯               _) h
    simp only [pathSnocEquiv, Equiv.coe_fn_mk, hcast, snocPath_zero, snocPath_last, pathWeight_snoc]
    simp_rw [hinner, 𝒩                     , ← 𝒦             ]
    rfl
  have hCprev : (if j = 0 then 0 else condC (m + 1) P π (j - 1)) =
      c * pStart m P π 1 j +
      (1 - (b + c)) * ∑ x : BinPath m,
        if count1 x = j ∧ x 0 = 1 ∧ x (Fin.last m) = 0 then pathWeight P π x else 0 := by
    have hrev_form : (if j = 0 then 0 else condC (m + 1) P π (j - 1)) =
        ∑ w : BinPath (m + 1),
          if count1 (fun i : Fin (m + 1) => w i.castSucc) = j ∧ w 0 = 1 ∧ w (Fin.last (m + 1)) = 0
          then pathWeight P π w else 0 := by
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl]
        symm
        refine 𝓌                  fun w _ => ?_
        rw [if_neg]
        rintro ⟨hcnt, hw0, _⟩
        have hpos : 0 < count1 (fun i : Fin (m + 1) => w i.castSucc) := by
          rw [count1_eq_sum]
          refine 𝕃               (fun _ _ => Nat.zero_le _) ⟨0, 𝒯               _, ?_⟩
          simp [hw0]
        omega
      · rw [if_neg hj]
        unfold condC
        rw [← (pathRevEquiv (m + 1)).sum_comp]
        refine 𝒞                rfl fun w _ => ?_
        have h0r : pathRevEquiv (m + 1) w 0 = w (Fin.last (m + 1)) := by simp [pathRevEquiv, Fin.rev_zero]
        have hlr : pathRevEquiv (m + 1) w (Fin.last (m + 1)) = w 0 := by simp [pathRevEquiv, Fin.rev_last]
        have hN0r : count1 (fun i : Fin (m + 1) => pathRevEquiv (m + 1) w i.castSucc) =
            count1 (fun i : Fin (m + 1) => w i.succ) := by
          simp only [count1_eq_sum, pathRevEquiv, Equiv.coe_fn_mk]
          rw [← Equiv.sum_comp Fin.revPerm]
          refine 𝒞                rfl fun i _ => ?_
          simp [Fin.rev_castSucc]
        rw [h0r, hlr, hN0r, pathWeight_rev hdb w]
        have hrel := count1_succ_add_zero w
        have hiff : (count1 (fun i : Fin (m + 1) => w i.succ) = j - 1 ∧
              w (Fin.last (m + 1)) = 0 ∧ w 0 = 1) ↔
            (count1 (fun i : Fin (m + 1) => w i.castSucc) = j ∧
              w 0 = 1 ∧ w (Fin.last (m + 1)) = 0) := by
          constructor
          · rintro ⟨hc, hl, h0⟩
            rw [hl, h0] at hrel; simp at hrel
            exact ⟨by omega, h0, hl⟩
          · rintro ⟨hc, h0, hl⟩
            rw [hl, h0] at hrel; simp at hrel
            exact ⟨by omega, hl, h0⟩
        simp [hiff]
    rw [hrev_form, ← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    have hcast : ∀ (x : BinPath m) (e : Fin 2), (fun i : Fin (m + 1) => snocPath x e i.castSucc) = x :=
      fun x e => funext fun i => snocPath_castSucc x e i
    have hinner : ∀ x : BinPath m,
        (∑ e : Fin 2, if count1 x = j ∧ x 0 = 1 ∧ e = 0
          then pathWeight P π x * P (x (Fin.last m)) e else 0) =
        c * (if count1 x = j ∧ x 0 = 1 then pathWeight P π x else 0) +
        (1 - (b + c)) * (if count1 x = j ∧ x 0 = 1 ∧ x (Fin.last m) = 0 then pathWeight P π x else 0) := by
      intro x
      rw [𝒪                    (0 : Fin 2)]
      · have hP0 : P (x (Fin.last m)) 0 = c + (1 - (b + c)) * (if x (Fin.last m) = 0 then 1 else 0) := by
          generalize x (Fin.last m) = d; fin_cases d
          · simp [P, mkKernel]; ring
          · simp [P, mkKernel]
        rw [hP0]
        by_cases h1 : count1 x = j ∧ x 0 = 1 <;> by_cases h2 : x (Fin.last m) = 0 <;>
          (simp [h1, h2]; try ring)
      · intro e _ he; simp [he]
      · intro h; exact absurd (𝒯               _) h
    simp only [pathSnocEquiv, Equiv.coe_fn_mk, hcast, snocPath_zero, snocPath_last, pathWeight_snoc]
    simp_rw [hinner, 𝒩                     , ← 𝒦             ]
    rfl
  have hends_eq :
      (∑ x : BinPath m, if count1 x = j ∧ x 0 = 0 ∧ x (Fin.last m) = 1 then pathWeight P π x else 0) =
      (∑ x : BinPath m, if count1 x = j ∧ x 0 = 1 ∧ x (Fin.last m) = 0 then pathWeight P π x else 0) := by
    rw [← (pathRevEquiv m).sum_comp]
    refine 𝒞                rfl fun x _ => ?_
    have h0r : pathRevEquiv m x 0 = x (Fin.last m) := by simp [pathRevEquiv, Fin.rev_zero]
    have hlr : pathRevEquiv m x (Fin.last m) = x 0 := by simp [pathRevEquiv, Fin.rev_last]
    have hcr : count1 (pathRevEquiv m x) = count1 x := by
      simp only [count1_eq_sum, pathRevEquiv, Equiv.coe_fn_mk]
      exact Equiv.sum_comp Fin.revPerm (fun i => if x i = 1 then 1 else 0)
    rw [h0r, hlr, hcr, pathWeight_rev hdb x]
    have : (count1 x = j ∧ x (Fin.last m) = 0 ∧ x 0 = 1) ↔ (count1 x = j ∧ x 0 = 1 ∧ x (Fin.last m) = 0) := by
      tauto
    simp [this]
  have hsplit_nu : nu (m + 1) P π j = pStart m P π 0 j + pStart m P π 1 j := by
    rw [nu_succ_eq_path]
    unfold pStart
    rw [← 𝒩                     ]
    refine 𝒞                rfl fun x _ => ?_
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases fin2_cases (x 0) with hx0 | hx0 <;> by_cases hk : count1 x = j <;> simp [hk, hx0, h10, P, π]
  rw [hCj, hCprev, hends_eq, hsplit_nu]
  simp only [π, mkPi, 𝒸                  , 𝒲                   ]
  field_simp [hγ]
  ring

private lemma condC_sub_stein {b c : ℝ} (hγ : b + c ≠ 0) (m j : ℕ) (hj : j ≤ m) :
    ((m + 1 : ℕ) : ℝ) * (condC (m + 1) (mkKernel b c) (mkPi b c) j -
        ((b + c) / ((m + 1 : ℕ) : ℝ)) *
          steinA (m + 1) (fun k => nu (m + 1) (mkKernel b c) (mkPi b c) k) j) =
      ∑ k ∈ 𝒜            (j + 1),
        ((k : ℝ) * ((b + c) * nu (m + 1) (mkKernel b c) (mkPi b c) k) -
          ((m + 1 : ℕ) : ℝ) * ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k)) := by
  let P := mkKernel b c
  let π := mkPi b c
  have htel : condC (m + 1) P π j =
      ∑ k ∈ 𝒜            (j + 1),
        (b + c) * (π 1 * nu (m + 1) P π k - pStart m P π 1 k) := by
    induction j with
    | zero =>
      have h0 := condC_sub_prev hγ m 0
      simp only [↓reduceIte, sub_zero] at h0
      simpa using h0
    | succ j ih =>
      rw [𝓁                    , ← ih (by omega)]
      have hs := condC_sub_prev hγ m (j + 1)
      simp only [𝓺               , ↓reduceIte, 𝓍                 ] at hs
      linarith
  have hA : steinA (m + 1) (fun k => nu (m + 1) P π k) j =
      ∑ k ∈ 𝒜            (j + 1), (((m + 1 : ℕ) : ℝ) * π 1 - (k : ℝ)) * nu (m + 1) P π k := by
    unfold steinA
    rw [mean_nu_eq hγ (m + 1)]
    have hsum_fin : ∀ f : ℕ → ℝ,
        (∑ r : Fin (m + 2), if (r : ℕ) ≤ j then f r else 0) =
        ∑ k ∈ 𝒜            (j + 1), f k := by
      intro f
      rw [← 𝓴                ]
      refine 𝓘              (fun (r : Fin (m + 2)) _ => (r : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr; simp only [𝒾                , 𝒯              , true_and] at hr
        exact 𝒥.mpr                (by omega)
      · intro r1 _ r2 _ h; exact Fin.ext h
      · intro k hk
        rw [𝒥               ] at hk
        exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
      · intro _ _; rfl
    exact hsum_fin (fun k => (((m + 1 : ℕ) : ℝ) * π 1 - (k : ℝ)) * nu (m + 1) P π k)
  have hmne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [htel, hA]
  have h1 : ((m + 1 : ℕ) : ℝ) * (((b + c) / ((m + 1 : ℕ) : ℝ)) *
      ∑ k ∈ 𝒜            (j + 1), (((m + 1 : ℕ) : ℝ) * π 1 - (k : ℝ)) * nu (m + 1) P π k) =
      (b + c) * ∑ k ∈ 𝒜            (j + 1), (((m + 1 : ℕ) : ℝ) * π 1 - (k : ℝ)) * nu (m + 1) P π k := by
    rw [← mul_assoc, mul_div_cancel₀ _ hmne]
  rw [mul_sub, h1, 𝒦             , 𝒦             , ← 𝒻                     ]
  refine 𝒞                rfl fun k _ => by ring

/-! ### Antipersistent polynomial convolution & nonnegativity -/

private lemma coeff_X_mul_deriv (p : Polynomial ℝ) (k : ℕ) :
    (X * derivative p).coeff k = (k : ℝ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private noncomputable def dPoly (u v s : ℝ) (k : ℕ) : Polynomial ℝ :=
  Hpoly u v (-s) (k + 1)

private lemma dPoly_zero (u v s : ℝ) : dPoly u v s 0 = 1 := rfl

private lemma dPoly_one (u v s : ℝ) : dPoly u v s 1 = C u + C v * X := by
  simp [dPoly, Hpoly]

private lemma dPoly_succ_succ (u v s : ℝ) (k : ℕ) :
    dPoly u v s (k + 2) = (C u + C v * X) * dPoly u v s (k + 1) + C s * X * dPoly u v s k := by
  simp only [dPoly, Hpoly, map_neg, neg_mul, sub_neg_eq_add]

private lemma coeff_nonneg_of_mul {p q : Polynomial ℝ}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) :
    0 ≤ (p * q).coeff k := by
  rw [coeff_mul]
  exact 𝓃                 fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma dPoly_coeff_nonneg {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    ∀ k j, 0 ≤ (dPoly u v s k).coeff j := by
  have hT : ∀ j, 0 ≤ (C u + C v * X).coeff j := by
    intro j; cases j with
    | zero => simp [hu]
    | succ j => cases j with | zero => simp [hv] | succ j => simp
  have hQ : ∀ j, 0 ≤ (C s * X).coeff j := by
    intro j; cases j with
    | zero => simp
    | succ j => cases j with | zero => simp [hs] | succ j => simp
  intro k
  induction k using 𝓊                       with
  | h k ih =>
    match k with
    | 0 => intro j; rw [dPoly_zero, coeff_one]; split_ifs <;> norm_num
    | 1 => intro j; rw [dPoly_one]; exact hT j
    | k + 2 =>
      intro j
      rw [dPoly_succ_succ, coeff_add]
      exact add_nonneg
        (coeff_nonneg_of_mul hT (ih (k + 1) (by omega)) j)
        (coeff_nonneg_of_mul hQ (ih k (by omega)) j)

private noncomputable def convD (u v s : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => ∑ i ∈ 𝒜            (n + 1), dPoly u v s i * dPoly u v s (n - i)

private lemma convD_coeff_nonneg {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (n j : ℕ) : 0 ≤ (convD u v s n).coeff j := by
  cases n with
  | zero => simp [convD]
  | succ n =>
    simp only [convD, finsetSum_coeff]
    exact 𝓃                 fun i _ =>
      coeff_nonneg_of_mul (dPoly_coeff_nonneg hu hv hs i) (dPoly_coeff_nonneg hu hv hs (n - i)) j

private lemma convD_rec (u v s : ℝ) (k : ℕ) :
    convD u v s (k + 2) =
      dPoly u v s (k + 1) + (C u + C v * X) * convD u v s (k + 1) + C s * X * convD u v s k := by
  cases k with
  | zero =>
    simp [convD, 𝓁                    , dPoly_zero, dPoly_one]
  | succ k =>
    simp only [convD]
    conv_lhs => rw [𝓎                     , 𝓎                     ]
    simp only [𝓶           , dPoly_zero, one_mul]
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hsub1]
    have hshift : ∀ i ∈ 𝒜            (k + 1),
        dPoly u v s (i + 1 + 1) * dPoly u v s (k + 1 + 1 - (i + 1 + 1)) =
        (C u + C v * X) * (dPoly u v s (i + 1) * dPoly u v s (k + 1 - (i + 1))) +
        (C s * X) * (dPoly u v s i * dPoly u v s (k - i)) := by
      intro i _
      have hi2 : i + 1 + 1 = i + 2 := by omega
      rw [hi2, dPoly_succ_succ]
      have h1 : k + 1 + 1 - (i + 2) = k - i := by omega
      have h2 : k + 1 - (i + 1) = k - i := by omega
      rw [h1, h2]
      ring
    rw [𝒞                rfl hshift, 𝒩                     , ← 𝒦             , ← 𝒦             ]
    have hmid : (C u + C v * X) * ∑ i ∈ 𝒜            (k + 2), dPoly u v s i * dPoly u v s (k + 1 - i) =
        (C u + C v * X) * dPoly u v s (k + 1) +
        (C u + C v * X) * ∑ i ∈ 𝒜            (k + 1), dPoly u v s (i + 1) * dPoly u v s (k + 1 - (i + 1)) := by
      conv_lhs => rw [𝓎                     ]
      simp only [𝓶           , dPoly_zero, one_mul]
      ring
    rw [show (0 : ℕ) + 1 = 1 from rfl, dPoly_one]
    linear_combination -hmid

private lemma derivative_dPoly (u v s : ℝ) : ∀ k : ℕ,
    derivative (dPoly u v s k) = C v * convD u v s k + C s * convD u v s (k - 1) := by
  intro k
  induction k using 𝓊                       with
  | h k ih =>
    match k with
    | 0 => simp [dPoly_zero, convD]
    | 1 => simp [dPoly_one, convD, dPoly_zero]
    | 2 =>
      rw [dPoly_succ_succ, dPoly_one, dPoly_zero]
      simp [convD, 𝓁                    , dPoly_zero, dPoly_one, derivative_add, derivative_mul]
      ring
    | k + 3 =>
      rw [dPoly_succ_succ, derivative_add, derivative_mul, derivative_mul]
      have hT' : derivative (C u + C v * X) = C v := by simp
      have hQ' : derivative (C s * X) = C s := by simp
      rw [hT', hQ', ih (k + 2) (by omega), ih (k + 1) (by omega)]
      rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
      have hrec1 := convD_rec u v s (k + 1)
      have hrec0 := convD_rec u v s k
      linear_combination C v * hrec1.symm + C s * hrec0.symm

private lemma mul_dPoly_eq_convD (u v s : ℝ) : ∀ k : ℕ,
    ((k + 1 : ℕ) : Polynomial ℝ) * dPoly u v s (k + 1) =
      (C u + C v * X) * convD u v s (k + 1) + 2 * (C s * X) * convD u v s k := by
  intro k
  induction k using 𝓊                       with
  | h k ih =>
    match k with
    | 0 =>
      simp [dPoly_one, convD, dPoly_zero]
    | 1 =>
      rw [dPoly_succ_succ, dPoly_one, dPoly_zero]
      simp [convD, 𝓁                    , dPoly_zero, dPoly_one]
      ring
    | k + 2 =>
      rw [dPoly_succ_succ]
      have hcast : ((k + 3 : ℕ) : Polynomial ℝ) = ((k + 2 : ℕ) : Polynomial ℝ) + 1 := by
        push_cast; ring
      have hcast2 : ((k + 3 : ℕ) : Polynomial ℝ) = ((k + 1 : ℕ) : Polynomial ℝ) + 2 := by
        push_cast; ring
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hrec1 := convD_rec u v s (k + 1)
      have hrec0 := convD_rec u v s k
      linear_combination
        (C u + C v * X) * dPoly u v s (k + 2) * hcast
        + (C s * X) * dPoly u v s (k + 1) * hcast2
        + (C u + C v * X) * ih1
        + (C s * X) * ih0
        - (C u + C v * X) * hrec1
        - 2 * (C s * X) * hrec0

private lemma rPoly_gen_eq {b c : ℝ} (hγ : b + c ≠ 0) (m : ℕ) :
    (∑ k ∈ 𝒜            (m + 2), C ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k) * X ^ k) =
      C b * X * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
        C (b * (b + c - 1)) * X * Hpoly (1 - b) (1 - c) (1 - b - c) m := by
  let L : ℕ → Polynomial ℝ := fun m =>
    C b * X * ((PD b c ^ m) 1 0 + (PD b c ^ m) 1 1)
  have hLHS : ∀ m : ℕ,
      (∑ k ∈ 𝒜            (m + 2), C ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k) * X ^ k) = L m := by
    intro m
    simp only [L, PD_pow_eq_path_sum, 𝒦             , ← 𝒩                     ]
    simp_rw [pStart, 𝒦             , map_sum, 𝒶             ]
    rw [𝒴              ]
    refine 𝒞                rfl fun w _ => ?_
    by_cases hw0 : w 0 = 1
    · have hcnt : count1 w = 1 + count1 (fun i : Fin m => w i.succ) := by
        simp only [count1_eq_sum]
        rw [Fin.sum_univ_succ, hw0]; simp
      have hlt : count1 w < m + 2 := 𝓣                 (count1_le w)
      rw [𝒪                    (count1 w)]
      · rw [if_pos ⟨rfl, hw0⟩]
        have hlast : (if w 0 = 1 ∧ w (Fin.last m) = 0 then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ) else 0) +
            (if w 0 = 1 ∧ w (Fin.last m) = 1 then
              C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
                X ^ count1 (fun i : Fin m => w i.succ) else 0) =
            C (∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) *
              X ^ count1 (fun i : Fin m => w i.succ) := by
          generalize w (Fin.last m) = e; fin_cases e <;> simp [hw0]
        rw [hlast]
        unfold pathWeight
        rw [hw0, hcnt, pow_add, pow_one]
        have hπ1 : (b + c) * mkPi b c 1 = b := by
          simp only [mkPi, 𝒸                  , 𝒲                   ]; field_simp [hγ]
        have hmul_b : (b + c) * (mkPi b c 1 * ∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ)) =
            b * ∏ i : Fin m, mkKernel b c (w i.castSucc) (w i.succ) := by
          rw [← mul_assoc, hπ1]
        rw [hmul_b, map_mul]
        ring
      · intro k _ hk; simp [hk.symm]
      · intro hmem; exact absurd (𝒥.mpr                hlt) hmem
    · simp only [hw0, false_and, ↓reduceIte, add_zero, mul_zero]
      refine 𝓌                  fun k _ => by simp
  have hrec : ∀ m : ℕ, L m =
      C b * X * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
        C (b * (b + c - 1)) * X * Hpoly (1 - b) (1 - c) (1 - b - c) m := by
    intro m
    induction m using 𝓊                       with
    | h m ih =>
      match m with
      | 0 => simp [L, Hpoly]
      | 1 =>
        dsimp only [L]; rw [pow_one]
        apply 𝓰             ; intro k
        rcases k with _ | _ | _ | k <;>
          (simp [PD, Hpoly, add_mul, mul_add, sub_mul, mul_sub, mul_assoc,
            coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X]; try ring)
      | m + 2 =>
        have hCH : PD b c ^ (m + 2) =
            (C (1 - b) + C (1 - c) * X) • PD b c ^ (m + 1) -
            (C (1 - b - c) * X) • PD b c ^ m := by
          rw [pow_add, PD_cayley_hamilton, 𝔡             ,
            𝓯              , 𝓯              , 𝔢             , ← pow_succ]
        have hLstep : L (m + 2) =
            (C (1 - b) + C (1 - c) * X) * L (m + 1) - C (1 - b - c) * X * L m := by
          simp only [L, hCH, 𝔂               , 𝓲                , smul_eq_mul]
          ring
        rw [hLstep, ih (m + 1) (by omega), ih m (by omega)]
        simp only [Hpoly]
        ring
  exact (hLHS m).trans (hrec m)

private lemma antipersistent_condC_ge_stein {b c : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hγ1 : 1 ≤ b + c)
    (m j : ℕ) (hj : j ≤ m) :
    ((b + c) / ((m + 1 : ℕ) : ℝ)) *
      steinA (m + 1) (fun k => nu (m + 1) (mkKernel b c) (mkPi b c) k) j ≤
    condC (m + 1) (mkKernel b c) (mkPi b c) j := by
  have hγpos : 0 < b + c := by linarith
  have hγne : b + c ≠ 0 := hγpos.ne'
  set u := 1 - b
  set v := 1 - c
  set s := b + c - 1
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hs : 0 ≤ s := by linarith
  have hneg_s : 1 - b - c = -s := by simp [s]; ring
  let aP : Polynomial ℝ := ∑ k ∈ 𝒜            (m + 2), C ((b + c) * nu (m + 1) (mkKernel b c) (mkPi b c) k) * X ^ k
  let rP : Polynomial ℝ := ∑ k ∈ 𝒜            (m + 2), C ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k) * X ^ k
  let W : Polynomial ℝ := if m < 2 then 0 else C (b * c * s) * X * convD u v s (m - 1)
  have hCu : C u = 1 - C b := by simp [u, map_sub]
  have hCv : C v = 1 - C c := by simp [v, map_sub]
  have hCs : C s = C b + C c - 1 := by simp [s, map_sub, map_add]
  have haP_eq : aP = (C c + C b * X) * dPoly u v s m +
      C ((b + c) * s) * X * (if m = 0 then 0 else dPoly u v s (m - 1)) := by
    have hV := Vpoly_gen_eq hγne (m + 1) (𝔉            m)
    have haV : aP = C (b + c) * Vpoly b c (m + 1) := by
      rw [← hV, 𝒦             ]
      refine 𝒞                rfl fun k _ => by simp only [map_mul]; ring
    rw [haV]
    unfold Vpoly
    rw [hneg_s]
    cases m with
    | zero =>
      apply 𝓰             ; intro k
      rcases k with _ | _ | k <;>
        (simp [dPoly, Hpoly, s, add_mul, mul_add, sub_mul, mul_sub, mul_assoc,
          coeff_add, coeff_sub, coeff_C_mul, coeff_X]
         try (field_simp [hγne]; ring))
    | succ m =>
      simp only [𝓺               , ↓reduceIte, 𝓍                 ]
      have hrec : Hpoly u v (-s) (m + 3) = (C u + C v * X) * dPoly u v s (m + 1) + C s * X * dPoly u v s m := by
        simpa [dPoly] using dPoly_succ_succ u v s m
      change C (b + c) * (Hpoly u v (-s) (m + 3) - C (-s) * (C (b / (b + c)) + C (c / (b + c)) * X) * dPoly u v s (m + 1)) = _
      rw [hrec]
      have h1 : (b + c) * u + (b + c) * s * (b / (b + c)) = c := by
        simp only [u, s]; field_simp [hγne]; ring
      have h2 : (b + c) * v + (b + c) * s * (c / (b + c)) = b := by
        simp only [v, s]; field_simp [hγne]; ring
      have hc1' : C ((b + c) * u + (b + c) * s * (b / (b + c))) = C c := by rw [h1]
      have hc2' : C ((b + c) * v + (b + c) * s * (c / (b + c))) = C b := by rw [h2]
      simp only [map_add, map_mul, map_neg] at hc1' hc2' ⊢
      linear_combination hc1' * dPoly u v s (m + 1) + hc2' * X * dPoly u v s (m + 1)
  have hrP_eq : rP = C b * X * dPoly u v s m +
      C (b * s) * X * (if m = 0 then 0 else dPoly u v s (m - 1)) := by
    have hr := rPoly_gen_eq hγne m
    rw [hneg_s] at hr
    dsimp only [rP]
    rw [hr]
    cases m with
    | zero => simp [dPoly, Hpoly]
    | succ m =>
      simp only [𝓺               , ↓reduceIte, 𝓍                 ]
      rfl
  have hpoly_id : X * derivative aP - ((m + 1 : ℕ) : Polynomial ℝ) * rP = (1 - X) * W := by
    rw [haP_eq, hrP_eq]
    rcases m with _ | _ | m
    · simp only [↓reduceIte, mul_zero, add_zero, dPoly_zero, mul_one, W]
      have h1 : derivative (C c + C b * X) = C b := by simp
      rw [h1]; norm_num
    · dsimp only [W]
      simp only [show (0 : ℕ) + 1 = 1 from rfl, show ¬ (1 = 0) by decide, show (1 : ℕ) < 2 by decide,
        ↓reduceIte, 𝓮           , dPoly_one, dPoly_zero, mul_one, mul_zero]
      have h1 : derivative ((C c + C b * X) * (C u + C v * X) + C ((b + c) * s) * X) =
          C b * (C u + C v * X) + (C c + C b * X) * C v + C ((b + c) * s) := by
        simp [derivative_add, derivative_mul]
      rw [h1, hCu, hCv, show C ((b + c) * s) = (C b + C c) * C s by simp [map_mul, map_add],
        show C (b * s) = C b * C s by simp [map_mul], hCs]
      norm_num; ring
    · dsimp only [W]
      have hnotlt : ¬ (m + 2 < 2) := by omega
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      change X * derivative ((C c + C b * X) * dPoly u v s (m + 2) +
            C ((b + c) * s) * X * (if m + 2 = 0 then 0 else dPoly u v s (m + 2 - 1))) -
          ((m + 3 : ℕ) : Polynomial ℝ) * (C b * X * dPoly u v s (m + 2) +
            C (b * s) * X * (if m + 2 = 0 then 0 else dPoly u v s (m + 2 - 1))) =
        (1 - X) * (if m + 2 < 2 then 0 else C (b * c * s) * X * convD u v s (m + 2 - 1))
      rw [if_neg (by omega), if_neg hnotlt, hsub1]
      have hd2' := derivative_dPoly u v s (m + 2)
      have hd1' := derivative_dPoly u v s (m + 1)
      rw [hsub1] at hd2'
      rw [show m + 1 - 1 = m by omega] at hd1'
      have hmul2 := mul_dPoly_eq_convD u v s (m + 1)
      have hmul1 := mul_dPoly_eq_convD u v s m
      have hrecC := convD_rec u v s m
      have hda : derivative ((C c + C b * X) * dPoly u v s (m + 2) + C ((b + c) * s) * X * dPoly u v s (m + 1)) =
          C b * dPoly u v s (m + 2) + (C c + C b * X) * derivative (dPoly u v s (m + 2)) +
          C ((b + c) * s) * dPoly u v s (m + 1) + C ((b + c) * s) * X * derivative (dPoly u v s (m + 1)) := by
        simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one]
        ring
      rw [hda, hd2', hd1']
      rw [hCu, hCv, hCs] at hmul2 hmul1 hrecC
      rw [hCv, hCs]
      have hcast3 : ((m + 3 : ℕ) : Polynomial ℝ) = ((m + 2 : ℕ) : Polynomial ℝ) + 1 := by
        push_cast; ring
      have hcast2 : ((m + 3 : ℕ) : Polynomial ℝ) = ((m + 1 : ℕ) : Polynomial ℝ) + 2 := by
        push_cast; ring
      have hgs : C ((b + c) * s) = (C b + C c) * (C b + C c - 1) := by
        rw [map_mul, map_add, hCs]
      have hbs : C (b * s) = C b * (C b + C c - 1) := by
        rw [map_mul, hCs]
      have hbcs : C (b * c * s) = C b * C c * (C b + C c - 1) := by
        rw [map_mul, map_mul, hCs]
      rw [hgs, hbs, hbcs]
      linear_combination
        -(C b * X * dPoly u v s (m + 2)) * hcast3
        - (C b * (C b + C c - 1) * X * dPoly u v s (m + 1)) * hcast2
        - (C b * X) * hmul2
        - (C b * (C b + C c - 1) * X) * hmul1
        + (X * (C b - C c) * (C b + C c - 1)) * hrecC
  have hsum_coeff :
      (∑ k ∈ 𝒜            (j + 1),
        ((k : ℝ) * ((b + c) * nu (m + 1) (mkKernel b c) (mkPi b c) k) -
          ((m + 1 : ℕ) : ℝ) * ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k))) =
      W.coeff j := by
    have hcoeff : ∀ k ≤ m + 1,
        (X * derivative aP - ((m + 1 : ℕ) : Polynomial ℝ) * rP).coeff k =
        (k : ℝ) * ((b + c) * nu (m + 1) (mkKernel b c) (mkPi b c) k) -
          ((m + 1 : ℕ) : ℝ) * ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k) := by
      intro k hk
      rw [coeff_sub, coeff_X_mul_deriv, coeff_natCast_mul]
      have ha_k : aP.coeff k = (b + c) * nu (m + 1) (mkKernel b c) (mkPi b c) k := by
        simp only [aP, finsetSum_coeff, coeff_C_mul_X_pow]
        rw [𝒪                    k]
        · simp
        · intro i _ hik; simp [hik.symm]
        · intro hmem; exact absurd (𝒥.mpr                (by omega)) hmem
      have hr_k : rP.coeff k = (b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k := by
        simp only [rP, finsetSum_coeff, coeff_C_mul_X_pow]
        rw [𝒪                    k]
        · simp
        · intro i _ hik; simp [hik.symm]
        · intro hmem; exact absurd (𝒥.mpr                (by omega)) hmem
      rw [ha_k, hr_k]
    have htel : ∀ t : ℕ, (∑ k ∈ 𝒜            (t + 1), ((1 - X) * W).coeff k) = W.coeff t := by
      intro t
      induction t with
      | zero => simp [sub_mul]
      | succ t ih =>
        rw [𝓁                    , ih, sub_mul, one_mul, coeff_sub, coeff_X_mul]
        ring
    calc (∑ k ∈ 𝒜            (j + 1),
            ((k : ℝ) * ((b + c) * nu (m + 1) (mkKernel b c) (mkPi b c) k) -
              ((m + 1 : ℕ) : ℝ) * ((b + c) * pStart m (mkKernel b c) (mkPi b c) 1 k)))
        = ∑ k ∈ 𝒜            (j + 1), (X * derivative aP - ((m + 1 : ℕ) : Polynomial ℝ) * rP).coeff k := by
          refine 𝒞                rfl fun k hk => (hcoeff k (by rw [𝒥               ] at hk; omega)).symm
      _ = ∑ k ∈ 𝒜            (j + 1), ((1 - X) * W).coeff k := by rw [hpoly_id]
      _ = W.coeff j := htel j
  have hWnn : 0 ≤ W.coeff j := by
    simp only [W]
    split_ifs with hm2
    · simp
    · rw [mul_assoc, coeff_C_mul]
      refine mul_nonneg (by positivity) ?_
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul]
        exact convD_coeff_nonneg hu hv hs (m - 1) j
  have hdiff := condC_sub_stein hγne m j hj
  rw [hsum_coeff] at hdiff
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith

private lemma antipersistent_poincare {b c : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hγ1 : 1 ≤ b + c)
    (n : ℕ) (hn : 1 ≤ n) (f : Counts 2 → ℝ) :
    ((b + c) / (4 * (n : ℝ))) * windowVariance n (mkKernel b c) (mkPi b c) f ≤
      windowEnergy n (mkKernel b c) (mkPi b c) f := by
  obtain ⟨m, rfl⟩ := 𝓙                       hn
  rw [𝔎            1 m]
  have hrev := mkKernel_reversible hb0 hb1.le hc0 hc1.le
  rcases hrev with ⟨hπpos, hπsum, hPnn, hProw, hdb, _⟩
  rw [windowVariance_eq, windowEnergy_eq hdb]
  have hνnn : ∀ k : Fin (m + 2), 0 ≤ nu (m + 1) (mkKernel b c) (mkPi b c) k := fun k =>
    nu_nonneg (fun i => (hπpos i).le) hPnn k
  have hνsum : ∑ k : Fin (m + 2), nu (m + 1) (mkKernel b c) (mkPi b c) k = 1 :=
    sum_nu_eq_one hπsum hProw
  have h1 := variance_le_stein hνnn hνsum (fun k => f (mkCounts (m + 1) k))
  have hγpos : 0 < b + c := by linarith
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h2 : ((b + c) / ((m + 1 : ℕ) : ℝ)) *
        variance (fun k : Fin (m + 2) => nu (m + 1) (mkKernel b c) (mkPi b c) k)
          (fun k => f (mkCounts (m + 1) k)) ≤
      ∑ j ∈ 𝒜            (m + 1),
        condC (m + 1) (mkKernel b c) (mkPi b c) j *
          (f (mkCounts (m + 1) (j + 1)) - f (mkCounts (m + 1) j)) ^ 2 := by
    calc ((b + c) / ((m + 1 : ℕ) : ℝ)) *
            variance (fun k : Fin (m + 2) => nu (m + 1) (mkKernel b c) (mkPi b c) k)
              (fun k => f (mkCounts (m + 1) k))
        ≤ ((b + c) / ((m + 1 : ℕ) : ℝ)) *
            ∑ j ∈ 𝒜            (m + 1),
              steinA (m + 1) (fun k => nu (m + 1) (mkKernel b c) (mkPi b c) k) j *
                (f (mkCounts (m + 1) (j + 1)) - f (mkCounts (m + 1) j)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ j ∈ 𝒜            (m + 1),
            (((b + c) / ((m + 1 : ℕ) : ℝ)) *
              steinA (m + 1) (fun k => nu (m + 1) (mkKernel b c) (mkPi b c) k) j) *
            (f (mkCounts (m + 1) (j + 1)) - f (mkCounts (m + 1) j)) ^ 2 := by
          rw [𝒦             ]; refine 𝒞                rfl fun j _ => by ring
      _ ≤ ∑ j ∈ 𝒜            (m + 1),
            condC (m + 1) (mkKernel b c) (mkPi b c) j *
              (f (mkCounts (m + 1) (j + 1)) - f (mkCounts (m + 1) j)) ^ 2 := by
          refine 𝒿                 fun j hj => ?_
          rw [𝒥               ] at hj
          exact mul_le_mul_of_nonneg_right
            (antipersistent_condC_ge_stein hb0 hb1 hc0 hc1 hγ1 m j (by omega)) (sq_nonneg _)
  have hvar_nn : 0 ≤ variance (fun k : Fin (m + 2) => nu (m + 1) (mkKernel b c) (mkPi b c) k)
      (fun k => f (mkCounts (m + 1) k)) := by
    unfold variance
    exact 𝓃                 fun k _ => mul_nonneg (hνnn k) (sq_nonneg _)
  have hfrac_le : (b + c) / (4 * ((m + 1 : ℕ) : ℝ)) ≤ (b + c) / ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hmpos]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hfrac_le hvar_nn).trans h2

end OMA.P_arxiv_2609_27836_H2

namespace OMA.P_arxiv_2609_27836_H2

/-! ### Stage 3: Persistent algebra (Lemmas A.7, A.10, and Theorem A.11 Schur row-sum bound) -/

private noncomputable def VpolyParam (π0 π1 r : ℝ) (m : ℕ) : Polynomial ℝ :=
  Hpoly (π0 + r * π1) (π1 + r * π0) r (m + 1) -
    C r * (C π1 + C π0 * X) * Hpoly (π0 + r * π1) (π1 + r * π0) r m

private lemma VpolyParam_eq_Vpoly {b c : ℝ} (hγ : b + c ≠ 0) (m : ℕ) :
    VpolyParam (c / (b + c)) (b / (b + c)) (1 - b - c) m = Vpoly b c m := by
  have hα : c / (b + c) + (1 - b - c) * (b / (b + c)) = 1 - b := by field_simp [hγ]; ring
  have hδ : b / (b + c) + (1 - b - c) * (c / (b + c)) = 1 - c := by field_simp [hγ]; ring
  unfold VpolyParam Vpoly
  rw [hα, hδ]

private noncomputable def Dpoly (π0 π1 r : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
      (C (π0 + r * π1) + C (π1 + r * π0) * X) * Dpoly π0 π1 r (m + 1) -
        C r * X * Dpoly π0 π1 r m +
        (C π1 + C π0 * X) * Hpoly (π0 + r * π1) (π1 + r * π0) r (m + 1) -
        X * Hpoly (π0 + r * π1) (π1 + r * π0) r m

private lemma hasDerivAt_Hpoly_coeff (π0 π1 r : ℝ) : ∀ (m j : ℕ),
    HasDerivAt (fun x => (Hpoly (π0 + x * π1) (π1 + x * π0) x m).coeff j)
      ((Dpoly π0 π1 r m).coeff j) r := by
  intro m
  induction m using 𝓊                       with
  | h m ih =>
    intro j
    match m with
    | 0 =>
      simp only [Hpoly, Dpoly, coeff_zero]
      exact hasDerivAt_const r 0
    | 1 =>
      simp only [Hpoly, Dpoly, coeff_zero]
      exact hasDerivAt_const r _
    | m + 2 =>
      have hα : HasDerivAt (fun x => π0 + x * π1) π1 r := by
        simpa only [one_mul] using ((hasDerivAt_id' r).mul_const π1).const_add π0
      have hδ : HasDerivAt (fun x => π1 + x * π0) π0 r := by
        simpa only [one_mul] using ((hasDerivAt_id' r).mul_const π0).const_add π1
      have hr : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id' r
      have hstep_fn : ∀ x,
          (Hpoly (π0 + x * π1) (π1 + x * π0) x (m + 2)).coeff j =
          (π0 + x * π1) * (Hpoly (π0 + x * π1) (π1 + x * π0) x (m + 1)).coeff j +
            (if j = 0 then 0 else
              (π1 + x * π0) * (Hpoly (π0 + x * π1) (π1 + x * π0) x (m + 1)).coeff (j - 1) -
                x * (Hpoly (π0 + x * π1) (π1 + x * π0) x m).coeff (j - 1)) := by
        intro x
        simp only [Hpoly, coeff_sub, add_mul, coeff_add, mul_assoc, coeff_C_mul]
        cases j with
        | zero => simp
        | succ j => simp [coeff_X_mul]; ring
      have hstep_D : (Dpoly π0 π1 r (m + 2)).coeff j =
          (π1 * (Hpoly (π0 + r * π1) (π1 + r * π0) r (m + 1)).coeff j +
            (π0 + r * π1) * (Dpoly π0 π1 r (m + 1)).coeff j) +
          (if j = 0 then 0 else
            (π0 * (Hpoly (π0 + r * π1) (π1 + r * π0) r (m + 1)).coeff (j - 1) +
              (π1 + r * π0) * (Dpoly π0 π1 r (m + 1)).coeff (j - 1)) -
            (1 * (Hpoly (π0 + r * π1) (π1 + r * π0) r m).coeff (j - 1) +
              r * (Dpoly π0 π1 r m).coeff (j - 1))) := by
        simp only [Dpoly, coeff_sub, coeff_add, add_mul, mul_assoc, coeff_C_mul]
        cases j with
        | zero => simp; ring
        | succ j => simp [coeff_X_mul]; ring
      simp_rw [hstep_fn]
      rw [hstep_D]
      have hd1 := hα.mul (ih (m + 1) (by omega) j)
      cases j with
      | zero =>
        simp only [↓reduceIte, add_zero]
        exact hd1
      | succ j =>
        simp only [𝓺               , ↓reduceIte, 𝓍                 ]
        exact hd1.add ((hδ.mul (ih (m + 1) (by omega) j)).sub (hr.mul (ih m (by omega) j)))

private lemma palm_conv_sub_eq (π0 π1 r : ℝ) : ∀ m : ℕ,
    (m : Polynomial ℝ) * Hpoly (π0 + r * π1) (π1 + r * π0) r m -
      ∑ k ∈ 𝒜            m, VpolyParam π0 π1 r k * Hpoly (π0 + r * π1) (π1 + r * π0) r (m - k) =
    C r * Dpoly π0 π1 r m := by
  let H := Hpoly (π0 + r * π1) (π1 + r * π0) r
  let V := VpolyParam π0 π1 r
  let T : Polynomial ℝ := C (π0 + r * π1) + C (π1 + r * π0) * X
  let S : ℕ → Polynomial ℝ := fun m => ∑ k ∈ 𝒜            m, V k * H (m - k)
  have hSrec : ∀ m : ℕ, S (m + 2) - T * S (m + 1) + C r * X * S m = V (m + 1) := by
    intro m
    have hS2 : S (m + 2) = (∑ k ∈ 𝒜            m, V k * H (m + 2 - k)) + V m * T + V (m + 1) := by
      simp only [S]
      rw [𝓁                    , 𝓁                    ]
      have h1 : m + 2 - (m + 1) = 1 := by omega
      have h2 : m + 2 - m = 2 := by omega
      rw [h1, h2]
      simp [H, Hpoly, T]
    have hS1 : S (m + 1) = (∑ k ∈ 𝒜            m, V k * H (m + 1 - k)) + V m := by
      simp only [S]
      rw [𝓁                    ]
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      simp [H, Hpoly]
    rw [hS2, hS1]
    have hcancel : (∑ k ∈ 𝒜            m, V k * H (m + 2 - k)) -
        T * (∑ k ∈ 𝒜            m, V k * H (m + 1 - k)) +
        C r * X * (∑ k ∈ 𝒜            m, V k * H (m - k)) = 0 := by
      simp only [𝒦             , ← 𝒻                     , ← 𝒩                     ]
      refine 𝓌                  fun k hk => ?_
      rw [𝒥               ] at hk
      have h2 : m + 2 - k = (m - k) + 2 := by omega
      have h1 : m + 1 - k = (m - k) + 1 := by omega
      rw [h2, h1]
      change V k * (T * H (m - k + 1) - C r * X * H (m - k)) - T * (V k * H (m - k + 1)) +
        C r * X * (V k * H (m - k)) = 0
      ring
    linear_combination hcancel
  intro m
  induction m using 𝓊                       with
  | h m ih =>
    match m with
    | 0 => simp [Hpoly, Dpoly]
    | 1 => simp [Hpoly, Dpoly, VpolyParam]
    | m + 2 =>
      have ih1 : ((m + 1 : ℕ) : Polynomial ℝ) * H (m + 1) - S (m + 1) = C r * Dpoly π0 π1 r (m + 1) :=
        ih (m + 1) (by omega)
      have ih0 : (m : Polynomial ℝ) * H m - S m = C r * Dpoly π0 π1 r m :=
        ih m (by omega)
      have hSr := hSrec m
      have hH2 : H (m + 2) = T * H (m + 1) - C r * X * H m := rfl
      have hV1 : V (m + 1) = H (m + 2) - C r * (C π1 + C π0 * X) * H (m + 1) := rfl
      have hD2 : Dpoly π0 π1 r (m + 2) =
          T * Dpoly π0 π1 r (m + 1) - C r * X * Dpoly π0 π1 r m +
          (C π1 + C π0 * X) * H (m + 1) - X * H m := rfl
      have hcast : ((m + 2 : ℕ) : Polynomial ℝ) = ((m + 1 : ℕ) : Polynomial ℝ) + 1 := by
        push_cast; ring
      have hcast0 : ((m + 2 : ℕ) : Polynomial ℝ) = (m : Polynomial ℝ) + 2 := by
        push_cast; ring
      change ((m + 2 : ℕ) : Polynomial ℝ) * H (m + 2) - S (m + 2) = C r * Dpoly π0 π1 r (m + 2)
      rw [hD2]
      linear_combination
        T * ih1 - C r * X * ih0 - hSr - hV1
        + (((m + 2 : ℕ) : Polynomial ℝ) - 1) * hH2
        + (T * H (m + 1)) * hcast - (C r * X * H m) * hcast0

private lemma quad_bound_helper {a b α δ β χ S W1 W2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hχ : 0 < χ)
    (hαβ : α + β = 1) (hδχ : δ + χ = 1) (hdet : 0 ≤ α * δ - β * χ)
    (hS : 0 < S) (hW1nn : 0 ≤ W1)
    (hvar : 0 ≤ W2 * S - W1 ^ 2)
    (hW2 : W2 * (α * δ) = β * χ * (a * b * S - (a + b) * W1 + W2)) :
    (α + δ) * W1 ≤ (a * β * δ + b * χ * α) * S := by
  set M : ℝ := W1 / S
  set y : ℝ := β * χ / (α * δ)
  set A : ℝ := a * β * δ + b * χ * α
  set B : ℝ := α + δ
  set x0 : ℝ := A / B
  have hBpos : 0 < B := by linarith
  have hMnn : 0 ≤ M := div_nonneg hW1nn hS.le
  have hypos : 0 < y := by positivity
  have hyle : y ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hW1M : W1 = M * S := (div_mul_cancel₀ W1 hS.ne').symm
  have hvar_M : 0 ≤ W2 / S - M ^ 2 := by
    have h1 : W2 / S - M ^ 2 = (W2 * S - W1 ^ 2) / S ^ 2 := by
      dsimp only [M]; field_simp [hS.ne']
    rw [h1]; exact div_nonneg hvar (sq_nonneg S)
  have hdiv : W2 / S = y * (a * b - (a + b) * M + W2 / S) := by
    dsimp only [y, M]
    field_simp [hS.ne', hα.ne', hδ.ne']
    linarith [hW2]
  have hM_quad : M ^ 2 - y * (a - M) * (b - M) ≤ 0 := by
    have hident : M ^ 2 - y * (a - M) * (b - M) = (y - 1) * (W2 / S - M ^ 2) := by
      linear_combination hdiv
    rw [hident]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hvar_M
  have hx0_nn : 0 ≤ x0 := div_nonneg (by dsimp only [A]; positivity) hBpos.le
  have hx0_quad : 0 ≤ x0 ^ 2 - y * (a - x0) * (b - x0) := by
    have hB2 : α * δ * (B ^ 2 * (x0 ^ 2 - y * (a - x0) * (b - x0))) =
        α * δ * (β * a - χ * b) ^ 2 := by
      dsimp only [x0, y, A, B]
      field_simp [hBpos.ne', hα.ne', hδ.ne']
      have hβ' : β = 1 - α := by linarith
      have hχ' : χ = 1 - δ := by linarith
      rw [hβ', hχ']; ring
    have hnn : 0 ≤ α * δ * (B ^ 2 * (x0 ^ 2 - y * (a - x0) * (b - x0))) := by
      rw [hB2]; positivity
    have hpos : 0 < α * δ * B ^ 2 := by positivity
    nlinarith
  have hdiff : 0 ≤ (x0 - M) * ((1 - y) * (x0 + M) + y * (a + b)) := by
    have hid : (x0 - M) * ((1 - y) * (x0 + M) + y * (a + b)) =
        (x0 ^ 2 - y * (a - x0) * (b - x0)) - (M ^ 2 - y * (a - M) * (b - M)) := by ring
    rw [hid]; linarith
  have hfac_pos : 0 < (1 - y) * (x0 + M) + y * (a + b) := by
    have h1 : 0 ≤ (1 - y) * (x0 + M) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < y * (a + b) := mul_pos hypos (by linarith)
    linarith
  have hM_le_x0 : M ≤ x0 := by nlinarith
  have hBM : B * M ≤ A := by
    have h1 : B * M ≤ B * x0 := mul_le_mul_of_nonneg_left hM_le_x0 hBpos.le
    have h2 : B * x0 = A := mul_div_cancel₀ A hBpos.ne'
    linarith
  rw [hW1M]
  nlinarith

private lemma hasDerivAt_Qbin_nonneg {π0 π1 r : ℝ}
    (hπ0 : 0 < π0) (hπ1 : 0 < π1) (hπs : π0 + π1 = 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (a b : ℕ) :
    ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt (fun x => Qbin (π0 + x * π1) (π1 + x * π0) ((1 - x) * π1) ((1 - x) * π0) a b) d r := by
  set α : ℝ := π0 + r * π1
  set δ : ℝ := π1 + r * π0
  set β : ℝ := (1 - r) * π1
  set χ : ℝ := (1 - r) * π0
  have h1mr : 0 < 1 - r := by linarith
  have hα : 0 < α := by positivity
  have hδ : 0 < δ := by positivity
  have hβ : 0 < β := by positivity
  have hχ : 0 < χ := by positivity
  have hαβ : α + β = 1 := by dsimp only [α, β]; linarith
  have hδχ : δ + χ = 1 := by dsimp only [δ, χ]; linarith
  have hdet : α * δ - β * χ = r := by
    dsimp only [α, δ, β, χ]
    linear_combination r * (π0 + π1 + 1) * hπs
  let N := min a b + 1
  let w : ℕ → ℝ := fun h =>
    (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * δ ^ (b - h) * (β * χ) ^ h
  set A : ℝ := (a : ℝ) * β * δ + (b : ℝ) * χ * α
  set B : ℝ := α + δ
  have hBpos : 0 < B := by linarith
  have hterm_deriv : ∀ h : ℕ,
      HasDerivAt
        (fun x => (a.choose h : ℝ) * (b.choose h : ℝ) *
          (π0 + x * π1) ^ (a - h) * (π1 + x * π0) ^ (b - h) * (((1 - x) * π1) * ((1 - x) * π0)) ^ h)
        (((A - B * (h : ℝ)) * w h) / ((1 - r) * α * δ)) r := by
    intro h
    have hdα : HasDerivAt (fun x => (π0 + x * π1) ^ (a - h))
        (((a - h : ℕ) : ℝ) * α ^ (a - h - 1) * π1) r := by
      have h1 : HasDerivAt (fun x => π0 + x * π1) π1 r := by
        simpa only [one_mul] using ((hasDerivAt_id' r).mul_const π1).const_add π0
      exact h1.pow (a - h)
    have hdδ : HasDerivAt (fun x => (π1 + x * π0) ^ (b - h))
        (((b - h : ℕ) : ℝ) * δ ^ (b - h - 1) * π0) r := by
      have h1 : HasDerivAt (fun x => π1 + x * π0) π0 r := by
        simpa only [one_mul] using ((hasDerivAt_id' r).mul_const π0).const_add π1
      exact h1.pow (b - h)
    have hdbx : HasDerivAt (fun x => (((1 - x) * π1) * ((1 - x) * π0)) ^ h)
        ((h : ℝ) * (β * χ) ^ (h - 1) * (-2 * (1 - r) * π1 * π0)) r := by
      have h1 : HasDerivAt (fun x => ((1 - x) * π1) * ((1 - x) * π0)) (-2 * (1 - r) * π1 * π0) r := by
        have hlin : HasDerivAt (fun x => 1 - x) (-1) r := (hasDerivAt_id' r).const_sub 1
        have hmul := (hlin.mul_const π1).mul (hlin.mul_const π0)
        refine hmul.congr_deriv ?_; ring
      exact h1.pow h
    have hcomb := (((hdα.const_mul ((a.choose h : ℝ) * (b.choose h : ℝ))).mul hdδ).mul hdbx)
    refine hcomb.congr_deriv ?_
    by_cases hle : h ≤ min a b
    · have ha : h ≤ a := le_trans hle (min_le_left _ _)
      have hb : h ≤ b := le_trans hle (min_le_right _ _)
      have hpow_α : α * (((a - h : ℕ) : ℝ) * α ^ (a - h - 1)) = ((a - h : ℕ) : ℝ) * α ^ (a - h) := by
        cases h' : a - h with
        | zero => simp
        | succ k => rw [𝓍                 , pow_succ']; ring
      have hpow_δ : δ * (((b - h : ℕ) : ℝ) * δ ^ (b - h - 1)) = ((b - h : ℕ) : ℝ) * δ ^ (b - h) := by
        cases h' : b - h with
        | zero => simp
        | succ k => rw [𝓍                 , pow_succ']; ring
      have hpow_bx : (1 - r) * ((h : ℝ) * (β * χ) ^ (h - 1) * (-2 * (1 - r) * π1 * π0)) =
          -2 * (h : ℝ) * (β * χ) ^ h := by
        cases h with
        | zero => simp
        | succ k =>
          have hbx : β * χ = (1 - r) * (1 - r) * π1 * π0 := by dsimp only [β, χ]; ring
          rw [𝓍                 , pow_succ', hbx]
          ring
      have hden_ne : (1 - r) * α * δ ≠ 0 := by positivity
      rw [eq_div_iff hden_ne]
      have hca : ((a - h : ℕ) : ℝ) = (a : ℝ) - (h : ℝ) := 𝔊            ha
      have hcb : ((b - h : ℕ) : ℝ) = (b : ℝ) - (h : ℝ) := 𝔊            hb
      have h1r_π1 : (1 - r) * π1 = β := rfl
      have h1r_π0 : (1 - r) * π0 = χ := rfl
      have hB_id : β * δ + χ * α + 2 * α * δ = B := by dsimp only [B]; linear_combination δ * hαβ + α * hδχ
      have h1 : (((((a.choose h : ℝ) * (b.choose h : ℝ) * (((a - h : ℕ) : ℝ) * α ^ (a - h - 1) * π1)) * δ ^ (b - h) +
            (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * (((b - h : ℕ) : ℝ) * δ ^ (b - h - 1) * π0)) *
            (β * χ) ^ h +
            (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * δ ^ (b - h) *
            ((h : ℝ) * (β * χ) ^ (h - 1) * (-2 * (1 - r) * π1 * π0))) * ((1 - r) * α * δ)) =
          (a.choose h : ℝ) * (b.choose h : ℝ) * (
            (α * (((a - h : ℕ) : ℝ) * α ^ (a - h - 1))) * ((1 - r) * π1) * δ ^ (b - h) * δ * (β * χ) ^ h +
            (δ * (((b - h : ℕ) : ℝ) * δ ^ (b - h - 1))) * ((1 - r) * π0) * α ^ (a - h) * α * (β * χ) ^ h +
            α ^ (a - h) * δ ^ (b - h) * (α * δ) * ((1 - r) * ((h : ℝ) * (β * χ) ^ (h - 1) * (-2 * (1 - r) * π1 * π0)))) := by
        ring
      change (((((a.choose h : ℝ) * (b.choose h : ℝ) * (((a - h : ℕ) : ℝ) * α ^ (a - h - 1) * π1)) * δ ^ (b - h) +
            (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * (((b - h : ℕ) : ℝ) * δ ^ (b - h - 1) * π0)) *
            (β * χ) ^ h +
            (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * δ ^ (b - h) *
            ((h : ℝ) * (β * χ) ^ (h - 1) * (-2 * (1 - r) * π1 * π0))) * ((1 - r) * α * δ)) =
          (A - B * (h : ℝ)) * w h
      rw [h1, hpow_α, hpow_δ, hpow_bx, h1r_π1, h1r_π0, hca, hcb]
      dsimp only [w, A]
      linear_combination -((h : ℝ) * (a.choose h : ℝ) * (b.choose h : ℝ) * α ^ (a - h) * δ ^ (b - h) * (β * χ) ^ h) * hB_id
    · have hgt : min a b < h := not_le.mp hle
      have hcz : (a.choose h : ℝ) * (b.choose h : ℝ) = 0 := by
        rcases lt_or_ge a h with ha | ha
        · simp [𝒷                        ha]
        · simp [𝒷                        (by omega : b < h)]
      simp only [w, Pi.mul_apply, hcz, zero_mul, mul_zero, add_zero, zero_div]
  have hsum_deriv : HasDerivAt
      (fun x => Qbin (π0 + x * π1) (π1 + x * π0) ((1 - x) * π1) ((1 - x) * π0) a b)
      (∑ h ∈ 𝒜            N, ((A - B * (h : ℝ)) * w h) / ((1 - r) * α * δ)) r := by
    simpa [Qbin, N] using HasDerivAt.fun_sum fun h (_ : h ∈ 𝒜            N) => hterm_deriv h
  refine ⟨∑ h ∈ 𝒜            N, ((A - B * (h : ℝ)) * w h) / ((1 - r) * α * δ), ?_, hsum_deriv⟩
  rw [← 𝔣             ]
  refine div_nonneg ?_ (by positivity)
  have hwnn : ∀ h, 0 ≤ w h := fun h => by dsimp only [w]; positivity
  set S : ℝ := ∑ h ∈ 𝒜            N, w h
  set W1 : ℝ := ∑ h ∈ 𝒜            N, (h : ℝ) * w h
  set W2 : ℝ := ∑ h ∈ 𝒜            N, (h : ℝ) ^ 2 * w h
  have hrew : (∑ h ∈ 𝒜            N, (A - B * (h : ℝ)) * w h) = A * S - B * W1 := by
    have hpt : ∀ h : ℕ, (A - B * (h : ℝ)) * w h = A * w h - B * ((h : ℝ) * w h) := fun h => by ring
    rw [𝒞                rfl fun h _ => hpt h, 𝒻                     , ← 𝒦             , ← 𝒦             ]
  rw [hrew]
  by_cases hab : a = 0 ∨ b = 0
  · have hN1 : N = 1 := by simp only [N]; rcases hab with rfl | rfl <;> simp
    have hW1_0 : W1 = 0 := by dsimp only [W1]; rw [hN1]; simp
    have hSnn : 0 ≤ S := 𝓃                 fun h _ => hwnn h
    have hAnn : 0 ≤ A := by positivity
    rw [hW1_0, mul_zero, sub_zero]
    exact mul_nonneg hAnn hSnn
  · push Not at hab
    have hSpos : 0 < S := by
      refine 𝕃               (fun h _ => hwnn h) ⟨0, 𝒥.mpr                (by positivity), ?_⟩
      simp only [w, Nat.choose_zero_right, 𝔞           , one_mul, 𝓶           , pow_zero, mul_one]
      positivity
    have hW1nn : 0 ≤ W1 := 𝓃                 fun h _ => mul_nonneg (𝓨               _) (hwnn h)
    have hW2_eq : W2 * (α * δ) = β * χ * ∑ h ∈ 𝒜            N, ((a : ℝ) - h) * ((b : ℝ) - h) * w h := by
      dsimp only [W2]
      have hNpos : N = min a b + 1 := rfl
      rw [hNpos, 𝓎                     ]
      simp only [𝓻            , zero_pow two_ne_zero, zero_mul, add_zero]
      have hlast : ((a : ℝ) - ((min a b : ℕ) : ℝ)) * ((b : ℝ) - ((min a b : ℕ) : ℝ)) * w (min a b) = 0 := by
        rcases le_total a b with h | h
        · rw [min_eq_left h]; ring
        · rw [min_eq_right h]; ring
      rw [𝓁                    , hlast, add_zero, 𝒶             , 𝒦             ]
      refine 𝒞                rfl fun h hh => ?_
      rw [𝒥               ] at hh
      have ha : h < a := lt_of_lt_of_le hh (min_le_left _ _)
      have hb : h < b := lt_of_lt_of_le hh (min_le_right _ _)
      have hca : ((h + 1 : ℕ) : ℝ) * (a.choose (h + 1) : ℝ) = ((a : ℝ) - h) * (a.choose h : ℝ) := by
        have hnat : a.choose (h + 1) * (h + 1) = a.choose h * (a - h) := by
          have := 𝔩                        a h
          linarith
        have hreal : (a.choose (h + 1) : ℝ) * ((h + 1 : ℕ) : ℝ) = (a.choose h : ℝ) * ((a - h : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [𝔊            ha.le] at hreal
        linarith
      have hcb : ((h + 1 : ℕ) : ℝ) * (b.choose (h + 1) : ℝ) = ((b : ℝ) - h) * (b.choose h : ℝ) := by
        have hnat : b.choose (h + 1) * (h + 1) = b.choose h * (b - h) := by
          have := 𝔩                        b h
          linarith
        have hreal : (b.choose (h + 1) : ℝ) * ((h + 1 : ℕ) : ℝ) = (b.choose h : ℝ) * ((b - h : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [𝔊            hb.le] at hreal
        linarith
      have hpα : α ^ (a - h) = α * α ^ (a - (h + 1)) := by
        rw [← pow_succ', show a - (h + 1) + 1 = a - h by omega]
      have hpδ : δ ^ (b - h) = δ * δ ^ (b - (h + 1)) := by
        rw [← pow_succ', show b - (h + 1) + 1 = b - h by omega]
      dsimp only [w]
      rw [hpα, hpδ, pow_succ (β * χ) h]
      have hmul : (((h + 1 : ℕ) : ℝ) ^ 2 * ((a.choose (h + 1) : ℝ) * (b.choose (h + 1) : ℝ) *
          α ^ (a - (h + 1)) * δ ^ (b - (h + 1)) * ((β * χ) ^ h * (β * χ))) * (α * δ)) =
          (((h + 1 : ℕ) : ℝ) * (a.choose (h + 1) : ℝ)) * (((h + 1 : ℕ) : ℝ) * (b.choose (h + 1) : ℝ)) *
          α ^ (a - (h + 1)) * δ ^ (b - (h + 1)) * (β * χ) ^ h * (β * χ) * (α * δ) := by ring
      rw [hmul, hca, hcb]
      ring
    have hW2_exp : W2 * (α * δ) = β * χ * ((a : ℝ) * (b : ℝ) * S - ((a : ℝ) + (b : ℝ)) * W1 + W2) := by
      rw [hW2_eq]
      congr 1
      have hpt : ∀ h : ℕ, ((a : ℝ) - h) * ((b : ℝ) - h) * w h =
          (a : ℝ) * (b : ℝ) * w h - ((a : ℝ) + (b : ℝ)) * ((h : ℝ) * w h) + (h : ℝ) ^ 2 * w h := fun h => by ring
      rw [𝒞                rfl fun h _ => hpt h]
      simp_rw [𝒩                     , 𝒻                     , ← 𝒦             ]
      rfl
    have hvar : 0 ≤ W2 * S - W1 ^ 2 := by
      have hsum_sq : 0 ≤ ∑ h ∈ 𝒜            N, w h * (S * (h : ℝ) - W1) ^ 2 :=
        𝓃                 fun h _ => mul_nonneg (hwnn h) (sq_nonneg _)
      have hpt : ∀ h : ℕ, w h * (S * (h : ℝ) - W1) ^ 2 =
          S ^ 2 * ((h : ℝ) ^ 2 * w h) - 2 * S * W1 * ((h : ℝ) * w h) + W1 ^ 2 * w h := fun h => by ring
      rw [𝒞                rfl fun h _ => hpt h] at hsum_sq
      simp_rw [𝒩                     , 𝒻                     , ← 𝒦             ] at hsum_sq
      have hfactor : S ^ 2 * W2 - 2 * S * W1 * W1 + W1 ^ 2 * S = S * (W2 * S - W1 ^ 2) := by ring
      rw [hfactor] at hsum_sq
      nlinarith
    have ha_pos : (0 : ℝ) < a := 𝓷.mpr            (𝕂                  hab.1)
    have hb_pos : (0 : ℝ) < b := 𝓷.mpr            (𝕂                  hab.2)
    have hle := quad_bound_helper ha_pos hb_pos hα hδ hβ hχ hαβ hδχ (by linarith [hdet]) hSpos hW1nn hvar hW2_exp
    linarith

private lemma palm_conv_coeff_le {b c : ℝ}
    (hb0 : 0 < b) (_hb1 : b < 1) (hc0 : 0 < c) (_hc1 : c < 1) (hγ1 : b + c ≤ 1)
    (m j : ℕ) :
    (∑ k ∈ 𝒜            m, Vpoly b c k * Hpoly (1 - b) (1 - c) (1 - b - c) (m - k)).coeff j ≤
      (m : ℝ) * (Hpoly (1 - b) (1 - c) (1 - b - c) m).coeff j := by
  have hγpos : 0 < b + c := by linarith
  have hγne : b + c ≠ 0 := hγpos.ne'
  set π0 := c / (b + c)
  set π1 := b / (b + c)
  set r := 1 - b - c
  have hπ0 : 0 < π0 := by dsimp only [π0]; positivity
  have hπ1 : 0 < π1 := by dsimp only [π1]; positivity
  have hπs : π0 + π1 = 1 := by dsimp only [π0, π1]; field_simp [hγne]; ring
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hα : π0 + r * π1 = 1 - b := by dsimp only [π0, π1, r]; field_simp [hγne]; ring
  have hδ : π1 + r * π0 = 1 - c := by dsimp only [π0, π1, r]; field_simp [hγne]; ring
  have hsub := palm_conv_sub_eq π0 π1 r m
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff j) hsub
  simp only [coeff_sub, coeff_natCast_mul, coeff_C_mul] at hcoeff
  have hDnn : 0 ≤ (Dpoly π0 π1 r m).coeff j := by
    by_cases hjm : j < m
    · obtain ⟨d, hdnn, hd⟩ := hasDerivAt_Qbin_nonneg hπ0 hπ1 hπs hr0 hr1 (m - 1 - j) j
      have hH_eq : (fun x => (Hpoly (π0 + x * π1) (π1 + x * π0) x m).coeff j) =
          (fun x => Qbin (π0 + x * π1) (π1 + x * π0) ((1 - x) * π1) ((1 - x) * π0) (m - 1 - j) j) := by
        funext x
        have hdetx : (π0 + x * π1) * (π1 + x * π0) - ((1 - x) * π1) * ((1 - x) * π0) = x := by
          linear_combination x * (π0 + π1 + 1) * hπs
        have hq := Hpoly_coeff_eq_qClosed (π0 + x * π1) (π1 + x * π0) ((1 - x) * π1) ((1 - x) * π0) m j
        rw [hdetx] at hq
        rw [hq, qClosed, if_pos hjm]
      have hd1 := hasDerivAt_Hpoly_coeff π0 π1 r m j
      rw [hH_eq] at hd1
      rw [hd1.unique hd]
      exact hdnn
    · have hH_zero : (fun x => (Hpoly (π0 + x * π1) (π1 + x * π0) x m).coeff j) = fun _ => 0 := by
        funext x
        have hdetx : (π0 + x * π1) * (π1 + x * π0) - ((1 - x) * π1) * ((1 - x) * π0) = x := by
          linear_combination x * (π0 + π1 + 1) * hπs
        have hq := Hpoly_coeff_eq_qClosed (π0 + x * π1) (π1 + x * π0) ((1 - x) * π1) ((1 - x) * π0) m j
        rw [hdetx] at hq
        rw [hq, qClosed, if_neg hjm]
      have hd1 := hasDerivAt_Hpoly_coeff π0 π1 r m j
      rw [hH_zero] at hd1
      rw [hd1.unique (hasDerivAt_const r 0)]
  have hVeq : (∑ k ∈ 𝒜            m, VpolyParam π0 π1 r k * Hpoly (π0 + r * π1) (π1 + r * π0) r (m - k)) =
      ∑ k ∈ 𝒜            m, Vpoly b c k * Hpoly (1 - b) (1 - c) (1 - b - c) (m - k) := by
    refine 𝒞                rfl fun k _ => ?_
    rw [VpolyParam_eq_Vpoly hγne, hα, hδ]
  rw [hVeq, hα, hδ] at hcoeff
  have hrD : 0 ≤ r * (Dpoly π0 π1 r m).coeff j := mul_nonneg hr0 hDnn
  linarith

/-! ### Lemma A.10 (cross-length Palm comparison) and Theorem A.11 (Schur row-sum bound) -/

private lemma Qbin_nonneg {α δ β χ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hbx : 0 ≤ β * χ) (r s : ℕ) :
    0 ≤ Qbin α δ β χ r s :=
  𝓃                 fun _ _ => by positivity

private lemma Qbin_mono_left {α δ β χ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hbx : 0 ≤ β * χ)
    (r s h : ℕ) : α ^ h * Qbin α δ β χ r s ≤ Qbin α δ β χ (r + h) s := by
  unfold Qbin
  rw [𝒦             ]
  have hsub : 𝒜            (min r s + 1) ⊆ 𝒜            (min (r + h) s + 1) :=
    𝓿                 (by omega)
  refine (𝒿                 fun k hk => ?_).trans (𝓈                                     hsub fun _ _ _ => by positivity)
  rw [𝒥               ] at hk
  have hkr : k ≤ r := by omega
  have hch : (r.choose k : ℝ) ≤ ((r + h).choose k : ℝ) := by
    exact_mod_cast 𝔱                    k (𝕌                r h)
  have hpow : α ^ h * α ^ (r - k) = α ^ (r + h - k) := by
    rw [← pow_add, show h + (r - k) = r + h - k by omega]
  calc α ^ h * ((r.choose k : ℝ) * (s.choose k : ℝ) * α ^ (r - k) * δ ^ (s - k) * (β * χ) ^ k)
      = (r.choose k : ℝ) * ((s.choose k : ℝ) * α ^ (r + h - k) * δ ^ (s - k) * (β * χ) ^ k) := by
        rw [← hpow]; ring
    _ ≤ ((r + h).choose k : ℝ) * ((s.choose k : ℝ) * α ^ (r + h - k) * δ ^ (s - k) * (β * χ) ^ k) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = ((r + h).choose k : ℝ) * (s.choose k : ℝ) * α ^ (r + h - k) * δ ^ (s - k) * (β * χ) ^ k := by ring

private lemma Qbin_mono_right {α δ β χ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hbx : 0 ≤ β * χ)
    (r s h : ℕ) : δ ^ h * Qbin α δ β χ r s ≤ Qbin α δ β χ r (s + h) := by
  unfold Qbin
  rw [𝒦             ]
  have hsub : 𝒜            (min r s + 1) ⊆ 𝒜            (min r (s + h) + 1) :=
    𝓿                 (by omega)
  refine (𝒿                 fun k hk => ?_).trans (𝓈                                     hsub fun _ _ _ => by positivity)
  rw [𝒥               ] at hk
  have hks : k ≤ s := by omega
  have hch : (s.choose k : ℝ) ≤ ((s + h).choose k : ℝ) := by
    exact_mod_cast 𝔱                    k (𝕌                s h)
  have hpow : δ ^ h * δ ^ (s - k) = δ ^ (s + h - k) := by
    rw [← pow_add, show h + (s - k) = s + h - k by omega]
  calc δ ^ h * ((r.choose k : ℝ) * (s.choose k : ℝ) * α ^ (r - k) * δ ^ (s - k) * (β * χ) ^ k)
      = (s.choose k : ℝ) * ((r.choose k : ℝ) * α ^ (r - k) * δ ^ (s + h - k) * (β * χ) ^ k) := by
        rw [← hpow]; ring
    _ ≤ ((s + h).choose k : ℝ) * ((r.choose k : ℝ) * α ^ (r - k) * δ ^ (s + h - k) * (β * χ) ^ k) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (r.choose k : ℝ) * ((s + h).choose k : ℝ) * α ^ (r - k) * δ ^ (s + h - k) * (β * χ) ^ k := by ring

private lemma qClosed_cross_le {α δ β χ ρ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hbx : 0 ≤ β * χ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ α * δ)
    {n i h : ℕ} (hih : i + h < n) :
    ρ ^ h * qClosed α δ β χ (n - h) i ^ 2 ≤
      qClosed α δ β χ n i * qClosed α δ β χ n (i + h) := by
  have hi_nh : i < n - h := by omega
  have hi_n : i < n := by omega
  simp only [qClosed, hi_nh, hi_n, hih, ↓reduceIte]
  set v := n - h - 1 - i
  have h1 : n - 1 - i = v + h := by omega
  have h2 : n - 1 - (i + h) = v := by omega
  rw [h1, h2]
  have hm1 := Qbin_mono_left hα hδ hbx v i h
  have hm2 := Qbin_mono_right hα hδ hbx v i h
  have hqnn := Qbin_nonneg hα hδ hbx v i
  have hmul : (α * δ) ^ h * Qbin α δ β χ v i ^ 2 ≤ Qbin α δ β χ (v + h) i * Qbin α δ β χ v (i + h) := by
    calc (α * δ) ^ h * Qbin α δ β χ v i ^ 2
        = (α ^ h * Qbin α δ β χ v i) * (δ ^ h * Qbin α δ β χ v i) := by rw [mul_pow]; ring
      _ ≤ Qbin α δ β χ (v + h) i * Qbin α δ β χ v (i + h) :=
          mul_le_mul hm1 hm2 (by positivity) (Qbin_nonneg hα hδ hbx (v + h) i)
  have hρpow : ρ ^ h ≤ (α * δ) ^ h := pow_le_pow_left₀ hρ0 hρ h
  exact (mul_le_mul_of_nonneg_right hρpow (sq_nonneg _)).trans hmul

private lemma schur_row_sum_le {s : ℝ} (hs0 : 0 ≤ s) :
    ∀ n : ℕ, 1 ≤ n →
      (1 + (1 - s ^ 2) * ((n - 1 : ℕ) : ℝ)) +
        2 * ∑ h ∈ 𝒬          1 n, s ^ h * (1 + (1 - s ^ 2) * ((n - h - 1 : ℕ) : ℝ)) ≤
      (n : ℝ) * (1 + s) ^ 2 := by
  have htel : ∀ k : ℕ, ∑ h ∈ 𝒬          1 (k + 1), (s ^ h - s ^ (h + 2)) = s + s ^ 2 - s ^ (k + 1) - s ^ (k + 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [𝓱                       (by omega : 1 ≤ k + 1), ih]
      ring
  intro n hn
  obtain ⟨m, rfl⟩ := 𝓙                       hn
  rw [𝔎            1 m]
  clear hn
  induction m with
  | zero =>
    simp only [Nat.zero_add, 𝓮           , 𝓻            , mul_zero, add_zero, 𝕨              ,
      𝕙               , 𝔞           , one_mul]
    nlinarith
  | succ m ih =>
    have hdiff :
        ((1 + (1 - s ^ 2) * ((m + 1 : ℕ) : ℝ)) +
          2 * ∑ h ∈ 𝒬          1 (m + 2), s ^ h * (1 + (1 - s ^ 2) * ((m + 2 - h - 1 : ℕ) : ℝ))) -
        ((1 + (1 - s ^ 2) * (m : ℝ)) +
          2 * ∑ h ∈ 𝒬          1 (m + 1), s ^ h * (1 + (1 - s ^ 2) * ((m + 1 - h - 1 : ℕ) : ℝ))) =
        (1 + s) ^ 2 - 2 * s ^ (m + 2) := by
      rw [𝓱                       (by omega : 1 ≤ m + 1)]
      have hlast : m + 2 - (m + 1) - 1 = 0 := by omega
      rw [hlast]
      have hsub : (∑ h ∈ 𝒬          1 (m + 1), s ^ h * (1 + (1 - s ^ 2) * ((m + 2 - h - 1 : ℕ) : ℝ))) -
          (∑ h ∈ 𝒬          1 (m + 1), s ^ h * (1 + (1 - s ^ 2) * ((m + 1 - h - 1 : ℕ) : ℝ))) =
          ∑ h ∈ 𝒬          1 (m + 1), (s ^ h - s ^ (h + 2)) := by
        rw [← 𝒻                     ]
        refine 𝒞                rfl fun h hh => ?_
        rw [𝒰             ] at hh
        have hcast : ((m + 2 - h - 1 : ℕ) : ℝ) = ((m + 1 - h - 1 : ℕ) : ℝ) + 1 := by
          have : m + 2 - h - 1 = (m + 1 - h - 1) + 1 := by omega
          rw [this, 𝕐           , 𝔞           ]
        rw [hcast, pow_add]
        ring
      have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have ht := htel m
      simp only [𝓻            , mul_zero, add_zero, mul_one]
      linear_combination (1 - s ^ 2) * h1 + 2 * hsub + 2 * ht
    have hspow : 0 ≤ s ^ (m + 2) := pow_nonneg hs0 _
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 : m + 1 + 1 - 1 = m + 1 := by omega
    have h0 : m + 1 - 1 = m := by omega
    change (1 + (1 - s ^ 2) * ((m + 2 - 1 : ℕ) : ℝ)) +
        2 * ∑ h ∈ 𝒬          1 (m + 2), s ^ h * (1 + (1 - s ^ 2) * ((m + 2 - h - 1 : ℕ) : ℝ)) ≤
      ((m + 2 : ℕ) : ℝ) * (1 + s) ^ 2
    rw [show m + 2 - 1 = m + 1 by omega]
    rw [h0] at ih
    rw [hcast, add_mul, one_mul]
    linarith [hdiff, ih, hspow]

private lemma quad_form_le_of_entry_bound {n : ℕ} {K : ℕ → ℕ → ℝ} {q w g : ℕ → ℝ} {R : ℝ}
    (hqnn : ∀ i, 0 ≤ q i) (hwnn : ∀ h, 0 ≤ w h)
    (hK : ∀ i < n, ∀ j < n, K i j ≤ w (𝓗        i j) * 𝓏         (q i * q j))
    (hKnn : ∀ i < n, ∀ j < n, 0 ≤ K i j)
    (hR : w 0 + 2 * ∑ h ∈ 𝒬          1 n, w h ≤ R) :
    ∑ i ∈ 𝒜            n, ∑ j ∈ 𝒜            n, K i j * g i * g j ≤
      R * ∑ i ∈ 𝒜            n, q i * (g i) ^ 2 := by
  have hpair : ∀ i ∈ 𝒜            n, ∀ j ∈ 𝒜            n,
      K i j * g i * g j ≤
        (1 / 2 : ℝ) * w (𝓗        i j) * (q i * (g i) ^ 2 + q j * (g j) ^ 2) := by
    intro i hi j hj
    rw [𝒥               ] at hi hj
    have h1 : K i j * g i * g j ≤ K i j * |g i| * |g j| := by
      have habs : g i * g j ≤ |g i| * |g j| := by rw [← abs_mul]; exact le_abs_self _
      have := mul_le_mul_of_nonneg_left habs (hKnn i hi j hj)
      linarith
    have h2 : K i j * |g i| * |g j| ≤
        w (𝓗        i j) * ((𝓏         (q i) * |g i|) * (𝓏         (q j) * |g j|)) := by
      have hsq : 𝓏         (q i * q j) = 𝓏         (q i) * 𝓏         (q j) :=
        𝕬             (hqnn i) (q j)
      have := mul_le_mul_of_nonneg_right (hK i hi j hj) (mul_nonneg (abs_nonneg (g i)) (abs_nonneg (g j)))
      rw [hsq] at this
      linarith
    have hamgm : (𝓏         (q i) * |g i|) * (𝓏         (q j) * |g j|) ≤
        (1 / 2 : ℝ) * (q i * (g i) ^ 2 + q j * (g j) ^ 2) := by
      have hsq_nonneg : 0 ≤ (𝓏         (q i) * |g i| - 𝓏         (q j) * |g j|) ^ 2 := sq_nonneg _
      have hqi : (𝓏         (q i) * |g i|) ^ 2 = q i * (g i) ^ 2 := by
        rw [mul_pow, 𝔫            (hqnn i), sq_abs]
      have hqj : (𝓏         (q j) * |g j|) ^ 2 = q j * (g j) ^ 2 := by
        rw [mul_pow, 𝔫            (hqnn j), sq_abs]
      nlinarith
    calc K i j * g i * g j ≤ K i j * |g i| * |g j| := h1
      _ ≤ w (𝓗        i j) * ((𝓏         (q i) * |g i|) * (𝓏         (q j) * |g j|)) := h2
      _ ≤ w (𝓗        i j) * ((1 / 2 : ℝ) * (q i * (g i) ^ 2 + q j * (g j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hamgm (hwnn _)
      _ = (1 / 2 : ℝ) * w (𝓗        i j) * (q i * (g i) ^ 2 + q j * (g j) ^ 2) := by ring
  have hrow : ∀ i ∈ 𝒜            n,
      ∑ j ∈ 𝒜            n, w (𝓗        i j) ≤ w 0 + 2 * ∑ h ∈ 𝒬          1 n, w h := by
    intro i hi
    rw [𝒥               ] at hi
    have hsplit : (∑ j ∈ 𝒜            n, w (𝓗        i j)) =
        w 0 + (∑ j ∈ 𝒜            i, w (i - j)) + ∑ j ∈ 𝒬          (i + 1) n, w (j - i) := by
      have h1 : 𝒜            n = 𝒜            (i + 1) ∪ 𝒬          (i + 1) n := by
        ext x; simp only [𝒥               , 𝓥               , 𝒰             ]; omega
      have hdisj : Disjoint (𝒜            (i + 1)) (𝒬          (i + 1) n) := by
        rw [𝓠                   ]; intro x hx1 hx2
        simp only [𝒥               , 𝒰             ] at hx1 hx2; omega
      rw [h1, 𝔷                hdisj, 𝓁                    , Nat.dist_self]
      have hleft : ∑ j ∈ 𝒜            i, w (𝓗        i j) = ∑ j ∈ 𝒜            i, w (i - j) := by
        refine 𝒞                rfl fun j hj => ?_
        rw [𝒥               ] at hj
        rw [𝔧                           hj.le]
      have hright : ∑ j ∈ 𝒬          (i + 1) n, w (𝓗        i j) =
          ∑ j ∈ 𝒬          (i + 1) n, w (j - i) := by
        refine 𝒞                rfl fun j hj => ?_
        rw [𝒰             ] at hj
        rw [𝔬                     (by omega)]
      rw [hleft, hright]; ring
    rw [hsplit]
    have hL : ∑ j ∈ 𝒜            i, w (i - j) ≤ ∑ h ∈ 𝒬          1 n, w h := by
      have heq : ∑ j ∈ 𝒜            i, w (i - j) = ∑ h ∈ 𝒬          1 (i + 1), w h := by
        refine 𝓘              (fun j _ => i - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [𝒥               ] at hj; rw [𝒰             ]; omega
        · intro j1 hj1 j2 hj2 heq
          rw [𝒥               ] at hj1 hj2; omega
        · intro h hh; rw [𝒰             ] at hh
          exact ⟨i - h, 𝒥.mpr                (by omega), by omega⟩
        · intro _ _; rfl
      rw [heq]
      exact 𝓈                                     (𝓼                           (by omega)) fun _ _ _ => hwnn _
    have hR' : ∑ j ∈ 𝒬          (i + 1) n, w (j - i) ≤ ∑ h ∈ 𝒬          1 n, w h := by
      have heq : ∑ j ∈ 𝒬          (i + 1) n, w (j - i) = ∑ h ∈ 𝒬          1 (n - i), w h := by
        refine 𝓘              (fun j _ => j - i) ?_ ?_ ?_ ?_
        · intro j hj; rw [𝒰             ] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; rw [𝒰             ] at hj1 hj2; omega
        · intro h hh; rw [𝒰             ] at hh
          exact ⟨i + h, 𝒰.mpr              (by omega), by omega⟩
        · intro _ _; rfl
      rw [heq]
      exact 𝓈                                     (𝓼                           (by omega)) fun _ _ _ => hwnn _
    linarith
  calc (∑ i ∈ 𝒜            n, ∑ j ∈ 𝒜            n, K i j * g i * g j)
      ≤ ∑ i ∈ 𝒜            n, ∑ j ∈ 𝒜            n,
          (1 / 2 : ℝ) * w (𝓗        i j) * (q i * (g i) ^ 2 + q j * (g j) ^ 2) :=
        𝒿                 fun i hi => 𝒿                 fun j hj => hpair i hi j hj
    _ = ∑ i ∈ 𝒜            n, (∑ j ∈ 𝒜            n, w (𝓗        i j)) * (q i * (g i) ^ 2) := by
        have hexp : ∀ i j, (1 / 2 : ℝ) * w (𝓗        i j) * (q i * (g i) ^ 2 + q j * (g j) ^ 2) =
            (1 / 2 : ℝ) * (w (𝓗        i j) * (q i * (g i) ^ 2)) +
            (1 / 2 : ℝ) * (w (𝓗        i j) * (q j * (g j) ^ 2)) := fun _ _ => by ring
        simp_rw [hexp, 𝒩                     , ← 𝒦             ]
        have hsym : (∑ i ∈ 𝒜            n, ∑ j ∈ 𝒜            n, w (𝓗        i j) * (q j * (g j) ^ 2)) =
            ∑ i ∈ 𝒜            n, ∑ j ∈ 𝒜            n, w (𝓗        i j) * (q i * (g i) ^ 2) := by
          rw [𝒴              ]
          refine 𝒞                rfl fun i _ => 𝒞                rfl fun j _ => by rw [Nat.dist_comm]
        rw [hsym]
        simp_rw [← 𝒶             ]
        ring
    _ ≤ ∑ i ∈ 𝒜            n, R * (q i * (g i) ^ 2) := by
        refine 𝒿                 fun i hi =>
          mul_le_mul_of_nonneg_right ((hrow i hi).trans hR) (mul_nonneg (hqnn i) (sq_nonneg _))
    _ = R * ∑ i ∈ 𝒜            n, q i * (g i) ^ 2 := by rw [← 𝒦             ]

/-! ### Stage 4: Persistent regime (`0 < b + c ≤ 1`), Refresh-Skeleton & Theorem A.5 / A.8 / A.9 / A.11 -/

private def appendJoin : List ℕ → List ℕ
  | [] => [1]
  | [x] => [x + 1]
  | x :: xs => x :: appendJoin xs

private def appendCut (ls : List ℕ) : List ℕ := ls ++ [1]

private def comps : ℕ → Finset (List ℕ)
  | 0 => {[1]}
  | m + 1 => (comps m).image appendJoin ∪ (comps m).image appendCut

private lemma appendJoin_append_singleton (pre : List ℕ) (x : ℕ) :
    appendJoin (pre ++ [x]) = pre ++ [x + 1] := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      change a :: appendJoin ((b :: bs) ++ [x]) = a :: ((b :: bs) ++ [x + 1])
      rw [ih]

private lemma appendJoin_length {ls : List ℕ} (hne : ls ≠ []) :
    (appendJoin ls).length = ls.length := by
  have h := 𝓇                            hne
  rw [← h, appendJoin_append_singleton]
  simp

private lemma appendJoin_sum {ls : List ℕ} (hne : ls ≠ []) :
    (appendJoin ls).sum = ls.sum + 1 := by
  have h := 𝓇                            hne
  rw [← h, appendJoin_append_singleton]
  simp only [𝓧              , 𝓜                 ]
  omega

private lemma appendJoin_getElem {ls : List ℕ} (hne : ls ≠ []) (i : ℕ) (hi : i < ls.length) :
    (appendJoin ls)[i]'(by rw [appendJoin_length hne]; exact hi) =
      ls[i] + if i + 1 = ls.length then 1 else 0 := by
  have h := 𝓇                            hne
  set pre := ls.dropLast
  set x := ls.getLast hne
  have hlen : ls.length = pre.length + 1 := by
    conv_lhs => rw [← h]
    simp
  have hget_ls : ∀ j (hj : j < (pre ++ [x]).length),
      (pre ++ [x])[j] = if hlt : j < pre.length then pre[j] else x := by
    intro j hj
    by_cases hlt : j < pre.length
    · rw [dif_pos hlt, 𝔃                        hlt]
    · rw [dif_neg hlt, 𝔁                         (𝔟                hlt)]
      have heq : j - pre.length = 0 := by simp at hj; omega
      simp [heq]
  have hget_aj : ∀ j (hj : j < (pre ++ [x + 1]).length),
      (pre ++ [x + 1])[j] = if hlt : j < pre.length then pre[j] else x + 1 := by
    intro j hj
    by_cases hlt : j < pre.length
    · rw [dif_pos hlt, 𝔃                        hlt]
    · rw [dif_neg hlt, 𝔁                         (𝔟                hlt)]
      have heq : j - pre.length = 0 := by simp at hj; omega
      simp [heq]
  have h1 : (appendJoin ls)[i]'(by rw [appendJoin_length hne]; exact hi) =
      (pre ++ [x + 1])[i]'(by simp; omega) := by
    congr 1; rw [← h, appendJoin_append_singleton]
  have h2 : ls[i] = (pre ++ [x])[i]'(by simp; omega) := by
    congr 1; exact h.symm
  rw [h1, h2, hget_aj, hget_ls]
  by_cases hlt : i < pre.length
  · rw [dif_pos hlt, dif_pos hlt, if_neg (by omega), add_zero]
  · rw [dif_neg hlt, dif_neg hlt, if_pos (by omega)]

private lemma list_length_le_sum {ls : List ℕ} (hpos : ∀ x ∈ ls, 0 < x) :
    ls.length ≤ ls.sum := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    have ha : 0 < a := hpos a (by simp)
    have has : as.length ≤ as.sum := ih fun x hx => hpos x (by simp [hx])
    simp only [𝓭               , 𝓛            ]
    omega

private lemma mem_comps_iff : ∀ (m : ℕ) (ls : List ℕ),
    ls ∈ comps m ↔ ls.sum = m + 1 ∧ ∀ x ∈ ls, 0 < x := by
  intro m
  induction m with
  | zero =>
    intro ls
    simp only [comps, 𝓫                   ]
    constructor
    · rintro rfl; simp
    · rintro ⟨hsum, hpos⟩
      cases ls with
      | nil => simp at hsum
      | cons a as =>
        have ha : 0 < a := hpos a (by simp)
        simp only [𝓛            ] at hsum
        cases as with
        | nil =>
          simp only [𝕏           , add_zero] at hsum
          simp [hsum]
        | cons b bs =>
          have hb : 0 < b := hpos b (by simp)
          simp only [𝓛            ] at hsum
          omega
  | succ m ih =>
    intro ls
    simp only [comps, 𝓥               , 𝔹               , ih]
    constructor
    · rintro (⟨ls', ⟨hsum', hpos'⟩, rfl⟩ | ⟨ls', ⟨hsum', hpos'⟩, rfl⟩)
      · have hne : ls' ≠ [] := by intro h; rw [h] at hsum'; simp at hsum'
        refine ⟨by rw [appendJoin_sum hne, hsum'], ?_⟩
        rw [← 𝓇                            hne, appendJoin_append_singleton]
        intro x hx
        simp only [𝔏              , 𝔗                 ] at hx
        rcases hx with hx | rfl
        · exact hpos' x (𝔒                    ls' hx)
        · omega
      · refine ⟨by simp [appendCut, hsum'], ?_⟩
        intro x hx
        simp only [appendCut, 𝔏              , 𝔗                 ] at hx
        rcases hx with hx | rfl
        · exact hpos' x hx
        · omega
    · rintro ⟨hsum, hpos⟩
      have hne : ls ≠ [] := by intro h; rw [h] at hsum; simp at hsum
      have hsplit := 𝓇                            hne
      set pre := ls.dropLast
      set x := ls.getLast hne
      have hxpos : 0 < x := hpos x (𝕊                hne)
      have hpresum : pre.sum + x = m + 2 := by
        have := congrArg 𝕰        hsplit
        simp only [𝓧              , 𝓜                 ] at this
        omega
      by_cases hx1 : x = 1
      · right
        refine ⟨pre, ⟨by omega, fun y hy => hpos y (𝔒                    ls hy)⟩, ?_⟩
        rw [appendCut, ← hx1, hsplit]
      · left
        refine ⟨pre ++ [x - 1], ⟨by simp only [𝓧              , 𝓜                 ]; omega, ?_⟩, ?_⟩
        · intro y hy
          simp only [𝔏              , 𝔗                 ] at hy
          rcases hy with hy | rfl
          · exact hpos y (𝔒                    ls hy)
          · omega
        · rw [appendJoin_append_singleton, show x - 1 + 1 = x by omega, hsplit]

private lemma comps_ne_nil {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) : ls ≠ [] := by
  have hs := ((mem_comps_iff m ls).mp h).1
  intro hnil; rw [hnil] at hs; simp at hs

private lemma comps_length_pos {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) : 0 < ls.length :=
  𝓢                         (comps_ne_nil h)

private lemma comps_sum {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) : ls.sum = m + 1 :=
  ((mem_comps_iff m ls).mp h).1

private lemma comps_pos {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) : ∀ x ∈ ls, 0 < x :=
  ((mem_comps_iff m ls).mp h).2

private lemma comps_length_le_sum {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) : ls.length ≤ ls.sum :=
  list_length_le_sum (comps_pos h)

private lemma appendJoin_injOn (m : ℕ) : Set.InjOn appendJoin (comps m : Set (List ℕ)) := by
  intro ls1 h1 ls2 h2 heq
  have hne1 := comps_ne_nil (𝔤.mp              h1)
  have hne2 := comps_ne_nil (𝔤.mp              h2)
  have hs1 := 𝓇                            hne1
  have hs2 := 𝓇                            hne2
  rw [← hs1, ← hs2, appendJoin_append_singleton, appendJoin_append_singleton] at heq
  have hlen : ls1.dropLast.length = ls2.dropLast.length := by
    have := congrArg 𝔑           heq
    simp only [𝓉                 , 𝒹                    ] at this
    omega
  obtain ⟨hpre, hlast⟩ := 𝖄               heq hlen
  have hl : ls1.getLast hne1 = ls2.getLast hne2 := by
    have := congrArg (fun l => l.getD 0 0) hlast
    simp at this
    omega
  rw [← hs1, ← hs2, hpre, hl]

private lemma appendCut_inj : 𝕔                  appendCut := by
  intro ls1 ls2 heq
  exact (𝖃                    [1]).mp heq

private lemma comps_disjoint (m : ℕ) :
    Disjoint ((comps m).image appendJoin) ((comps m).image appendCut) := by
  rw [𝓠                   ]
  intro ls h1 h2
  rw [𝔹               ] at h1 h2
  obtain ⟨ls1, hls1, rfl⟩ := h1
  obtain ⟨ls2, _, heq⟩ := h2
  have hne1 := comps_ne_nil hls1
  have hpos1 : 0 < ls1.getLast hne1 := comps_pos hls1 _ (𝕊                hne1)
  have hs1 := 𝓇                            hne1
  rw [← hs1, appendJoin_append_singleton] at heq
  have hlast := congrArg (fun l => l.getLast?) heq
  simp only [appendCut, 𝕼                              _ (𝖂                _ _),
    𝕻                      , Option.some.injEq] at hlast
  omega

private lemma sum_comps_succ {α : Type*} [AddCommMonoid α] (m : ℕ) (F : List ℕ → α) :
    ∑ ls ∈ comps (m + 1), F ls =
      (∑ ls ∈ comps m, F (appendJoin ls)) + (∑ ls ∈ comps m, F (appendCut ls)) := by
  rw [comps, 𝔷                (comps_disjoint m),
    𝔜                (appendJoin_injOn m),
    𝔜                (fun _ _ _ _ h => appendCut_inj h)]

/-! ### Skeleton weights, block colorings, and Markov equivalence -/

private def skelWeight (γ ρ : ℝ) (ls : List ℕ) : ℝ :=
  ρ ^ (ls.sum - ls.length) * γ ^ (ls.length - 1)

private lemma skelWeight_nonneg {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (ls : List ℕ) :
    0 ≤ skelWeight γ ρ ls := by
  unfold skelWeight; positivity

private lemma skelWeight_appendJoin (γ ρ : ℝ) {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) :
    skelWeight γ ρ (appendJoin ls) = ρ * skelWeight γ ρ ls := by
  have hne := comps_ne_nil h
  have hle := comps_length_le_sum h
  unfold skelWeight
  rw [appendJoin_sum hne, appendJoin_length hne,
    show ls.sum + 1 - ls.length = (ls.sum - ls.length) + 1 by omega, pow_succ']
  ring

private lemma skelWeight_appendCut (γ ρ : ℝ) {m : ℕ} {ls : List ℕ} (h : ls ∈ comps m) :
    skelWeight γ ρ (appendCut ls) = γ * skelWeight γ ρ ls := by
  have hpos := comps_length_pos h
  unfold skelWeight appendCut
  simp only [𝓧              , 𝓜                 , 𝓉                 , 𝒹                    ]
  rw [show ls.sum + 1 - (ls.length + 1) = ls.sum - ls.length by omega,
    show ls.length + 1 - 1 = (ls.length - 1) + 1 by omega, pow_succ']
  ring

private def colWeight (π : Fin 2 → ℝ) (ls : List ℕ) (col : Fin ls.length → Fin 2) : ℝ :=
  ∏ r : Fin ls.length, π (col r)

private lemma colWeight_nonneg {π : Fin 2 → ℝ} (hπ : ∀ a, 0 ≤ π a) (ls : List ℕ)
    (col : Fin ls.length → Fin 2) : 0 ≤ colWeight π ls col :=
  𝔔                  fun r _ => hπ (col r)

private def colCount (ls : List ℕ) (col : Fin ls.length → Fin 2) : ℕ :=
  ∑ r : Fin ls.length, if col r = 1 then ls[r] else 0

private def lastCol (ls : List ℕ) (col : Fin ls.length → Fin 2) : Fin 2 :=
  if h : 0 < ls.length then col ⟨ls.length - 1, 𝕀          h 𝓽              ⟩ else 0

private def joinColEquiv {ls : List ℕ} (hne : ls ≠ []) :
    (Fin ls.length → Fin 2) ≃ (Fin (appendJoin ls).length → Fin 2) :=
  Equiv.arrowCongr (finCongr (appendJoin_length hne).symm) (Equiv.refl _)

private lemma colWeight_joinCol {π : Fin 2 → ℝ} {ls : List ℕ} (hne : ls ≠ [])
    (col : Fin ls.length → Fin 2) :
    colWeight π (appendJoin ls) (joinColEquiv hne col) = colWeight π ls col := by
  unfold colWeight
  rw [← (finCongr (appendJoin_length hne).symm).prod_comp]
  refine 𝓋                 rfl fun r _ => ?_
  simp [joinColEquiv]

private lemma lastCol_joinCol {ls : List ℕ} (hne : ls ≠ [])
    (col : Fin ls.length → Fin 2) :
    lastCol (appendJoin ls) (joinColEquiv hne col) = lastCol ls col := by
  have hpos : 0 < ls.length := 𝓢                         hne
  have hpos' : 0 < (appendJoin ls).length := by rw [appendJoin_length hne]; exact hpos
  simp only [lastCol, dif_pos hpos, dif_pos hpos', joinColEquiv, Equiv.arrowCongr_apply]
  apply congrArg col
  apply Fin.ext
  simp [appendJoin_length hne]

private lemma colCount_joinCol {ls : List ℕ} (hne : ls ≠ [])
    (col : Fin ls.length → Fin 2) :
    colCount (appendJoin ls) (joinColEquiv hne col) =
      colCount ls col + if lastCol ls col = 1 then 1 else 0 := by
  have hpos : 0 < ls.length := 𝓢                         hne
  unfold colCount
  rw [← (finCongr (appendJoin_length hne).symm).sum_comp]
  simp only [Fin.getElem_fin]
  have hterm : ∀ r : Fin ls.length,
      (if joinColEquiv hne col (finCongr (appendJoin_length hne).symm r) = 1
        then (appendJoin ls)[(finCongr (appendJoin_length hne).symm r : ℕ)] else 0) =
      (if col r = 1 then ls[(r : ℕ)] else 0) +
        (if (r : ℕ) + 1 = ls.length then (if col r = 1 then 1 else 0) else 0) := by
    intro r
    have h1 : joinColEquiv hne col (finCongr (appendJoin_length hne).symm r) = col r := by
      simp [joinColEquiv]
    rw [h1]
    have hget := appendJoin_getElem hne r.val r.isLt
    simp only [finCongr_apply, Fin.val_cast]
    rw [hget]
    by_cases hc : col r = 1 <;> by_cases hl : (r : ℕ) + 1 = ls.length <;> simp [hc, hl]
  rw [𝒞                rfl fun r _ => hterm r, 𝒩                     ]
  congr 1
  rw [𝒪                    ⟨ls.length - 1, 𝕀          hpos 𝓽              ⟩]
  · simp [lastCol, dif_pos hpos, show ls.length - 1 + 1 = ls.length by omega]
  · intro r _ hr
    have hne' : (r : ℕ) + 1 ≠ ls.length := by
      intro heq; exact hr (Fin.ext (by dsimp only; omega))
    simp [hne']
  · intro h; exact absurd (𝒯               _) h

private lemma joinCol_update {ls : List ℕ} (hne : ls ≠ [])
    (col : Fin ls.length → Fin 2) (r : Fin ls.length) (a : Fin 2) :
    𝒢               (joinColEquiv hne col) (finCongr (appendJoin_length hne).symm r) a =
      joinColEquiv hne (𝒢               col r a) := by
  funext i
  by_cases hi : i = finCongr (appendJoin_length hne).symm r
  · subst hi; simp [joinColEquiv]
  · have hi' : (finCongr (appendJoin_length hne).symm).symm i ≠ r := by
      intro h; exact hi (by rw [← h]; simp)
    simp only [joinColEquiv, Equiv.arrowCongr_apply, 𝕓                  , Equiv.refl_apply,
      𝒽                     hi, 𝒽                     hi']

private def snocCol (ls : List ℕ) (col : Fin ls.length → Fin 2) (e : Fin 2) :
    Fin (appendCut ls).length → Fin 2 :=
  fun i => if h : (i : ℕ) < ls.length then col ⟨i, h⟩ else e

private def cutColEquiv (ls : List ℕ) :
    (Fin ls.length → Fin 2) × Fin 2 ≃ (Fin (appendCut ls).length → Fin 2) where
  toFun p := snocCol ls p.1 p.2
  invFun col' :=
    (fun i => col' ⟨i.val, by rw [appendCut, 𝓉                 , 𝒹                    ]; exact 𝓪                 i.isLt⟩,
     col' ⟨ls.length, by simp [appendCut]⟩)
  left_inv p := by
    ext i
    · simp [snocCol, i.isLt]
    · simp [snocCol]
  right_inv col' := by
    funext i
    simp only [snocCol]
    by_cases h : (i : ℕ) < ls.length
    · rw [dif_pos h]
    · rw [dif_neg h]
      apply congrArg col'
      apply Fin.ext
      dsimp only
      have hi := i.isLt
      simp only [appendCut, 𝓉                 , 𝒹                    ] at hi
      omega

private lemma colWeight_snocCol (π : Fin 2 → ℝ) (ls : List ℕ)
    (col : Fin ls.length → Fin 2) (e : Fin 2) :
    colWeight π (appendCut ls) (snocCol ls col e) = colWeight π ls col * π e := by
  unfold colWeight
  have hlen : (appendCut ls).length = ls.length + 1 := by simp [appendCut]
  rw [← (finCongr hlen).symm.prod_comp, Fin.prod_univ_castSucc]
  congr 1
  · refine 𝓋                 rfl fun r _ => ?_
    simp [snocCol, r.isLt]
  · simp [snocCol]

private lemma lastCol_snocCol (ls : List ℕ) (col : Fin ls.length → Fin 2) (e : Fin 2) :
    lastCol (appendCut ls) (snocCol ls col e) = e := by
  have hlen : (appendCut ls).length = ls.length + 1 := by simp [appendCut]
  simp [lastCol, snocCol, hlen]

private lemma colCount_snocCol (ls : List ℕ) (col : Fin ls.length → Fin 2) (e : Fin 2) :
    colCount (appendCut ls) (snocCol ls col e) = colCount ls col + if e = 1 then 1 else 0 := by
  unfold colCount
  have hlen : (appendCut ls).length = ls.length + 1 := by simp [appendCut]
  rw [← (finCongr hlen).symm.sum_comp, Fin.sum_univ_castSucc]
  simp only [Fin.getElem_fin, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last]
  congr 1
  · refine 𝒞                rfl fun r _ => ?_
    have hc : snocCol ls col e (Fin.cast hlen.symm r.castSucc) = col r := by
      simp [snocCol, r.isLt]
    rw [hc]
    simp only [appendCut, 𝔃                        r.isLt]
  · have hc : snocCol ls col e (Fin.cast hlen.symm (Fin.last ls.length)) = e := by
      simp [snocCol]
    rw [hc]
    simp only [appendCut, 𝔁                         le_rfl, 𝓮           , 𝓖                     ]

private lemma snocCol_update_left (ls : List ℕ) (col : Fin ls.length → Fin 2) (e : Fin 2)
    (r : Fin ls.length) (a : Fin 2) :
    𝒢               (snocCol ls col e)
      ⟨r.val, by rw [appendCut, 𝓉                 , 𝒹                    ]; exact 𝓪                 r.isLt⟩ a =
      snocCol ls (𝒢               col r a) e := by
  funext i
  by_cases hi : (i : ℕ) < ls.length
  · by_cases hir : (i : ℕ) = r.val
    · have h1 : i = ⟨r.val, by rw [appendCut, 𝓉                 , 𝒹                    ]; exact 𝓪                 r.isLt⟩ :=
        Fin.ext hir
      simp only [h1, 𝓩                   , snocCol, dif_pos r.isLt]
    · have h1 : i ≠ ⟨r.val, by rw [appendCut, 𝓉                 , 𝒹                    ]; exact 𝓪                 r.isLt⟩ :=
        fun h => hir (congrArg Fin.val h)
      have h2 : (⟨i.val, hi⟩ : Fin ls.length) ≠ r := fun h => hir (congrArg Fin.val h)
      simp only [𝒽                     h1, snocCol, dif_pos hi, 𝒽                     h2]
  · have h1 : i ≠ ⟨r.val, by rw [appendCut, 𝓉                 , 𝒹                    ]; exact 𝓪                 r.isLt⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := r.isLt; omega
    simp only [𝒽                     h1, snocCol, dif_neg hi]

private lemma snocCol_update_last (ls : List ℕ) (col : Fin ls.length → Fin 2) (e a : Fin 2) :
    𝒢               (snocCol ls col e) ⟨ls.length, by simp [appendCut]⟩ a =
      snocCol ls col a := by
  funext i
  by_cases hi : (i : ℕ) < ls.length
  · have h1 : i ≠ ⟨ls.length, by simp [appendCut]⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [𝒽                     h1, snocCol, dif_pos hi]
  · have hlen := i.isLt
    simp only [appendCut, 𝓉                 , 𝒹                    ] at hlen
    have h1 : i = ⟨ls.length, by simp [appendCut]⟩ := Fin.ext (by dsimp only; omega)
    simp only [h1, 𝓩                   , snocCol, lt_self_iff_false, ↓reduceDIte]

private def expectComp (γ ρ : ℝ) (π : Fin 2 → ℝ) (m : ℕ) (F : ℕ → Fin 2 → ℝ) : ℝ :=
  ∑ ls ∈ comps m, skelWeight γ ρ ls *
    ∑ col : Fin ls.length → Fin 2, colWeight π ls col * F (colCount ls col) (lastCol ls col)

private lemma expectComp_succ (γ ρ : ℝ) (π : Fin 2 → ℝ) (m : ℕ) (F : ℕ → Fin 2 → ℝ) :
    expectComp γ ρ π (m + 1) F =
      expectComp γ ρ π m (fun k y =>
        ρ * F (k + if y = 1 then 1 else 0) y + γ * (π 0 * F k 0 + π 1 * F (k + 1) 1)) := by
  unfold expectComp
  rw [sum_comps_succ, ← 𝒩                     ]
  refine 𝒞                rfl fun ls hls => ?_
  have hne := comps_ne_nil hls
  rw [skelWeight_appendJoin γ ρ hls, skelWeight_appendCut γ ρ hls]
  have hJ : (∑ col : Fin (appendJoin ls).length → Fin 2,
        colWeight π (appendJoin ls) col * F (colCount (appendJoin ls) col) (lastCol (appendJoin ls) col)) =
      ∑ col : Fin ls.length → Fin 2,
        colWeight π ls col * F (colCount ls col + if lastCol ls col = 1 then 1 else 0) (lastCol ls col) := by
    rw [← (joinColEquiv hne).sum_comp]
    refine 𝒞                rfl fun col _ => ?_
    rw [colWeight_joinCol hne, colCount_joinCol hne, lastCol_joinCol hne]
  have hC : (∑ col : Fin (appendCut ls).length → Fin 2,
        colWeight π (appendCut ls) col * F (colCount (appendCut ls) col) (lastCol (appendCut ls) col)) =
      ∑ col : Fin ls.length → Fin 2,
        colWeight π ls col * (π 0 * F (colCount ls col) 0 + π 1 * F (colCount ls col + 1) 1) := by
    rw [← (cutColEquiv ls).sum_comp, 𝓀                    ]
    refine 𝒞                rfl fun col _ => ?_
    simp only [cutColEquiv, Equiv.coe_fn_mk, Fin.sum_univ_two, colWeight_snocCol,
      colCount_snocCol, lastCol_snocCol, Fin.zero_ne_one, ↓reduceIte, add_zero]
    ring
  rw [hJ, hC]
  have hrhs :
      (∑ col : Fin ls.length → Fin 2,
        colWeight π ls col *
          (ρ * F (colCount ls col + if lastCol ls col = 1 then 1 else 0) (lastCol ls col) +
           γ * (π 0 * F (colCount ls col) 0 + π 1 * F (colCount ls col + 1) 1))) =
      ρ * (∑ col : Fin ls.length → Fin 2,
        colWeight π ls col * F (colCount ls col + if lastCol ls col = 1 then 1 else 0) (lastCol ls col)) +
      γ * (∑ col : Fin ls.length → Fin 2,
        colWeight π ls col * (π 0 * F (colCount ls col) 0 + π 1 * F (colCount ls col + 1) 1)) := by
    simp_rw [𝒦             , ← 𝒩                     ]
    refine 𝒞                rfl fun col _ => by ring
  rw [hrhs]
  ring

private lemma sum_fin1_fun (h : (Fin 1 → Fin 2) → ℝ) :
    (∑ col : Fin 1 → Fin 2, h col) = h (fun _ => 0) + h (fun _ => 1) := by
  let e : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
  rw [← e.sum_comp, Fin.sum_univ_two]
  rfl

private lemma expectComp_eq_pathWeight {b c : ℝ} (hγ : b + c ≠ 0) :
    ∀ (m : ℕ) (F : ℕ → Fin 2 → ℝ),
      expectComp (b + c) (1 - b - c) (mkPi b c) m F =
        ∑ w : BinPath m, pathWeight (mkKernel b c) (mkPi b c) w * F (count1 w) (w (Fin.last m)) := by
  intro m
  induction m with
  | zero =>
    intro F
    unfold expectComp
    simp only [comps, 𝔐                   , skelWeight, 𝓜                 , 𝒹                    ,
      𝓮           , pow_zero, mul_one, one_mul]
    change (∑ col : Fin 1 → Fin 2, colWeight (mkPi b c) [1] col * F (colCount [1] col) (lastCol [1] col)) =
      ∑ w : Fin 1 → Fin 2, pathWeight (mkKernel b c) (mkPi b c) w * F (count1 w) (w (Fin.last 0))
    rw [sum_fin1_fun, sum_fin1_fun]
    simp only [colWeight, colCount, lastCol, pathWeight, count1_eq_sum, 𝒹                    ,
      Fin.prod_univ_one, Fin.sum_univ_one, 𝓽              , ↓reduceDIte,
      𝓹                   , 𝔀                , mul_one, Fin.getElem_fin, Fin.val_zero,
      𝓖                     , Fin.zero_ne_one, ↓reduceIte]
  | succ m ih =>
    intro F
    rw [expectComp_succ, ih]
    rw [← (pathSnocEquiv m).sum_comp, 𝓀                    ]
    refine 𝒞                rfl fun w _ => ?_
    simp only [pathSnocEquiv, Equiv.coe_fn_mk, pathWeight_snoc, snocPath_last]
    have hcnt : ∀ e : Fin 2, count1 (snocPath w e) = count1 w + if e = 1 then 1 else 0 := by
      intro e
      simp only [count1_eq_sum]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine 𝒞                rfl fun i _ => by rw [snocPath_castSucc]
      · rw [snocPath_last]
    simp_rw [hcnt, Fin.sum_univ_two]
    simp only [Fin.zero_ne_one, ↓reduceIte, add_zero]
    rcases fin2_cases (w (Fin.last m)) with hw | hw <;> rw [hw]
    · simp only [Fin.zero_ne_one, ↓reduceIte, add_zero, mkKernel, mkPi,
        𝒲                   , 𝒸                  ]
      field_simp [hγ]; ring
    · simp only [↓reduceIte, mkKernel, mkPi, 𝒲                   , 𝒸                  ]
      field_simp [hγ]; ring

private lemma expectComp_const {γ ρ : ℝ} {π : Fin 2 → ℝ}
    (hγρ : ρ + γ = 1) (hπs : π 0 + π 1 = 1) :
    ∀ (m : ℕ) (c : ℝ), expectComp γ ρ π m (fun _ _ => c) = c := by
  intro m c
  induction m with
  | zero =>
    unfold expectComp
    simp only [comps, 𝔐                   , skelWeight, 𝓜                 , 𝒹                    ,
      𝓮           , pow_zero, mul_one, one_mul]
    change (∑ col : Fin 1 → Fin 2, colWeight π [1] col * c) = c
    rw [sum_fin1_fun]
    simp only [colWeight, 𝒹                    , Fin.prod_univ_one]
    linear_combination c * hπs
  | succ m ih =>
    rw [expectComp_succ]
    have hconst : (fun (_ : ℕ) (_ : Fin 2) => ρ * c + γ * (π 0 * c + π 1 * c)) = fun _ _ => c := by
      funext _ _
      linear_combination c * hγρ + γ * c * hπs
    rw [hconst, ih]

/-! ### Theorem A.5: Annealed refresh-block Poincaré inequality -/

private def varComp (γ ρ : ℝ) (π : Fin 2 → ℝ) (m : ℕ) (F : ℕ → Fin 2 → ℝ) : ℝ :=
  expectComp γ ρ π m (fun k y => (F k y - expectComp γ ρ π m F) ^ 2)

private def blockEnergy (γ ρ : ℝ) (π : Fin 2 → ℝ) (m : ℕ) (F : ℕ → Fin 2 → ℝ) : ℝ :=
  ∑ ls ∈ comps m, skelWeight γ ρ ls *
    ∑ r : Fin ls.length,
      ∑ col : Fin ls.length → Fin 2, colWeight π ls col *
        (π 0 * π 1 * (F (colCount ls (𝒢               col r 1)) (lastCol ls (𝒢               col r 1)) -
                      F (colCount ls (𝒢               col r 0)) (lastCol ls (𝒢               col r 0))) ^ 2)

private lemma law_of_total_var_step {γ ρ π0 π1 a b0 b1 μ : ℝ}
    (hγρ : ρ + γ = 1) (hπs : π0 + π1 = 1) :
    let g := ρ * a + γ * (π0 * b0 + π1 * b1)
    ρ * (a - μ) ^ 2 + γ * (π0 * (b0 - μ) ^ 2 + π1 * (b1 - μ) ^ 2) =
      (g - μ) ^ 2 + (ρ * (a - g) ^ 2 + γ * (π0 * (b0 - g) ^ 2 + π1 * (b1 - g) ^ 2)) := by
  intro g
  dsimp only [g]
  have hρ' : ρ = 1 - γ := by linarith
  have hπ1' : π1 = 1 - π0 := by linarith
  rw [hρ', hπ1']; ring

private lemma jensen_three {γ ρ π0 π1 A B0 B1 : ℝ}
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hπ0 : 0 ≤ π0) (hπ1 : 0 ≤ π1)
    (hγρ : ρ + γ = 1) (hπs : π0 + π1 = 1) :
    (ρ * A + γ * (π0 * B0 + π1 * B1)) ^ 2 ≤
      ρ * A ^ 2 + γ * (π0 * B0 ^ 2 + π1 * B1 ^ 2) := by
  have hdiff : ρ * A ^ 2 + γ * (π0 * B0 ^ 2 + π1 * B1 ^ 2) -
      (ρ * A + γ * (π0 * B0 + π1 * B1)) ^ 2 =
      ρ * γ * π0 * (A - B0) ^ 2 + ρ * γ * π1 * (A - B1) ^ 2 +
      γ ^ 2 * π0 * π1 * (B0 - B1) ^ 2 := by
    have hρ' : ρ = 1 - γ := by linarith
    have hπ1' : π1 = 1 - π0 := by linarith
    rw [hρ', hπ1']; ring
  have hnn : 0 ≤ ρ * γ * π0 * (A - B0) ^ 2 + ρ * γ * π1 * (A - B1) ^ 2 +
      γ ^ 2 * π0 * π1 * (B0 - B1) ^ 2 := by positivity
  linarith

private lemma eq_A27_helper {γ ρ π0 π1 a0 a1 b0 b1 : ℝ}
    (hγρ : ρ + γ = 1) (hπs : π0 + π1 = 1) :
    let g0 := ρ * a0 + γ * (π0 * a0 + π1 * a1)
    let g1 := ρ * b1 + γ * (π0 * b0 + π1 * b1)
    let v0 := ρ * (a0 - g0) ^ 2 + γ * (π0 * (a0 - g0) ^ 2 + π1 * (a1 - g0) ^ 2)
    let v1 := ρ * (b1 - g1) ^ 2 + γ * (π0 * (b0 - g1) ^ 2 + π1 * (b1 - g1) ^ 2)
    π0 * π1 * (g1 - g0) ^ 2 + (π0 * v0 + π1 * v1) ≤
      ρ * (π0 * π1 * (b1 - a0) ^ 2) +
      γ * (π0 * (π0 * π1 * (b0 - a0) ^ 2) + π1 * (π0 * π1 * (b1 - a1) ^ 2)) +
      γ * (π0 * (π0 * π1 * (a1 - a0) ^ 2) + π1 * (π0 * π1 * (b1 - b0) ^ 2)) := by
  intro g0 g1 v0 v1
  have hident :
      (ρ * (π0 * π1 * (b1 - a0) ^ 2) +
       γ * (π0 * (π0 * π1 * (b0 - a0) ^ 2) + π1 * (π0 * π1 * (b1 - a1) ^ 2)) +
       γ * (π0 * (π0 * π1 * (a1 - a0) ^ 2) + π1 * (π0 * π1 * (b1 - b0) ^ 2))) -
      (π0 * π1 * (g1 - g0) ^ 2 + (π0 * v0 + π1 * v1)) =
      γ ^ 2 * π0 ^ 2 * π1 ^ 2 * (a0 - a1 - b0 + b1) ^ 2 := by
    dsimp only [g0, g1, v0, v1]
    have hρ' : ρ = 1 - γ := by linarith
    have hπ1' : π1 = 1 - π0 := by linarith
    rw [hρ', hπ1']; ring
  have hnn : 0 ≤ γ ^ 2 * π0 ^ 2 * π1 ^ 2 * (a0 - a1 - b0 + b1) ^ 2 := by positivity
  linarith

private lemma colWeight_update_swap (π : Fin 2 → ℝ) (ls : List ℕ)
    (col : Fin ls.length → Fin 2) (r : Fin ls.length) (a : Fin 2) :
    colWeight π ls (𝒢               col r a) * π (col r) =
      colWeight π ls col * π a := by
  unfold colWeight
  rw [← 𝔈                     _ _ (𝒯               r),
    ← 𝔈                     _ (fun s => π (col s)) (𝒯               r)]
  have hprod : (∏ s ∈ 𝓑.erase           r, π (𝒢               col r a s)) =
      ∏ s ∈ 𝓑.erase           r, π (col s) := by
    refine 𝓋                 rfl fun s hs => ?_
    rw [𝒽                     (𝔇                      hs)]
  rw [𝓩                   , hprod]
  ring

private lemma sum_colWeight_avg_coord {π : Fin 2 → ℝ} (hπs : π 0 + π 1 = 1)
    (ls : List ℕ) (r : Fin ls.length) (h : (Fin ls.length → Fin 2) → ℝ) :
    (∑ col : Fin ls.length → Fin 2, colWeight π ls col * h col) =
      ∑ col : Fin ls.length → Fin 2, colWeight π ls col *
        (π 0 * h (𝒢               col r 0) + π 1 * h (𝒢               col r 1)) := by
  let flip : (Fin ls.length → Fin 2) → (Fin ls.length → Fin 2) :=
    fun col => 𝒢               col r (if col r = 0 then 1 else 0)
  have hflip_inv : 𝔪                   flip := by
    intro col
    funext s
    by_cases hs : s = r
    · subst hs
      rcases fin2_cases (col s) with h | h <;> simp [flip, h]
    · simp [flip, 𝒢              , hs]
  let flipEquiv : (Fin ls.length → Fin 2) ≃ (Fin ls.length → Fin 2) :=
    𝔪.toPerm                   flip hflip_inv
  have hpart : ∀ a : Fin 2,
      (∑ col : Fin ls.length → Fin 2, colWeight π ls col * (π a * h (𝒢               col r a))) =
      ∑ col : Fin ls.length → Fin 2, if col r = a then colWeight π ls col * h col else 0 := by
    intro a
    let b : Fin 2 := if a = 0 then 1 else 0
    have hab : a ≠ b := by rcases fin2_cases a with rfl | rfl <;> decide
    have hsum_ab : π a + π b = 1 := by
      rcases fin2_cases a with rfl | rfl
      · simpa [b] using hπs
      · simp only [b, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; linarith
    have hsplit : ∀ col : Fin ls.length → Fin 2,
        colWeight π ls col * (π a * h (𝒢               col r a)) =
        (if col r = a then colWeight π ls col * (π a * h col) else 0) +
        (if col r = b then colWeight π ls col * (π a * h (𝒢               col r a)) else 0) := by
      intro col
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases (col r) with hcr | hcr
      · have hu : 𝒢               col r 0 = col := by
          funext s; by_cases hs : s = r
          · subst hs; simp [hcr]
          · simp [𝒽                     hs]
        simp [b, hcr, hu]
      · simp [b, hcr]
      · simp [b, hcr]
      · have hu : 𝒢               col r 1 = col := by
          funext s; by_cases hs : s = r
          · subst hs; simp [hcr]
          · simp [𝒽                     hs]
        simp [b, hcr, hu]
    rw [𝒞                rfl fun col _ => hsplit col, 𝒩                     ]
    have hsecond :
        (∑ col : Fin ls.length → Fin 2,
          if col r = b then colWeight π ls col * (π a * h (𝒢               col r a)) else 0) =
        ∑ col : Fin ls.length → Fin 2,
          if col r = a then colWeight π ls col * (π b * h col) else 0 := by
      rw [← flipEquiv.sum_comp]
      refine 𝒞                rfl fun col _ => ?_
      have hflip_r : flipEquiv col r = if col r = 0 then 1 else 0 := by simp [flipEquiv, flip]
      have hiff : flipEquiv col r = b ↔ col r = a := by
        rw [hflip_r]
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases (col r) with hcr | hcr <;>
          simp [b, hcr]
      by_cases hca : col r = a
      · rw [if_pos (hiff.mpr hca), if_pos hca]
        have hupd : 𝒢               (flipEquiv col) r a = col := by
          funext s
          by_cases hs : s = r
          · subst hs; simp [hca]
          · simp [flipEquiv, flip, 𝒢              , hs]
        rw [hupd]
        have hcw := colWeight_update_swap π ls (flipEquiv col) r a
        rw [hupd, hiff.mpr hca] at hcw
        linear_combination h (col) * hcw.symm
      · rw [if_neg (fun h => hca (hiff.mp h)), if_neg hca]
    rw [hsecond, ← 𝒩                     ]
    refine 𝒞                rfl fun col _ => ?_
    by_cases hca : col r = a
    · rw [if_pos hca, if_pos hca, if_pos hca]
      linear_combination colWeight π ls col * h col * hsum_ab
    · simp [hca]
  simp_rw [mul_add, 𝒩                     ]
  rw [hpart 0, hpart 1, ← 𝒩                     ]
  refine 𝒞                rfl fun col _ => ?_
  rcases fin2_cases (col r) with h | h <;> simp [h]

private lemma annealed_block_poincare {γ ρ : ℝ} {π : Fin 2 → ℝ}
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hγρ : ρ + γ = 1)
    (hπ0 : 0 ≤ π 0) (hπ1 : 0 ≤ π 1) (hπs : π 0 + π 1 = 1) :
    ∀ (m : ℕ) (F : ℕ → Fin 2 → ℝ),
      varComp γ ρ π m F ≤ blockEnergy γ ρ π m F := by
  have hπnn : ∀ a : Fin 2, 0 ≤ π a := fun a => by rcases fin2_cases a with rfl | rfl <;> assumption
  intro m
  induction m with
  | zero =>
    intro F
    unfold varComp blockEnergy expectComp
    simp only [comps, 𝔐                   , skelWeight, 𝓜                 , 𝒹                    ,
      𝓮           , pow_zero, mul_one, one_mul, Fin.sum_univ_one]
    change (∑ col : Fin 1 → Fin 2, colWeight π [1] col *
        (F (colCount [1] col) (lastCol [1] col) -
          ∑ c2 : Fin 1 → Fin 2, colWeight π [1] c2 * F (colCount [1] c2) (lastCol [1] c2)) ^ 2) ≤
      ∑ col : Fin 1 → Fin 2, colWeight π [1] col * (π 0 * π 1 *
        (F (colCount [1] (𝒢               col 0 1)) (lastCol [1] (𝒢               col 0 1)) -
         F (colCount [1] (𝒢               col 0 0)) (lastCol [1] (𝒢               col 0 0))) ^ 2)
    rw [sum_fin1_fun, sum_fin1_fun, sum_fin1_fun]
    simp only [colWeight, colCount, lastCol, 𝒹                    , Fin.prod_univ_one,
      Fin.sum_univ_one, 𝓽              , ↓reduceDIte, 𝓮           , Fin.mk_zero, Fin.getElem_fin,
      Fin.val_zero, 𝓖                     , Fin.zero_ne_one, ↓reduceIte, 𝓩                   ]
    have hident :
        π 0 * (F 0 0 - (π 0 * F 0 0 + π 1 * F 1 1)) ^ 2 +
        π 1 * (F 1 1 - (π 0 * F 0 0 + π 1 * F 1 1)) ^ 2 =
        π 0 * (π 0 * π 1 * (F 1 1 - F 0 0) ^ 2) +
        π 1 * (π 0 * π 1 * (F 1 1 - F 0 0) ^ 2) := by
      have hπ1' : π 1 = 1 - π 0 := by linarith
      rw [hπ1']; ring
    linarith
  | succ m ih =>
    intro F
    let G : ℕ → Fin 2 → ℝ := fun k y =>
      ρ * F (k + if y = 1 then 1 else 0) y + γ * (π 0 * F k 0 + π 1 * F (k + 1) 1)
    let condVar : ℕ → Fin 2 → ℝ := fun k y =>
      ρ * (F (k + if y = 1 then 1 else 0) y - G k y) ^ 2 +
      γ * (π 0 * (F k 0 - G k y) ^ 2 + π 1 * (F (k + 1) 1 - G k y) ^ 2)
    have hmean : expectComp γ ρ π (m + 1) F = expectComp γ ρ π m G := expectComp_succ γ ρ π m F
    have hltv : varComp γ ρ π (m + 1) F = varComp γ ρ π m G + expectComp γ ρ π m condVar := by
      unfold varComp
      rw [hmean, expectComp_succ]
      have hpt : ∀ k y,
          ρ * (F (k + if y = 1 then 1 else 0) y - expectComp γ ρ π m G) ^ 2 +
          γ * (π 0 * (F k 0 - expectComp γ ρ π m G) ^ 2 +
               π 1 * (F (k + 1) 1 - expectComp γ ρ π m G) ^ 2) =
          (G k y - expectComp γ ρ π m G) ^ 2 + condVar k y := fun k y =>
        law_of_total_var_step hγρ hπs
      simp_rw [hpt]
      unfold expectComp
      simp_rw [mul_add, 𝒩                     , mul_add, 𝒩                     ]
    rw [hltv]
    refine (add_le_add (ih G) le_rfl).trans ?_
    unfold blockEnergy expectComp
    rw [sum_comps_succ, ← 𝒩                     , ← 𝒩                     ]
    refine 𝒿                 fun ls hls => ?_
    have hne := comps_ne_nil hls
    have hpos := comps_length_pos hls
    rw [skelWeight_appendJoin γ ρ hls, skelWeight_appendCut γ ρ hls]
    have hsw : 0 ≤ skelWeight γ ρ ls := skelWeight_nonneg hγ hρ ls
    rw [show skelWeight γ ρ ls * (∑ r : Fin ls.length, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 * (G (colCount ls (𝒢               col r 1))
            (lastCol ls (𝒢               col r 1)) -
            G (colCount ls (𝒢               col r 0))
            (lastCol ls (𝒢               col r 0))) ^ 2)) +
        skelWeight γ ρ ls * (∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * condVar (colCount ls col) (lastCol ls col)) =
        skelWeight γ ρ ls * ((∑ r : Fin ls.length, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 * (G (colCount ls (𝒢               col r 1))
            (lastCol ls (𝒢               col r 1)) -
            G (colCount ls (𝒢               col r 0))
            (lastCol ls (𝒢               col r 0))) ^ 2)) +
          ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * condVar (colCount ls col) (lastCol ls col)) by ring]
    rw [show ρ * skelWeight γ ρ ls * (∑ r : Fin (appendJoin ls).length, ∑ col : Fin (appendJoin ls).length → Fin 2,
          colWeight π (appendJoin ls) col * (π 0 * π 1 *
            (F (colCount (appendJoin ls) (𝒢               col r 1)) (lastCol (appendJoin ls) (𝒢               col r 1)) -
             F (colCount (appendJoin ls) (𝒢               col r 0)) (lastCol (appendJoin ls) (𝒢               col r 0))) ^ 2)) +
        γ * skelWeight γ ρ ls * (∑ r : Fin (appendCut ls).length, ∑ col : Fin (appendCut ls).length → Fin 2,
          colWeight π (appendCut ls) col * (π 0 * π 1 *
            (F (colCount (appendCut ls) (𝒢               col r 1)) (lastCol (appendCut ls) (𝒢               col r 1)) -
             F (colCount (appendCut ls) (𝒢               col r 0)) (lastCol (appendCut ls) (𝒢               col r 0))) ^ 2)) =
        skelWeight γ ρ ls * (ρ * (∑ r : Fin (appendJoin ls).length, ∑ col : Fin (appendJoin ls).length → Fin 2,
          colWeight π (appendJoin ls) col * (π 0 * π 1 *
            (F (colCount (appendJoin ls) (𝒢               col r 1)) (lastCol (appendJoin ls) (𝒢               col r 1)) -
             F (colCount (appendJoin ls) (𝒢               col r 0)) (lastCol (appendJoin ls) (𝒢               col r 0))) ^ 2)) +
        γ * (∑ r : Fin (appendCut ls).length, ∑ col : Fin (appendCut ls).length → Fin 2,
          colWeight π (appendCut ls) col * (π 0 * π 1 *
            (F (colCount (appendCut ls) (𝒢               col r 1)) (lastCol (appendCut ls) (𝒢               col r 1)) -
             F (colCount (appendCut ls) (𝒢               col r 0)) (lastCol (appendCut ls) (𝒢               col r 0))) ^ 2))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hsw
    -- Rewrite appendJoin block sum over Fin ls.length
    have hJsum : (∑ r : Fin (appendJoin ls).length, ∑ col : Fin (appendJoin ls).length → Fin 2,
          colWeight π (appendJoin ls) col * (π 0 * π 1 *
            (F (colCount (appendJoin ls) (𝒢               col r 1)) (lastCol (appendJoin ls) (𝒢               col r 1)) -
             F (colCount (appendJoin ls) (𝒢               col r 0)) (lastCol (appendJoin ls) (𝒢               col r 0))) ^ 2)) =
        ∑ r : Fin ls.length, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 *
            (F (colCount ls (𝒢               col r 1) + if lastCol ls (𝒢               col r 1) = 1 then 1 else 0)
               (lastCol ls (𝒢               col r 1)) -
             F (colCount ls (𝒢               col r 0) + if lastCol ls (𝒢               col r 0) = 1 then 1 else 0)
               (lastCol ls (𝒢               col r 0))) ^ 2) := by
      rw [← (finCongr (appendJoin_length hne).symm).sum_comp]
      refine 𝒞                rfl fun r _ => ?_
      rw [← (joinColEquiv hne).sum_comp]
      refine 𝒞                rfl fun col _ => ?_
      rw [colWeight_joinCol hne, joinCol_update hne, joinCol_update hne,
        colCount_joinCol hne, colCount_joinCol hne, lastCol_joinCol hne, lastCol_joinCol hne]
    -- Rewrite appendCut block sum into Fin ls.length + new last block
    have hCsum : (∑ r : Fin (appendCut ls).length, ∑ col : Fin (appendCut ls).length → Fin 2,
          colWeight π (appendCut ls) col * (π 0 * π 1 *
            (F (colCount (appendCut ls) (𝒢               col r 1)) (lastCol (appendCut ls) (𝒢               col r 1)) -
             F (colCount (appendCut ls) (𝒢               col r 0)) (lastCol (appendCut ls) (𝒢               col r 0))) ^ 2)) =
        (∑ r : Fin ls.length, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (
            π 0 * (π 0 * π 1 * (F (colCount ls (𝒢               col r 1)) 0 -
                                F (colCount ls (𝒢               col r 0)) 0) ^ 2) +
            π 1 * (π 0 * π 1 * (F (colCount ls (𝒢               col r 1) + 1) 1 -
                                F (colCount ls (𝒢               col r 0) + 1) 1) ^ 2))) +
        ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 * (F (colCount ls col + 1) 1 - F (colCount ls col) 0) ^ 2) := by
      have hlen : (appendCut ls).length = ls.length + 1 := by simp [appendCut]
      rw [← (finCongr hlen).symm.sum_comp, Fin.sum_univ_castSucc]
      congr 1
      · refine 𝒞                rfl fun r _ => ?_
        rw [← (cutColEquiv ls).sum_comp, 𝓀                    ]
        refine 𝒞                rfl fun col _ => ?_
        simp only [cutColEquiv, Equiv.coe_fn_mk, Fin.sum_univ_two, colWeight_snocCol]
        have hr_eq : (finCongr hlen).symm r.castSucc =
            ⟨r.val, by rw [appendCut, 𝓉                 , 𝒹                    ]; exact 𝓪                 r.isLt⟩ :=
          Fin.ext rfl
        rw [hr_eq, snocCol_update_left, snocCol_update_left, snocCol_update_left, snocCol_update_left,
          colCount_snocCol, colCount_snocCol, colCount_snocCol, colCount_snocCol,
          lastCol_snocCol, lastCol_snocCol, lastCol_snocCol, lastCol_snocCol]
        simp only [Fin.zero_ne_one, ↓reduceIte, add_zero]
        ring
      · rw [← (cutColEquiv ls).sum_comp, 𝓀                    ]
        refine 𝒞                rfl fun col _ => ?_
        simp only [cutColEquiv, Equiv.coe_fn_mk, Fin.sum_univ_two, colWeight_snocCol]
        have hlast_eq : (finCongr hlen).symm (Fin.last ls.length) = ⟨ls.length, by simp [appendCut]⟩ := Fin.ext rfl
        rw [hlast_eq, snocCol_update_last, snocCol_update_last, snocCol_update_last, snocCol_update_last,
          colCount_snocCol, colCount_snocCol, lastCol_snocCol, lastCol_snocCol]
        simp only [Fin.zero_ne_one, ↓reduceIte, add_zero]
        linear_combination colWeight π ls col * (π 0 * π 1 * (F (colCount ls col + 1) 1 - F (colCount ls col) 0) ^ 2) * hπs
    rw [hJsum, hCsum]
    let lastIdx : Fin ls.length := ⟨ls.length - 1, 𝕀          hpos 𝓽              ⟩
    rw [← 𝓒                    _ _ (𝒯               lastIdx),
      ← 𝓒                    _ (fun r => ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 *
            (F (colCount ls (𝒢               col r 1) + if lastCol ls (𝒢               col r 1) = 1 then 1 else 0)
               (lastCol ls (𝒢               col r 1)) -
             F (colCount ls (𝒢               col r 0) + if lastCol ls (𝒢               col r 0) = 1 then 1 else 0)
               (lastCol ls (𝒢               col r 0))) ^ 2)) (𝒯               lastIdx),
      ← 𝓒                    _ (fun r => ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (
            π 0 * (π 0 * π 1 * (F (colCount ls (𝒢               col r 1)) 0 -
                                F (colCount ls (𝒢               col r 0)) 0) ^ 2) +
            π 1 * (π 0 * π 1 * (F (colCount ls (𝒢               col r 1) + 1) 1 -
                                F (colCount ls (𝒢               col r 0) + 1) 1) ^ 2))) (𝒯               lastIdx)]
    -- Non-last blocks: Jensen (3-point)
    have hnonlast :
        (∑ r ∈ 𝓑.erase           lastIdx, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 *
            (G (colCount ls (𝒢               col r 1)) (lastCol ls (𝒢               col r 1)) -
             G (colCount ls (𝒢               col r 0)) (lastCol ls (𝒢               col r 0))) ^ 2)) ≤
        ρ * (∑ r ∈ 𝓑.erase           lastIdx, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (π 0 * π 1 *
            (F (colCount ls (𝒢               col r 1) + if lastCol ls (𝒢               col r 1) = 1 then 1 else 0)
               (lastCol ls (𝒢               col r 1)) -
             F (colCount ls (𝒢               col r 0) + if lastCol ls (𝒢               col r 0) = 1 then 1 else 0)
               (lastCol ls (𝒢               col r 0))) ^ 2)) +
        γ * (∑ r ∈ 𝓑.erase           lastIdx, ∑ col : Fin ls.length → Fin 2,
          colWeight π ls col * (
            π 0 * (π 0 * π 1 * (F (colCount ls (𝒢               col r 1)) 0 -
                                F (colCount ls (𝒢               col r 0)) 0) ^ 2) +
            π 1 * (π 0 * π 1 * (F (colCount ls (𝒢               col r 1) + 1) 1 -
                                F (colCount ls (𝒢               col r 0) + 1) 1) ^ 2))) := by
      simp_rw [𝒦             , ← 𝒩                     ]
      refine 𝒿                 fun r hr => ?_
      have hrne : r ≠ lastIdx := 𝔇                      hr
      refine 𝒿                 fun col _ => ?_
      have hl1 : lastCol ls (𝒢               col r 1) = lastCol ls col := by
        simp only [lastCol, dif_pos hpos]
        exact 𝒽                     hrne.symm 1 col
      have hl0 : lastCol ls (𝒢               col r 0) = lastCol ls col := by
        simp only [lastCol, dif_pos hpos]
        exact 𝒽                     hrne.symm 0 col
      rw [hl1, hl0]
      set k1 := colCount ls (𝒢               col r 1)
      set k0 := colCount ls (𝒢               col r 0)
      set y := lastCol ls col
      have hGdiff : G k1 y - G k0 y =
          ρ * (F (k1 + if y = 1 then 1 else 0) y - F (k0 + if y = 1 then 1 else 0) y) +
          γ * (π 0 * (F k1 0 - F k0 0) + π 1 * (F (k1 + 1) 1 - F (k0 + 1) 1)) := by
        dsimp only [G]; ring
      rw [hGdiff]
      have hj := jensen_three hγ hρ hπ0 hπ1 hγρ hπs
        (A := F (k1 + if y = 1 then 1 else 0) y - F (k0 + if y = 1 then 1 else 0) y)
        (B0 := F k1 0 - F k0 0) (B1 := F (k1 + 1) 1 - F (k0 + 1) 1)
      have hcw := colWeight_nonneg hπnn ls col
      have hfac : 0 ≤ colWeight π ls col * (π 0 * π 1) := by positivity
      have := mul_le_mul_of_nonneg_left hj hfac
      linarith
    -- Last block + condVar + new last block: eq. (A.27)
    have hlast :
        (∑ col : Fin ls.length → Fin 2, colWeight π ls col * (π 0 * π 1 *
          (G (colCount ls (𝒢               col lastIdx 1)) (lastCol ls (𝒢               col lastIdx 1)) -
           G (colCount ls (𝒢               col lastIdx 0)) (lastCol ls (𝒢               col lastIdx 0))) ^ 2)) +
        (∑ col : Fin ls.length → Fin 2, colWeight π ls col * condVar (colCount ls col) (lastCol ls col)) ≤
        ρ * (∑ col : Fin ls.length → Fin 2, colWeight π ls col * (π 0 * π 1 *
          (F (colCount ls (𝒢               col lastIdx 1) +
                if lastCol ls (𝒢               col lastIdx 1) = 1 then 1 else 0)
             (lastCol ls (𝒢               col lastIdx 1)) -
           F (colCount ls (𝒢               col lastIdx 0) +
                if lastCol ls (𝒢               col lastIdx 0) = 1 then 1 else 0)
             (lastCol ls (𝒢               col lastIdx 0))) ^ 2)) +
        γ * (∑ col : Fin ls.length → Fin 2, colWeight π ls col * (
          π 0 * (π 0 * π 1 * (F (colCount ls (𝒢               col lastIdx 1)) 0 -
                              F (colCount ls (𝒢               col lastIdx 0)) 0) ^ 2) +
          π 1 * (π 0 * π 1 * (F (colCount ls (𝒢               col lastIdx 1) + 1) 1 -
                              F (colCount ls (𝒢               col lastIdx 0) + 1) 1) ^ 2))) +
        γ * (∑ col : Fin ls.length → Fin 2, colWeight π ls col *
          (π 0 * π 1 * (F (colCount ls col + 1) 1 - F (colCount ls col) 0) ^ 2)) := by
      rw [sum_colWeight_avg_coord hπs ls lastIdx (fun col => condVar (colCount ls col) (lastCol ls col)),
        sum_colWeight_avg_coord hπs ls lastIdx (fun col => π 0 * π 1 * (F (colCount ls col + 1) 1 - F (colCount ls col) 0) ^ 2)]
      simp_rw [𝒦             , ← 𝒩                     ]
      refine 𝒿                 fun col _ => ?_
      have hl1 : lastCol ls (𝒢               col lastIdx 1) = 1 := by
        simp [lastCol, dif_pos hpos, lastIdx]
      have hl0 : lastCol ls (𝒢               col lastIdx 0) = 0 := by
        simp [lastCol, dif_pos hpos, lastIdx]
      rw [hl1, hl0]
      simp only [Fin.zero_ne_one, ↓reduceIte, add_zero]
      set k0 := colCount ls (𝒢               col lastIdx 0)
      set k1 := colCount ls (𝒢               col lastIdx 1)
      have hA27 := eq_A27_helper hγρ hπs (a0 := F k0 0) (a1 := F (k0 + 1) 1) (b0 := F k1 0) (b1 := F (k1 + 1) 1)
      have hcw := colWeight_nonneg hπnn ls col
      have hmul := mul_le_mul_of_nonneg_left hA27 hcw
      have hG0 : G k0 0 = ρ * F k0 0 + γ * (π 0 * F k0 0 + π 1 * F (k0 + 1) 1) := by simp [G]
      have hG1 : G k1 1 = ρ * F (k1 + 1) 1 + γ * (π 0 * F k1 0 + π 1 * F (k1 + 1) 1) := by simp [G]
      have hcv0 : condVar k0 0 = ρ * (F k0 0 - G k0 0) ^ 2 +
          γ * (π 0 * (F k0 0 - G k0 0) ^ 2 + π 1 * (F (k0 + 1) 1 - G k0 0) ^ 2) := by simp [condVar]
      have hcv1 : condVar k1 1 = ρ * (F (k1 + 1) 1 - G k1 1) ^ 2 +
          γ * (π 0 * (F k1 0 - G k1 1) ^ 2 + π 1 * (F (k1 + 1) 1 - G k1 1) ^ 2) := by simp [condVar]
      rw [hcv0, hcv1, hG0, hG1]
      linarith
    linarith

/-! ### Corollary A.8, Lemma A.9, and `persistent_poincare` -/

private def otherOnes (ls : List ℕ) (col : Fin ls.length → Fin 2) (r : ℕ) : ℕ :=
  ∑ s : Fin ls.length, if (s : ℕ) ≠ r ∧ col s = 1 then ls[s] else 0

private lemma colCount_update_zero (ls : List ℕ) (col : Fin ls.length → Fin 2) (r : Fin ls.length) :
    colCount ls (𝒢               col r 0) = otherOnes ls col r.val := by
  unfold colCount otherOnes
  refine 𝒞                rfl fun s _ => ?_
  by_cases hsr : s = r
  · subst hsr; simp
  · have hne : (s : ℕ) ≠ (r : ℕ) := fun h => hsr (Fin.ext h)
    simp [𝒽                     hsr, hne]

private lemma colCount_update_one (ls : List ℕ) (col : Fin ls.length → Fin 2) (r : Fin ls.length) :
    colCount ls (𝒢               col r 1) = otherOnes ls col r.val + ls[r] := by
  unfold colCount otherOnes
  rw [← 𝓒                    _ _ (𝒯               r),
    ← 𝓒                    _ (fun s : Fin ls.length => if (s : ℕ) ≠ r.val ∧ col s = 1 then ls[s] else 0) (𝒯               r)]
  simp only [𝓩                   , ↓reduceIte, ne_eq, not_true_eq_false, false_and, zero_add]
  rw [add_comm]
  congr 1
  refine 𝒞                rfl fun s hs => ?_
  have hsr : s ≠ r := 𝔇                      hs
  have hne : (s : ℕ) ≠ (r : ℕ) := fun h => hsr (Fin.ext h)
  simp [𝒽                     hsr, hne]

private lemma otherOnes_add_le_sum (ls : List ℕ) (col : Fin ls.length → Fin 2) (r : Fin ls.length) :
    otherOnes ls col r.val + ls[r] ≤ ls.sum := by
  have hsum_eq : (∑ s : Fin ls.length, ls[s]) = ls.sum := by
    clear col r
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [𝓭               , 𝓛            , Fin.sum_univ_succ, Fin.getElem_fin,
        Fin.val_zero, Fin.val_succ, 𝓖                     , 𝓦                     ]
      rw [← ih]
      rfl
  rw [← hsum_eq, ← 𝓒                    _ (fun s : Fin ls.length => ls[s]) (𝒯               r), add_comm]
  unfold otherOnes
  rw [← 𝓒                    _ _ (𝒯               r)]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
  refine Nat.add_le_add_left (𝒿                 fun s _ => ?_) _
  split_ifs <;> omega

private def blockSum (π : Fin 2 → ℝ) (ls : List ℕ) (r i j : ℕ) : ℝ :=
  ∑ col : Fin ls.length → Fin 2, colWeight π ls col *
    if otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 ∧
       otherOnes ls col r ≤ j ∧ j < otherOnes ls col r + ls.getD r 0
    then 1 else 0

private def Kmat (γ ρ : ℝ) (π : Fin 2 → ℝ) (m i j : ℕ) : ℝ :=
  ∑ ls ∈ comps m, skelWeight γ ρ ls * ∑ r ∈ 𝒜            ls.length, blockSum π ls r i j

private lemma Kmat_comm (γ ρ : ℝ) (π : Fin 2 → ℝ) (m i j : ℕ) :
    Kmat γ ρ π m i j = Kmat γ ρ π m j i := by
  unfold Kmat blockSum
  refine 𝒞                rfl fun ls _ => ?_
  congr 1
  refine 𝒞                rfl fun r _ => ?_
  refine 𝒞                rfl fun col _ => ?_
  congr 1
  refine if_congr ?_ rfl rfl
  tauto

private lemma Kmat_nonneg {γ ρ : ℝ} {π : Fin 2 → ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hπ : ∀ a, 0 ≤ π a) (m i j : ℕ) : 0 ≤ Kmat γ ρ π m i j := by
  unfold Kmat blockSum
  refine 𝓃                 fun ls _ => mul_nonneg (skelWeight_nonneg hγ hρ ls) ?_
  refine 𝓃                 fun r _ => 𝓃                 fun col _ => ?_
  refine mul_nonneg (colWeight_nonneg hπ ls col) ?_
  split_ifs <;> norm_num

private lemma blockEnergy_count_eq_Kmat (γ ρ : ℝ) (π : Fin 2 → ℝ) (m : ℕ) (φ : ℕ → ℝ) :
    blockEnergy γ ρ π m (fun k _ => φ k) =
      π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1),
        Kmat γ ρ π m i j * (φ (i + 1) - φ i) * (φ (j + 1) - φ j) := by
  let g : ℕ → ℝ := fun i => φ (i + 1) - φ i
  have htel : ∀ a L : ℕ, a + L ≤ m + 1 →
      φ (a + L) - φ a = ∑ i ∈ 𝒜            (m + 1), if a ≤ i ∧ i < a + L then g i else 0 := by
    intro a L hle
    have h1 : φ (a + L) - φ a = ∑ i ∈ 𝒬          a (a + L), g i := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [show a + (L + 1) = (a + L) + 1 by omega,
          𝓱                       (by omega : a ≤ a + L), ← ih (by omega)]
        dsimp only [g]; ring
    rw [h1, ← 𝓴                ]
    refine 𝒞                ?_ fun _ _ => rfl
    ext i
    simp only [𝒰             , 𝒾                , 𝒥               ]
    omega
  have hsq : ∀ a L : ℕ, a + L ≤ m + 1 →
      (φ (a + L) - φ a) ^ 2 =
        ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1),
          (if a ≤ i ∧ i < a + L ∧ a ≤ j ∧ j < a + L then (1 : ℝ) else 0) * g i * g j := by
    intro a L hle
    rw [htel a L hle, sq, 𝒶             ]
    refine 𝒞                rfl fun i _ => ?_
    rw [𝒦             ]
    refine 𝒞                rfl fun j _ => ?_
    by_cases hi : a ≤ i ∧ i < a + L <;> by_cases hj : a ≤ j ∧ j < a + L <;> simp [hi, hj]
  unfold blockEnergy
  have hlhs :
      (∑ ls ∈ comps m, skelWeight γ ρ ls * ∑ r : Fin ls.length,
        ∑ col : Fin ls.length → Fin 2, colWeight π ls col *
          (π 0 * π 1 * (φ (colCount ls (𝒢               col r 1)) -
                        φ (colCount ls (𝒢               col r 0))) ^ 2)) =
      π 0 * π 1 * ∑ ls ∈ comps m, skelWeight γ ρ ls * ∑ r ∈ 𝒜            ls.length,
        ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1),
          blockSum π ls r i j * g i * g j := by
    rw [𝒦             ]
    refine 𝒞                rfl fun ls hls => ?_
    have hsum := comps_sum hls
    rw [show π 0 * π 1 * (skelWeight γ ρ ls * ∑ r ∈ 𝒜            ls.length,
          ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1), blockSum π ls r i j * g i * g j) =
        skelWeight γ ρ ls * (π 0 * π 1 * ∑ r ∈ 𝒜            ls.length,
          ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1), blockSum π ls r i j * g i * g j) by ring]
    congr 1
    rw [𝒦             , ← Fin.sum_univ_eq_sum_range]
    refine 𝒞                rfl fun r _ => ?_
    have hgetD : ls.getD r.val 0 = ls[r] := by simp [𝒳                         , r.isLt]
    have hstep : ∀ col : Fin ls.length → Fin 2,
        colWeight π ls col * (π 0 * π 1 * (φ (colCount ls (𝒢               col r 1)) -
          φ (colCount ls (𝒢               col r 0))) ^ 2) =
        π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1),
          (colWeight π ls col *
            if otherOnes ls col r.val ≤ i ∧ i < otherOnes ls col r.val + ls.getD r.val 0 ∧
               otherOnes ls col r.val ≤ j ∧ j < otherOnes ls col r.val + ls.getD r.val 0
            then 1 else 0) * g i * g j := by
      intro col
      rw [colCount_update_one, colCount_update_zero,
        hsq (otherOnes ls col r.val) ls[r] (by have := otherOnes_add_le_sum ls col r; omega),
        hgetD]
      simp_rw [𝒦             ]
      refine 𝒞                rfl fun i _ => 𝒞                rfl fun j _ => by ring
    rw [𝒞                rfl fun col _ => hstep col, ← 𝒦             ]
    congr 1
    trans ∑ i ∈ 𝒜            (m + 1), ∑ col : Fin ls.length → Fin 2, ∑ j ∈ 𝒜            (m + 1),
        (colWeight π ls col *
          if otherOnes ls col r.val ≤ i ∧ i < otherOnes ls col r.val + ls.getD r.val 0 ∧
             otherOnes ls col r.val ≤ j ∧ j < otherOnes ls col r.val + ls.getD r.val 0
          then 1 else 0) * g i * g j
    · exact 𝒴              
    · refine 𝒞                rfl fun i _ => ?_
      trans ∑ j ∈ 𝒜            (m + 1), ∑ col : Fin ls.length → Fin 2,
          (colWeight π ls col *
            if otherOnes ls col r.val ≤ i ∧ i < otherOnes ls col r.val + ls.getD r.val 0 ∧
               otherOnes ls col r.val ≤ j ∧ j < otherOnes ls col r.val + ls.getD r.val 0
            then 1 else 0) * g i * g j
      · exact 𝒴              
      · refine 𝒞                rfl fun j _ => ?_
        unfold blockSum
        simp_rw [𝒶             ]
  rw [hlhs]
  congr 1
  trans ∑ ls ∈ comps m, ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1),
      skelWeight γ ρ ls * (∑ r ∈ 𝒜            ls.length, blockSum π ls r i j) * g i * g j
  · refine 𝒞                rfl fun ls _ => ?_
    simp_rw [𝒦             ]
    rw [𝒴               (s := 𝒜            ls.length) (t := 𝒜            (m + 1))]
    refine 𝒞                rfl fun i _ => ?_
    rw [𝒴               (s := 𝒜            ls.length) (t := 𝒜            (m + 1))]
    refine 𝒞                rfl fun j _ => ?_
    rw [𝒶             , 𝒶             ]
    refine 𝒞                rfl fun r _ => by ring
  · rw [𝒴               (s := comps m) (t := 𝒜            (m + 1))]
    refine 𝒞                rfl fun i _ => ?_
    rw [𝒴               (s := comps m) (t := 𝒜            (m + 1))]
    refine 𝒞                rfl fun j _ => ?_
    unfold Kmat
    simp_rw [𝒶             ]
    rfl

/-! ### Block polynomials, `Fpoly = Hpoly`, and Corollary A.8 (`Kmat_diag_le`) -/

private noncomputable def blockPoly (π : Fin 2 → ℝ) (ls : List ℕ) : Polynomial ℝ :=
  (ls.map fun L => C (π 0) + C (π 1) * X ^ L).prod

private lemma blockPoly_nil (π : Fin 2 → ℝ) : blockPoly π [] = 1 := rfl

private lemma blockPoly_cons (π : Fin 2 → ℝ) (L : ℕ) (ls : List ℕ) :
    blockPoly π (L :: ls) = (C (π 0) + C (π 1) * X ^ L) * blockPoly π ls := by
  simp [blockPoly]

private lemma blockPoly_append (π : Fin 2 → ℝ) (l1 l2 : List ℕ) :
    blockPoly π (l1 ++ l2) = blockPoly π l1 * blockPoly π l2 := by
  simp [blockPoly, 𝕹              , 𝕶               ]

private lemma prod_fin_eq_list_map_prod {α : Type*} [CommMonoid α] (f : ℕ → α) (ls : List ℕ) :
    (∏ r : Fin ls.length, f ls[r]) = (ls.map f).prod := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [𝓭               , 𝕸            , 𝕵             , Fin.prod_univ_succ,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, 𝓖                     , 𝓦                     ]
    rw [← ih]
    rfl

private lemma sum_colWeight_X_pow_colCount (π : Fin 2 → ℝ) (ls : List ℕ) :
    (∑ col : Fin ls.length → Fin 2, C (colWeight π ls col) * X ^ colCount ls col) =
      blockPoly π ls := by
  have h1 : blockPoly π ls =
      ∏ r : Fin ls.length, ∑ a : Fin 2, C (π a) * X ^ (if a = 1 then ls[r] else 0) := by
    unfold blockPoly
    rw [← prod_fin_eq_list_map_prod]
    refine 𝓋                 rfl fun r _ => ?_
    simp [Fin.sum_univ_two]
  rw [h1, 𝔳               ]
  refine 𝒞                rfl fun col _ => ?_
  simp only [colWeight, colCount, map_prod, 𝔨                      , 𝔥                         ]

private lemma sum_colWeight_X_pow_otherOnes {π : Fin 2 → ℝ} (hπs : π 0 + π 1 = 1)
    (ls : List ℕ) {r : ℕ} (hr : r < ls.length) :
    (∑ col : Fin ls.length → Fin 2, C (colWeight π ls col) * X ^ otherOnes ls col r) =
      blockPoly π (ls.take r) * blockPoly π (ls.drop (r + 1)) := by
  have h1 :
      (∑ col : Fin ls.length → Fin 2, C (colWeight π ls col) * X ^ otherOnes ls col r) =
      ∏ s : Fin ls.length,
        ∑ a : Fin 2, C (π a) * X ^ (if (s : ℕ) ≠ r ∧ a = 1 then ls[s] else 0) := by
    rw [𝔳               ]
    refine 𝒞                rfl fun col _ => ?_
    simp only [colWeight, otherOnes, map_prod, 𝔨                      , 𝔥                         ]
  rw [h1]
  have hterm : ∀ s : Fin ls.length,
      (∑ a : Fin 2, C (π a) * X ^ (if (s : ℕ) ≠ r ∧ a = 1 then ls[s] else 0)) =
      if (s : ℕ) = r then 1 else C (π 0) + C (π 1) * X ^ ls[s] := by
    intro s
    by_cases hsr : (s : ℕ) = r
    · simp only [hsr, ne_eq, not_true_eq_false, false_and, ↓reduceIte, pow_zero, mul_one,
        Fin.sum_univ_two, ← map_add, hπs, map_one]
    · simp [hsr, Fin.sum_univ_two]
  rw [𝓋                 rfl fun s _ => hterm s]
  clear h1 hterm
  induction ls generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero =>
      simp only [𝓭               , Fin.prod_univ_succ, Fin.val_zero, ↓reduceIte, one_mul,
        Fin.val_succ, 𝓺               , Fin.getElem_fin, 𝓦                     , 𝕎             ,
        blockPoly_nil, 𝓾                  , 𝔦             ]
      exact prod_fin_eq_list_map_prod (fun L => C (π 0) + C (π 1) * X ^ L) as
    | succ r =>
      simp only [𝓭               , Fin.prod_univ_succ, Fin.val_zero, Nat.zero_ne_add_one,
        ↓reduceIte, Fin.getElem_fin, 𝓖                     , Fin.val_succ, add_left_inj,
        𝓦                     , 𝕭                  , blockPoly_cons, 𝓾                  ]
      have hsub := ih (by simp at hr; omega)
      simp only [Fin.getElem_fin] at hsub
      rw [hsub, mul_assoc]

private lemma sum_comps_blockPoly {b c : ℝ} (hγ : b + c ≠ 0) (m : ℕ) :
    (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) * blockPoly (mkPi b c) ls) =
      Vpoly b c (m + 1) := by
  apply 𝓰             ; intro k
  rw [𝓓                         ]
  have hcoef_lhs :
      (∑ ls ∈ comps m, (C (skelWeight (b + c) (1 - b - c) ls) * blockPoly (mkPi b c) ls).coeff k) =
      expectComp (b + c) (1 - b - c) (mkPi b c) m (fun c _ => if c = k then 1 else 0) := by
    unfold expectComp
    refine 𝒞                rfl fun ls _ => ?_
    rw [coeff_C_mul, ← sum_colWeight_X_pow_colCount, 𝓓                         ]
    congr 1
    refine 𝒞                rfl fun col _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hc : k = colCount ls col
    · simp [hc]
    · simp [hc, Ne.symm hc]
  rw [hcoef_lhs, expectComp_eq_pathWeight hγ]
  have hV := congrArg (fun p : Polynomial ℝ => p.coeff k) (Vpoly_gen_eq hγ (m + 1) (𝔉            m))
  rw [𝓓                         ] at hV
  rw [← hV]
  by_cases hk : k < m + 2
  · rw [𝒪                    k]
    · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
      rw [nu_succ_eq_path m k]
      refine 𝒞                rfl fun w _ => ?_
      split_ifs <;> simp
    · intro j _ hjk
      simp [coeff_C_mul, coeff_X_pow, hjk.symm]
    · intro h; exact absurd (𝒥.mpr                hk) h
  · have hzeroR : (∑ j ∈ 𝒜            (m + 2), (C (nu (m + 1) (mkKernel b c) (mkPi b c) j) * X ^ j).coeff k) = 0 := by
      refine 𝓌                  fun j hj => ?_
      rw [𝒥               ] at hj
      simp [coeff_C_mul, coeff_X_pow, show k ≠ j by omega]
    rw [hzeroR]
    refine 𝓌                  fun w _ => ?_
    have hle : count1 w ≤ m + 1 := count1_le w
    rw [if_neg (by omega), mul_zero]

private noncomputable def geomPoly (L : ℕ) : Polynomial ℝ :=
  ∑ t ∈ 𝒜            L, X ^ t

private lemma geomPoly_succ (L : ℕ) : geomPoly (L + 1) = 1 + X * geomPoly L := by
  unfold geomPoly
  rw [𝓎                     , pow_zero, add_comm, 𝒦             ]
  congr 1
  refine 𝒞                rfl fun t _ => by rw [pow_succ']

private noncomputable def Fpoly (b c : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | k + 1 =>
      C ((1 - b - c) ^ k) * geomPoly (k + 1) +
      ∑ L ∈ 𝓔          1 k, C ((1 - b - c) ^ (L - 1) * (b + c)) * geomPoly L * Vpoly b c (k + 1 - L)

private lemma Fpoly_eq_Hpoly {b c : ℝ} (hγ : b + c ≠ 0) :
    ∀ k : ℕ, Fpoly b c k = Hpoly (1 - b) (1 - c) (1 - b - c) k := by
  let γ := b + c
  let ρ := 1 - b - c
  let U : ℕ → Polynomial ℝ := fun j =>
    C (ρ ^ j) + C γ * ∑ t ∈ 𝒜            j, C (ρ ^ t) * Vpoly b c (j - t)
  let W : ℕ → Polynomial ℝ := fun j =>
    Hpoly (1 - b) (1 - c) ρ (j + 1) - C ρ * X * Hpoly (1 - b) (1 - c) ρ j
  have hU_succ : ∀ j : ℕ, U (j + 1) = C ρ * U j + C γ * Vpoly b c (j + 1) := by
    intro j
    dsimp only [U]
    rw [𝓎                     ]
    simp only [𝓶           , pow_zero, map_one, one_mul, Nat.succ_sub_succ_eq_sub]
    have hpow : ∀ t : ℕ, C (ρ ^ (t + 1)) = C ρ * C (ρ ^ t) := fun t => by rw [pow_succ', map_mul]
    simp_rw [hpow, mul_assoc, ← 𝒦             ]
    ring
  have hW_alg : ∀ (cb cc p0 p1 p2 : Polynomial ℝ),
      p2 = ((1 - cb) + (1 - cc) * X) * p1 - (1 - cb - cc) * X * p0 →
      (p2 - (1 - cb - cc) * X * p1) =
        (1 - cb - cc) * (p1 - (1 - cb - cc) * X * p0) +
        ((cb + cc) * p2 - (1 - cb - cc) * (cb + cc * X) * p1) := by
    intro cb cc p0 p1 p2 hrec
    rw [hrec]; ring
  have hW_succ : ∀ j : ℕ, W (j + 1) = C ρ * W j + C γ * Vpoly b c (j + 1) := by
    intro j
    have hγb : C γ * C (b / (b + c)) = C b := by
      rw [← map_mul]; congr 1; dsimp only [γ]; field_simp [hγ]
    have hγc : C γ * C (c / (b + c)) = C c := by
      rw [← map_mul]; congr 1; dsimp only [γ]; field_simp [hγ]
    have hsub1 : C (1 - b) = 1 - C b := by rw [map_sub, map_one]
    have hsub2 : C (1 - c) = 1 - C c := by rw [map_sub, map_one]
    have hsub3 : C ρ = 1 - C b - C c := by dsimp only [ρ]; rw [map_sub, map_sub, map_one]
    have hsumg : C γ = C b + C c := by dsimp only [γ]; rw [map_add]
    have hVmul : C γ * Vpoly b c (j + 1) =
        (C b + C c) * Hpoly (1 - b) (1 - c) ρ (j + 2) -
        (1 - C b - C c) * (C b + C c * X) * Hpoly (1 - b) (1 - c) ρ (j + 1) := by
      dsimp only [Vpoly]
      change C γ * (Hpoly (1 - b) (1 - c) ρ (j + 2) -
        C ρ * (C (b / (b + c)) + C (c / (b + c)) * X) * Hpoly (1 - b) (1 - c) ρ (j + 1)) = _
      rw [mul_sub, ← hsub3, ← hsumg]
      congr 1
      calc C γ * (C ρ * (C (b / (b + c)) + C (c / (b + c)) * X) * Hpoly (1 - b) (1 - c) ρ (j + 1))
          = C ρ * (C γ * C (b / (b + c)) + C γ * C (c / (b + c)) * X) * Hpoly (1 - b) (1 - c) ρ (j + 1) := by ring
        _ = C ρ * (C b + C c * X) * Hpoly (1 - b) (1 - c) ρ (j + 1) := by rw [hγb, hγc]
    have hH : Hpoly (1 - b) (1 - c) ρ (j + 2) =
        ((1 - C b) + (1 - C c) * X) * Hpoly (1 - b) (1 - c) ρ (j + 1) -
        (1 - C b - C c) * X * Hpoly (1 - b) (1 - c) ρ j := by
      rw [← hsub3, ← hsub1, ← hsub2]; rfl
    have hmain := hW_alg (C b) (C c)
      (Hpoly (1 - b) (1 - c) ρ j) (Hpoly (1 - b) (1 - c) ρ (j + 1)) (Hpoly (1 - b) (1 - c) ρ (j + 2)) hH
    rw [hVmul]
    dsimp only [W]
    rw [hsub3]
    exact hmain
  have hUW : ∀ j : ℕ, U j = W j := by
    intro j
    induction j with
    | zero =>
      simp [U, W, Hpoly]
    | succ j ih =>
      rw [hU_succ, hW_succ, ih]
  have hF_step : ∀ k : ℕ, Fpoly b c (k + 2) - C ρ * X * Fpoly b c (k + 1) = U (k + 1) := by
    intro k
    dsimp only [Fpoly, U]
    rw [show geomPoly (k + 2) = 1 + X * geomPoly (k + 1) from geomPoly_succ (k + 1)]
    have hIcc_split :
        (∑ L ∈ 𝓔          1 (k + 1), C (ρ ^ (L - 1) * γ) * geomPoly L * Vpoly b c (k + 2 - L)) =
        C γ * Vpoly b c (k + 1) +
        ∑ L ∈ 𝓔          1 k, C (ρ ^ L * γ) * geomPoly (L + 1) * Vpoly b c (k + 1 - L) := by
      rw [show 𝓔          1 (k + 1) = insert 1 (𝓔          2 (k + 1)) by
        ext x; simp only [𝓅             , 𝓵                ]; omega]
      rw [𝓳                 (by simp)]
      congr 1
      · simp [geomPoly]
      · refine 𝓘              (fun L _ => L - 1) ?_ ?_ ?_ ?_
        · intro L hL; rw [𝓅             ] at hL ⊢; omega
        · intro L1 h1 L2 h2 heq; rw [𝓅             ] at h1 h2; omega
        · intro L hL; rw [𝓅             ] at hL
          exact ⟨L + 1, 𝓅.mpr              (by omega), by omega⟩
        · intro L hL; rw [𝓅             ] at hL
          rw [show L - 1 + 1 = L by omega, show k + 1 - (L - 1) = k + 2 - L by omega]
    rw [hIcc_split]
    have hdiff_sum :
        (∑ L ∈ 𝓔          1 k, C (ρ ^ L * γ) * geomPoly (L + 1) * Vpoly b c (k + 1 - L)) -
        C ρ * X * (∑ L ∈ 𝓔          1 k, C (ρ ^ (L - 1) * γ) * geomPoly L * Vpoly b c (k + 1 - L)) =
        ∑ L ∈ 𝓔          1 k, C (ρ ^ L * γ) * Vpoly b c (k + 1 - L) := by
      rw [𝒦             , ← 𝒻                     ]
      refine 𝒞                rfl fun L hL => ?_
      rw [𝓅             ] at hL
      rw [geomPoly_succ L, show C (ρ ^ L * γ) = C ρ * C (ρ ^ (L - 1) * γ) by
        rw [← map_mul]; congr 1; rw [show ρ ^ L = ρ * ρ ^ (L - 1) by
          rw [← pow_succ', show L - 1 + 1 = L by omega]]; ring]
      ring
    have hUsum : C γ * (∑ t ∈ 𝒜            (k + 1), C (ρ ^ t) * Vpoly b c (k + 1 - t)) =
        C γ * Vpoly b c (k + 1) + ∑ L ∈ 𝓔          1 k, C (ρ ^ L * γ) * Vpoly b c (k + 1 - L) := by
      rw [𝓎                     , mul_add]
      simp only [𝓶           , pow_zero, map_one, one_mul]
      rw [add_comm]
      congr 1
      rw [𝒦             ]
      refine 𝓘              (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [𝒥               ] at ht; rw [𝓅             ]; omega
      · intro t1 _ t2 _ heq; omega
      · intro L hL; rw [𝓅             ] at hL
        exact ⟨L - 1, 𝒥.mpr                (by omega), by omega⟩
      · intro t _
        rw [show C (ρ ^ (t + 1) * γ) = C γ * C (ρ ^ (t + 1)) by rw [← map_mul]; ring]
        ring
    have hlead : C (ρ ^ (k + 1)) * (1 + X * geomPoly (k + 1)) - C ρ * X * (C (ρ ^ k) * geomPoly (k + 1)) =
        C (ρ ^ (k + 1)) := by
      rw [pow_succ', map_mul]; ring
    rw [hUsum]
    linear_combination hlead + hdiff_sum
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [Fpoly, Hpoly, geomPoly]
    | succ k =>
      have h1 := hF_step k
      rw [hUW (k + 1), ih] at h1
      dsimp only [W] at h1
      linear_combination h1

private lemma sum_comps_first_block {b c : ℝ} (hγ : b + c ≠ 0) (m : ℕ) :
    (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
        geomPoly (ls.getD 0 0) * blockPoly (mkPi b c) (ls.drop 1)) =
      Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) := by
  rw [← Fpoly_eq_Hpoly hγ (m + 1)]
  dsimp only [Fpoly]
  have hmem_sing : [m + 1] ∈ comps m := (mem_comps_iff m [m + 1]).mpr ⟨by simp, by simp⟩
  rw [← 𝓒                    _ _ hmem_sing]
  congr 1
  · simp [skelWeight, blockPoly]
  · have hbij : (∑ ls ∈ (comps m).erase [m + 1],
          C (skelWeight (b + c) (1 - b - c) ls) * geomPoly (ls.getD 0 0) * blockPoly (mkPi b c) (ls.drop 1)) =
        ∑ p ∈ (𝓔          1 m).sigma (fun L => comps (m - L)),
          C (skelWeight (b + c) (1 - b - c) (p.1 :: p.2)) * geomPoly p.1 * blockPoly (mkPi b c) p.2 := by
      refine 𝓘              (fun ls _ => ⟨ls.getD 0 0, ls.drop 1⟩) ?_ ?_ ?_ ?_
      · intro ls hls
        rw [𝔾               ] at hls
        have hne := comps_ne_nil hls.2
        have hsum := comps_sum hls.2
        have hpos := comps_pos hls.2
        cases ls with
        | nil => exact absurd rfl hne
        | cons L suf =>
          simp only [𝔲                  , 𝓾                  , 𝔦             , 𝓂               ,
            𝓅             , mem_comps_iff]
          have hLpos : 0 < L := hpos L (by simp)
          simp only [𝓛            ] at hsum
          have hsuf_ne : suf ≠ [] := by
            intro hs; subst hs
            simp only [𝕏           , add_zero] at hsum
            exact hls.1 (by simp [hsum])
          have hsuf_sum_pos : 0 < suf.sum := by
            cases suf with
            | nil => exact absurd rfl hsuf_ne
            | cons a as =>
              have ha := hpos a (by simp)
              simp only [𝓛            ]; omega
          refine ⟨⟨by omega, by omega⟩, by omega, fun x hx => hpos x (by simp [hx])⟩
      · intro ls1 h1 ls2 h2 heq
        have hne1 := comps_ne_nil (𝔄                       h1)
        have hne2 := comps_ne_nil (𝔄                       h2)
        cases ls1 with
        | nil => exact absurd rfl hne1
        | cons a1 t1 =>
          cases ls2 with
          | nil => exact absurd rfl hne2
          | cons a2 t2 =>
            simp only [𝔲                  , 𝓾                  , 𝔦             , Sigma.mk.inj_iff,
              heq_eq_eq] at heq
            rw [heq.1, heq.2]
      · intro p hp
        rw [𝓂               , 𝓅             ] at hp
        have hsuf_ne := comps_ne_nil hp.2
        have hsuf_sum := comps_sum hp.2
        have hsuf_pos := comps_pos hp.2
        refine ⟨p.1 :: p.2, ?_, ?_⟩
        · rw [𝔾               , mem_comps_iff]
          refine ⟨by intro h; have ht := congrArg 𝕯         h; simp at ht; exact hsuf_ne ht, ?_, ?_⟩
          · simp only [𝓛            , hsuf_sum]; omega
          · intro x hx
            simp only [𝕷            ] at hx
            rcases hx with rfl | hx
            · omega
            · exact hsuf_pos x hx
        · simp
      · intro ls hls
        have hne := comps_ne_nil (𝔄                       hls)
        cases ls with
        | nil => exact absurd rfl hne
        | cons a t => simp
    rw [hbij, 𝓬               ]
    refine 𝒞                rfl fun L hL => ?_
    rw [𝓅             ] at hL
    have hsw : ∀ suf ∈ comps (m - L),
        skelWeight (b + c) (1 - b - c) (L :: suf) =
          (1 - b - c) ^ (L - 1) * (b + c) * skelWeight (b + c) (1 - b - c) suf := by
      intro suf hsuf
      have hpos := comps_length_pos hsuf
      have hle := comps_length_le_sum hsuf
      unfold skelWeight
      simp only [𝓛            , 𝓭               ]
      rw [show L + suf.sum - (suf.length + 1) = (L - 1) + (suf.sum - suf.length) by omega,
        show suf.length + 1 - 1 = (suf.length - 1) + 1 by omega, pow_add, pow_succ']
      ring
    have hrew : (∑ suf ∈ comps (m - L),
          C (skelWeight (b + c) (1 - b - c) (L :: suf)) * geomPoly L * blockPoly (mkPi b c) suf) =
        C ((1 - b - c) ^ (L - 1) * (b + c)) * geomPoly L *
          ∑ suf ∈ comps (m - L), C (skelWeight (b + c) (1 - b - c) suf) * blockPoly (mkPi b c) suf := by
      rw [𝒦             ]
      refine 𝒞                rfl fun suf hsuf => ?_
      rw [hsw suf hsuf, map_mul]
      ring
    rw [hrew, sum_comps_blockPoly hγ (m - L), show m - L + 1 = m + 1 - L by omega]

private lemma Kmat_diag_gen_eq {b c : ℝ} (hγ : b + c ≠ 0) (m : ℕ) :
    (∑ i ∈ 𝒜            (m + 1), C (Kmat (b + c) (1 - b - c) (mkPi b c) m i i) * X ^ i) =
      C (1 - b - c) * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
      C (b + c) * ∑ p ∈ 𝒜            (m + 1),
        Vpoly b c p * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1 - p) := by
  have hπs : mkPi b c 0 + mkPi b c 1 = 1 := by
    simp only [mkPi, 𝒲                   , 𝒸                  ]; field_simp [hγ]; ring
  have hLHS :
      (∑ i ∈ 𝒜            (m + 1), C (Kmat (b + c) (1 - b - c) (mkPi b c) m i i) * X ^ i) =
      ∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
        ∑ r ∈ 𝒜            ls.length,
          blockPoly (mkPi b c) (ls.take r) * geomPoly (ls.getD r 0) *
            blockPoly (mkPi b c) (ls.drop (r + 1)) := by
    simp_rw [Kmat, map_sum, map_mul, 𝒶             ]
    rw [𝒴              ]
    refine 𝒞                rfl fun ls hls => ?_
    have hsum := comps_sum hls
    rw [𝒦             ]
    have hswap : (∑ i ∈ 𝒜            (m + 1),
          C (skelWeight (b + c) (1 - b - c) ls) *
            C (∑ r ∈ 𝒜            ls.length, blockSum (mkPi b c) ls r i i) * X ^ i) =
        ∑ r ∈ 𝒜            ls.length, C (skelWeight (b + c) (1 - b - c) ls) *
          ∑ i ∈ 𝒜            (m + 1), C (blockSum (mkPi b c) ls r i i) * X ^ i := by
      simp_rw [map_sum, 𝒦             , 𝒶             ]
      rw [𝒴              ]
      refine 𝒞                rfl fun r _ => 𝒞                rfl fun i _ => by ring
    rw [hswap]
    refine 𝒞                rfl fun r hr => ?_
    rw [𝒥               ] at hr
    congr 1
    have hgetD : ls.getD r 0 = ls[r] := by simp [𝒳                         , hr]
    simp_rw [blockSum, map_sum, map_mul, 𝒶             ]
    rw [𝒴              ]
    have hcol_inner : ∀ col : Fin ls.length → Fin 2,
        (∑ i ∈ 𝒜            (m + 1),
          C (colWeight (mkPi b c) ls col) *
            C (if otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 ∧
                  otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 then 1 else 0) * X ^ i) =
        (C (colWeight (mkPi b c) ls col) * X ^ otherOnes ls col r) * geomPoly (ls.getD r 0) := by
      intro col
      have hle : otherOnes ls col r + ls.getD r 0 ≤ m + 1 := by
        rw [hgetD]
        have hle' := otherOnes_add_le_sum ls col ⟨r, hr⟩
        simp only [Fin.getElem_fin] at hle'
        omega
      have hsumX : (∑ i ∈ 𝒜            (m + 1),
            if otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 then X ^ i else (0 : Polynomial ℝ)) =
          X ^ otherOnes ls col r * geomPoly (ls.getD r 0) := by
        rw [geomPoly, 𝒦             ]
        rw [← 𝓴                ]
        refine 𝓘              (fun i _ => i - otherOnes ls col r) ?_ ?_ ?_ ?_
        · intro i hi; simp only [𝒾                , 𝒥               ] at hi ⊢; omega
        · intro i1 h1 i2 h2 heq; simp only [𝒾                , 𝒥               ] at h1 h2; omega
        · intro t ht; rw [𝒥               ] at ht
          refine ⟨otherOnes ls col r + t, ?_, by omega⟩
          simp only [𝒾                , 𝒥               ]; omega
        · intro i hi
          simp only [𝒾                , 𝒥               ] at hi
          rw [← pow_add, show otherOnes ls col r + (i - otherOnes ls col r) = i by omega]
      have hpt : ∀ i ∈ 𝒜            (m + 1),
          C (colWeight (mkPi b c) ls col) *
            C (if otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 ∧
                  otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 then 1 else 0) * X ^ i =
          C (colWeight (mkPi b c) ls col) *
            if otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 then X ^ i else 0 := by
        intro i _
        by_cases hcond : otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0
        · have hboth : otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 ∧
              otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 := ⟨hcond.1, hcond.2, hcond.1, hcond.2⟩
          rw [if_pos hboth, if_pos hcond, map_one, mul_one]
        · have hnot : ¬ (otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0 ∧
              otherOnes ls col r ≤ i ∧ i < otherOnes ls col r + ls.getD r 0) := by tauto
          rw [if_neg hnot, if_neg hcond, map_zero, mul_zero, zero_mul]
      rw [𝒞                rfl hpt, ← 𝒦             , hsumX]
      ring
    rw [𝒞                rfl fun col _ => hcol_inner col, ← 𝒶             ,
      sum_colWeight_X_pow_otherOnes hπs ls hr]
    ring
  rw [hLHS]
  -- Split r = 0 and 1 ≤ r < ls.length
  have hsplit_r :
      (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
        ∑ r ∈ 𝒜            ls.length,
          blockPoly (mkPi b c) (ls.take r) * geomPoly (ls.getD r 0) *
            blockPoly (mkPi b c) (ls.drop (r + 1))) =
      (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
          geomPoly (ls.getD 0 0) * blockPoly (mkPi b c) (ls.drop 1)) +
      (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
        ∑ r ∈ 𝒬          1 ls.length,
          blockPoly (mkPi b c) (ls.take r) * geomPoly (ls.getD r 0) *
            blockPoly (mkPi b c) (ls.drop (r + 1))) := by
    rw [← 𝒩                     ]
    refine 𝒞                rfl fun ls hls => ?_
    have hpos := comps_length_pos hls
    have hrange : 𝒜            ls.length = insert 0 (𝒬          1 ls.length) := by
      ext r; simp only [𝒥               , 𝓵                , 𝒰             ]; omega
    rw [hrange, 𝓳                 (by simp)]
    simp only [𝕎             , blockPoly_nil, one_mul, zero_add]
    ring
  rw [hsplit_r, sum_comps_first_block hγ m]
  -- Evaluate the r ≥ 1 sum via prefix/suffix bijection
  have hpos_part :
      (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
        ∑ r ∈ 𝒬          1 ls.length,
          blockPoly (mkPi b c) (ls.take r) * geomPoly (ls.getD r 0) *
            blockPoly (mkPi b c) (ls.drop (r + 1))) =
      C (b + c) * ∑ p ∈ 𝓔          1 m,
        Vpoly b c p * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1 - p) := by
    have hsigma :
        (∑ ls ∈ comps m, C (skelWeight (b + c) (1 - b - c) ls) *
          ∑ r ∈ 𝒬          1 ls.length,
            blockPoly (mkPi b c) (ls.take r) * geomPoly (ls.getD r 0) *
              blockPoly (mkPi b c) (ls.drop (r + 1))) =
        ∑ q ∈ (comps m).sigma (fun ls => 𝒬          1 ls.length),
          C (skelWeight (b + c) (1 - b - c) q.1) *
            blockPoly (mkPi b c) (q.1.take q.2) * geomPoly (q.1.getD q.2 0) *
              blockPoly (mkPi b c) (q.1.drop (q.2 + 1)) := by
      rw [𝓬               ]
      refine 𝒞                rfl fun ls _ => ?_
      rw [𝒦             ]
      refine 𝒞                rfl fun r _ => by ring
    rw [hsigma]
    let T := (𝓔          1 m).sigma (fun p => comps (p - 1) ×ˢ comps (m - p))
    have hbij :
        (∑ q ∈ (comps m).sigma (fun ls => 𝒬          1 ls.length),
          C (skelWeight (b + c) (1 - b - c) q.1) *
            blockPoly (mkPi b c) (q.1.take q.2) * geomPoly (q.1.getD q.2 0) *
              blockPoly (mkPi b c) (q.1.drop (q.2 + 1))) =
        ∑ t ∈ T,
          C (b + c) *
            (C (skelWeight (b + c) (1 - b - c) t.2.1) * blockPoly (mkPi b c) t.2.1) *
            (C (skelWeight (b + c) (1 - b - c) t.2.2) * geomPoly (t.2.2.getD 0 0) *
              blockPoly (mkPi b c) (t.2.2.drop 1)) := by
      refine 𝓘             
        (fun q _ => (⟨(q.1.take q.2).sum, (q.1.take q.2, q.1.drop q.2)⟩ : Σ _ : ℕ, List ℕ × List ℕ))
        ?_ ?_ ?_ ?_
      · intro q hq
        rw [𝓂               , 𝒰             ] at hq
        have hsum := comps_sum hq.1
        have hpos := comps_pos hq.1
        have htd : (q.1.take q.2).sum + (q.1.drop q.2).sum = m + 1 := by
          rw [← 𝓧              , 𝓸                    , hsum]
        have hpre_ne : q.1.take q.2 ≠ [] := by
          intro h
          have := congrArg 𝔑           h
          simp only [𝕆               , 𝕍              ] at this
          omega
        have hrest_ne : q.1.drop q.2 ≠ [] := by
          intro h
          have := congrArg 𝔑           h
          simp only [𝕺               , 𝕍              ] at this
          omega
        have hpre_pos : ∀ x ∈ q.1.take q.2, 0 < x := fun x hx => hpos x (𝔭                    hx)
        have hrest_pos : ∀ x ∈ q.1.drop q.2, 0 < x := fun x hx => hpos x (𝔮                    hx)
        have hpre_sum_pos : 0 < (q.1.take q.2).sum := by
          have := list_length_le_sum hpre_pos
          have := 𝓢                         hpre_ne
          omega
        have hrest_sum_pos : 0 < (q.1.drop q.2).sum := by
          have := list_length_le_sum hrest_pos
          have := 𝓢                         hrest_ne
          omega
        simp only [T, 𝓂               , 𝓅             , 𝔯                 , mem_comps_iff]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, hpre_pos⟩, ⟨by omega, hrest_pos⟩⟩⟩
      · intro q1 h1 q2 h2 heq
        rw [𝓂               , 𝒰             ] at h1 h2
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
        obtain ⟨_, htake, hdrop⟩ := heq
        have hls : q1.1 = q2.1 := by
          rw [← 𝓸                     q1.2 q1.1, htake, hdrop, 𝓸                    ]
        have hr : q1.2 = q2.2 := by
          have := congrArg 𝔑           htake
          simp only [𝕆               ] at this
          omega
        exact Sigma.ext hls (heq_of_eq hr)
      · intro t ht
        simp only [T, 𝓂               , 𝓅             , 𝔯                 ] at ht
        obtain ⟨hp, hpre, hrest⟩ := ht
        have hpre_sum := comps_sum hpre
        have hrest_sum := comps_sum hrest
        have hpre_len := comps_length_pos hpre
        have hrest_len := comps_length_pos hrest
        refine ⟨⟨t.2.1 ++ t.2.2, t.2.1.length⟩, ?_, ?_⟩
        · simp only [𝓂               , mem_comps_iff, 𝒰             , 𝓧              ,
            𝓉                 ]
          refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
          intro x hx
          rw [𝔏              ] at hx
          rcases hx with hx | hx
          · exact comps_pos hpre x hx
          · exact comps_pos hrest x hx
        · simp only [𝕮             , 𝖀             ]
          have hps : t.2.1.sum = t.1 := by omega
          exact Sigma.ext hps (heq_of_eq rfl)
      · intro q hq
        rw [𝓂               , 𝒰             ] at hq
        have htd : q.1 = q.1.take q.2 ++ q.1.drop q.2 := (𝓸                     q.2 q.1).symm
        have hpre_len : 0 < (q.1.take q.2).length := by simp; omega
        have hrest_len : 0 < (q.1.drop q.2).length := by simp; omega
        have hpre_le : (q.1.take q.2).length ≤ (q.1.take q.2).sum :=
          list_length_le_sum fun x hx => comps_pos hq.1 x (𝔭                    hx)
        have hrest_le : (q.1.drop q.2).length ≤ (q.1.drop q.2).sum :=
          list_length_le_sum fun x hx => comps_pos hq.1 x (𝔮                    hx)
        have hsw : skelWeight (b + c) (1 - b - c) q.1 =
            (b + c) * skelWeight (b + c) (1 - b - c) (q.1.take q.2) *
              skelWeight (b + c) (1 - b - c) (q.1.drop q.2) := by
          unfold skelWeight
          conv_lhs => rw [htd]
          simp only [𝓧              , 𝓉                 ]
          rw [show (q.1.take q.2).sum + (q.1.drop q.2).sum - ((q.1.take q.2).length + (q.1.drop q.2).length) =
                ((q.1.take q.2).sum - (q.1.take q.2).length) + ((q.1.drop q.2).sum - (q.1.drop q.2).length) by omega,
              show (q.1.take q.2).length + (q.1.drop q.2).length - 1 =
                ((q.1.take q.2).length - 1) + ((q.1.drop q.2).length - 1) + 1 by omega,
              pow_add, pow_add, pow_succ]
          ring
        have hget0 : (q.1.drop q.2).getD 0 0 = q.1.getD q.2 0 := by
          simp [𝒳                         , 𝕾                 ]
        have hdrop1 : (q.1.drop q.2).drop 1 = q.1.drop (q.2 + 1) := by
          rw [𝖁             , add_comm]
        rw [hsw, hget0, hdrop1, map_mul, map_mul]
        ring
    rw [hbij]
    dsimp only [T]
    rw [𝓬               , 𝒦             ]
    refine 𝒞                rfl fun p hp => ?_
    rw [𝓅             ] at hp
    rw [𝕘                 ]
    simp_rw [← 𝒦             , ← 𝒶             ]
    rw [← 𝒦             , sum_comps_blockPoly hγ (p - 1), sum_comps_first_block hγ (m - p),
      show p - 1 + 1 = p by omega, show m - p + 1 = m + 1 - p by omega]
    ring
  rw [hpos_part]
  have hrange : 𝒜            (m + 1) = insert 0 (𝓔          1 m) := by
    ext p; simp only [𝒥               , 𝓵                , 𝓅             ]; omega
  rw [hrange, 𝓳                 (by simp)]
  have hV0 : Vpoly b c 0 = 1 := by simp [Vpoly, Hpoly]
  rw [hV0, one_mul, 𝓶           ]
  have h1 : C (1 - b - c) + C (b + c) = (1 : Polynomial ℝ) := by
    rw [← map_add, show (1 - b - c) + (b + c) = 1 by ring, map_one]
  calc Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
        C (b + c) * ∑ p ∈ 𝓔          1 m, Vpoly b c p * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1 - p)
      = (C (1 - b - c) + C (b + c)) * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
        C (b + c) * ∑ p ∈ 𝓔          1 m, Vpoly b c p * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1 - p) := by
          rw [h1, one_mul]
    _ = C (1 - b - c) * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
        C (b + c) * (Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1) +
          ∑ p ∈ 𝓔          1 m, Vpoly b c p * Hpoly (1 - b) (1 - c) (1 - b - c) (m + 1 - p)) := by ring

private lemma Kmat_diag_le {b c : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hγ1 : b + c ≤ 1) (m i : ℕ) (hi : i < m + 1) :
    Kmat (b + c) (1 - b - c) (mkPi b c) m i i ≤
      (1 + (b + c) * (m : ℝ)) * qClosed (1 - b) (1 - c) b c (m + 1) i := by
  have hγpos : 0 < b + c := by linarith
  have hgen := congrArg (fun p : Polynomial ℝ => p.coeff i) (Kmat_diag_gen_eq hγpos.ne' m)
  rw [𝓓                         , 𝒪                    i] at hgen
  · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, coeff_add] at hgen
    have hpalm := palm_conv_coeff_le hb0 hb1 hc0 hc1 hγ1 (m + 1) i
    have hdet : (1 - b) * (1 - c) - b * c = 1 - b - c := by ring
    have hq := Hpoly_coeff_eq_qClosed (1 - b) (1 - c) b c (m + 1) i
    rw [hdet] at hq
    rw [hgen]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hpalm hγpos.le
    rw [hq, hcast] at hmul
    rw [hq]
    linarith
  · intro j _ hji; simp [coeff_C_mul, coeff_X_pow, hji.symm]
  · intro h; exact absurd (𝒥.mpr                hi) h

/-! ### Lemma A.9: Marked-block deletion identity -/

private lemma blockSum_eq_zero_of_le (π : Fin 2 → ℝ) (ls : List ℕ) (r i h : ℕ)
    (hle : ls.getD r 0 ≤ h) : blockSum π ls r i (i + h) = 0 := by
  unfold blockSum
  refine 𝓌                  fun col _ => ?_
  rw [if_neg (by omega), mul_zero]

private lemma blockSum_set_sub (π : Fin 2 → ℝ) (ls : List ℕ) {r i h : ℕ}
    (hr : r < ls.length) (hh : h < ls[r]) :
    blockSum π ls r i (i + h) = blockSum π (ls.set r (ls[r] - h)) r i i := by
  unfold blockSum
  let eqLen : Fin ls.length ≃ Fin (ls.set r (ls[r] - h)).length :=
    finCongr (𝓆              ).symm
  let eqCol : (Fin ls.length → Fin 2) ≃ (Fin (ls.set r (ls[r] - h)).length → Fin 2) :=
    Equiv.arrowCongr eqLen (Equiv.refl _)
  rw [← eqCol.sum_comp]
  refine 𝒞                rfl fun col _ => ?_
  have hcw : colWeight π (ls.set r (ls[r] - h)) (eqCol col) = colWeight π ls col := by
    unfold colWeight
    rw [← eqLen.prod_comp]
    refine 𝓋                 rfl fun s _ => by simp [eqCol]
  have hoth : otherOnes (ls.set r (ls[r] - h)) (eqCol col) r = otherOnes ls col r := by
    unfold otherOnes
    rw [← eqLen.sum_comp]
    refine 𝒞                rfl fun s _ => ?_
    have hval : (eqLen s : ℕ) = (s : ℕ) := rfl
    have hcol : eqCol col (eqLen s) = col s := by simp [eqCol]
    rw [hval, hcol]
    by_cases hsr : (s : ℕ) = r
    · simp [hsr]
    · simp only [hsr, ne_eq, not_false_eq_true, true_and]
      have hget : (ls.set r (ls[r] - h))[(eqLen s : ℕ)]'(eqLen s).isLt = ls[s] := by
        simp [hval, 𝓚                      (Ne.symm hsr)]
      simp only [Fin.getElem_fin]
      rw [hget]
      rfl
  have hget1 : ls.getD r 0 = ls[r] := by simp [𝒳                         , hr]
  have hget2 : (ls.set r (ls[r] - h)).getD r 0 = ls[r] - h := by
    have hr' : r < (ls.set r (ls[r] - h)).length := by rw [𝓆              ]; exact hr
    rw [𝒳                         , 𝕽                        hr', Option.getD_some, 𝓐                    ]
  rw [hcw, hoth, hget1, hget2]
  congr 1
  refine if_congr ?_ rfl rfl
  omega

private lemma list_sum_set (ls : List ℕ) {r : ℕ} (hr : r < ls.length) (v : ℕ) :
    (ls.set r v).sum + ls[r] = ls.sum + v := by
  induction ls generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero =>
      simp only [𝕳                 , 𝓛            , 𝓖                     ]
      omega
    | succ r =>
      simp only [𝕴                 , 𝓛            , 𝓦                     ]
      have h := ih (by simp at hr; omega)
      omega

private lemma Kmat_deletion (γ ρ : ℝ) (π : Fin 2 → ℝ) {m i h : ℕ} (hm : h ≤ m) :
    Kmat γ ρ π m i (i + h) = ρ ^ h * Kmat γ ρ π (m - h) i i := by
  have hsig1 : Kmat γ ρ π m i (i + h) =
      ∑ p ∈ ((comps m).sigma (fun ls => 𝒜            ls.length)).filter
          (fun p => h < p.1.getD p.2 0),
        skelWeight γ ρ p.1 * blockSum π p.1 p.2 i (i + h) := by
    unfold Kmat
    rw [𝓴                , 𝓬               ]
    refine 𝒞                rfl fun ls _ => ?_
    rw [𝒦             ]
    refine 𝒞                rfl fun r _ => ?_
    by_cases hh : h < ls.getD r 0
    · rw [if_pos hh]
    · rw [if_neg hh, blockSum_eq_zero_of_le π ls r i h (𝔟                hh), mul_zero]
  have hsig2 : ρ ^ h * Kmat γ ρ π (m - h) i i =
      ∑ p ∈ (comps (m - h)).sigma (fun ls => 𝒜            ls.length),
        ρ ^ h * (skelWeight γ ρ p.1 * blockSum π p.1 p.2 i i) := by
    unfold Kmat
    rw [𝒦             , 𝓬               ]
    refine 𝒞                rfl fun ls _ => ?_
    rw [𝒦             , 𝒦             ]
  rw [hsig1, hsig2]
  refine 𝓘              (fun p _ => ⟨p.1.set p.2 (p.1.getD p.2 0 - h), p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [𝒾                , 𝓂               , 𝒥               ] at hp
    obtain ⟨⟨hls, hr⟩, hh⟩ := hp
    have hsum := comps_sum hls
    have hpos := comps_pos hls
    have hget : p.1.getD p.2 0 = p.1[p.2] := by simp [𝒳                         , hr]
    have hss := list_sum_set p.1 hr (p.1.getD p.2 0 - h)
    rw [𝓂               , mem_comps_iff, 𝒥               , 𝓆              ]
    dsimp only
    rw [hget] at hh hss ⊢
    refine ⟨⟨by omega, ?_⟩, hr⟩
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := 𝔓                   hx
    rw [𝓆              ] at hidx
    by_cases hir : idx = p.2
    · subst hir; rw [𝓐                    ]; omega
    · rw [𝓚                      (Ne.symm hir)]; exact hpos _ (𝔅                hidx)
  · intro p1 h1 p2 h2 heq
    simp only [𝒾                , 𝓂               , 𝒥               ] at h1 h2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hset, hr_eq⟩ := heq
    have hlen : p1.1.length = p2.1.length := by
      have := congrArg 𝔑           hset
      simp only [𝓆              ] at this
      exact this
    have hlist : p1.1 = p2.1 := by
      refine 𝕿                hlen fun idx hidx1 hidx2 => ?_
      have hget := congrArg (fun l => l.getD idx 0) hset
      by_cases hir : idx = p1.2
      · subst hir
        have h1' : p1.1.getD p1.2 0 = p1.1[p1.2] := by simp [𝒳                         , hidx1]
        have h2' : p2.1.getD p1.2 0 = p2.1[p1.2] := by simp [𝒳                         , hidx2]
        have hget1 : (p1.1.set p1.2 (p1.1.getD p1.2 0 - h)).getD p1.2 0 = p1.1[p1.2] - h := by
          simp [𝒳                         , 𝓆              , hidx1, 𝓐                    ]
        have hget2 : (p2.1.set p2.2 (p2.1.getD p2.2 0 - h)).getD p1.2 0 = p2.1[p1.2] - h := by
          rw [← hr_eq]
          simp [𝒳                         , 𝓆              , hidx2, 𝓐                    ]
        rw [hget1, hget2] at hget
        have hh1 := h1.2; rw [h1'] at hh1
        have hh2 := h2.2; rw [← hr_eq, h2'] at hh2
        omega
      · have hget1 : (p1.1.set p1.2 (p1.1.getD p1.2 0 - h)).getD idx 0 = p1.1[idx] := by
          simp [𝒳                         , 𝓆              , hidx1, 𝓚                      (Ne.symm hir)]
        have hget2 : (p2.1.set p2.2 (p2.1.getD p2.2 0 - h)).getD idx 0 = p2.1[idx] := by
          rw [← hr_eq]
          simp [𝒳                         , 𝓆              , hidx2, 𝓚                      (Ne.symm hir)]
        rw [hget1, hget2] at hget
        exact hget
    exact Sigma.ext hlist (heq_of_eq hr_eq)
  · intro q hq
    rw [𝓂               , 𝒥               ] at hq
    obtain ⟨hls, hr⟩ := hq
    have hsum := comps_sum hls
    have hpos := comps_pos hls
    have hget : q.1.getD q.2 0 = q.1[q.2] := by simp [𝒳                         , hr]
    have hss := list_sum_set q.1 hr (q.1[q.2] + h)
    refine ⟨⟨q.1.set q.2 (q.1[q.2] + h), q.2⟩, ?_, ?_⟩
    · simp only [𝒾                , 𝓂               , mem_comps_iff, 𝒥               , 𝓆              ]
      have hget_new : (q.1.set q.2 (q.1[q.2] + h)).getD q.2 0 = q.1[q.2] + h := by
        simp [𝒳                         , 𝓆              , hr, 𝓐                    ]
      have hqpos : 0 < q.1[q.2] := hpos _ (𝔅                hr)
      refine ⟨⟨⟨by omega, ?_⟩, hr⟩, by rw [hget_new]; omega⟩
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := 𝔓                   hx
      rw [𝓆              ] at hidx
      by_cases hir : idx = q.2
      · subst hir; rw [𝓐                    ]; omega
      · rw [𝓚                      (Ne.symm hir)]; exact hpos _ (𝔅                hidx)
    · have hget_new : (q.1.set q.2 (q.1[q.2] + h)).getD q.2 0 = q.1[q.2] + h := by
        simp [𝒳                         , 𝓆              , hr, 𝓐                    ]
      have hback : (q.1.set q.2 (q.1[q.2] + h)).set q.2 (q.1[q.2] + h - h) = q.1 := by
        rw [𝓍                 , 𝕱           , 𝕲                    ]
      simp only [hget_new, hback]
  · intro p hp
    simp only [𝒾                , 𝓂               , 𝒥               ] at hp
    obtain ⟨⟨hls, hr⟩, hh⟩ := hp
    have hget : p.1.getD p.2 0 = p.1[p.2] := by simp [𝒳                         , hr]
    rw [hget] at hh ⊢
    rw [blockSum_set_sub π p.1 hr hh]
    have hss := list_sum_set p.1 hr (p.1[p.2] - h)
    have hle := comps_length_le_sum hls
    have hle_new : (p.1.set p.2 (p.1[p.2] - h)).length ≤ (p.1.set p.2 (p.1[p.2] - h)).sum := by
      refine list_length_le_sum fun x hx => ?_
      obtain ⟨idx, hidx, rfl⟩ := 𝔓                   hx
      rw [𝓆              ] at hidx
      by_cases hir : idx = p.2
      · subst hir; rw [𝓐                    ]; omega
      · rw [𝓚                      (Ne.symm hir)]; exact comps_pos hls _ (𝔅                hidx)
    have hsw : skelWeight γ ρ p.1 = ρ ^ h * skelWeight γ ρ (p.1.set p.2 (p.1[p.2] - h)) := by
      unfold skelWeight
      rw [𝓆              ] at hle_new ⊢
      rw [show p.1.sum - p.1.length = h + ((p.1.set p.2 (p.1[p.2] - h)).sum - p.1.length) by omega,
        pow_add]
      ring
    rw [hsw]
    ring

/-! ### Persistent Poincaré inequality (`0 < b, c < 1`, `b + c ≤ 1`, `1 ≤ n`) -/

private lemma persistent_poincare {b c : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hγ1 : b + c ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (f : Counts 2 → ℝ) :
    ((b + c) / (4 * (n : ℝ))) * windowVariance n (mkKernel b c) (mkPi b c) f ≤
      windowEnergy n (mkKernel b c) (mkPi b c) f := by
  obtain ⟨m, rfl⟩ := 𝓙                       hn
  rw [𝔎            1 m]
  set γ := b + c
  set ρ := 1 - b - c
  set π := mkPi b c
  have hγpos : 0 < γ := by dsimp only [γ]; linarith
  have hρnn : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρlt : ρ < 1 := by dsimp only [ρ]; linarith
  have hγρ : ρ + γ = 1 := by dsimp only [γ, ρ]; ring
  have hπ0pos : 0 < π 0 := by simp only [π, mkPi, 𝒲                   ]; positivity
  have hπ1pos : 0 < π 1 := by simp only [π, mkPi, 𝒸                  , 𝒲                   ]; positivity
  have hπs : π 0 + π 1 = 1 := by
    simp only [π, mkPi, 𝒲                   , 𝒸                  ]
    field_simp [hγpos.ne']; ring
  have hπnn : ∀ a : Fin 2, 0 ≤ π a := fun a => by
    rcases fin2_cases a with rfl | rfl <;> linarith
  have hdb : ∀ i j : Fin 2, π i * mkKernel b c i j = π j * mkKernel b c j i :=
    (mkKernel_reversible hb0 hb1.le hc0 hc1.le).2.2.2.2.1
  let φ : ℕ → ℝ := fun k => f (mkCounts (m + 1) k)
  let g : ℕ → ℝ := fun i => φ (i + 1) - φ i
  -- Step 1: windowVariance = varComp
  have hvar_eq : windowVariance (m + 1) (mkKernel b c) π f = varComp γ ρ π m (fun k _ => φ k) := by
    rw [windowVariance_eq]
    unfold variance varComp
    have hexp : ∀ h : ℕ → ℝ,
        (∑ k : Fin (m + 2), nu (m + 1) (mkKernel b c) π k * h k) =
        expectComp γ ρ π m (fun k _ => h k) := by
      intro h
      rw [expectComp_eq_pathWeight hγpos.ne']
      dsimp only [π]
      simp_rw [nu_succ_eq_path m, 𝒶             ]
      rw [𝒴              ]
      refine 𝒞                rfl fun w _ => ?_
      have hlt : count1 w < m + 2 := 𝓣                 (count1_le w)
      rw [𝒪                    ⟨count1 w, hlt⟩]
      · simp
      · intro k _ hk
        simp only [ite_mul, zero_mul, ite_eq_right_iff]
        intro heq; exact absurd (Fin.ext heq.symm) hk
      · intro hmem; exact absurd (𝒯               _) hmem
    rw [hexp φ, hexp (fun k => (φ k - expectComp γ ρ π m (fun k _ => φ k)) ^ 2)]
  -- Step 2: varComp ≤ blockEnergy = π0 * π1 * g^T K g
  have hpoinc : windowVariance (m + 1) (mkKernel b c) π f ≤
      π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), ∑ j ∈ 𝒜            (m + 1),
        Kmat γ ρ π m i j * g i * g j := by
    rw [hvar_eq]
    exact (annealed_block_poincare hγpos.le hρnn hγρ hπ0pos.le hπ1pos.le hπs m (fun k _ => φ k)).trans
      (le_of_eq (blockEnergy_count_eq_Kmat γ ρ π m φ))
  -- Step 3: Entrywise Schur bound on Kmat
  set s := 𝓏         ρ
  have hs0 : 0 ≤ s := 𝕫                ρ
  have hs1 : s ≤ 1 := by
    rw [show (1 : ℝ) = 𝓏         1 from 𝕪.symm            ]
    exact 𝕁                 hρlt.le
  have hs2 : s ^ 2 = ρ := 𝔫            hρnn
  have h1ms2 : 1 - s ^ 2 = γ := by rw [hs2]; dsimp only [γ, ρ]; ring
  let q : ℕ → ℝ := fun i => qClosed (1 - b) (1 - c) b c (m + 1) i
  let w : ℕ → ℝ := fun h => s ^ h * (1 + (1 - s ^ 2) * (((m + 1) - h - 1 : ℕ) : ℝ))
  have hqnn : ∀ i, 0 ≤ q i := by
    intro i; dsimp only [q, qClosed]
    split_ifs
    · exact Qbin_nonneg (by linarith) (by linarith) (by positivity) _ _
    · rfl
  have hwnn : ∀ h, 0 ≤ w h := by
    intro h; dsimp only [w]
    rw [h1ms2]
    positivity
  have hKentry : ∀ i < m + 1, ∀ j < m + 1,
      Kmat γ ρ π m i j ≤ w (𝓗        i j) * 𝓏         (q i * q j) := by
    have hupper : ∀ i h : ℕ, i + h < m + 1 →
        Kmat γ ρ π m i (i + h) ≤ w h * 𝓏         (q i * q (i + h)) := by
      intro i h hih
      have hhm : h ≤ m := by omega
      rw [Kmat_deletion γ ρ π hhm]
      have hdiag := Kmat_diag_le hb0 hb1 hc0 hc1 hγ1 (m - h) i (by omega)
      have hcross := qClosed_cross_le (α := 1 - b) (δ := 1 - c) (β := b) (χ := c) (ρ := ρ)
        (by linarith) (by linarith) (by positivity) hρnn (by dsimp only [ρ]; nlinarith) hih
      have hsqrt_cross : s ^ h * qClosed (1 - b) (1 - c) b c (m + 1 - h) i ≤
          𝓏         (q i * q (i + h)) := by
        have hqnh : 0 ≤ qClosed (1 - b) (1 - c) b c (m + 1 - h) i := by
          dsimp only [qClosed]
          split_ifs
          · exact Qbin_nonneg (by linarith) (by linarith) (by positivity) _ _
          · rfl
        have hsq_le : (s ^ h * qClosed (1 - b) (1 - c) b c (m + 1 - h) i) ^ 2 ≤ q i * q (i + h) := by
          rw [mul_pow, ← pow_mul, mul_comm h 2, pow_mul, hs2]
          exact hcross
        have h1 := 𝕁                 hsq_le
        rwa [𝕩            (mul_nonneg (pow_nonneg hs0 h) hqnh)] at h1
      have h1mh : m - h + 1 = m + 1 - h := by omega
      have hmh : (m + 1) - h - 1 = m - h := by omega
      have hρh : ρ ^ h = s ^ h * s ^ h := by
        rw [← hs2, ← mul_pow, ← sq]
      calc ρ ^ h * Kmat γ ρ π (m - h) i i
          ≤ ρ ^ h * ((1 + γ * ((m - h : ℕ) : ℝ)) * qClosed (1 - b) (1 - c) b c (m - h + 1) i) :=
            mul_le_mul_of_nonneg_left hdiag (pow_nonneg hρnn h)
        _ = (s ^ h * (1 + γ * ((m - h : ℕ) : ℝ))) * (s ^ h * qClosed (1 - b) (1 - c) b c (m + 1 - h) i) := by
            rw [h1mh, hρh]; ring
        _ ≤ (s ^ h * (1 + γ * ((m - h : ℕ) : ℝ))) * 𝓏         (q i * q (i + h)) :=
            mul_le_mul_of_nonneg_left hsqrt_cross (by positivity)
        _ = w h * 𝓏         (q i * q (i + h)) := by
            dsimp only [w]; rw [h1ms2, hmh]
    intro i hi j hj
    rcases le_total i j with hij | hji
    · have hdist : 𝓗        i j = j - i := 𝔬                     hij
      have hji' : i + (j - i) = j := by omega
      have hres := hupper i (j - i) (by omega)
      rwa [hji', ← hdist] at hres
    · have hdist : 𝓗        i j = i - j := 𝔧                           hji
      have hij' : j + (i - j) = i := by omega
      have hres := hupper j (i - j) (by omega)
      rw [Kmat_comm, mul_comm (q i) (q j)]
      rwa [hij', ← hdist] at hres
  have hR : w 0 + 2 * ∑ h ∈ 𝒬          1 (m + 1), w h ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
    have hschur := schur_row_sum_le hs0 (m + 1) (𝔉            m)
    have hw0 : w 0 = 1 + (1 - s ^ 2) * (((m + 1) - 1 : ℕ) : ℝ) := by
      dsimp only [w]; simp
    rw [hw0]
    have h4 : ((m + 1 : ℕ) : ℝ) * (1 + s) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
      have hsq4 : (1 + s) ^ 2 ≤ 4 := by nlinarith
      have hnpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    exact hschur.trans h4
  have hquad := quad_form_le_of_entry_bound (g := g) hqnn hwnn hKentry
    (fun i _ j _ => Kmat_nonneg hγpos.le hρnn hπnn m i j) hR
  -- Step 4: Match q i with condC
  have hcond_eq : ∀ i ∈ 𝒜            (m + 1),
      condC (m + 1) (mkKernel b c) π i = γ * π 0 * π 1 * q i := by
    intro i hi
    rw [𝒥               ] at hi
    have hgen := congrArg (fun p : Polynomial ℝ => p.coeff i) (condC_gen_eq hγpos.ne' (m + 1) (𝔉            m))
    rw [𝓓                         , 𝒪                    i] at hgen
    · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] at hgen
      have hdet : (1 - b) * (1 - c) - b * c = 1 - b - c := by ring
      have hq := Hpoly_coeff_eq_qClosed (1 - b) (1 - c) b c (m + 1) i
      rw [hdet] at hq
      rw [hgen, hq]
    · intro j _ hji; simp [coeff_C_mul, coeff_X_pow, hji.symm]
    · intro h; exact absurd (𝒥.mpr                hi) h
  have hEeq : windowEnergy (m + 1) (mkKernel b c) π f =
      γ * π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), q i * (g i) ^ 2 := by
    rw [windowEnergy_eq hdb, 𝒦             ]
    refine 𝒞                rfl fun i hi => ?_
    rw [hcond_eq i hi]
    dsimp only [g, φ]; ring
  rw [hEeq]
  have hmul_quad := mul_le_mul_of_nonneg_left hquad (mul_nonneg hπ0pos.le hπ1pos.le)
  have hcomb : windowVariance (m + 1) (mkKernel b c) π f ≤
      4 * ((m + 1 : ℕ) : ℝ) * (π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), q i * (g i) ^ 2) := by
    have := hpoinc.trans hmul_quad
    linarith
  have h4npos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hcomb (div_nonneg hγpos.le h4npos.le)
  have hrhs : (γ / (4 * ((m + 1 : ℕ) : ℝ))) *
      (4 * ((m + 1 : ℕ) : ℝ) * (π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), q i * (g i) ^ 2)) =
      γ * π 0 * π 1 * ∑ i ∈ 𝒜            (m + 1), q i * (g i) ^ 2 := by
    field_simp [h4npos.ne']
  linarith

/-! ### Stage 5: Interior unification, boundary perturbation, and lower bound (`1 / 4 ≤ a`) -/

private lemma interior_poincare {b c : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) (hn : 1 ≤ n) (f : Counts 2 → ℝ) :
    ((b + c) / (4 * (n : ℝ))) * windowVariance n (mkKernel b c) (mkPi b c) f ≤
      windowEnergy n (mkKernel b c) (mkPi b c) f := by
  rcases le_total (b + c) 1 with hle | hge
  · exact persistent_poincare hb0 hb1 hc0 hc1 hle n hn f
  · exact antipersistent_poincare hb0 hb1 hc0 hc1 hge n hn f

private lemma all_poincare {b c : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (n : ℕ) (hn : 1 ≤ n) (f : Counts 2 → ℝ) :
    ((b + c) / (4 * (n : ℝ))) * windowVariance n (mkKernel b c) (mkPi b c) f ≤
      windowEnergy n (mkKernel b c) (mkPi b c) f := by
  have hγpos : 0 < b + c := by linarith
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  let π0 : ℝ := c / (b + c)
  let π1 : ℝ := b / (b + c)
  let bk : ℕ → ℝ := fun k => (1 - ε k) * b + ε k * π1
  let ck : ℕ → ℝ := fun k => (1 - ε k) * c + ε k * π0
  have hε0 : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε1 : ∀ k, ε k < 1 := fun k => by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := 𝓨               k
    linarith
  have hπ0pos : 0 < π0 := by dsimp only [π0]; positivity
  have hπ1pos : 0 < π1 := by dsimp only [π1]; positivity
  have hπ0lt : π0 < 1 := by dsimp only [π0]; rw [div_lt_one hγpos]; linarith
  have hπ1lt : π1 < 1 := by dsimp only [π1]; rw [div_lt_one hγpos]; linarith
  have hπsum : π0 + π1 = 1 := by dsimp only [π0, π1]; field_simp [hγpos.ne']; ring
  have hbk0 : ∀ k, 0 < bk k := fun k => by
    dsimp only [bk]
    have h1 := mul_pos (sub_pos.mpr (hε1 k)) hb0
    have h2 := mul_pos (hε0 k) hπ1pos
    linarith
  have hbk1 : ∀ k, bk k < 1 := fun k => by
    dsimp only [bk]
    have h1 : (1 - ε k) * b ≤ (1 - ε k) * 1 := mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr (hε1 k).le)
    have h2 : ε k * π1 < ε k * 1 := mul_lt_mul_of_pos_left hπ1lt (hε0 k)
    linarith
  have hck0 : ∀ k, 0 < ck k := fun k => by
    dsimp only [ck]
    have h1 := mul_pos (sub_pos.mpr (hε1 k)) hc0
    have h2 := mul_pos (hε0 k) hπ0pos
    linarith
  have hck1 : ∀ k, ck k < 1 := fun k => by
    dsimp only [ck]
    have h1 : (1 - ε k) * c ≤ (1 - ε k) * 1 := mul_le_mul_of_nonneg_left hc1 (sub_nonneg.mpr (hε1 k).le)
    have h2 : ε k * π0 < ε k * 1 := mul_lt_mul_of_pos_left hπ0lt (hε0 k)
    linarith
  have hmkPi_eq : ∀ k, mkPi (bk k) (ck k) = mkPi b c := by
    intro k
    have hsumk : 0 < bk k + ck k := by linarith [hbk0 k, hck0 k]
    funext i
    rcases fin2_cases i with rfl | rfl
    · simp only [mkPi, 𝒲                   ]
      rw [div_eq_div_iff hsumk.ne' hγpos.ne']
      dsimp only [bk, ck, π0, π1]
      field_simp [hγpos.ne']
    · simp only [mkPi, 𝒸                  , 𝒲                   ]
      rw [div_eq_div_iff hsumk.ne' hγpos.ne']
      dsimp only [bk, ck, π0, π1]
      field_simp [hγpos.ne']
  have hε_lim : 𝒱              ε 𝒵            (nhds 0) := by
    have h1 : 𝒱              (fun k : ℕ => ((k : ℝ) + 2)) 𝒵            𝒵            :=
      𝔙                        tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : 𝒱              (fun k : ℕ => ((k : ℝ) + 2)⁻¹) 𝒵            (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [ε, one_div] using h2
  have hbk_lim : 𝒱              bk 𝒵            (nhds b) := by
    have h1 : 𝒱              (fun k => (1 - ε k) * b + ε k * π1) 𝒵           
        (nhds ((1 - 0) * b + 0 * π1)) :=
      ((tendsto_const_nhds.sub hε_lim).mul tendsto_const_nhds).add (hε_lim.mul tendsto_const_nhds)
    simpa [bk] using h1
  have hck_lim : 𝒱              ck 𝒵            (nhds c) := by
    have h1 : 𝒱              (fun k => (1 - ε k) * c + ε k * π0) 𝒵           
        (nhds ((1 - 0) * c + 0 * π0)) :=
      ((tendsto_const_nhds.sub hε_lim).mul tendsto_const_nhds).add (hε_lim.mul tendsto_const_nhds)
    simpa [ck] using h1
  have hK_lim : ∀ i j : Fin 2,
      𝒱              (fun k => mkKernel (bk k) (ck k) i j) 𝒵            (nhds (mkKernel b c i j)) := by
    intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [mkKernel, 𝒲                   , 𝒸                  ]
    · exact tendsto_const_nhds.sub hbk_lim
    · exact hbk_lim
    · exact hck_lim
    · exact tendsto_const_nhds.sub hck_lim
  have hpw_lim : ∀ w : BinPath n,
      𝒱              (fun k => pathWeight (mkKernel (bk k) (ck k)) (mkPi b c) w) 𝒵           
        (nhds (pathWeight (mkKernel b c) (mkPi b c) w)) := by
    intro w
    unfold pathWeight
    exact tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun i _ => hK_lim (w i.castSucc) (w i.succ))
  have hvar_lim :
      𝒱              (fun k => windowVariance n (mkKernel (bk k) (ck k)) (mkPi b c) f) 𝒵           
        (nhds (windowVariance n (mkKernel b c) (mkPi b c) f)) := by
    unfold windowVariance variance
    have hmean_lim :
        𝒱             
          (fun k => ∑ w : BinPath n, pathWeight (mkKernel (bk k) (ck k)) (mkPi b c) w *
            f (occupation (fun i : Fin n => w i.castSucc)))
          𝒵           
          (nhds (∑ w : BinPath n, pathWeight (mkKernel b c) (mkPi b c) w *
            f (occupation (fun i : Fin n => w i.castSucc)))) :=
      tendsto_finsetSum _ fun w _ => (hpw_lim w).mul tendsto_const_nhds
    exact tendsto_finsetSum _ fun w _ =>
      (hpw_lim w).mul ((tendsto_const_nhds.sub hmean_lim).pow 2)
  have henergy_lim :
      𝒱              (fun k => windowEnergy n (mkKernel (bk k) (ck k)) (mkPi b c) f) 𝒵           
        (nhds (windowEnergy n (mkKernel b c) (mkPi b c) f)) := by
    unfold windowEnergy
    exact (tendsto_finsetSum _ fun w _ => (hpw_lim w).mul tendsto_const_nhds).div_const 2
  have hlhs_lim :
      𝒱             
        (fun k => ((bk k + ck k) / (4 * (n : ℝ))) * windowVariance n (mkKernel (bk k) (ck k)) (mkPi b c) f)
        𝒵           
        (nhds (((b + c) / (4 * (n : ℝ))) * windowVariance n (mkKernel b c) (mkPi b c) f)) :=
    (((hbk_lim.add hck_lim).div_const (4 * (n : ℝ)))).mul hvar_lim
  refine le_of_tendsto_of_tendsto' hlhs_lim henergy_lim fun k => ?_
  have hstep := interior_poincare (hbk0 k) (hbk1 k) (hck0 k) (hck1 k) n hn f
  rwa [hmkPi_eq k] at hstep

private lemma normalizedRatios_lower_bound :
    ∀ a ∈ normalizedRatios 2, (1 / 4 : ℝ) ≤ a := by
  rintro a ⟨n, P, π, hn, hrev, rfl⟩
  have hparams := kernel_params hrev
  dsimp only at hparams
  obtain ⟨hb0, hb1, hc0, hc1, hPeq, hπeq⟩ := hparams
  set b := P 0 1
  set c := P 1 0
  have hγpos : 0 < b + c := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := 𝓷.mpr            (by omega)
  have hgap : baseGap P π = b + c := by
    rw [hPeq, hπeq]
    exact baseGap_mkKernel hb0 hc0
  rw [hgap]
  have hproj : (b + c) / (4 * (n : ℝ)) ≤ projectedGap n P π := by
    unfold projectedGap
    split_ifs with h
    · obtain ⟨f0, hf0⟩ := h
      refine le_csInf ⟨windowEnergy n P π f0 / windowVariance n P π f0, f0, hf0, rfl⟩ ?_
      rintro x ⟨f, hf, rfl⟩
      rw [le_div_iff₀ hf, hPeq, hπeq]
      exact all_poincare hb0 hb1 hc0 hc1 n (by omega) f
    · rw [div_le_one (by positivity)]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
  rw [le_div_iff₀ hγpos]
  have hmul := mul_le_mul_of_nonneg_left hproj hnpos.le
  have hsimp : (n : ℝ) * ((b + c) / (4 * (n : ℝ))) = (1 / 4 : ℝ) * (b + c) := by
    field_simp [hnpos.ne']
  linarith

/-! ### Stage 6: Sharpness upper bound (`1 / 4` is greatest lower bound) and `OMA.solution` -/

private def tent (M r : ℕ) : ℝ :=
  if r ≤ M then (r : ℝ)
  else if r ≤ 2 * M then ((2 * M - r : ℕ) : ℝ)
  else 0

private noncomputable def tentExp (s : ℝ) (M r : ℕ) : ℝ :=
  s⁻¹ ^ r * tent M r

private lemma tent_zero (M : ℕ) : tent M 0 = 0 := by simp [tent]

private lemma tent_eq_zero_of_ge {M r : ℕ} (hr : 2 * M ≤ r) : tent M r = 0 := by
  unfold tent
  by_cases h1 : r ≤ M
  · have hM0 : M = 0 := by omega
    have hr0 : r = 0 := by omega
    simp [hM0, hr0]
  · rw [if_neg h1]
    by_cases h2 : r ≤ 2 * M
    · rw [if_pos h2, show 2 * M - r = 0 by omega]; simp
    · rw [if_neg h2]

private lemma tent_nonneg (M r : ℕ) : 0 ≤ tent M r := by
  unfold tent
  split_ifs <;> positivity

private lemma tent_diff_sq {M r : ℕ} (hr : r < 2 * M) :
    (tent M (r + 1) - tent M r) ^ 2 = 1 := by
  unfold tent
  by_cases h1 : r < M
  · rw [if_pos (by omega : r + 1 ≤ M), if_pos (by omega : r ≤ M)]
    push_cast; ring
  · rw [if_neg (by omega : ¬ r + 1 ≤ M), if_pos (by omega : r + 1 ≤ 2 * M)]
    have hcast : ((2 * M - r : ℕ) : ℝ) = ((2 * M - (r + 1) : ℕ) : ℝ) + 1 := by
      have : 2 * M - r = (2 * M - (r + 1)) + 1 := by omega
      rw [this, 𝕐           , 𝔞           ]
    by_cases h2 : r ≤ M
    · have hrM : r = M := by omega
      rw [if_pos h2]
      have hsub : ((2 * M - (r + 1) : ℕ) : ℝ) + 1 = (r : ℝ) := by
        have : 2 * M - (r + 1) + 1 = r := by omega
        exact_mod_cast this
      linarith [show (((2 * M - (r + 1) : ℕ) : ℝ) - (r : ℝ)) ^ 2 = 1 by nlinarith]
    · rw [if_neg h2, if_pos (by omega : r ≤ 2 * M), hcast]
      ring

private lemma tent_energy_sum {s : ℝ} (hs : s ≠ 0) (M : ℕ) :
    (∑ r ∈ 𝒜            (2 * M), s ^ (2 * r) * (tentExp s M (r + 1) - tentExp s M r) ^ 2) =
      (s⁻¹ - 1) ^ 2 * (∑ r ∈ 𝒬          1 (2 * M), tent M r ^ 2) + (2 * (M : ℝ)) * s⁻¹ := by
  have hterm : ∀ r ∈ 𝒜            (2 * M),
      s ^ (2 * r) * (tentExp s M (r + 1) - tentExp s M r) ^ 2 =
        (s⁻¹ - 1) ^ 2 * tent M r ^ 2 +
        s⁻¹ * (s⁻¹ - 1) * (tent M (r + 1) ^ 2 - tent M r ^ 2) +
        s⁻¹ := by
    intro r hr
    rw [𝒥               ] at hr
    unfold tentExp
    have hpow : s ^ (2 * r) * (s⁻¹ ^ (r + 1) * tent M (r + 1) - s⁻¹ ^ r * tent M r) ^ 2 =
        (s⁻¹ * tent M (r + 1) - tent M r) ^ 2 := by
      have hcancel : s ^ r * s⁻¹ ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
      calc s ^ (2 * r) * (s⁻¹ ^ (r + 1) * tent M (r + 1) - s⁻¹ ^ r * tent M r) ^ 2
          = (s ^ r * (s⁻¹ ^ (r + 1) * tent M (r + 1) - s⁻¹ ^ r * tent M r)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2]
        _ = ((s ^ r * s⁻¹ ^ r) * (s⁻¹ * tent M (r + 1)) - (s ^ r * s⁻¹ ^ r) * tent M r) ^ 2 := by
            rw [pow_succ]; ring
        _ = (s⁻¹ * tent M (r + 1) - tent M r) ^ 2 := by rw [hcancel]; ring
    rw [hpow]
    have hdiff := tent_diff_sq hr
    have hid : (s⁻¹ * tent M (r + 1) - tent M r) ^ 2 =
        (s⁻¹ - 1) ^ 2 * tent M r ^ 2 +
        s⁻¹ * (s⁻¹ - 1) * (tent M (r + 1) ^ 2 - tent M r ^ 2) +
        s⁻¹ * (tent M (r + 1) - tent M r) ^ 2 := by ring
    rw [hid, hdiff, mul_one]
  rw [𝒞                rfl hterm, 𝒩                     , 𝒩                     ,
    ← 𝒦             , ← 𝒦             ]
  have htel : ∑ r ∈ 𝒜            (2 * M), (tent M (r + 1) ^ 2 - tent M r ^ 2) = 0 := by
    have hsum : ∀ k : ℕ, ∑ r ∈ 𝒜            k, (tent M (r + 1) ^ 2 - tent M r ^ 2) =
        tent M k ^ 2 - tent M 0 ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [𝓁                    , ih]; ring
    rw [hsum (2 * M), tent_eq_zero_of_ge le_rfl, tent_zero]
    ring
  have hsq : ∑ r ∈ 𝒜            (2 * M), tent M r ^ 2 = ∑ r ∈ 𝒬          1 (2 * M), tent M r ^ 2 := by
    cases M with
    | zero => simp
    | succ M =>
      rw [show 𝒜            (2 * (M + 1)) = insert 0 (𝒬          1 (2 * (M + 1))) by
        ext x; simp only [𝒥               , 𝓵                , 𝒰             ]; omega,
        𝓳                 (by simp), tent_zero]
      simp
  rw [htel, hsq]
  simp only [𝔸               , 𝔶                , nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma tent_sum_sq_ge {M : ℕ} (hM : 1 ≤ M) :
    ((M : ℝ) ^ 3) / 3 ≤ ∑ r ∈ 𝒬          1 (2 * M), tent M r ^ 2 := by
  have hsum_sq : ∀ k : ℕ, ((k : ℝ) ^ 3) / 3 ≤ ∑ r ∈ 𝒜            (k + 1), (r : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [𝓁                    ]
      push_cast
      have hk : (0 : ℝ) ≤ (k : ℝ) := 𝓨               k
      nlinarith
  have h1 : ∑ r ∈ 𝒜            (M + 1), (r : ℝ) ^ 2 = ∑ r ∈ 𝒬          1 (M + 1), tent M r ^ 2 := by
    rw [show 𝒜            (M + 1) = insert 0 (𝒬          1 (M + 1)) by
      ext x; simp only [𝒥               , 𝓵                , 𝒰             ]; omega,
      𝓳                 (by simp)]
    simp only [𝓻            , zero_pow two_ne_zero, zero_add]
    refine 𝒞                rfl fun r hr => ?_
    rw [𝒰             ] at hr
    unfold tent
    rw [if_pos (by omega)]
  have h2 : ∑ r ∈ 𝒬          1 (M + 1), tent M r ^ 2 ≤ ∑ r ∈ 𝒬          1 (2 * M), tent M r ^ 2 :=
    𝓈                                     (𝓼                           (by omega))
      fun _ _ _ => sq_nonneg _
  exact (hsum_sq M).trans (by rw [h1]; exact h2)

private lemma variance_eq_second_sub_sq {α : Type*} [Fintype α] {μ f : α → ℝ}
    (hsum : ∑ x, μ x = 1) :
    variance μ f = (∑ x, μ x * f x ^ 2) - (∑ x, μ x * f x) ^ 2 := by
  unfold variance
  set m := ∑ x, μ x * f x
  have hpt : ∀ x, μ x * (f x - m) ^ 2 = μ x * f x ^ 2 - 2 * m * (μ x * f x) + m ^ 2 * μ x :=
    fun x => by ring
  simp_rw [hpt, 𝒩                     , 𝒻                     , ← 𝒦             , hsum]
  change (∑ x, μ x * f x ^ 2) - 2 * m * m + m ^ 2 * 1 = (∑ x, μ x * f x ^ 2) - m ^ 2
  ring

private def blockPath (n r a : ℕ) : BinPath n :=
  fun i => if a ≤ (i : ℕ) ∧ (i : ℕ) < a + r then 0 else 1

private lemma count1_blockPath {n r a : ℕ} (_ha : 1 ≤ a) (har : a + r < n) :
    count1 (fun i : Fin n => blockPath n r a i.castSucc) = n - r := by
  have h0 : (𝓑.filter           fun i : Fin n => blockPath n r a i.castSucc = 0).card = r := by
    have hbij : (𝓑.filter           fun i : Fin n => blockPath n r a i.castSucc = 0).card =
        (𝒬          a (a + r)).card := by
      refine 𝕦               (fun i _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        rw [𝒾                ] at hi
        have hi2 : (if a ≤ (i : ℕ) ∧ (i : ℕ) < a + r then (0 : Fin 2) else 1) = 0 := hi.2
        rw [𝒰             ]
        by_contra hnot
        rw [if_neg hnot] at hi2
        exact absurd hi2 (by decide)
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro j hj
        rw [𝒰             ] at hj
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        rw [𝒾                ]
        refine ⟨𝒯               _, ?_⟩
        change (if a ≤ j ∧ j < a + r then (0 : Fin 2) else 1) = 0
        rw [if_pos hj]
    rw [hbij, 𝔍           ]; omega
  have hsum : (𝓑.filter           fun i : Fin n => blockPath n r a i.castSucc = 0).card +
      count1 (fun i : Fin n => blockPath n r a i.castSucc) = n := by
    rw [𝔖                 , count1_eq_sum, ← 𝒩                     ]
    have h1 : ∀ i : Fin n,
        (if blockPath n r a i.castSucc = 0 then 1 else 0) +
        (if blockPath n r a i.castSucc = 1 then 1 else 0) = 1 := by
      intro i; rcases fin2_cases (blockPath n r a i.castSucc) with h | h <;> simp [h]
    simp [h1]
  omega

private lemma blockPath_inj {n r1 a1 r2 a2 : ℕ}
    (hr1 : 1 ≤ r1) (ha1 : 1 ≤ a1) (har1 : a1 + r1 < n)
    (_hr2 : 1 ≤ r2) (ha2 : 1 ≤ a2) (har2 : a2 + r2 < n)
    (heq : blockPath n r1 a1 = blockPath n r2 a2) : r1 = r2 ∧ a1 = a2 := by
  have hc1 := count1_blockPath ha1 har1
  have hc2 := count1_blockPath ha2 har2
  rw [heq] at hc1
  have hr : r1 = r2 := by omega
  have ha : a1 = a2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval := congrFun heq ⟨a1, by omega⟩
      simp only [blockPath] at hval
      rw [if_pos (by omega), if_neg (by omega)] at hval
      exact absurd hval (by decide)
    · have hval := congrFun heq ⟨a2, by omega⟩
      simp only [blockPath] at hval
      rw [if_neg (by omega), if_pos (by omega)] at hval
      exact absurd hval (by decide)
  exact ⟨hr, ha⟩

private lemma pathWeight_blockPath {p q : ℝ} {n r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (har : a + r < n) :
    pathWeight (mkKernel p q) (mkPi p q) (blockPath n r a) =
      (p / (p + q)) * q * p * (1 - p) ^ (r - 1) * (1 - q) ^ (n - r - 1) := by
  unfold pathWeight
  have h0 : blockPath n r a 0 = 1 := by
    change (if a ≤ (0 : Fin (n + 1)).val ∧ (0 : Fin (n + 1)).val < a + r then (0 : Fin 2) else 1) = 1
    rw [if_neg (by simp; omega)]
  rw [h0]
  simp only [mkPi, 𝒸                  , 𝒲                   ]
  -- Partition Fin n transitions into 4 disjoint pieces
  have hprod : (∏ i : Fin n, mkKernel p q (blockPath n r a i.castSucc) (blockPath n r a i.succ)) =
      q * p * (1 - p) ^ (r - 1) * (1 - q) ^ (n - r - 1) := by
    have hstep : ∀ i : Fin n,
        mkKernel p q (blockPath n r a i.castSucc) (blockPath n r a i.succ) =
        if (i : ℕ) = a - 1 then q
        else if a ≤ (i : ℕ) ∧ (i : ℕ) < a + r - 1 then 1 - p
        else if (i : ℕ) = a + r - 1 then p
        else 1 - q := by
      intro i
      simp only [blockPath, Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : (i : ℕ) = a - 1
      · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
        simp [mkKernel]
      · rw [if_neg h1]
        by_cases h2 : a ≤ (i : ℕ) ∧ (i : ℕ) < a + r - 1
        · rw [if_pos h2, if_pos (by omega), if_pos (by omega)]
          simp [mkKernel]
        · rw [if_neg h2]
          by_cases h3 : (i : ℕ) = a + r - 1
          · rw [if_pos h3, if_pos (by omega), if_neg (by omega)]
            simp [mkKernel]
          · rw [if_neg h3, if_neg (by omega), if_neg (by omega)]
            simp [mkKernel]
    rw [𝓋                 rfl fun i _ => hstep i,
      Fin.prod_univ_eq_prod_range (fun i : ℕ =>
        if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
        else if i = a + r - 1 then p else 1 - q)]
    let s1 : Finset ℕ := {a - 1}
    let s2 : Finset ℕ := 𝒬          a (a + r - 1)
    let s3 : Finset ℕ := {a + r - 1}
    let s4 : Finset ℕ := 𝒜            (a - 1) ∪ 𝒬          (a + r) n
    have hunion : 𝒜            n = s1 ∪ (s2 ∪ (s3 ∪ s4)) := by
      ext i; simp only [s1, s2, s3, s4, 𝒥               , 𝓥               ,
        𝓫                   , 𝒰             ]; omega
    have hd1 : Disjoint s1 (s2 ∪ (s3 ∪ s4)) := by
      rw [𝓠                   ]; intro i hi1 hi2
      simp only [s1, s2, s3, s4, 𝓥               , 𝓫                   , 𝒰             ,
        𝒥               ] at hi1 hi2; omega
    have hd2 : Disjoint s2 (s3 ∪ s4) := by
      rw [𝓠                   ]; intro i hi1 hi2
      simp only [s2, s3, s4, 𝓥               , 𝓫                   , 𝒰             ,
        𝒥               ] at hi1 hi2; omega
    have hd3 : Disjoint s3 s4 := by
      rw [𝓠                   ]; intro i hi1 hi2
      simp only [s3, s4, 𝓥               , 𝓫                   , 𝒰             ,
        𝒥               ] at hi1 hi2; omega
    have hd4 : Disjoint (𝒜            (a - 1)) (𝒬          (a + r) n) := by
      rw [𝓠                   ]; intro i hi1 hi2
      simp only [𝒥               , 𝒰             ] at hi1 hi2; omega
    rw [hunion, 𝔘                 hd1, 𝔘                 hd2, 𝔘                 hd3]
    have hp1 : ∏ i ∈ s1, (if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
        else if i = a + r - 1 then p else 1 - q) = q := by
      simp [s1]
    have hp2 : ∏ i ∈ s2, (if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
        else if i = a + r - 1 then p else 1 - q) = (1 - p) ^ (r - 1) := by
      have hc : ∀ i ∈ s2, (if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
          else if i = a + r - 1 then p else 1 - q) = 1 - p := by
        intro i hi; simp only [s2, 𝒰             ] at hi
        rw [if_neg (by omega), if_pos hi]
      rw [𝓋                 rfl hc, 𝔵                ]
      simp only [s2, 𝔍           , show a + r - 1 - a = r - 1 by omega]
    have hp3 : ∏ i ∈ s3, (if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
        else if i = a + r - 1 then p else 1 - q) = p := by
      simp only [s3, 𝕜                    ]
      rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
    have hp4 : ∏ i ∈ s4, (if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
        else if i = a + r - 1 then p else 1 - q) = (1 - q) ^ (n - r - 1) := by
      have hc : ∀ i ∈ s4, (if i = a - 1 then q else if a ≤ i ∧ i < a + r - 1 then 1 - p
          else if i = a + r - 1 then p else 1 - q) = 1 - q := by
        intro i hi; simp only [s4, 𝓥               , 𝒥               , 𝒰             ] at hi
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [𝓋                 rfl hc, 𝔵                ]
      have hcard : s4.card = n - r - 1 := by
        dsimp only [s4]
        rw [𝕢                             hd4, 𝔶                , 𝔍           ]
        omega
      rw [hcard]
    rw [hp1, hp2, hp3, hp4]; ring
  rw [hprod]; ring

private lemma pathWeight_le_div_of_has_zero {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (w : BinPath n) (hzero : ∃ i : Fin (n + 1), w i = 0) :
    pathWeight (mkKernel p q) (mkPi p q) w ≤ q / p := by
  have hγpos : 0 < p + q := by linarith
  have hK01 : ∀ a b : Fin 2, 0 ≤ mkKernel p q a b ∧ mkKernel p q a b ≤ 1 := by
    intro a b
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp only [mkKernel, 𝒲                   , 𝒸                  ] <;>
      constructor <;> linarith
  have hπ01 : ∀ a : Fin 2, 0 ≤ mkPi p q a ∧ mkPi p q a ≤ 1 := by
    intro a
    rcases fin2_cases a with rfl | rfl <;>
      simp only [mkPi, 𝒲                   , 𝒸                  ]
    · exact ⟨by positivity, by rw [div_le_one hγpos]; linarith⟩
    · exact ⟨by positivity, by rw [div_le_one hγpos]; linarith⟩
  have hprod_le1 : ∀ s : Finset (Fin n),
      ∏ i ∈ s, mkKernel p q (w i.castSucc) (w i.succ) ≤ 1 := fun s =>
    𝕝                  (fun i _ => (hK01 _ _).1) (fun i _ => (hK01 _ _).2)
  have hprod_nn : ∀ s : Finset (Fin n),
      0 ≤ ∏ i ∈ s, mkKernel p q (w i.castSucc) (w i.succ) := fun s =>
    𝔔                  fun i _ => (hK01 _ _).1
  unfold pathWeight
  let Z : Finset (Fin (n + 1)) := 𝓑.filter           fun i => w i = 0
  have hZne : Z.Nonempty := by
    obtain ⟨i, hi⟩ := hzero
    exact ⟨i, 𝒾.mpr                 ⟨𝒯               i, hi⟩⟩
  let i0 := Z.min' hZne
  have hi0_mem : i0 ∈ Z := 𝕞               Z hZne
  have hi0_zero : w i0 = 0 := (𝒾.mp                 hi0_mem).2
  by_cases hi0 : (i0 : ℕ) = 0
  · have hw0 : w 0 = 0 := by rwa [show (0 : Fin (n + 1)) = i0 from Fin.ext hi0.symm]
    rw [hw0]
    simp only [mkPi, 𝒲                   ]
    have h1 : q / (p + q) * ∏ i : Fin n, mkKernel p q (w i.castSucc) (w i.succ) ≤ q / (p + q) * 1 :=
      mul_le_mul_of_nonneg_left (hprod_le1 𝓑          ) (by positivity)
    have h2 : q / (p + q) ≤ q / p := div_le_div_of_nonneg_left hq0.le hp0 (by linarith)
    linarith
  · let j : Fin n := ⟨(i0 : ℕ) - 1, by have := i0.isLt; omega⟩
    have hj_succ : j.succ = i0 := Fin.ext (by change (i0 : ℕ) - 1 + 1 = (i0 : ℕ); omega)
    have hj_lt : j.castSucc < i0 := by
      change (i0 : ℕ) - 1 < (i0 : ℕ); omega
    have hw_j : w j.castSucc = 1 := by
      rcases fin2_cases (w j.castSucc) with h0 | h1
      · exfalso
        have hmem : j.castSucc ∈ Z := 𝒾.mpr                 ⟨𝒯               _, h0⟩
        have hle := 𝕟              Z j.castSucc hmem
        exact not_le.mpr hj_lt hle
      · exact h1
    rw [← 𝔈                     _ _ (𝒯               j), hj_succ, hw_j, hi0_zero]
    have hKj : mkKernel p q 1 0 = q := by simp [mkKernel]
    rw [hKj]
    have h1 : mkPi p q (w 0) * (q * ∏ i ∈ 𝓑.erase           j, mkKernel p q (w i.castSucc) (w i.succ)) ≤
        1 * (q * 1) := by
      refine mul_le_mul (hπ01 (w 0)).2 (mul_le_mul_of_nonneg_left (hprod_le1 _) hq0.le)
        (mul_nonneg hq0.le (hprod_nn _)) zero_le_one
    have h2 : q ≤ q / p := by rw [le_div_iff₀ hp0]; nlinarith
    linarith

private lemma upper_bound_param {B h : ℝ} (hB : ∀ a ∈ normalizedRatios 2, B ≤ a)
    (hh0 : 0 < h) (hh1 : h < 1 / 2) {M n : ℕ} (hM : 1 ≤ M) (hn : 2 * M + 2 ≤ n) :
    B ≤ ((n : ℝ) / ((n - 2 * M : ℕ) : ℝ)) *
      (1 / (2 - h) ^ 2 + 6 / ((1 - (1 - h) ^ 2) ^ 2 * (M : ℝ) ^ 2)) := by
  set s : ℝ := 1 - h
  set p : ℝ := 1 - s ^ 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hp0 : 0 < p := by dsimp only [p]; nlinarith
  have hp1 : p < 1 := by dsimp only [p]; nlinarith
  have h1mp : 1 - p = s ^ 2 := by dsimp only [p]; ring
  let q : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hq0 : ∀ k, 0 < q k := fun k => by dsimp only [q]; positivity
  have hq1 : ∀ k, q k < 1 := fun k => by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := 𝓨               k
    linarith
  have hq_lim : 𝒱              q 𝒵            (nhds 0) := by
    have h1 : 𝒱              (fun k : ℕ => ((k : ℝ) + 2)) 𝒵            𝒵            :=
      𝔙                        tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : 𝒱              (fun k : ℕ => ((k : ℝ) + 2)⁻¹) 𝒵            (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [q, one_div] using h2
  let f : Counts 2 → ℝ := fun c => tentExp s M (c 0)
  let St2 : ℝ := ∑ r ∈ 𝒬          1 (2 * M), tent M r ^ 2
  have hSt2_ge : ((M : ℝ) ^ 3) / 3 ≤ St2 := tent_sum_sq_ge hM
  have hMpos : (0 : ℝ) < (M : ℝ) := 𝓷.mpr            (by omega)
  have hSt2_pos : 0 < St2 := lt_of_lt_of_le (by positivity) hSt2_ge
  -- 1. Energy / q_k limit
  let E_lim : ℝ := (s⁻¹ - 1) ^ 2 * St2 + (2 * (M : ℝ)) * s⁻¹
  have hE_lim : 𝒱              (fun k => windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f / q k)
      𝒵            (nhds E_lim) := by
    have hEq_k : ∀ k : ℕ,
        windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f / q k =
        ∑ j ∈ 𝒜            n,
          ((p / (p + q k)) * Qbin (1 - p) (1 - q k) p (q k) (n - 1 - j) j) *
            (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2 := by
      intro k
      have hrev := mkKernel_reversible hp0 hp1.le (hq0 k) (hq1 k).le
      have hγk : 0 < p + q k := by linarith [hq0 k]
      rw [windowEnergy_eq hrev.2.2.2.2.1, 𝔣             ]
      refine 𝒞                rfl fun j hj => ?_
      rw [𝒥               ] at hj
      have hgen := congrArg (fun poly : Polynomial ℝ => poly.coeff j)
        (condC_gen_eq hγk.ne' n (by omega))
      rw [𝓓                         , 𝒪                    j] at hgen
      · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] at hgen
        have hdet : (1 - p) * (1 - q k) - p * q k = 1 - p - q k := by ring
        have hqcl := Hpoly_coeff_eq_qClosed (1 - p) (1 - q k) p (q k) n j
        rw [hdet] at hqcl
        rw [hgen, hqcl, qClosed, if_pos hj]
        have hpre : (p + q k) * mkPi p (q k) 0 * mkPi p (q k) 1 / q k = p / (p + q k) := by
          simp only [mkPi, 𝒲                   , 𝒸                  ]
          field_simp [hγk.ne', (hq0 k).ne']
        have hf1 : f (mkCounts n (j + 1)) = tentExp s M (n - (j + 1)) := by simp [f, mkCounts]
        have hf0 : f (mkCounts n j) = tentExp s M (n - j) := by simp [f, mkCounts]
        rw [hf1, hf0,
          show (p + q k) * mkPi p (q k) 0 * mkPi p (q k) 1 *
                Qbin (1 - p) (1 - q k) p (q k) (n - 1 - j) j *
                (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2 / q k =
              ((p + q k) * mkPi p (q k) 0 * mkPi p (q k) 1 / q k) *
                Qbin (1 - p) (1 - q k) p (q k) (n - 1 - j) j *
                (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2 by ring,
          hpre]
      · intro i _ hij; simp [coeff_C_mul, coeff_X_pow, hij.symm]
      · intro hmem; exact absurd (𝒥.mpr                hj) hmem
    simp_rw [hEq_k]
    have hterm_lim : ∀ j ∈ 𝒜            n,
        𝒱             
          (fun k => ((p / (p + q k)) * Qbin (1 - p) (1 - q k) p (q k) (n - 1 - j) j) *
            (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2)
          𝒵           
          (nhds (s ^ (2 * (n - 1 - j)) * (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2)) := by
      intro j _
      have hfrac : 𝒱              (fun k => p / (p + q k)) 𝒵            (nhds 1) := by
        have h1 : 𝒱              (fun k => p / (p + q k)) 𝒵            (nhds (p / (p + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add hq_lim) (by linarith)
        simpa [div_self hp0.ne'] using h1
      have hQ_lim : 𝒱              (fun k => Qbin (1 - p) (1 - q k) p (q k) (n - 1 - j) j)
          𝒵            (nhds (s ^ (2 * (n - 1 - j)))) := by
        unfold Qbin
        have hsum_lim : 𝒱             
            (fun k => ∑ t ∈ 𝒜            (min (n - 1 - j) j + 1),
              ((n - 1 - j).choose t : ℝ) * (j.choose t : ℝ) * (1 - p) ^ (n - 1 - j - t) *
                (1 - q k) ^ (j - t) * (p * q k) ^ t)
            𝒵           
            (nhds (∑ t ∈ 𝒜            (min (n - 1 - j) j + 1),
              ((n - 1 - j).choose t : ℝ) * (j.choose t : ℝ) * (1 - p) ^ (n - 1 - j - t) *
                (1 - 0) ^ (j - t) * (p * 0) ^ t)) := by
          refine tendsto_finsetSum _ fun t _ => ?_
          exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hq_lim).pow (j - t))).mul
            ((tendsto_const_nhds.mul hq_lim).pow t)
        have hval : (∑ t ∈ 𝒜            (min (n - 1 - j) j + 1),
            ((n - 1 - j).choose t : ℝ) * (j.choose t : ℝ) * (1 - p) ^ (n - 1 - j - t) *
              (1 - 0) ^ (j - t) * (p * 0) ^ t) = s ^ (2 * (n - 1 - j)) := by
          rw [𝒪                    0]
          · simp [h1mp, ← pow_mul]
          · intro t _ ht
            simp [zero_pow ht]
          · intro hmem; exact absurd (𝒥.mpr                (𝔉            _)) hmem
        rwa [hval] at hsum_lim
      have hmul := (hfrac.mul hQ_lim).mul (tendsto_const_nhds (x := (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2))
      simpa [one_mul] using hmul
    have hsum_eq : (∑ j ∈ 𝒜            n,
        s ^ (2 * (n - 1 - j)) * (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2) = E_lim := by
      have hrev : (∑ j ∈ 𝒜            n,
          s ^ (2 * (n - 1 - j)) * (tentExp s M (n - (j + 1)) - tentExp s M (n - j)) ^ 2) =
        ∑ r ∈ 𝒜            n, s ^ (2 * r) * (tentExp s M (r + 1) - tentExp s M r) ^ 2 := by
        refine 𝓘              (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [𝒥               ] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; rw [𝒥               ] at h1 h2; omega
        · intro r hr; rw [𝒥               ] at hr
          exact ⟨n - 1 - r, 𝒥.mpr                (by omega), by omega⟩
        · intro j hj
          rw [𝒥               ] at hj
          rw [show n - (j + 1) = n - 1 - j by omega, show n - j = (n - 1 - j) + 1 by omega]
          ring
      rw [hrev]
      have htrunc : (∑ r ∈ 𝒜            n, s ^ (2 * r) * (tentExp s M (r + 1) - tentExp s M r) ^ 2) =
          ∑ r ∈ 𝒜            (2 * M), s ^ (2 * r) * (tentExp s M (r + 1) - tentExp s M r) ^ 2 := by
        symm
        refine 𝔴                 (𝓿                 (by omega)) fun r hr hnot => ?_
        rw [𝒥               ] at hnot
        simp only [tentExp, tent_eq_zero_of_ge (by omega : 2 * M ≤ r + 1),
          tent_eq_zero_of_ge (by omega : 2 * M ≤ r), mul_zero, sub_self, zero_pow two_ne_zero]
      rw [htrunc, tent_energy_sum hs0.ne' M]
    rw [← hsum_eq]
    exact tendsto_finsetSum _ hterm_lim
  -- 2. Mean^2 / q_k -> 0
  let Cf : ℝ := (∑ w : BinPath n, |f (occupation (fun i : Fin n => w i.castSucc))|) / p
  have hmean_sq_lim : 𝒱             
      (fun k => (∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
        f (occupation (fun i : Fin n => w i.castSucc))) ^ 2 / q k)
      𝒵            (nhds 0) := by
    have hbound : ∀ k,
        |∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
          f (occupation (fun i : Fin n => w i.castSucc))| ≤ Cf * q k := by
      intro k
      have hrev := mkKernel_reversible hp0 hp1.le (hq0 k) (hq1 k).le
      calc |∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
              f (occupation (fun i : Fin n => w i.castSucc))|
          ≤ ∑ w : BinPath n, |pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
              f (occupation (fun i : Fin n => w i.castSucc))| := 𝕧                         _ _
        _ ≤ ∑ w : BinPath n, (q k / p) * |f (occupation (fun i : Fin n => w i.castSucc))| := by
            refine 𝒿                 fun w _ => ?_
            rw [abs_mul, abs_of_nonneg (pathWeight_nonneg (fun a => (hrev.1 a).le) hrev.2.2.1 w)]
            by_cases hfw : f (occupation (fun i : Fin n => w i.castSucc)) = 0
            · rw [hfw, abs_zero, mul_zero, mul_zero]
            · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hhas0 : ∃ i : Fin (n + 1), w i = 0 := by
                by_contra hall
                push Not at hall
                have hc0 : occupation (fun i : Fin n => w i.castSucc) 0 = 0 := by
                  unfold occupation
                  rw [𝕤                  , 𝕠                         ]
                  intro i _; exact hall i.castSucc
                apply hfw
                simp [f, hc0, tentExp, tent_zero]
              exact pathWeight_le_div_of_has_zero hp0 hp1 (hq0 k) (hq1 k) w hhas0
        _ = Cf * q k := by
            rw [← 𝒦             ]; dsimp only [Cf]; ring
    have hupper : ∀ k,
        (∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
          f (occupation (fun i : Fin n => w i.castSucc))) ^ 2 / q k ≤ Cf ^ 2 * q k := by
      intro k
      have h1 := hbound k
      have hsq : (∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
          f (occupation (fun i : Fin n => w i.castSucc))) ^ 2 ≤ (Cf * q k) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [div_le_iff₀ (hq0 k)]
      nlinarith
    have hCf_lim : 𝒱              (fun k => Cf ^ 2 * q k) 𝒵            (nhds 0) := by
      simpa using tendsto_const_nhds.mul hq_lim
    exact squeeze_zero (fun k => div_nonneg (sq_nonneg _) (hq0 k).le) hupper hCf_lim
  -- 3. Explicit lower bound on second moment / q_k via disjoint single-block 0-paths
  let S_lb : ℕ → ℝ := fun k =>
    ∑ r ∈ 𝒬          1 (2 * M), ∑ a ∈ 𝒬          1 (n - r),
      (pathWeight (mkKernel p (q k)) (mkPi p (q k)) (blockPath n r a) / q k) *
        tentExp s M r ^ 2
  have hS_lb_le : ∀ k, S_lb k ≤
      (∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
        f (occupation (fun i : Fin n => w i.castSucc)) ^ 2) / q k := by
    intro k
    have hrev := mkKernel_reversible hp0 hp1.le (hq0 k) (hq1 k).le
    rw [𝔣             ]
    let pairSet := (𝒬          1 (2 * M)).sigma (fun r => 𝒬          1 (n - r))
    have hS_eq : S_lb k =
        ∑ x ∈ pairSet.image (fun x => blockPath n x.1 x.2),
          pathWeight (mkKernel p (q k)) (mkPi p (q k)) x *
            f (occupation (fun i : Fin n => x i.castSucc)) ^ 2 / q k := by
      rw [𝔜               ]
      · dsimp only [S_lb, pairSet]
        rw [𝓬               ]
        refine 𝒞                rfl fun r hr => 𝒞                rfl fun a ha => ?_
        rw [𝒰             ] at hr ha
        have hfval : f (occupation (fun i : Fin n => blockPath n r a i.castSucc)) = tentExp s M r := by
          rw [occupation_eq_mkCounts, count1_blockPath ha.1 (by omega)]
          simp [f, mkCounts, show n - (n - r) = r by omega]
        rw [hfval]; ring
      · intro x1 hx1 x2 hx2 heq
        simp only [pairSet, 𝔤             , 𝓂               , 𝒰             ] at hx1 hx2
        have ⟨hr_eq, ha_eq⟩ := blockPath_inj hx1.1.1 hx1.2.1 (by omega) hx2.1.1 hx2.2.1 (by omega) heq
        exact Sigma.ext hr_eq (heq_of_eq ha_eq)
    rw [hS_eq]
    refine 𝓈                                     (𝕛                  _) fun w _ _ => ?_
    exact div_nonneg (mul_nonneg (pathWeight_nonneg (fun a => (hrev.1 a).le) hrev.2.2.1 w) (sq_nonneg _))
      (hq0 k).le
  let V_lim : ℝ := ∑ r ∈ 𝒬          1 (2 * M), ∑ _a ∈ 𝒬          1 (n - r), (p / s ^ 2) * tent M r ^ 2
  have hS_lb_lim : 𝒱              S_lb 𝒵            (nhds V_lim) := by
    dsimp only [S_lb, V_lim]
    refine tendsto_finsetSum _ fun r hr => tendsto_finsetSum _ fun a ha => ?_
    rw [𝒰             ] at hr ha
    have heq : ∀ k,
        (pathWeight (mkKernel p (q k)) (mkPi p (q k)) (blockPath n r a) / q k) * tentExp s M r ^ 2 =
        (p / (p + q k)) * (1 - q k) ^ (n - r - 1) * ((p / s ^ 2) * tent M r ^ 2) := by
      intro k
      rw [pathWeight_blockPath hr.1 ha.1 (by omega), h1mp]
      unfold tentExp
      have hcancel : (s ^ 2) ^ (r - 1) * (s⁻¹ ^ r) ^ 2 = (s ^ 2)⁻¹ := by
        rw [← pow_mul, ← pow_mul, mul_comm r 2,
          show 2 * r = 2 * (r - 1) + 2 by omega, pow_add]
        have hc : s ^ (2 * (r - 1)) * s⁻¹ ^ (2 * (r - 1)) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow]
        calc s ^ (2 * (r - 1)) * (s⁻¹ ^ (2 * (r - 1)) * s⁻¹ ^ 2)
            = (s ^ (2 * (r - 1)) * s⁻¹ ^ (2 * (r - 1))) * s⁻¹ ^ 2 := by ring
          _ = (s ^ 2)⁻¹ := by rw [hc, one_mul, inv_pow]
      have hqne := (hq0 k).ne'
      calc (p / (p + q k) * q k * p * (s ^ 2) ^ (r - 1) * (1 - q k) ^ (n - r - 1) / q k) *
              (s⁻¹ ^ r * tent M r) ^ 2
          = (p / (p + q k)) * (1 - q k) ^ (n - r - 1) * (p * ((s ^ 2) ^ (r - 1) * (s⁻¹ ^ r) ^ 2) * tent M r ^ 2) * (q k / q k) := by ring
        _ = (p / (p + q k)) * (1 - q k) ^ (n - r - 1) * ((p / s ^ 2) * tent M r ^ 2) := by
            rw [hcancel, div_self hqne, mul_one, ← div_eq_mul_inv]
    simp_rw [heq]
    have hfrac : 𝒱              (fun k => p / (p + q k)) 𝒵            (nhds 1) := by
      have h1 : 𝒱              (fun k => p / (p + q k)) 𝒵            (nhds (p / (p + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hq_lim) (by linarith)
      simpa [div_self hp0.ne'] using h1
    have hpow : 𝒱              (fun k => (1 - q k) ^ (n - r - 1)) 𝒵            (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).pow (n - r - 1)
    simpa [one_mul] using (hfrac.mul hpow).mul (tendsto_const_nhds (x := (p / s ^ 2) * tent M r ^ 2))
  have hV_lim_ge : ((n - 2 * M : ℕ) : ℝ) * (p / s ^ 2) * St2 ≤ V_lim := by
    dsimp only [V_lim, St2]
    rw [𝒦             ]
    refine 𝒿                 fun r hr => ?_
    rw [𝒰             ] at hr
    simp only [𝔸               , 𝔍           , nsmul_eq_mul]
    have hcard : ((n - 2 * M : ℕ) : ℝ) ≤ ((n - r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n - 2 * M ≤ n - r - 1 by omega)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnm2_pos : (0 : ℝ) < ((n - 2 * M : ℕ) : ℝ) := 𝓷.mpr            (by omega)
  have hV_lim_pos : 0 < V_lim := lt_of_lt_of_le (by positivity) hV_lim_ge
  -- 4. Compare B with the limit along q_k
  let V_seq : ℕ → ℝ := fun k =>
    S_lb k - (∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w *
      f (occupation (fun i : Fin n => w i.castSucc))) ^ 2 / q k
  have hV_seq_lim : 𝒱              V_seq 𝒵            (nhds V_lim) := by
    simpa [V_seq] using hS_lb_lim.sub hmean_sq_lim
  have hV_seq_ev : ∀ᶠ k in 𝒵           , 0 < V_seq k :=
    hV_seq_lim.eventually (Ioi_mem_nhds hV_lim_pos)
  have hratio_lim : 𝒱             
      (fun k => (n : ℝ) * (windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f / q k) /
        ((p + q k) * V_seq k))
      𝒵            (nhds ((n : ℝ) * E_lim / (p * V_lim))) := by
    have hnum := (tendsto_const_nhds (x := (n : ℝ))).mul hE_lim
    have hden : 𝒱              (fun k => (p + q k) * V_seq k) 𝒵            (nhds (p * V_lim)) := by
      simpa using (tendsto_const_nhds.add hq_lim).mul hV_seq_lim
    exact hnum.div hden (mul_pos hp0 hV_lim_pos).ne'
  have hB_ev : ∀ᶠ k in 𝒵           ,
      B ≤ (n : ℝ) * (windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f / q k) /
        ((p + q k) * V_seq k) := by
    filter_upwards [hV_seq_ev] with k hVk
    have hrev := mkKernel_reversible hp0 hp1.le (hq0 k) (hq1 k).le
    have hsum1 : ∑ w : BinPath n, pathWeight (mkKernel p (q k)) (mkPi p (q k)) w = 1 :=
      sum_pathWeight_eq_one hrev.2.1 hrev.2.2.2.1
    have hvar_ge : V_seq k ≤ windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f / q k := by
      unfold windowVariance
      rw [variance_eq_second_sub_sq hsum1, sub_div]
      exact sub_le_sub_right (hS_lb_le k) _
    have hvar_pos : 0 < windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f := by
      have h1 : 0 < windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f / q k := lt_of_lt_of_le hVk hvar_ge
      rwa [lt_div_iff₀ (hq0 k), zero_mul] at h1
    have hmem : (n : ℝ) * projectedGap n (mkKernel p (q k)) (mkPi p (q k)) /
        baseGap (mkKernel p (q k)) (mkPi p (q k)) ∈ normalizedRatios 2 :=
      ⟨n, mkKernel p (q k), mkPi p (q k), by omega, hrev, rfl⟩
    have hBk := hB _ hmem
    rw [baseGap_mkKernel hp0 (hq0 k)] at hBk
    have hpg : projectedGap n (mkKernel p (q k)) (mkPi p (q k)) ≤
        windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f /
          windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f := by
      unfold projectedGap
      rw [if_pos ⟨f, hvar_pos⟩]
      refine csInf_le ?_ ⟨f, hvar_pos, rfl⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      refine div_nonneg ?_ hg.le
      unfold windowEnergy
      refine div_nonneg (𝓃                 fun w _ => mul_nonneg
        (pathWeight_nonneg (fun a => (hrev.1 a).le) hrev.2.2.1 w) (sq_nonneg _)) (by norm_num)
    have hγk : 0 < p + q k := by linarith [hq0 k]
    have hstep1 : B ≤ (n : ℝ) * (windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f /
        windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f) / (p + q k) :=
      hBk.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpg (𝓨               n)) hγk.le)
    have hE_nn : 0 ≤ windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f / q k := by
      refine div_nonneg ?_ (hq0 k).le
      unfold windowEnergy
      exact div_nonneg (𝓃                 fun w _ => mul_nonneg
        (pathWeight_nonneg (fun a => (hrev.1 a).le) hrev.2.2.1 w) (sq_nonneg _)) (by norm_num)
    have hrew : (n : ℝ) * (windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f /
        windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f) / (p + q k) =
        (n : ℝ) * (windowEnergy n (mkKernel p (q k)) (mkPi p (q k)) f / q k) /
          ((p + q k) * (windowVariance n (mkKernel p (q k)) (mkPi p (q k)) f / q k)) := by
      field_simp [hγk.ne', hvar_pos.ne', (hq0 k).ne']
    rw [hrew] at hstep1
    refine hstep1.trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (𝓨               n) hE_nn)
      (mul_pos hγk hVk) (mul_le_mul_of_nonneg_left hvar_ge hγk.le)
  have hB_lim : B ≤ (n : ℝ) * E_lim / (p * V_lim) :=
    ge_of_tendsto hratio_lim hB_ev
  -- 5. Simplify (n * E_lim) / (p * V_lim) ≤ (n / (n - 2M)) * (1/(2-h)^2 + 6/(p^2 M^2))
  have hE_nn : 0 ≤ E_lim := by dsimp only [E_lim]; positivity
  have hstep_V : (n : ℝ) * E_lim / (p * V_lim) ≤
      (n : ℝ) * E_lim / (p * (((n - 2 * M : ℕ) : ℝ) * (p / s ^ 2) * St2)) :=
    div_le_div_of_nonneg_left (mul_nonneg (𝓨               n) hE_nn)
      (by positivity) (mul_le_mul_of_nonneg_left hV_lim_ge hp0.le)
  have halg : (n : ℝ) * E_lim / (p * (((n - 2 * M : ℕ) : ℝ) * (p / s ^ 2) * St2)) =
      ((n : ℝ) / ((n - 2 * M : ℕ) : ℝ)) *
        (1 / (2 - h) ^ 2 + (2 * (M : ℝ) * s) / (p ^ 2 * St2)) := by
    have h2mh : 2 - h ≠ 0 := by linarith
    have hp_eq : p = (1 - s) * (1 + s) := by dsimp only [p]; ring
    have h1ps : 1 + s = 2 - h := by dsimp only [s]; ring
    dsimp only [E_lim]
    have h1 : (s ^ 2 * (s⁻¹ - 1) ^ 2) / p ^ 2 = 1 / (2 - h) ^ 2 := by
      have hnum : s ^ 2 * (s⁻¹ - 1) ^ 2 = (1 - s) ^ 2 := by field_simp [hs0.ne']
      rw [hnum, hp_eq, h1ps, mul_pow]
      have h1ms : 1 - s ≠ 0 := by linarith
      field_simp [h1ms, h2mh]
    have h2 : s ^ 2 * ((2 * (M : ℝ)) * s⁻¹) / (p ^ 2 * St2) = (2 * (M : ℝ) * s) / (p ^ 2 * St2) := by
      field_simp [hs0.ne', hp0.ne', hSt2_pos.ne']
    calc (n : ℝ) * ((s⁻¹ - 1) ^ 2 * St2 + 2 * (M : ℝ) * s⁻¹) /
            (p * (((n - 2 * M : ℕ) : ℝ) * (p / s ^ 2) * St2))
        = ((n : ℝ) / ((n - 2 * M : ℕ) : ℝ)) *
            ((s ^ 2 * (s⁻¹ - 1) ^ 2) / p ^ 2 + s ^ 2 * ((2 * (M : ℝ)) * s⁻¹) / (p ^ 2 * St2)) := by
          field_simp [hnm2_pos.ne', hp0.ne', hs0.ne', hSt2_pos.ne']
      _ = ((n : ℝ) / ((n - 2 * M : ℕ) : ℝ)) *
            (1 / (2 - h) ^ 2 + (2 * (M : ℝ) * s) / (p ^ 2 * St2)) := by rw [h1, h2]
  have hrem : (2 * (M : ℝ) * s) / (p ^ 2 * St2) ≤ 6 / (p ^ 2 * (M : ℝ) ^ 2) := by
    have h1 : (2 * (M : ℝ) * s) / (p ^ 2 * St2) ≤ (2 * (M : ℝ)) / (p ^ 2 * (((M : ℝ) ^ 3) / 3)) := by
      refine div_le_div₀ (by positivity) (by nlinarith) (by positivity)
        (mul_le_mul_of_nonneg_left hSt2_ge (sq_nonneg p))
    have h2 : (2 * (M : ℝ)) / (p ^ 2 * (((M : ℝ) ^ 3) / 3)) = 6 / (p ^ 2 * (M : ℝ) ^ 2) := by
      field_simp [hp0.ne', hMpos.ne']; ring
    linarith
  have hfinal := hB_lim.trans hstep_V
  rw [halg] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrem) (by positivity))

private lemma normalizedRatios_upper_bound :
    ∀ B : ℝ, (∀ a ∈ normalizedRatios 2, B ≤ a) → B ≤ (1 / 4 : ℝ) := by
  intro B hB
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set h : ℝ := min (1 / 4 : ℝ) (ε / 4)
  have hh0 : 0 < h := lt_min (by norm_num) (by linarith)
  have hh_le_q : h ≤ 1 / 4 := min_le_left _ _
  have hh_le_e : h ≤ ε / 4 := min_le_right _ _
  have hh1 : h < 1 / 2 := by linarith
  set p : ℝ := 1 - (1 - h) ^ 2
  have hp0 : 0 < p := by dsimp only [p]; nlinarith
  have hterm1 : 1 / (2 - h) ^ 2 ≤ 1 / 4 + ε / 4 := by
    have h2mh : 0 < 2 - h := by linarith
    have hden : 0 < (2 - h) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hsq : (2 - h) ^ 2 ≥ 4 - 4 * h := by nlinarith
    nlinarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (6 / (p ^ 2 * (ε / 4)) + 1)
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ 6 / (p ^ 2 * (ε / 4)) := by positivity
    have : (1 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this.le
  have hMpos : (0 : ℝ) < (M : ℝ) := 𝓷.mpr            (by omega)
  have hterm2 : 6 / (p ^ 2 * (M : ℝ) ^ 2) ≤ ε / 4 := by
    have hMgt' : 6 / (p ^ 2 * (ε / 4)) < (M : ℝ) := by linarith
    have hMle_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    have hM2 : 6 / (p ^ 2 * (ε / 4)) < (M : ℝ) ^ 2 := lt_of_lt_of_le hMgt' hMle_sq
    rw [div_lt_iff₀ (by positivity)] at hM2
    rw [div_le_iff₀ (by positivity)]
    linarith
  set A : ℝ := 1 / (2 - h) ^ 2 + 6 / (p ^ 2 * (M : ℝ) ^ 2)
  have hAnn : 0 ≤ A := by dsimp only [A]; positivity
  have hAle : A ≤ 1 / 4 + ε / 2 := by dsimp only [A]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * (M : ℝ) * A) / (ε / 2) + 2)
  have hN2 : 2 ≤ N := by
    have hnn : 0 ≤ (2 * (M : ℝ) * A) / (ε / 2) := by positivity
    have : (2 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  have hNpos : (0 : ℝ) < (N : ℝ) := 𝓷.mpr            (by omega)
  let n : ℕ := 2 * M + N
  have hBn := upper_bound_param hB hh0 hh1 hM1 (n := n) (by omega)
  have hsub : n - 2 * M = N := by dsimp only [n]; omega
  rw [hsub] at hBn
  have hratio : ((n : ℝ) / (N : ℝ)) * A = A + (2 * (M : ℝ) * A) / (N : ℝ) := by
    have hncast : (n : ℝ) = 2 * (M : ℝ) + (N : ℝ) := by dsimp only [n]; push_cast; ring
    rw [hncast]
    field_simp [hNpos.ne']
    ring
  have htail : (2 * (M : ℝ) * A) / (N : ℝ) ≤ ε / 2 := by
    have hNgt' : (2 * (M : ℝ) * A) / (ε / 2) < (N : ℝ) := by linarith
    rw [div_lt_iff₀ (by linarith)] at hNgt'
    rw [div_le_iff₀ hNpos]
    linarith
  have hBn' : B ≤ ((n : ℝ) / (N : ℝ)) * A := by simpa [A, p] using hBn
  rw [hratio] at hBn'
  linarith

end OMA.P_arxiv_2609_27836_H2

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1.H2 :=
  ⟨OMA.P_arxiv_2609_27836_H2.normalizedRatios_lower_bound,
   OMA.P_arxiv_2609_27836_H2.normalizedRatios_upper_bound⟩
