import OMAStatements.S_oeis_a047909
import Mathlib
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒞,univ → 𝒢,range → 𝒥,mem_powersetCard → 𝒩,mem_biUnion → 𝒪,sum_congr → 𝒬,mem_insert → 𝒱,card_univ → 𝒲,sum_const → 𝒳,sum_le_sum → 𝒷,subset_univ → 𝒸,mem_range → 𝒻,disjoint_left → 𝒽,Ico → 𝒿,mem_powerset → 𝓀,mem_image → 𝓁,card_insert_of_notMem → 𝓂,card_powersetCard → 𝓃,card_bij → 𝓅,sum_add_distrib → 𝓆,sum_fiberwise_of_maps_to → 𝓇,card_le_card → 𝓊,sum_le_sum_of_subset → 𝓋,prod_const → 𝓍,prod_ne_zero_iff → 𝓎,sum_mul → 𝓒,mul_sum → 𝓓,mem_Ico → 𝓔,prod_le_prod → 𝓖,notMem_empty → 𝓗,sum_union → 𝓜,mem_union → 𝓠,card_union_of_disjoint → 𝓥,prod_range_succ → 𝓨,mem_union_right → 𝓩,mem_insert_self → 𝓪,card_biUnion_le → 𝓫,induction_on → 𝓯,erase_insert → 𝓰,card_biUnion → 𝓱,card_filter → 𝓲,sum_insert → 𝓶,card_compl → 𝓷,sum_image → 𝓸,sum_empty → 𝓹,mem_sigma → 𝓺,mem_sdiff → 𝓻,mem_compl → 𝓼,prod_pos → 𝓿,sum_div → 𝔀,sum_bij → 𝔁,ext_iff → 𝔂,mem_pi → 𝔃,univ_inter → 𝔎,univ_eq_empty → 𝔏,sum_sigma → 𝔐,sum_nonneg → 𝔑,sum_neg_distrib → 𝔒,sum_le_sum_of_subset_of_nonneg → 𝔓,sum_ite_mem → 𝔔,sum_filter_add_sum_filter_not → 𝔖,sum_filter → 𝔗,sum_eq_zero → 𝔘,sum_card_fiberwise_eq_card_filter → 𝔙,single_le_sum → 𝔚,prod_sum → 𝔛,prod_subset → 𝔜,prod_pow_eq_pow_sum → 𝔞,prod_nonneg → 𝔟,prod_mul_distrib → 𝔡,prod_insert → 𝔢,prod_eq_zero → 𝔣,prod_empty → 𝔤,prod_div_distrib → 𝔥,prod_congr → 𝔦,prod_attach → 𝔧,powerset_insert → 𝔨,min'_mem → 𝔩,min'_le → 𝔪,mem_union_left → 𝔫,mem_of_mem_erase → 𝔬,mem_erase → 𝔭,max'_le → 𝔮,le_max' → 𝔯,insert_nonempty → 𝔰,insert_ne_empty → 𝔱,filter_true_of_mem → 𝔲,eq_empty_iff_forall_notMem → 𝔳,card_sdiff_of_subset → 𝔴,card_image_of_injective → 𝔵,card_erase_of_mem → 𝔶,card_erase_add_one → 𝔷,card_eq_sum_ones → 𝔸,card_eq_of_bijective → 𝔹,add_sum_erase → 𝔾,abs_sum_le_sum_abs → 𝕀
open Fintype renaming card → 𝒦,card_fin → 𝒵,card_coe → 𝒹,card_subtype_compl → 𝒾,card_le_of_injective → 𝓉,card_congr → 𝓌,card_sigma → 𝓙,card_of_bijective → 𝓦,card_subtype → 𝓮,equivFinOfCardEq → 𝔈,card_unique → 𝔉,card_eq_zero_iff → 𝔊,card_eq_one_iff → 𝔍
open Nat renaming descFactorial_eq_factorial_mul_choose → 𝒴,choose_mul_factorial_mul_factorial → 𝒶,cast_sub → 𝓈,card_eq_fintype_card → 𝓏,cast_sum → 𝓐,descFactorial_succ → 𝓑,mul_le_mul_right → 𝓘,sub_add_cancel → 𝓚,cast_mul → 𝓢,factorial_pos → 𝓣,cast_prod → 𝓬,descFactorial_le_pow → 𝓭,sub_mul → 𝓳,le_zero → 𝓴,pow_le_pow_right → 𝓵,cast_zero → 𝔅,cast_one → 𝔇
open Real renaming sqrt → 𝒯,exp → 𝒰,dist_eq → 𝓛,sqrt_mul → 𝓧,sqrt_eq_rpow → 𝓽,rpow_natCast → 𝓾,exp_add → 𝔄,rpow_mul → 𝕂,rpow_add → 𝕃,norm_eq_abs → 𝕄,exp_zero → 𝕆,exp_ne_zero → 𝕊,exp_nat_mul → 𝕌


namespace OMA.A047909Proof

open OMA.S_oeis_a047909 Asymptotics Filter Topology
open scoped BigOperators

/-! ### 1. General multinomial counting lemma -/

/-- The number of functions `α → Fin k` with prescribed fiber cardinalities `c : Fin k → ℕ`
satisfies `card * ∏ v, (c v)! = |α|!`. -/
theorem card_fiber_eq {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (c : Fin k → ℕ), (∑ v, c v) = 𝒦            α →
      𝒦            {f : α → Fin k // ∀ v, (𝒢.filter           fun i => f i = v).card = c v} *
        (∏ v, (c v).factorial) = (𝒦            α).factorial
  | 0, c, hsum => by
    simp only [𝔏                   , 𝓹               , 𝔤                , mul_one] at hsum ⊢
    have hEmpty : IsEmpty α := 𝔊.1                        hsum.symm
    have hcard : 𝒦            {f : α → Fin 0 // ∀ v, (𝒢.filter           fun i => f i = v).card = c v} = 1 := by
      rw [𝔍                      ]
      refine ⟨⟨fun a => (IsEmpty.false a).elim, fun v => Fin.elim0 v⟩, ?_⟩
      rintro ⟨f, _⟩
      ext a
      exact (IsEmpty.false a).elim
    rw [hcard, ← hsum, Nat.factorial_zero]
  | k + 1, c, hsum => by
    let T := {f : α → Fin (k + 1) // ∀ v, (𝒢.filter           fun i => f i = v).card = c v}
    let P := (𝒢           : Finset α).powersetCard (c (Fin.last k))
    let c' : Fin k → ℕ := fun v => c v.castSucc
    let E := Σ S : P, {g : {i : α // i ∉ S.1} → Fin k //
      ∀ v, (𝒢.filter           fun i => g i = v).card = c' v}
    have hbij : T ≃ E :=
      { toFun := fun f =>
          let S : Finset α := 𝒢.filter           fun i => f.1 i = Fin.last k
          have hS : S ∈ P := 𝒩.2                       ⟨𝒸                  _, f.2 (Fin.last k)⟩
          ⟨⟨S, hS⟩, ⟨fun i => (f.1 i.1).castPred (by
              intro hlast
              exact i.2 (𝒜.2                 ⟨𝒞               _, hlast⟩)), by
            intro v
            dsimp only [c']
            have h1 := f.2 v.castSucc
            rw [← h1]
            refine 𝓅               (fun (i : {i : α // i ∉ S}) _ => i.1) ?_ ?_ ?_
            · intro i hi
              simp only [𝒜                , 𝒞              , true_and] at hi ⊢
              have : (f.1 i.1).castPred _ = v := hi
              calc f.1 i.1 = ((f.1 i.1).castPred _).castSucc := (Fin.castSucc_castPred _ _).symm
                _ = v.castSucc := by rw [this]
            · intro i₁ _ i₂ _ heq
              exact Subtype.ext heq
            · intro a ha
              simp only [𝒜                , 𝒞              , true_and] at ha
              have haS : a ∉ S := by
                intro hmem
                simp only [S, 𝒜                , 𝒞              , true_and] at hmem
                exact Fin.castSucc_ne_last v (ha.symm.trans hmem)
              refine ⟨⟨a, haS⟩, ?_, rfl⟩
              simp only [𝒜                , 𝒞              , true_and]
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred, ha]⟩⟩
        invFun := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ =>
          ⟨fun i => if hi : i ∈ S then Fin.last k else (g ⟨i, hi⟩).castSucc, by
            intro v
            refine Fin.lastCases ?_ ?_ v
            · have hSc : S.card = c (Fin.last k) := (𝒩.1                       hS).2
              rw [← hSc]
              congr 1
              ext i
              simp only [𝒜                , 𝒞              , true_and]
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi, Fin.castSucc_ne_last]
            · intro u
              have hgu : (𝒢.filter           fun i => g i = u).card = c u.castSucc := hg u
              rw [← hgu]
              refine 𝓅               (fun i hi => ⟨i, by
                simp only [𝒜                , 𝒞              , true_and] at hi
                intro hmem
                simp only [hmem, ↓reduceDIte] at hi
                exact Fin.castSucc_ne_last u hi.symm⟩) ?_ ?_ ?_
              · intro i hi
                simp only [𝒜                , 𝒞              , true_and] at hi ⊢
                split_ifs at hi with hmem
                · exact (Fin.castSucc_ne_last u hi.symm).elim
                · exact Fin.castSucc_injective k hi
              · intro i₁ _ i₂ _ heq
                exact congrArg Subtype.val heq
              · intro j hj
                simp only [𝒜                , 𝒞              , true_and] at hj
                refine ⟨j.1, ?_, Subtype.ext rfl⟩
                simp only [𝒜                , 𝒞              , true_and, j.2, ↓reduceDIte, hj]⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          dsimp
          by_cases hi : f i = Fin.last k
          · have hmem : i ∈ 𝒢.filter           (fun x => f x = Fin.last k) :=
              𝒜.2                 ⟨𝒞               _, hi⟩
            simp [hmem, hi]
          · have hmem : i ∉ 𝒢.filter           (fun x => f x = Fin.last k) := by
              simp [hi]
            simp [hmem]
        right_inv := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ => by
          have hS_eq : 𝒢.filter           (fun x => (if hx : x ∈ S then Fin.last k else (g ⟨x, hx⟩).castSucc) = Fin.last k) = S := by
            ext x; simp only [𝒜                , 𝒞              , true_and]
            by_cases hx : x ∈ S <;> simp [hx, Fin.castSucc_ne_last]
          have hS_sub : (⟨𝒢.filter           (fun x => (if hx : x ∈ S then Fin.last k else (g ⟨x, hx⟩).castSucc) = Fin.last k),
              𝒩.2                       ⟨𝒸                  _, by rw [hS_eq]; exact (𝒩.1                       hS).2⟩⟩ : P) = ⟨S, hS⟩ :=
            Subtype.ext hS_eq
          refine Sigma.ext hS_sub ?_
          have hheq : ∀ (S' : P) (h : S' = ⟨S, hS⟩)
              (hp : ∀ i : {x // x ∉ S'.1}, (if hx : i.1 ∈ S then Fin.last k else (g ⟨i.1, hx⟩).castSucc) ≠ Fin.last k)
              (hf' : ∀ v, (𝒢.filter           fun i : {x // x ∉ S'.1} =>
                (if hx : i.1 ∈ S then Fin.last k else (g ⟨i.1, hx⟩).castSucc).castPred (hp i) = v).card = c' v),
              HEq (⟨fun i : {x // x ∉ S'.1} => (if hx : i.1 ∈ S then Fin.last k else (g ⟨i.1, hx⟩).castSucc).castPred (hp i), hf'⟩ :
                {g : {i : α // i ∉ S'.1} → Fin k // ∀ v, (𝒢.filter           fun i => g i = v).card = c' v})
                (⟨g, hg⟩ : {g : {i : α // i ∉ S.1} → Fin k // ∀ v, (𝒢.filter           fun i => g i = v).card = c' v}) := by
            rintro S' rfl hp hf'; apply heq_of_eq; apply Subtype.ext; funext ⟨i, hi⟩; simp [hi]
          exact hheq _ hS_sub _ _ }
    have hcardT : 𝒦            T = 𝒦            E := 𝓌                  hbij
    rw [hcardT, 𝓙                 , Fin.prod_univ_castSucc, ← mul_assoc]
    rw [𝓒             ]
    have hsum' : ∀ S : P, (∑ v : Fin k, c' v) = 𝒦            {i : α // i ∉ S.1} := by
      intro S
      have hSc : S.1.card = c (Fin.last k) := (𝒩.1                       S.2).2
      have hcompl : 𝒦            {i : α // i ∉ S.1} = 𝒦            α - S.1.card := by
        rw [𝒾                         , 𝒹               ]
      dsimp only [c']
      rw [hcompl, hSc, ← hsum, Fin.sum_univ_castSucc]
      omega
    have hterm : ∀ S : P,
        𝒦            {g : {i : α // i ∉ S.1} → Fin k //
          ∀ v, (𝒢.filter           fun i => g i = v).card = c' v} * (∏ v : Fin k, (c v.castSucc).factorial) =
          (𝒦            α - c (Fin.last k)).factorial := by
      intro S
      have hSc : S.1.card = c (Fin.last k) := (𝒩.1                       S.2).2
      have hcompl : 𝒦            {i : α // i ∉ S.1} = 𝒦            α - c (Fin.last k) := by
        rw [𝒾                         , 𝒹               , hSc]
      have ih := card_fiber_eq k c' (hsum' S)
      dsimp only [c'] at ih
      rwa [hcompl] at ih
    simp_rw [hterm]
    rw [𝒳               , 𝒲               , 𝒹               , 𝓃                       ,
      𝒲               , smul_eq_mul, mul_assoc]
    have hle : c (Fin.last k) ≤ 𝒦            α := by
      rw [← hsum, Fin.sum_univ_castSucc]; omega
    have hch := 𝒶                                      hle
    calc (𝒦            α).choose (c (Fin.last k)) *
          ((𝒦            α - c (Fin.last k)).factorial * (c (Fin.last k)).factorial)
        = (𝒦            α).choose (c (Fin.last k)) *
            (c (Fin.last k)).factorial * (𝒦            α - c (Fin.last k)).factorial := by ring
      _ = (𝒦            α).factorial := hch

/-! ### 2. Stirling asymptotic helpers -/

theorem tendsto_stirlingSeq_mul (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Stirling.stirlingSeq (c * n)) atTop (𝓝 (𝒯         Real.pi)) :=
  Stirling.tendsto_stirlingSeq_sqrt_pi.comp
    (tendsto_id.const_mul_atTop' (by positivity : (0 : ℕ) < c) |>.mono_left le_rfl |> fun _ =>
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by nlinarith⟩)

theorem factorial_eq_stirling (m : ℕ) (hm : 0 < m) :
    (m.factorial : ℝ) =
      Stirling.stirlingSeq m * 𝒯         (2 * m) * ((m : ℝ) / 𝒰        1) ^ m := by
  unfold Stirling.stirlingSeq
  have h1 : 𝒯         (2 * (m : ℝ)) ≠ 0 := by positivity
  have h2 : ((m : ℝ) / 𝒰        1) ^ m ≠ 0 := by positivity
  field_simp

/-! ### 3. Conjunct 1: Column asymptotics (`k > 1` fixed, `n → ∞`) -/

/-- Balanced sequences of length `n * k` with `n` copies of each symbol in `Fin k`. -/
abbrev Balanced (n k : ℕ) :=
  {f : Fin (n * k) → Fin k // ∀ v : Fin k, (𝒢.filter           fun i => f i = v).card = n}

theorem card_balanced (n k : ℕ) :
    𝒦            (Balanced n k) * (n.factorial ^ k) = (n * k).factorial := by
  have h := card_fiber_eq (α := Fin (n * k)) k (fun _ => n) (by simp [mul_comm])
  simpa [𝓍                , 𝒲               ] using h

theorem descFactorial_ratio_le (k n : ℕ) (hk : 2 ≤ k) :
    ∀ m ≤ n, (((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ m ≤
      ((k * n).descFactorial m : ℝ) * ((k - 1 : ℕ) : ℝ) ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := descFactorial_ratio_le k n hk m (by omega)
    rw [𝓑                     , 𝓑                     ]
    push_cast
    have hstep : (((k - 1) * n - m : ℕ) : ℝ) * (k : ℝ) ≤
        ((k * n - m : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hnat : ((k - 1) * n - m) * k ≤ (k * n - m) * (k - 1) := by
        have hk1 : 1 ≤ k - 1 := by omega
        have h1 : m ≤ (k - 1) * n := by nlinarith
        have h2 : m ≤ k * n := by nlinarith
        have h3 : 1 ≤ k := by omega
        zify [h1, h2, h3]
        nlinarith
      exact_mod_cast hnat
    have hnn1 : 0 ≤ (((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ m := by positivity
    have hnn2 : 0 ≤ ((k * n - m : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by positivity
    calc (((k - 1) * n - m : ℕ) : ℝ) * (((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ (m + 1)
        = ((((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ m) * ((((k - 1) * n - m : ℕ) : ℝ) * (k : ℝ)) := by ring
      _ ≤ (((k * n).descFactorial m : ℝ) * ((k - 1 : ℕ) : ℝ) ^ m) * (((k * n - m : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = ((k * n - m : ℕ) : ℝ) * ((k * n).descFactorial m : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := by ring

theorem card_balanced_missing_block (n k : ℕ) (hk : 2 ≤ k) (v : Fin k) :
    (𝒦            {f : Balanced n k //
      ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} : ℝ) ≤
      (𝒦            (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
  let block : Finset (Fin (n * k)) :=
    𝒢.filter           fun i => v.val * n ≤ i.val ∧ i.val < (v.val + 1) * n
  have hblock_card : block.card = n := by
    refine 𝔹                          
      (fun j (hj : j < n) => ⟨v.val * n + j, by
        have hv : v.val + 1 ≤ k := v.2
        have h1 : (v.val + 1) * n ≤ k * n := 𝓘                    n hv
        have h2 : (v.val + 1) * n = v.val * n + n := by ring
        have h3 : k * n = n * k := mul_comm k n
        omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [block, 𝒜                , 𝒞              , true_and] at hi
      have hmul : (v.val + 1) * n = v.val * n + n := by ring
      exact ⟨i.val - v.val * n, by omega, Fin.ext (by dsimp; omega)⟩
    · intro j hj
      simp only [block, 𝒜                , 𝒞              , true_and]
      have hmul : (v.val + 1) * n = v.val * n + n := by ring
      omega
    · intro j₁ j₂ _ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  have hcompl_card : blockᶜ.card = (k - 1) * n := by
    rw [𝓷                , 𝒵               , hblock_card]
    have : 1 ≤ k := by omega
    calc n * k - n = k * n - 1 * n := by ring
      _ = (k - 1) * n := (𝓳           k 1 n).symm
  -- Bijection between missing-block balanced functions and (S ⊆ blockᶜ of size n, rest : Sᶜ → Fin (k-1))
  let P := blockᶜ.powersetCard n
  let e_v : {u : Fin k // u ≠ v} ≃ Fin (k - 1) :=
    𝔈                        (by
      rw [𝒾                         , 𝒵               , 𝔉                  ])
  let E := Σ S : P, {g : {i : Fin (n * k) // i ∉ S.1} → Fin (k - 1) //
    ∀ u : Fin (k - 1), (𝒢.filter           fun i => g i = u).card = n}
  have hcard_le : 𝒦            {f : Balanced n k //
      ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} ≤
      𝒦            E := by
    refine 𝓉                           
      (fun f =>
        let S : Finset (Fin (n * k)) := 𝒢.filter           fun i => f.1.1 i = v
        have hSsub : S ⊆ blockᶜ := by
          intro i hi
          simp only [S, 𝒜                , 𝒞              , true_and] at hi
          simp only [𝓼               , block, 𝒜                , 𝒞              , true_and, not_and]
          intro h1 h2
          exact f.2 i h1 h2 hi
        have hS : S ∈ P := 𝒩.2                       ⟨hSsub, f.1.2 v⟩
        ⟨⟨S, hS⟩, ⟨fun i => e_v ⟨f.1.1 i.1, fun h => i.2 (𝒜.2                 ⟨𝒞               _, h⟩)⟩, by
          intro u
          obtain ⟨⟨w, hw⟩, rfl⟩ := e_v.surjective u
          refine Eq.trans ?_ (f.1.2 w)
          refine 𝓅               (fun (i : {i : Fin (n * k) // i ∉ S}) _ => i.1) ?_ ?_ ?_
          · intro i hi
            simp only [𝒜                , 𝒞              , true_and] at hi ⊢
            have := e_v.injective hi
            exact congrArg Subtype.val this
          · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
          · intro a ha
            simp only [𝒜                , 𝒞              , true_and] at ha
            have haS : a ∉ S := by
              simp only [S, 𝒜                , 𝒞              , true_and]
              rw [ha]; exact hw
            refine ⟨⟨a, haS⟩, ?_, rfl⟩
            simp only [𝒜                , 𝒞              , true_and]
            congr 1; exact Subtype.ext ha⟩⟩) ?_
    rintro ⟨⟨f₁, hf₁⟩, h1⟩ ⟨⟨f₂, hf₂⟩, h2⟩ heq
    have hS : (𝒢.filter           fun i => f₁ i = v) = (𝒢.filter           fun i => f₂ i = v) :=
      congrArg (fun x => x.1.1) heq
    apply Subtype.ext; apply Subtype.ext; funext i
    by_cases hi : f₁ i = v
    · have : i ∈ 𝒢.filter           (fun i => f₂ i = v) := by
        rw [← hS]; exact 𝒜.2                 ⟨𝒞               _, hi⟩
      simp only [𝒜                , 𝒞              , true_and] at this
      exact hi.trans this.symm
    · have hi1 : i ∉ 𝒢.filter           (fun i => f₁ i = v) := by simp [hi]
      have hi2 : i ∉ 𝒢.filter           (fun i => f₂ i = v) := by rwa [← hS]
      have hfeq : e_v ⟨f₁ i, hi⟩ = e_v ⟨f₂ i, fun h => hi2 (𝒜.2                 ⟨𝒞               _, h⟩)⟩ := by
        have hsigma : ∀ (x₁ x₂ : E), x₁ = x₂ →
            ∀ (h₁ : i ∉ x₁.1.1) (h₂ : i ∉ x₂.1.1), x₁.2.1 ⟨i, h₁⟩ = x₂.2.1 ⟨i, h₂⟩ := by
          rintro x _ rfl _ _; rfl
        exact hsigma _ _ heq hi1 hi2
      exact congrArg Subtype.val (e_v.injective hfeq)
  -- Compute Fintype.card E * n!^k
  have hE_mul : 𝒦            E * (n.factorial ^ k) =
      ((k - 1) * n).descFactorial n * ((k - 1) * n).factorial := by
    rw [𝓙                 ]
    have hpow : n.factorial ^ k = n.factorial ^ (k - 1) * n.factorial := by
      rw [← pow_succ, 𝓚                  (by omega)]
    rw [hpow, ← mul_assoc, 𝓒             ]
    have hterm : ∀ S : P,
        𝒦            {g : {i : Fin (n * k) // i ∉ S.1} → Fin (k - 1) //
          ∀ u : Fin (k - 1), (𝒢.filter           fun i => g i = u).card = n} * n.factorial ^ (k - 1) =
          ((k - 1) * n).factorial := by
      intro S
      have hSc : S.1.card = n := (𝒩.1                       S.2).2
      have hcardS : 𝒦            {i : Fin (n * k) // i ∉ S.1} = (k - 1) * n := by
        rw [𝒾                         , 𝒹               , 𝒵               , hSc]
        calc n * k - n = k * n - 1 * n := by ring
          _ = (k - 1) * n := (𝓳           k 1 n).symm
      have hf := card_fiber_eq (α := {i : Fin (n * k) // i ∉ S.1}) (k - 1) (fun _ => n)
        (by simp [hcardS])
      simpa [𝓍                , 𝒲               , hcardS] using hf
    simp_rw [hterm]
    rw [𝒳               , 𝒲               , 𝒹               , 𝓃                       ,
      hcompl_card, smul_eq_mul]
    calc ((k - 1) * n).choose n * ((k - 1) * n).factorial * n.factorial
        = (((k - 1) * n).choose n * n.factorial) * ((k - 1) * n).factorial := by ring
      _ = ((k - 1) * n).descFactorial n * ((k - 1) * n).factorial := by
          rw [𝒴                                        ]; ring
  have hB_mul : 𝒦            (Balanced n k) * (n.factorial ^ k) =
      (k * n).descFactorial n * ((k - 1) * n).factorial := by
    rw [card_balanced, mul_comm n k]
    have h1 : k * n - n = (k - 1) * n := by
      calc k * n - n = k * n - 1 * n := by ring
        _ = (k - 1) * n := (𝓳           k 1 n).symm
    rw [← h1]
    have hch := 𝒶                                      (show n ≤ k * n by nlinarith)
    rw [mul_comm ((k * n).choose n) n.factorial, ← 𝒴                                        ] at hch
    exact hch.symm
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) ^ k := by positivity
  have hfac2_pos : (0 : ℝ) < (((k - 1) * n).factorial : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hle_R : (𝒦            {f : Balanced n k //
      ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} : ℝ) ≤
      (𝒦            E : ℝ) := by exact_mod_cast hcard_le
  have hE_R : (𝒦            E : ℝ) * (n.factorial : ℝ) ^ k =
      (((k - 1) * n).descFactorial n : ℝ) * (((k - 1) * n).factorial : ℝ) := by exact_mod_cast hE_mul
  have hB_R : (𝒦            (Balanced n k) : ℝ) * (n.factorial : ℝ) ^ k =
      ((k * n).descFactorial n : ℝ) * (((k - 1) * n).factorial : ℝ) := by exact_mod_cast hB_mul
  have hdesc := descFactorial_ratio_le k n hk n le_rfl
  rw [div_pow]
  have hgoal : (𝒦            E : ℝ) ≤ (𝒦            (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) ^ n / (k : ℝ) ^ n) := by
    rw [← mul_div_assoc, le_div_iff₀ hk_pos]
    have : ((𝒦            E : ℝ) * (k : ℝ) ^ n) * (n.factorial : ℝ) ^ k ≤
        ((𝒦            (Balanced n k) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ n) * (n.factorial : ℝ) ^ k := by
      calc ((𝒦            E : ℝ) * (k : ℝ) ^ n) * (n.factorial : ℝ) ^ k
          = ((𝒦            E : ℝ) * (n.factorial : ℝ) ^ k) * (k : ℝ) ^ n := by ring
        _ = ((((k - 1) * n).descFactorial n : ℝ) * (k : ℝ) ^ n) * (((k - 1) * n).factorial : ℝ) := by rw [hE_R]; ring
        _ ≤ (((k * n).descFactorial n : ℝ) * ((k - 1 : ℕ) : ℝ) ^ n) * (((k - 1) * n).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hdesc (by positivity)
        _ = ((𝒦            (Balanced n k) : ℝ) * (n.factorial : ℝ) ^ k) * ((k - 1 : ℕ) : ℝ) ^ n := by rw [hB_R]; ring
        _ = ((𝒦            (Balanced n k) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ n) * (n.factorial : ℝ) ^ k := by ring
    exact le_of_mul_le_mul_right this hfact_pos
  linarith

theorem h_le_balanced (n k : ℕ) : h n k ≤ 𝒦            (Balanced n k) := by
  unfold h
  rw [𝓏                       ]
  refine 𝓉                            (fun f => ⟨f.1, f.2.1⟩) ?_
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hab
  exact Subtype.ext (congrArg (fun x : Balanced n k => x.1) hab)

theorem balanced_sub_h_le (n k : ℕ) (hk : 2 ≤ k) :
    (𝒦            (Balanced n k) : ℝ) - (h n k : ℝ) ≤
      (k : ℝ) * (𝒦            (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
  -- Every balanced f not counted by h has some v missing from block v
  let Good : Finset (Balanced n k) := 𝒢.filter           fun f =>
    ∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f.1 (g j) = j
  have hGood_card : Good.card = h n k := by
    unfold h
    rw [𝓏                       ]
    rw [← 𝒹               ]
    refine 𝓌                 
      { toFun := fun ⟨⟨f, hf⟩, hg⟩ => ⟨f, hf, (𝒜.1                 hg).2⟩
        invFun := fun ⟨f, hf, hg⟩ => ⟨⟨f, hf⟩, 𝒜.2                 ⟨𝒞               _, hg⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  let Bad (v : Fin k) : Finset (Balanced n k) := 𝒢.filter           fun f =>
    ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v
  have hsub : Goodᶜ ⊆ 𝒢.biUnion           Bad := by
    intro f hf
    simp only [𝓼               , Good, 𝒜                , 𝒞              , true_and] at hf
    rw [𝒪                 ]
    by_contra hall
    push Not at hall
    have hex : ∀ v : Fin k, ∃ i : Fin (n * k), v.val * n ≤ i.val ∧ i.val < (v.val + 1) * n ∧ f.1 i = v := by
      intro v
      have hv := hall v (𝒞               v)
      simp only [Bad, 𝒜                , 𝒞              , true_and, not_forall, not_not] at hv
      rcases hv with ⟨i, h1, h2, h3⟩
      exact ⟨i, h1, h2, h3⟩
    choose g hg1 hg2 hg3 using hex
    refine hf ⟨g, ?_, hg3⟩
    intro u w huw
    have h1 := hg2 u
    have h2 := hg1 w
    have h3 : (u.val + 1) * n ≤ w.val * n := 𝓘                    n huw
    exact Fin.lt_def.2 (by omega)
  have hcompl : (𝒦            (Balanced n k) : ℝ) - (h n k : ℝ) = (Goodᶜ.card : ℝ) := by
    rw [𝓷                , hGood_card, 𝓈            (h_le_balanced n k)]
  rw [hcompl]
  have h1 : (Goodᶜ.card : ℝ) ≤ ∑ v : Fin k, ((Bad v).card : ℝ) := by
    have hnat : Goodᶜ.card ≤ ∑ v : Fin k, (Bad v).card :=
      (𝓊                   hsub).trans 𝓫                     
    exact_mod_cast hnat
  have h2 : ∀ v : Fin k, ((Bad v).card : ℝ) ≤
      (𝒦            (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
    intro v
    have hcard : (Bad v).card = 𝒦            {f : Balanced n k //
        ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} := by
      rw [← 𝒹               ]
      exact 𝓌                  (Equiv.subtypeEquivRight fun f => by simp [Bad])
    rw [hcard]
    exact card_balanced_missing_block n k hk v
  calc (Goodᶜ.card : ℝ) ≤ ∑ v : Fin k, ((Bad v).card : ℝ) := h1
    _ ≤ ∑ _v : Fin k, (𝒦            (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n :=
        𝒷                 fun v _ => h2 v
    _ = (k : ℝ) * (𝒦            (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
        simp [𝒳               , mul_assoc]

theorem conjunct1 (k : ℕ) (hk : 1 < k) :
    IsEquivalent atTop (fun n : ℕ => (h n k : ℝ))
      (fun n : ℕ => (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) / (2 * Real.pi * n) ^ (((k : ℝ) - 1) / 2)) := by
  have hk2 : 2 ≤ k := hk
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [isEquivalent_iff_tendsto_one]
  · -- Show (h n k / M n k) → 1 and (M n k / asymp n) → 1
    let M : ℕ → ℝ := fun n => (𝒦            (Balanced n k) : ℝ)
    let G : ℕ → ℝ := fun n => (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) / (2 * Real.pi * n) ^ (((k : ℝ) - 1) / 2)
    have hM_pos : ∀ n : ℕ, 0 < M n := by
      intro n
      have hprod : M n * (n.factorial : ℝ) ^ k = ((n * k).factorial : ℝ) := by
        dsimp only [M]; exact_mod_cast card_balanced n k
      have h1 : (0 : ℝ) < ((n * k).factorial : ℝ) := by positivity
      have h2 : (0 : ℝ) < (n.factorial : ℝ) ^ k := by positivity
      nlinarith
    have hRatio1 : Tendsto (fun n => (h n k : ℝ) / M n) atTop (𝓝 1) := by
      have hlow : Tendsto (fun n : ℕ => 1 - (k : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n) atTop (𝓝 1) := by
        have hlt : (((k - 1 : ℕ) : ℝ) / k) < 1 := by
          rw [div_lt_one hk_pos]; exact_mod_cast (by omega : k - 1 < k)
        have hnn : 0 ≤ (((k - 1 : ℕ) : ℝ) / k) := by positivity
        have hpow : Tendsto (fun n : ℕ => (((k - 1 : ℕ) : ℝ) / k) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
        simpa using (tendsto_const_nhds.sub (hpow.const_mul (k : ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
      · intro n
        have hsub := balanced_sub_h_le n k hk2
        have hMp := hM_pos n
        rw [le_div_iff₀ hMp]
        dsimp only [M] at hMp ⊢
        linarith
      · intro n
        rw [div_le_one (hM_pos n)]
        dsimp only [M]
        exact_mod_cast h_le_balanced n k
    have hRatio2 : Tendsto (fun n => M n / G n) atTop (𝓝 1) := by
      have hEq : ∀ᶠ n : ℕ in atTop,
          M n / G n = (Stirling.stirlingSeq (k * n) / (Stirling.stirlingSeq n) ^ k) *
            (𝒯         Real.pi) ^ (k - 1) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hM_eq : M n = ((k * n).factorial : ℝ) / (n.factorial : ℝ) ^ k := by
          have hcb : M n * (n.factorial : ℝ) ^ k = ((k * n).factorial : ℝ) := by
            dsimp only [M]; rw [mul_comm k n]; exact_mod_cast card_balanced n k
          exact eq_div_of_mul_eq (by positivity) hcb
        rw [hM_eq, factorial_eq_stirling (k * n) (by nlinarith), factorial_eq_stirling n hn]
        dsimp only [G]
        have hkn_cast : ((k * n : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by push_cast; ring
        have hpow_k : (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) = (k : ℝ) ^ (k * n) * 𝒯         k := by
          rw [𝕃             hk_pos, 𝓽                , ← 𝓢           , 𝓾                ]
        have hpow_2pn : (2 * Real.pi * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) =
            (𝒯         (2 * n)) ^ (k - 1) * (𝒯         Real.pi) ^ (k - 1) := by
          have h1 : (((k : ℝ) - 1) / 2) = (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            rw [𝓈            (by omega : 1 ≤ k), 𝔇           ]; ring
          rw [h1, 𝕂             (by positivity), ← 𝓽                , 𝓾                ]
          rw [show 2 * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
            𝓧             (by positivity), mul_pow]
        have hsqrt_kn : 𝒯         (2 * ((k * n : ℕ) : ℝ)) = 𝒯         k * 𝒯         (2 * (n : ℝ)) := by
          rw [hkn_cast, show 2 * ((k : ℝ) * (n : ℝ)) = (k : ℝ) * (2 * (n : ℝ)) by ring,
            𝓧             (by positivity)]
        have hsqrt_pow : (𝒯         (2 * (n : ℝ))) ^ k =
            𝒯         (2 * (n : ℝ)) * (𝒯         (2 * (n : ℝ))) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hdiv_pow : (((k * n : ℕ) : ℝ) / 𝒰        1) ^ (k * n) =
            (k : ℝ) ^ (k * n) * (((n : ℝ) / 𝒰        1) ^ n) ^ k := by
          rw [hkn_cast, mul_div_assoc, mul_pow, ← pow_mul, mul_comm n k]
        rw [hpow_k, hpow_2pn, hsqrt_kn, mul_pow, mul_pow, hsqrt_pow, hdiv_pow]
        have hne1 : 𝒯         (2 * (n : ℝ)) ≠ 0 := by positivity
        have hne2 : 𝒯         (k : ℝ) ≠ 0 := by positivity
        have hne3 : (k : ℝ) ^ (k * n) ≠ 0 := by positivity
        have hne4 : (((n : ℝ) / 𝒰        1) ^ n) ^ k ≠ 0 := by positivity
        have hne5 : (𝒯         (2 * (n : ℝ))) ^ (k - 1) ≠ 0 := by positivity
        have hne6 : (𝒯         Real.pi) ^ (k - 1) ≠ 0 := by positivity
        field_simp
      have hLim : Tendsto (fun n : ℕ =>
          (Stirling.stirlingSeq (k * n) / (Stirling.stirlingSeq n) ^ k) *
            (𝒯         Real.pi) ^ (k - 1)) atTop (𝓝 1) := by
        have h1 := tendsto_stirlingSeq_mul k (by omega)
        have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.pow k
        have hsq_pos : (0 : ℝ) < 𝒯         Real.pi := by positivity
        have h3 := (h1.div h2 (by positivity)).mul_const ((𝒯         Real.pi) ^ (k - 1))
        have hval : (𝒯         Real.pi / (𝒯         Real.pi) ^ k) * (𝒯         Real.pi) ^ (k - 1) = 1 := by
          have hk1 : (𝒯         Real.pi) ^ k = 𝒯         Real.pi * (𝒯         Real.pi) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [hk1]
          have hne1 : 𝒯         Real.pi ≠ 0 := ne_of_gt hsq_pos
          have hne2 : (𝒯         Real.pi) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne1
          field_simp
        rwa [hval] at h3
      exact hLim.congr' (hEq.mono fun _ hx => hx.symm)
    have hProd : Tendsto (fun n => ((h n k : ℝ) / M n) * (M n / G n)) atTop (𝓝 (1 * 1)) :=
      hRatio1.mul hRatio2
    rw [one_mul] at hProd
    refine hProd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hMp : M n ≠ 0 := ne_of_gt (hM_pos n)
    simp only [Pi.div_apply]
    exact div_mul_div_cancel₀ hMp
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    positivity

/-! ### 4. Exact Inclusion-Exclusion formula for `h(n, k)` -/

theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ A ∈ s.powerset, (-1 : ℝ) ^ A.card = if s = ∅ then 1 else 0 := by
  induction s using 𝓯                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝔨                     , 𝓜               ]
    · rw [𝓸                (by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (𝓀.1                   ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (𝓀.1                   ht₂ h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [h1, h2]
        · have := 𝔂.1              heq x
          simpa [hx] using this)]
      have hcard : ∀ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card = -((-1 : ℝ) ^ t.card) := by
        intro t ht
        have hat : a ∉ t := fun h => ha (𝓀.1                   ht h)
        rw [𝓂                            hat, pow_succ]; ring
      rw [𝒬                rfl hcard, 𝔒                     , add_neg_cancel,
        if_neg (𝔱                      a s)]
    · rw [𝒽                   ]
      intro t ht1 ht2
      rcases 𝓁.1                ht2 with ⟨u, _, rfl⟩
      exact ha (𝓀.1                   ht1 (𝓪                      a u))

/-- Pairs `(f, p)` where `f` is balanced and `p` is a strictly increasing subsequence with `f (p j) = j`. -/
abbrev GoodPair (n k : ℕ) :=
  {x : Balanced n k × (Fin k → Fin (n * k)) // StrictMono x.2 ∧ ∀ j, x.1.1 (x.2 j) = j}

/-- For a `GoodPair`, the set of "earlier" occurrences of `j` strictly between `p (j-1)` and `p j`. -/
def badSet {n k : ℕ} (x : GoodPair n k) (j : Fin k) : Finset (Fin (n * k)) :=
  𝒢.filter           fun i =>
    x.1.1.1 i = j ∧ i < x.1.2 j ∧ (∀ h : 0 < j.val, x.1.2 ⟨j.val - 1, by omega⟩ < i)

/-- Every balanced function with an increasing `0..k-1` subsequence has a UNIQUE greedy witness `p`. -/
theorem card_h_eq_card_greedy (n k : ℕ) :
    h n k = 𝒦            {x : GoodPair n k // ∀ j, badSet x j = ∅} := by
  unfold h
  rw [𝓏                       ]
  -- Existence and uniqueness of greedy p for each f counted by h
  have hex_uniq : ∀ f : Balanced n k,
      (∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f.1 (g j) = j) →
      ∃! p : Fin k → Fin (n * k),
        ∃ hp : StrictMono p ∧ ∀ j, f.1 (p j) = j, ∀ j, badSet ⟨(f, p), hp⟩ j = ∅ := by
    intro f ⟨g, hg_mono, hg_val⟩
    -- Build greedy p by recursion on j : ℕ
    have hrec : ∀ m : ℕ, (hm : m ≤ k) →
        ∃ p : Fin m → Fin (n * k),
          StrictMono p ∧ (∀ j, f.1 (p j) = ⟨j.val, by omega⟩) ∧
          (∀ j : Fin m, p j ≤ g ⟨j.val, by omega⟩) ∧
          (∀ (j : Fin m) (i : Fin (n * k)), f.1 i = ⟨j.val, by omega⟩ →
            (∀ h : 0 < j.val, p ⟨j.val - 1, by omega⟩ < i) → p j ≤ i) := by
      intro m
      induction m with
      | zero =>
        intro _; exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
      | succ m ih =>
        intro hm
        obtain ⟨p, hp_mono, hp_val, hp_le, hp_min⟩ := ih (by omega)
        let S : Finset (Fin (n * k)) := 𝒢.filter           fun i =>
          f.1 i = ⟨m, by omega⟩ ∧ (∀ h : 0 < m, p ⟨m - 1, by omega⟩ < i)
        have hSne : S.Nonempty := by
          refine ⟨g ⟨m, by omega⟩, 𝒜.2                 ⟨𝒞               _, hg_val _, ?_⟩⟩
          intro hm0
          exact lt_of_le_of_lt (hp_le ⟨m - 1, by omega⟩) (hg_mono (Fin.lt_def.2 (by dsimp; omega)))
        let pm := S.min' hSne
        have hpm_mem := 𝒜.1                 (S.min'_mem hSne)
        let p' : Fin (m + 1) → Fin (n * k) := Fin.snoc p pm
        refine ⟨p', ?_, ?_, ?_, ?_⟩
        · intro a b
          refine Fin.lastCases ?_ ?_ b
          · intro hab
            have ha : a.val < m := Fin.lt_def.1 hab
            have hm0 : 0 < m := by omega
            have hle : p ⟨a.val, ha⟩ ≤ p ⟨m - 1, by omega⟩ :=
              hp_mono.monotone (Fin.le_def.2 (by dsimp; omega))
            have hsnoc : p' a = p ⟨a.val, ha⟩ := by
              have h1 : p' (⟨a.val, ha⟩ : Fin m).castSucc = p ⟨a.val, ha⟩ := by
                dsimp only [p']; exact Fin.snoc_castSucc _ _ _
              have h2 : a = (⟨a.val, ha⟩ : Fin m).castSucc := Fin.ext rfl
              rwa [← h2] at h1
            dsimp only [p']; rw [Fin.snoc_last]
            change p' a < pm
            rw [hsnoc]
            exact lt_of_le_of_lt hle (hpm_mem.2.2 hm0)
          · intro b' hab
            have ha : a.val < m := by have := Fin.lt_def.1 hab; simp only [Fin.val_castSucc] at this; omega
            have ha_eq : a = (⟨a.val, ha⟩ : Fin m).castSucc := Fin.ext rfl
            dsimp only [p']
            rw [ha_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hp_mono (Fin.lt_def.2 (by have := Fin.lt_def.1 hab; simpa using this))
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa [p'] using hpm_mem.2.1
          · intro j'; simpa [p'] using hp_val j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only [p']; rw [Fin.snoc_last]
            exact S.min'_le _ (𝒜.2                 ⟨𝒞               _, hg_val _, fun hm0 =>
              lt_of_le_of_lt (hp_le ⟨m - 1, by omega⟩) (hg_mono (Fin.lt_def.2 (by dsimp; omega)))⟩)
          · intro j'; simpa [p'] using hp_le j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · intro i hi hprev
            dsimp only [p']; rw [Fin.snoc_last]
            apply S.min'_le
            refine 𝒜.2                 ⟨𝒞               _, hi, fun hm0 => ?_⟩
            have h := hprev (by simp [hm0])
            have hEq : (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).castSucc :=
              Fin.ext (by simp)
            dsimp only [p'] at h
            rwa [hEq, Fin.snoc_castSucc] at h
          · intro j' i hi hprev
            dsimp only [p']; rw [Fin.snoc_castSucc]
            refine hp_min j' i hi fun hj' => ?_
            have h := hprev (by simpa using hj')
            have hEq : (⟨j'.castSucc.val - 1, by omega⟩ : Fin (m + 1)) = (⟨j'.val - 1, by omega⟩ : Fin m).castSucc :=
              Fin.ext (by simp)
            dsimp only [p'] at h
            rwa [hEq, Fin.snoc_castSucc] at h
    obtain ⟨p, hp_mono, hp_val, _, hp_min⟩ := hrec k le_rfl
    refine ⟨p, ⟨⟨hp_mono, hp_val⟩, ?_⟩, ?_⟩
    · intro j
      rw [𝔳                                ]
      intro i hi
      simp only [badSet, 𝒜                , 𝒞              , true_and] at hi
      exact not_le_of_gt hi.2.1 (hp_min j i hi.1 hi.2.2)
    · rintro q ⟨⟨hq_mono, hq_val⟩, hq_empty⟩
      funext j
      have hind : ∀ m : ℕ, (hm : m < k) → q ⟨m, hm⟩ = p ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm
          have h1 : p ⟨0, hm⟩ ≤ q ⟨0, hm⟩ := hp_min ⟨0, hm⟩ (q ⟨0, hm⟩) (hq_val _) (fun h => by dsimp at h; omega)
          have h2 : ¬ p ⟨0, hm⟩ < q ⟨0, hm⟩ := by
            intro hlt
            have hmem : p ⟨0, hm⟩ ∈ badSet ⟨(f, q), ⟨hq_mono, hq_val⟩⟩ ⟨0, hm⟩ :=
              𝒜.2                 ⟨𝒞               _, hp_val _, hlt, fun h => by dsimp at h; omega⟩
            rw [hq_empty] at hmem; exact 𝓗                   _ hmem
          exact le_antisymm (le_of_not_gt h2) h1
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have h1 : p ⟨m + 1, hm⟩ ≤ q ⟨m + 1, hm⟩ := by
            refine hp_min ⟨m + 1, hm⟩ (q ⟨m + 1, hm⟩) (hq_val _) fun _ => ?_
            change p ⟨m, by omega⟩ < q ⟨m + 1, hm⟩
            rw [← hprev]
            exact hq_mono (Fin.lt_def.2 (by dsimp; omega))
          have h2 : ¬ p ⟨m + 1, hm⟩ < q ⟨m + 1, hm⟩ := by
            intro hlt
            have hmem : p ⟨m + 1, hm⟩ ∈ badSet ⟨(f, q), ⟨hq_mono, hq_val⟩⟩ ⟨m + 1, hm⟩ := by
              refine 𝒜.2                 ⟨𝒞               _, hp_val _, hlt, fun _ => ?_⟩
              change q ⟨m, by omega⟩ < p ⟨m + 1, hm⟩
              rw [hprev]
              exact hp_mono (Fin.lt_def.2 (by dsimp; omega))
            rw [hq_empty] at hmem; exact 𝓗                   _ hmem
          exact le_antisymm (le_of_not_gt h2) h1
      exact hind j.val j.2
  -- Now construct the bijection
  refine 𝓦                        
    (f := fun (y : {x : GoodPair n k // ∀ j, badSet x j = ∅}) =>
      (⟨y.1.1.1.1, y.1.1.1.2, ⟨y.1.1.2, y.1.2.1, y.1.2.2⟩⟩ :
        {f : Fin (n * k) → Fin k //
          (∀ v : Fin k, (𝒢.filter           fun i => f i = v).card = n) ∧
          ∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f (g j) = j})) ?_ |>.symm
  constructor
  · rintro ⟨⟨⟨f₁, p₁⟩, hp₁⟩, h1⟩ ⟨⟨⟨f₂, p₂⟩, hp₂⟩, h2⟩ heq
    have hf : f₁ = f₂ := Subtype.ext (congrArg (fun z => z.1) heq)
    subst hf
    obtain ⟨p₀, _, huniq⟩ := hex_uniq f₁ ⟨p₁, hp₁⟩
    have hp : p₁ = p₂ := (huniq p₁ ⟨hp₁, h1⟩).trans (huniq p₂ ⟨hp₂, h2⟩).symm
    subst hp
    rfl
  · rintro ⟨f, hf, hg⟩
    obtain ⟨p, ⟨hp, hempty⟩, _⟩ := hex_uniq ⟨f, hf⟩ hg
    exact ⟨⟨⟨(⟨f, hf⟩, p), hp⟩, hempty⟩, rfl⟩

/-- Cumulative block offsets `off a j = ∑_{i < j} ((a i).val + 1)` for `j ≤ k`. -/
def blockOff {n k : ℕ} (a : Fin k → Fin n) (j : ℕ) : ℕ :=
  ∑ i ∈ 𝒢.filter           (fun i : Fin k => i.val < j), ((a i).val + 1)

theorem blockOff_zero {n k : ℕ} (a : Fin k → Fin n) : blockOff a 0 = 0 := by
  simp [blockOff]

theorem blockOff_succ {n k : ℕ} (a : Fin k → Fin n) (j : Fin k) :
    blockOff a (j.val + 1) = blockOff a j.val + ((a j).val + 1) := by
  unfold blockOff
  have hset : 𝒢.filter           (fun i : Fin k => i.val < j.val + 1) =
      insert j (𝒢.filter           (fun i : Fin k => i.val < j.val)) := by
    ext i; simp only [𝒜                , 𝒞              , true_and, 𝒱                ]
    constructor
    · intro h; by_cases hEq : i.val = j.val
      · left; exact Fin.ext hEq
      · right; omega
    · rintro (rfl | h) <;> omega
  rw [hset, 𝓶                 (by simp)]
  ring

theorem blockOff_k {n k : ℕ} (a : Fin k → Fin n) :
    blockOff a k = k + ∑ j : Fin k, (a j).val := by
  unfold blockOff
  have hset : 𝒢.filter           (fun i : Fin k => i.val < k) = 𝒢           := by
    ext i; simp
  rw [hset, 𝓆                     , 𝒳               , 𝒲               , 𝒵               , smul_eq_mul, mul_one, add_comm]

theorem blockOff_mono {n k : ℕ} (a : Fin k → Fin n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    blockOff a j₁ ≤ blockOff a j₂ := by
  unfold blockOff
  exact 𝓋                           (fun i hi => by
    simp only [𝒜                , 𝒞              , true_and] at hi ⊢; omega)

/-- For fixed `a : Fin k → Fin n`, count triples `(x : GoodPair n k, A : ∀ j, A j ⊆ badSet x j ∧ |A j| = a j)`. -/
theorem card_marked_eq (n k : ℕ) (hn : 1 ≤ n) (a : Fin k → Fin n) :
    (𝒦            {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
        ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} : ℝ) =
      ((n * k).factorial : ℝ) /
        (((k + ∑ j, (a j).val).factorial : ℝ) * ∏ j, ((n - 1 - (a j).val).factorial : ℝ)) := by
  let S_tot := k + ∑ j : Fin k, (a j).val
  have hS_le : S_tot ≤ n * k := by
    have h1 : ∑ j : Fin k, (a j).val ≤ ∑ _j : Fin k, (n - 1) :=
      𝒷                 fun j _ => by have := (a j).2; omega
    simp only [𝒳               , 𝒲               , 𝒵               , smul_eq_mul] at h1
    have h2 : k + k * (n - 1) = n * k := by
      calc k + k * (n - 1) = k * 1 + k * (n - 1) := by ring
        _ = k * (1 + (n - 1)) := (Nat.mul_add k 1 (n - 1)).symm
        _ = n * k := by rw [Nat.add_sub_of_le hn, mul_comm]
    omega
  -- Bijection with (Q : powersetCard S_tot univ, f_rest : Qᶜ → Fin k with counts n - 1 - a j)
  let P := (𝒢           : Finset (Fin (n * k))).powersetCard S_tot
  let c : Fin k → ℕ := fun j => n - 1 - (a j).val
  let RHS := Σ Q : P, {g : {i : Fin (n * k) // i ∉ Q.1} → Fin k //
    ∀ j, (𝒢.filter           fun i => g i = j).card = c j}
  -- Helper: given a tuple (x, A), the blocks B j = insert (p j) (A j) are pairwise ordered and disjoint!
  have hB_lt : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val})
      (j₁ j₂ : Fin k), j₁ < j₂ →
      ∀ u ∈ insert (y.1.1.1.2 j₁) (y.1.2 j₁), ∀ v ∈ insert (y.1.1.1.2 j₂) (y.1.2 j₂), u < v := by
    intro y j₁ j₂ hlt u hu v hv
    have hu_le : u ≤ y.1.1.1.2 j₁ := by
      rcases 𝒱.1                 hu with rfl | huA
      · exact le_rfl
      · exact le_of_lt (𝒜.1                 ((y.2 j₁).1 huA)).2.2.1
    have hv_gt : y.1.1.1.2 j₁ < v := by
      rcases 𝒱.1                 hv with rfl | hvA
      · exact y.1.1.2.1 hlt
      · have hfilt := 𝒜.1                 ((y.2 j₂).1 hvA)
        have hj2 : 0 < j₂.val := by have := Fin.lt_def.1 hlt; omega
        have h1 : y.1.1.1.2 j₁ ≤ y.1.1.1.2 ⟨j₂.val - 1, by omega⟩ :=
          y.1.1.2.1.monotone (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp; omega))
        exact lt_of_le_of_lt h1 (hfilt.2.2.2 hj2)
    exact lt_of_le_of_lt hu_le hv_gt
  have hB_card : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}) (j : Fin k),
      (insert (y.1.1.1.2 j) (y.1.2 j)).card = (a j).val + 1 := by
    intro y j
    have hnot : y.1.1.1.2 j ∉ y.1.2 j := fun hm =>
      lt_irrefl _ (𝒜.1                 ((y.2 j).1 hm)).2.2.1
    rw [𝓂                            hnot, (y.2 j).2]
  have hQ_card : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}),
      (𝒢.biUnion           fun j : Fin k => insert (y.1.1.1.2 j) (y.1.2 j)).card = S_tot := by
    intro y
    rw [𝓱                  ]
    · simp_rw [hB_card y]
      rw [𝓆                     , 𝒳               , 𝒲               , 𝒵               , smul_eq_mul, mul_one, add_comm]
    · intro j₁ _ j₂ _ hne
      exact 𝒽.2                    fun u hu1 hu2 => by
        rcases lt_or_gt_of_ne hne with h | h
        · exact lt_irrefl u (hB_lt y j₁ j₂ h u hu1 u hu2)
        · exact lt_irrefl u (hB_lt y j₂ j₁ h u hu2 u hu1)
  -- Construct bijection via Fin.orderIsoOfFin on Q
  have hbij : 𝒦            {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} = 𝒦            RHS := by
    -- Forward map: y ↦ (Q, f|_{Qᶜ})
    let toF : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
        ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} → RHS := fun y =>
      let Q : Finset (Fin (n * k)) := 𝒢.biUnion           fun j : Fin k => insert (y.1.1.1.2 j) (y.1.2 j)
      have hQ : Q ∈ P := 𝒩.2                       ⟨𝒸                  _, hQ_card y⟩
      ⟨⟨Q, hQ⟩, ⟨fun i => y.1.1.1.1.1 i.1, by
        intro j
        let Bj := insert (y.1.1.1.2 j) (y.1.2 j)
        have hBj_sub : Bj ⊆ 𝒢.filter           (fun i => y.1.1.1.1.1 i = j) := by
          intro i hi
          simp only [𝒜                , 𝒞              , true_and]
          rcases 𝒱.1                 hi with rfl | hiA
          · exact y.1.1.2.2 j
          · exact (𝒜.1                 ((y.2 j).1 hiA)).2.1
        have hQ_inter : ∀ i, i ∈ Q → y.1.1.1.1.1 i = j → i ∈ Bj := by
          intro i hiQ hfj
          rcases 𝒪.1                  hiQ with ⟨j', _, hij'⟩
          have hfj' : y.1.1.1.1.1 i = j' := by
            rcases 𝒱.1                 hij' with rfl | hiA
            · exact y.1.1.2.2 j'
            · exact (𝒜.1                 ((y.2 j').1 hiA)).2.1
          have : j' = j := hfj'.symm.trans hfj
          subst this; exact hij'
        have htot := y.1.1.1.1.2 j
        have hBj_c := hB_card y j
        have hcard_sdiff : ((𝒢.filter           fun i => y.1.1.1.1.1 i = j) \ Bj).card = c j := by
          rw [𝔴                           hBj_sub, htot, hBj_c]; dsimp [c]; omega
        rw [← hcard_sdiff]
        refine 𝓅               (fun (i : {i : Fin (n * k) // i ∉ Q}) _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [𝒜                , 𝒞              , true_and] at hi
          exact 𝓻.2                ⟨𝒜.2                 ⟨𝒞               _, hi⟩,
            fun hBj => i.2 (𝒪.2                  ⟨j, 𝒞               _, hBj⟩)⟩
        · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
        · intro i hi
          rcases 𝓻.1                hi with ⟨hfj, hnotBj⟩
          simp only [𝒜                , 𝒞              , true_and] at hfj
          have hiQ : i ∉ Q := fun hmem => hnotBj (hQ_inter i hmem hfj)
          exact ⟨⟨i, hiQ⟩, 𝒜.2                 ⟨𝒞               _, hfj⟩, rfl⟩⟩⟩
    -- Prove toF is bijective!
    refine 𝓦                         (f := toF) ⟨?_, ?_⟩
    · -- Injective: Q uniquely determines the sorted blocks B j = insert (p j) (A j), hence p j, A j, and f!
      intro y₁ y₂ heq
      have hQ : (𝒢.biUnion           fun j : Fin k => insert (y₁.1.1.1.2 j) (y₁.1.2 j)) =
          (𝒢.biUnion           fun j : Fin k => insert (y₂.1.1.1.2 j) (y₂.1.2 j)) :=
        congrArg (fun z => z.1.1) heq
      -- Key: in Q, the set of elements strictly less than any element of B_j has size in [blockOff a j, blockOff a (j+1))
      have hrank : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
            ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}) (j : Fin k) (u : Fin (n * k)),
            u ∈ insert (y.1.1.1.2 j) (y.1.2 j) ↔
            ∃ hu : u ∈ (𝒢.biUnion           fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')),
              blockOff a j.val ≤ ((𝒢.biUnion           fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')).filter (· < u)).card ∧
              ((𝒢.biUnion           fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')).filter (· < u)).card < blockOff a (j.val + 1) := by
        intro y j u
        let Qy := 𝒢.biUnion           fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')
        have hlt_count : ∀ (j₀ : Fin k) (v : Fin (n * k)), v ∈ insert (y.1.1.1.2 j₀) (y.1.2 j₀) →
            blockOff a j₀.val ≤ (Qy.filter (· < v)).card ∧ (Qy.filter (· < v)).card < blockOff a (j₀.val + 1) := by
          intro j₀ v hv
          let Prev := (𝒢.filter           fun j' : Fin k => j'.val < j₀.val).biUnion fun j' => insert (y.1.1.1.2 j') (y.1.2 j')
          have hPrev_card : Prev.card = blockOff a j₀.val := by
            rw [𝓱                  ]
            · unfold blockOff; exact 𝒬                rfl fun j' _ => hB_card y j'
            · intro j₁ _ j₂ _ hne
              exact 𝒽.2                    fun z hz1 hz2 => by
                rcases lt_or_gt_of_ne hne with h | h
                · exact lt_irrefl z (hB_lt y j₁ j₂ h z hz1 z hz2)
                · exact lt_irrefl z (hB_lt y j₂ j₁ h z hz2 z hz1)
          have hsub1 : Prev ⊆ Qy.filter (· < v) := by
            intro z hz
            rcases 𝒪.1                  hz with ⟨j', hj', hzj'⟩
            simp only [𝒜                , 𝒞              , true_and] at hj'
            exact 𝒜.2                 ⟨𝒪.2                  ⟨j', 𝒞               _, hzj'⟩,
              hB_lt y j' j₀ (Fin.lt_def.2 hj') z hzj' v hv⟩
          have hsub2 : Qy.filter (· < v) ⊆ (Prev ∪ insert (y.1.1.1.2 j₀) (y.1.2 j₀)).erase v := by
            intro z hz
            rcases 𝒜.1                 hz with ⟨hzQ, hzv⟩
            refine 𝔭.2                ⟨ne_of_lt hzv, ?_⟩
            rcases 𝒪.1                  hzQ with ⟨j', _, hzj'⟩
            rcases lt_trichotomy j' j₀ with hlt | rfl | hgt
            · exact 𝔫                     _ (𝒪.2                  ⟨j', 𝒜.2                 ⟨𝒞               _, Fin.lt_def.1 hlt⟩, hzj'⟩)
            · exact 𝓩                      _ hzj'
            · exact (not_lt_of_gt (hB_lt y j₀ j' hgt v hv z hzj') hzv).elim
          have hdisj : Disjoint Prev (insert (y.1.1.1.2 j₀) (y.1.2 j₀)) := by
            rw [𝒽                   ]; intro z hz1 hz2
            rcases 𝒪.1                  hz1 with ⟨j', hj', hzj'⟩
            simp only [𝒜                , 𝒞              , true_and] at hj'
            exact lt_irrefl z (hB_lt y j' j₀ (Fin.lt_def.2 hj') z hzj' z hz2)
          constructor
          · rw [← hPrev_card]; exact 𝓊                   hsub1
          · have hlt2 := 𝓊                   hsub2
            rw [𝔶                        (𝓩                      _ hv), 𝓥                             hdisj,
              hPrev_card, hB_card y j₀, ← blockOff_succ a j₀] at hlt2
            have hpos : 0 < blockOff a (j₀.val + 1) := by rw [blockOff_succ]; omega
            omega
        constructor
        · intro hu
          exact ⟨𝒪.2                  ⟨j, 𝒞               _, hu⟩, hlt_count j u hu⟩
        · rintro ⟨huQ, hlo, hhi⟩
          rcases 𝒪.1                  huQ with ⟨j', _, huj'⟩
          obtain ⟨hlo', hhi'⟩ := hlt_count j' u huj'
          have hEq : j' = j := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have hm : blockOff a (j'.val + 1) ≤ blockOff a j.val := blockOff_mono a (by have := Fin.lt_def.1 h; omega)
              have hlt : (Qy.filter (· < u)).card < blockOff a j.val := lt_of_lt_of_le hhi' hm
              exact not_lt_of_ge hlo hlt
            · have hm : blockOff a (j.val + 1) ≤ blockOff a j'.val := blockOff_mono a (by have := Fin.lt_def.1 h; omega)
              have hlt : (Qy.filter (· < u)).card < blockOff a j'.val := lt_of_lt_of_le hhi hm
              exact not_lt_of_ge hlo' hlt
          subst hEq; exact huj'
      -- Therefore B_j(y₁) = B_j(y₂) for all j!
      have hB_eq : ∀ j : Fin k, insert (y₁.1.1.1.2 j) (y₁.1.2 j) = insert (y₂.1.1.1.2 j) (y₂.1.2 j) := by
        intro j; ext u; rw [hrank y₁ j u, hrank y₂ j u, hQ]
      -- And p_j is the maximum element of B_j!
      have hp_eq : y₁.1.1.1.2 = y₂.1.1.1.2 := by
        funext j
        have hmax : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
            ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}),
            (insert (y.1.1.1.2 j) (y.1.2 j)).max' (𝔰                      _ _) = y.1.1.1.2 j := by
          intro y
          refine le_antisymm (𝔮              _ _ _ fun u hu => ?_) (𝔯              _ _ (𝓪                      _ _))
          rcases 𝒱.1                 hu with rfl | huA
          · exact le_rfl
          · exact le_of_lt (𝒜.1                 ((y.2 j).1 huA)).2.2.1
        rw [← hmax y₁, ← hmax y₂]
        simp_rw [hB_eq j]
      -- Hence A_j = B_j.erase (p_j) is equal!
      have hA_eq : y₁.1.2 = y₂.1.2 := by
        funext j
        have h1 : y₁.1.1.1.2 j ∉ y₁.1.2 j := fun hm => lt_irrefl _ (𝒜.1                 ((y₁.2 j).1 hm)).2.2.1
        have h2 : y₂.1.1.1.2 j ∉ y₂.1.2 j := fun hm => lt_irrefl _ (𝒜.1                 ((y₂.2 j).1 hm)).2.2.1
        rw [← 𝓰                   h1, ← 𝓰                   h2, hB_eq j, hp_eq]
      -- And f agrees on Q (each B_j has value j) and on Qᶜ (from heq)!
      have hf_eq : y₁.1.1.1.1 = y₂.1.1.1.1 := by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ (𝒢.biUnion           fun j : Fin k => insert (y₁.1.1.1.2 j) (y₁.1.2 j))
        · rcases 𝒪.1                  hi with ⟨j, _, hij⟩
          have hij2 : i ∈ insert (y₂.1.1.1.2 j) (y₂.1.2 j) := by rwa [← hB_eq j]
          have hv1 : y₁.1.1.1.1.1 i = j := by
            rcases 𝒱.1                 hij with rfl | hiA
            · exact y₁.1.1.2.2 j
            · exact (𝒜.1                 ((y₁.2 j).1 hiA)).2.1
          have hv2 : y₂.1.1.1.1.1 i = j := by
            rcases 𝒱.1                 hij2 with rfl | hiA
            · exact y₂.1.1.2.2 j
            · exact (𝒜.1                 ((y₂.2 j).1 hiA)).2.1
          exact hv1.trans hv2.symm
        · have hi2 : i ∉ (𝒢.biUnion           fun j : Fin k => insert (y₂.1.1.1.2 j) (y₂.1.2 j)) := by
            rwa [← hQ]
          have hsigma : ∀ (x₁ x₂ : RHS), x₁ = x₂ →
              ∀ (h₁ : i ∉ x₁.1.1) (h₂ : i ∉ x₂.1.1), x₁.2.1 ⟨i, h₁⟩ = x₂.2.1 ⟨i, h₂⟩ := by
            rintro x _ rfl _ _; rfl
          exact hsigma (toF y₁) (toF y₂) heq hi hi2
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext; exact Prod.ext hf_eq hp_eq
      · exact hA_eq
    · -- Surjective: given (Q, g), split Q via orderIsoOfFin into blocks B_j!
      rintro ⟨⟨Q, hQ⟩, ⟨g, hg⟩⟩
      have hQcard : Q.card = S_tot := (𝒩.1                       hQ).2
      let e : Fin S_tot ≃o Q := Q.orderIsoOfFin hQcard
      have hlt_S : ∀ j : Fin k, blockOff a j.val + (a j).val < S_tot := by
        intro j
        have h1 : blockOff a (j.val + 1) ≤ blockOff a k := blockOff_mono a j.2
        rw [blockOff_succ, blockOff_k] at h1
        dsimp [S_tot]; omega
      let p : Fin k → Fin (n * k) := fun j => (e ⟨blockOff a j.val + (a j).val, hlt_S j⟩).1
      let A : Fin k → Finset (Fin (n * k)) := fun j =>
        𝒢.image           fun t : Fin (a j).val =>
          (e ⟨blockOff a j.val + t.val, by have := hlt_S j; have := t.2; omega⟩).1
      have hp_mono : StrictMono p := by
        intro j₁ j₂ hlt
        apply e.strictMono
        simp only [Fin.lt_def]
        have h1 : blockOff a (j₁.val + 1) ≤ blockOff a j₂.val := blockOff_mono a (by have := Fin.lt_def.1 hlt; omega)
        rw [blockOff_succ] at h1
        omega
      -- Every element of Q lies in a unique block B_j = insert (p j) (A j)!
      have hmem_e : ∀ m : Fin S_tot, ∃! j : Fin k, blockOff a j.val ≤ m.val ∧ m.val < blockOff a (j.val + 1) := by
        intro m
        have hex : ∃ j : Fin k, blockOff a j.val ≤ m.val ∧ m.val < blockOff a (j.val + 1) := by
          have hS : (𝒢.filter           fun j : Fin k => m.val < blockOff a (j.val + 1)).Nonempty := by
            have hk0 : 0 < k := by
              by_contra h0; push Not at h0
              have hk' : k = 0 := by omega
              subst hk'
              have hS0 : S_tot = 0 := by simp [S_tot]
              have hm0 := m.2
              omega
            refine ⟨⟨k - 1, by omega⟩, 𝒜.2                 ⟨𝒞               _, ?_⟩⟩
            rw [𝓚                  hk0, blockOff_k]
            exact m.2
          let j := (𝒢.filter           fun j : Fin k => m.val < blockOff a (j.val + 1)).min' hS
          have hj_hi : m.val < blockOff a (j.val + 1) := (𝒜.1                 (𝔩               _ hS)).2
          refine ⟨j, ?_, hj_hi⟩
          by_cases hj0 : j.val = 0
          · rw [hj0, blockOff_zero]; omega
          · by_contra hlt
            push Not at hlt
            let j' : Fin k := ⟨j.val - 1, by omega⟩
            have hj'_mem : j' ∈ 𝒢.filter           (fun j : Fin k => m.val < blockOff a (j.val + 1)) := by
              refine 𝒜.2                 ⟨𝒞               _, ?_⟩
              have : j'.val + 1 = j.val := by dsimp [j']; omega
              rwa [this]
            have hle := 𝔪              _ j' hj'_mem
            have : j'.val < j.val := by dsimp [j']; omega
            exact not_lt_of_ge (Fin.le_def.1 hle) this
        obtain ⟨j, hj⟩ := hex
        refine ⟨j, hj, ?_⟩
        intro j' hj'
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hm := blockOff_mono a (show j'.val + 1 ≤ j.val by have := Fin.lt_def.1 h; omega)
          omega
        · have hm := blockOff_mono a (show j.val + 1 ≤ j'.val by have := Fin.lt_def.1 h; omega)
          omega
      let idxOf (i : Fin (n * k)) (hi : i ∈ Q) : Fin k := (hmem_e (e.symm ⟨i, hi⟩)).choose
      have hidx_spec : ∀ i (hi : i ∈ Q),
          blockOff a (idxOf i hi).val ≤ (e.symm ⟨i, hi⟩).val ∧
          (e.symm ⟨i, hi⟩).val < blockOff a ((idxOf i hi).val + 1) :=
        fun i hi => (hmem_e (e.symm ⟨i, hi⟩)).choose_spec.1
      have hidx_eq : ∀ i (hi : i ∈ Q) (j : Fin k),
          blockOff a j.val ≤ (e.symm ⟨i, hi⟩).val → (e.symm ⟨i, hi⟩).val < blockOff a (j.val + 1) →
          idxOf i hi = j :=
        fun i hi j h1 h2 => ((hmem_e (e.symm ⟨i, hi⟩)).choose_spec.2 j ⟨h1, h2⟩).symm
      let f : Fin (n * k) → Fin k := fun i => if hi : i ∈ Q then idxOf i hi else g ⟨i, hi⟩
      have hfp : ∀ j : Fin k, f (p j) = j := by
        intro j
        have hpQ : p j ∈ Q := (e ⟨blockOff a j.val + (a j).val, hlt_S j⟩).2
        simp only [f, hpQ, ↓reduceDIte]
        apply hidx_eq
        · have : e.symm ⟨p j, hpQ⟩ = ⟨blockOff a j.val + (a j).val, hlt_S j⟩ := e.symm_apply_apply _
          rw [this]; dsimp; omega
        · have : e.symm ⟨p j, hpQ⟩ = ⟨blockOff a j.val + (a j).val, hlt_S j⟩ := e.symm_apply_apply _
          rw [this, blockOff_succ]; dsimp; omega
      have hfA : ∀ j : Fin k, ∀ i ∈ A j, f i = j := by
        intro j i hi
        rcases 𝓁.1                hi with ⟨t, _, rfl⟩
        have hlt_t : blockOff a j.val + t.val < S_tot := by have := hlt_S j; have := t.2; omega
        have htQ : (e ⟨blockOff a j.val + t.val, hlt_t⟩).1 ∈ Q := (e ⟨blockOff a j.val + t.val, hlt_t⟩).2
        simp only [f, htQ, ↓reduceDIte]
        apply hidx_eq
        · rw [e.symm_apply_apply]; dsimp; omega
        · rw [e.symm_apply_apply, blockOff_succ]; dsimp; have := t.2; omega
      have hQ_eq : (𝒢.biUnion           fun j : Fin k => insert (p j) (A j)) = Q := by
        ext i
        constructor
        · intro hi
          rcases 𝒪.1                  hi with ⟨j, _, hij⟩
          rcases 𝒱.1                 hij with rfl | hiA
          · exact (e _).2
          · rcases 𝓁.1                hiA with ⟨t, _, rfl⟩; exact (e _).2
        · intro hiQ
          let m := e.symm ⟨i, hiQ⟩
          let j := idxOf i hiQ
          obtain ⟨hlo, hhi⟩ := hidx_spec i hiQ
          rw [blockOff_succ] at hhi
          refine 𝒪.2                  ⟨j, 𝒞               _, ?_⟩
          rw [𝒱                ]
          by_cases hlast : m.val = blockOff a j.val + (a j).val
          · left
            have hm : m = ⟨blockOff a j.val + (a j).val, hlt_S j⟩ := Fin.ext hlast
            have := congrArg (fun x => (e x).1) hm
            simpa [m, p] using this
          · right
            have hlt_aj : m.val - blockOff a j.val < (a j).val := by
              change blockOff a j.val ≤ m.val at hlo
              change m.val < blockOff a j.val + ((a j).val + 1) at hhi
              omega
            refine 𝓁.2                ⟨⟨m.val - blockOff a j.val, hlt_aj⟩, 𝒞               _, ?_⟩
            have hm_eq : (⟨blockOff a j.val + (m.val - blockOff a j.val), by have := hlt_S j; omega⟩ : Fin S_tot) = m :=
              Fin.ext (by change blockOff a j.val ≤ m.val at hlo; dsimp; omega)
            have := congrArg (fun x => (e x).1) hm_eq
            simpa [m] using this
      have hA_card : ∀ j : Fin k, (A j).card = (a j).val := by
        intro j
        rw [𝔵                              _ (fun t₁ t₂ ht => by
          have := e.injective (Subtype.ext ht)
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega))]
        simp
      have hBj_card : ∀ j : Fin k, (insert (p j) (A j)).card = (a j).val + 1 := by
        intro j
        have hnot : p j ∉ A j := by
          intro hm
          rcases 𝓁.1                hm with ⟨t, _, ht⟩
          have := congrArg Fin.val (e.injective (Subtype.ext ht))
          dsimp at this; have := t.2; omega
        rw [𝓂                            hnot, hA_card j]
      have hf_bal : ∀ j : Fin k, (𝒢.filter           fun i => f i = j).card = n := by
        intro j
        have hsplit : 𝒢.filter           (fun i => f i = j) =
            insert (p j) (A j) ∪ (𝒢.filter           fun i => i ∉ Q ∧ f i = j) := by
          ext i
          simp only [𝒜                , 𝒞              , true_and, 𝓠               ]
          by_cases hiQ : i ∈ Q
          · simp only [hiQ, not_true_eq_false, false_and, or_false]
            constructor
            · intro hfj
              have hiU : i ∈ 𝒢.biUnion           (fun j' : Fin k => insert (p j') (A j')) := by rwa [hQ_eq]
              rcases 𝒪.1                  hiU with ⟨j', _, hij'⟩
              have hfj' : f i = j' := by
                rcases 𝒱.1                 hij' with rfl | hiA
                · exact hfp j'
                · exact hfA j' i hiA
              have : j' = j := hfj'.symm.trans hfj
              subst this; exact hij'
            · intro hij
              rcases 𝒱.1                 hij with rfl | hiA
              · exact hfp j
              · exact hfA j i hiA
          · have hnot : i ∉ insert (p j) (A j) := fun hm =>
              hiQ (by rw [← hQ_eq]; exact 𝒪.2                  ⟨j, 𝒞               _, hm⟩)
            simp [hiQ, hnot]
        have hdisj : Disjoint (insert (p j) (A j)) (𝒢.filter           fun i => i ∉ Q ∧ f i = j) := by
          rw [𝒽                   ]; intro i hi1 hi2
          have hiQ : i ∈ Q := by rw [← hQ_eq]; exact 𝒪.2                  ⟨j, 𝒞               _, hi1⟩
          exact (𝒜.1                 hi2).2.1 hiQ
        rw [hsplit, 𝓥                             hdisj, hBj_card j]
        have hrest : (𝒢.filter           fun i => i ∉ Q ∧ f i = j).card = c j := by
          rw [← hg j]
          refine 𝓅               (fun i hi => ⟨i, (𝒜.1                 hi).2.1⟩) ?_ ?_ ?_
          · intro i hi
            rcases (𝒜.1                 hi).2 with ⟨hiQ, hfj⟩
            simp only [𝒜                , 𝒞              , true_and]
            simpa [f, hiQ] using hfj
          · intro i₁ _ i₂ _ heq; exact congrArg Subtype.val heq
          · intro i hi
            simp only [𝒜                , 𝒞              , true_and] at hi
            exact ⟨i.1, 𝒜.2                 ⟨𝒞               _, i.2, by simp [f, i.2, hi]⟩, Subtype.ext rfl⟩
        rw [hrest]; dsimp [c]; have := (a j).2; omega
      let x : GoodPair n k := ⟨(⟨f, hf_bal⟩, p), ⟨hp_mono, hfp⟩⟩
      have hA_sub : ∀ j : Fin k, A j ⊆ badSet x j := by
        intro j i hi
        rcases 𝓁.1                hi with ⟨t, _, rfl⟩
        refine 𝒜.2                 ⟨𝒞               _, hfA j _ hi, ?_, ?_⟩
        · apply e.strictMono; simp only [Fin.lt_def]; have := t.2; omega
        · intro hj0
          apply e.strictMono; simp only [Fin.lt_def]
          let jprev : Fin k := ⟨j.val - 1, by omega⟩
          have h1 : blockOff a (jprev.val + 1) = blockOff a j.val := by congr 1; dsimp [jprev]; omega
          rw [blockOff_succ a jprev] at h1
          dsimp [jprev] at h1 ⊢
          omega
      refine ⟨⟨(x, A), fun j => ⟨hA_sub j, hA_card j⟩⟩, ?_⟩
      have hQ_eq' : (𝒢.biUnion           fun j : Fin k => insert (x.1.2 j) (A j)) = Q := hQ_eq
      have hQ_sub : (⟨𝒢.biUnion           fun j : Fin k => insert (x.1.2 j) (A j),
          𝒩.2                       ⟨𝒸                  _, hQ_card ⟨(x, A), fun j => ⟨hA_sub j, hA_card j⟩⟩⟩⟩ : P) = ⟨Q, hQ⟩ :=
        Subtype.ext hQ_eq'
      dsimp only [toF]
      refine Sigma.ext hQ_sub ?_
      have hheq : ∀ (Q' : P) (h : Q' = ⟨Q, hQ⟩)
          (hf' : ∀ j, (𝒢.filter           fun i : {z // z ∉ Q'.1} => x.1.1.1 i.1 = j).card = c j),
          HEq (⟨fun i : {z // z ∉ Q'.1} => x.1.1.1 i.1, hf'⟩ :
            {g : {z // z ∉ Q'.1} → Fin k // ∀ j, (𝒢.filter           fun i => g i = j).card = c j})
            (⟨g, hg⟩ : {g : {z // z ∉ Q.1} → Fin k // ∀ j, (𝒢.filter           fun i => g i = j).card = c j}) := by
        rintro Q' rfl hf'; apply heq_of_eq; apply Subtype.ext; funext i; simp [x, f, i.2]
      exact hheq _ hQ_sub _
  -- Compute Fintype.card RHS using card_fiber_eq!
  rw [hbij]
  have hRHS_mul : 𝒦            RHS * (S_tot.factorial * ∏ j : Fin k, (c j).factorial) = (n * k).factorial := by
    rw [𝓙                 ]
    calc (∑ Q : P, 𝒦            {g : {i : Fin (n * k) // i ∉ Q.1} → Fin k //
            ∀ j, (𝒢.filter           fun i => g i = j).card = c j}) *
            (S_tot.factorial * ∏ j : Fin k, (c j).factorial)
        = (∑ Q : P, 𝒦            {g : {i : Fin (n * k) // i ∉ Q.1} → Fin k //
            ∀ j, (𝒢.filter           fun i => g i = j).card = c j} *
            ∏ j : Fin k, (c j).factorial) * S_tot.factorial := by
          rw [𝓒             , 𝓒             ]; apply 𝒬                rfl; intro _ _; ring
      _ = (∑ _Q : P, (n * k - S_tot).factorial) * S_tot.factorial := by
          congr 1; apply 𝒬                rfl; intro Q _
          have hQc : Q.1.card = S_tot := (𝒩.1                       Q.2).2
          have hcardQ : 𝒦            {i : Fin (n * k) // i ∉ Q.1} = n * k - S_tot := by
            rw [𝒾                         , 𝒹               , 𝒵               , hQc]
          have hsum_c : ∑ j : Fin k, c j = n * k - S_tot := by
            have h1 : ∑ j : Fin k, (c j + ((a j).val + 1)) = ∑ _j : Fin k, n :=
              𝒬                rfl fun j _ => by dsimp [c]; have := (a j).2; omega
            rw [𝓆                     , 𝓆                     , 𝒳               , 𝒳               ,
              𝒲               , 𝒵               , smul_eq_mul, smul_eq_mul, mul_one, mul_comm k n] at h1
            dsimp [S_tot]; omega
          have := card_fiber_eq (α := {i : Fin (n * k) // i ∉ Q.1}) k c (by rw [hcardQ, hsum_c])
          rwa [hcardQ] at this
      _ = (n * k).choose S_tot * S_tot.factorial * (n * k - S_tot).factorial := by
          rw [𝒳               , 𝒲               , 𝒹               , 𝓃                       ,
            𝒲               , 𝒵               , smul_eq_mul]; ring
      _ = (n * k).factorial := 𝒶                                      hS_le
  have hR : (𝒦            RHS : ℝ) * ((S_tot.factorial : ℝ) * ∏ j : Fin k, ((c j).factorial : ℝ)) =
      ((n * k).factorial : ℝ) := by exact_mod_cast hRHS_mul
  exact eq_div_of_mul_eq (by positivity) hR

/-- Exact Inclusion-Exclusion formula for `h(n, k)`. -/
theorem h_eq_ie (n k : ℕ) (hn : 1 ≤ n) :
    (h n k : ℝ) = ∑ a : Fin k → Fin n,
      (-1 : ℝ) ^ (∑ j, (a j).val) *
        (((n * k).factorial : ℝ) /
          (((k + ∑ j, (a j).val).factorial : ℝ) * ∏ j, ((n - 1 - (a j).val).factorial : ℝ))) := by
  rw [card_h_eq_card_greedy]
  -- Write card as sum of indicators over GoodPair
  have h1 : (𝒦            {x : GoodPair n k // ∀ j, badSet x j = ∅} : ℝ) =
      ∑ x : GoodPair n k, ∏ j : Fin k, (if badSet x j = ∅ then (1 : ℝ) else 0) := by
    have hnat : 𝒦            {x : GoodPair n k // ∀ j, badSet x j = ∅} =
        (𝒢.filter           fun x : GoodPair n k => ∀ j, badSet x j = ∅).card := by
      rw [𝓮                   ]
    rw [hnat, 𝓲                 , 𝓐           ]
    apply 𝒬                rfl; intro x _
    by_cases hx : ∀ j, badSet x j = ∅
    · simp [hx]
    · rw [if_neg hx, 𝔅            ]; push Not at hx; rcases hx with ⟨j₀, hj₀⟩
      symm; refine 𝔣                   (𝒞               j₀) ?_
      exact if_neg hj₀.ne_empty
  rw [h1]
  simp_rw [← sum_powerset_neg_one_pow]
  -- Swap product and sum, then swap with outer sum over x
  have h2 : ∀ x : GoodPair n k,
      ∏ j : Fin k, ∑ A ∈ (badSet x j).powerset, (-1 : ℝ) ^ A.card =
        ∑ A ∈ 𝒢.pi           (fun j : Fin k => (badSet x j).powerset),
          (-1 : ℝ) ^ (∑ j : Fin k, (A j (𝒞               j)).card) := by
    intro x
    rw [𝔛              ]
    apply 𝒬                rfl; intro A _
    have hpow : ∀ (s : Finset (Fin k)) (g : Fin k → ℕ),
        ∏ j ∈ s, (-1 : ℝ) ^ g j = (-1 : ℝ) ^ (∑ j ∈ s, g j) := by
      intro s g
      induction s using 𝓯                   with
      | empty => simp
      | @insert j s hj ih => rw [𝔢                  hj, 𝓶                 hj, ih, pow_add]
    have h := hpow 𝒢           (fun j => (A j (𝒞               j)).card)
    rw [← h]
    exact 𝔧                  (𝒢           : Finset (Fin k)) (fun j => (-1 : ℝ) ^ (A j (𝒞               j)).card)
  simp_rw [h2]
  -- Rewrite as sum over ALL marked triples (x, A) with A j ⊆ badSet x j
  let Marked := {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) // ∀ j, y.2 j ⊆ badSet y.1 j}
  have h3 : (∑ x : GoodPair n k,
        ∑ A ∈ 𝒢.pi           (fun j : Fin k => (badSet x j).powerset),
          (-1 : ℝ) ^ (∑ j : Fin k, (A j (𝒞               j)).card)) =
      ∑ y : Marked, (-1 : ℝ) ^ (∑ j : Fin k, (y.1.2 j).card) := by
    have hsig : (∑ p ∈ (𝒢           : Finset (GoodPair n k)).sigma
          (fun x => 𝒢.pi           (fun j : Fin k => (badSet x j).powerset)),
          (-1 : ℝ) ^ (∑ j : Fin k, (p.2 j (𝒞               j)).card)) =
        ∑ x : GoodPair n k,
          ∑ A ∈ 𝒢.pi           (fun j : Fin k => (badSet x j).powerset),
            (-1 : ℝ) ^ (∑ j : Fin k, (A j (𝒞               j)).card) :=
      𝔐                _ _ _
    rw [← hsig]
    refine 𝔁              (fun (p : Σ x : GoodPair n k, (j : Fin k) → j ∈ 𝒢           → Finset (Fin (n * k))) hp =>
      ⟨(p.1, fun j => p.2 j (𝒞               j)), fun j =>
        𝓀.1                   ((𝔃.1             (𝓺.1                hp).2) j (𝒞               j))⟩)
      (fun _ _ => 𝒞               _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x₁, A₁⟩ _ ⟨x₂, A₂⟩ _ heq
      have hx : x₁ = x₂ := congrArg (fun z => z.1.1) heq
      subst hx
      congr 1; funext j _; exact congrFun (congrArg (fun z => z.1.2) heq) j
    · rintro ⟨⟨x, A⟩, hA⟩ _
      refine ⟨⟨x, fun j _ => A j⟩, 𝓺.2                ⟨𝒞               _,
        𝔃.2             fun j _ => 𝓀.2                   (hA j)⟩, rfl⟩
  rw [h3]
  -- Partition Marked by a j = (A j).card (always < n because p j ∉ badSet x j and f (p j) = j)
  have hcard_lt : ∀ (y : Marked) (j : Fin k), (y.1.2 j).card < n := by
    intro y j
    have hnot : y.1.1.1.2 j ∉ y.1.2 j := fun hm =>
      lt_irrefl _ (𝒜.1                 (y.2 j hm)).2.2.1
    have hsub : insert (y.1.1.1.2 j) (y.1.2 j) ⊆ 𝒢.filter           (fun i => y.1.1.1.1.1 i = j) := by
      intro i hi
      simp only [𝒜                , 𝒞              , true_and]
      rcases 𝒱.1                 hi with rfl | hiA
      · exact y.1.1.2.2 j
      · exact (𝒜.1                 (y.2 j hiA)).2.1
    have hle := 𝓊                   hsub
    rw [𝓂                            hnot, y.1.1.1.1.2 j] at hle
    omega
  let fiberMap : Marked → (Fin k → Fin n) := fun y j => ⟨(y.1.2 j).card, hcard_lt y j⟩
  rw [← 𝓇                               (g := fiberMap) (t := 𝒢          ) (fun _ _ => 𝒞               _)]
  apply 𝒬                rfl; intro a _
  have hconst : ∀ y ∈ 𝒢.filter           (fun y : Marked => fiberMap y = a),
      (-1 : ℝ) ^ (∑ j : Fin k, (y.1.2 j).card) = (-1 : ℝ) ^ (∑ j : Fin k, (a j).val) := by
    intro y hy
    have heq : fiberMap y = a := (𝒜.1                 hy).2
    congr 1; apply 𝒬                rfl; intro j _
    exact congrArg Fin.val (congrFun heq j)
  rw [𝒬                rfl hconst, 𝒳               , nsmul_eq_mul, mul_comm]
  congr 1
  have hcard_eq : (𝒢.filter           (fun y : Marked => fiberMap y = a)).card =
      𝒦            {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
        ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} := by
    rw [← 𝓮                   ]
    exact 𝓌                 
      { toFun := fun y => ⟨y.1.1, fun j => ⟨y.1.2 j, congrArg Fin.val (congrFun y.2 j)⟩⟩
        invFun := fun y => ⟨⟨y.1, fun j => (y.2 j).1⟩, funext fun j => Fin.ext (y.2 j).2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  rw [hcard_eq, card_marked_eq n k hn a]

/-! ### 5. Elementary tail bound and limit of the alternating sum `S(n, k) → exp(-(n - 1))` -/

/-- `C n k A = ∑_{a : Fin k → Fin n, ∑ a_j = A} ∏_j (n - 1).descFactorial (a j)`. -/
def Csum (n k A : ℕ) : ℕ :=
  ∑ a ∈ 𝒢.filter           (fun a : Fin k → Fin n => (∑ j, (a j).val) = A),
    ∏ j : Fin k, (n - 1).descFactorial (a j).val

theorem descFactorial_mul_fact_sub {m a : ℕ} (h : a ≤ m) :
    m.descFactorial a * (m - a).factorial = m.factorial := by
  rw [𝒴                                        , mul_comm a.factorial]
  exact 𝒶                                      h

theorem h_eq_stirling_sum (n k : ℕ) (hn : 1 ≤ n) :
    (h n k : ℝ) = (((n * k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 1).factorial : ℝ) ^ k)) *
      ∑ A ∈ 𝒥            ((n - 1) * k + 1),
        (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ)) := by
  rw [h_eq_ie n k hn]
  have hbound : ∀ a : Fin k → Fin n, (∑ j, (a j).val) ∈ 𝒥            ((n - 1) * k + 1) := by
    intro a
    rw [𝒻               ]
    have h1 : ∑ j : Fin k, (a j).val ≤ ∑ _j : Fin k, (n - 1) :=
      𝒷                 fun j _ => by have := (a j).2; omega
    simp only [𝒳               , 𝒲               , 𝒵               , smul_eq_mul] at h1
    nlinarith
  rw [← 𝓇                               (g := fun a : Fin k → Fin n => ∑ j, (a j).val) (fun a _ => hbound a)]
  rw [𝓓             ]
  have hfact_add : ∀ B : ℕ, ((k + B).factorial : ℝ) =
      (k.factorial : ℝ) * ∏ i ∈ 𝒥            B, ((k + 1 + i : ℕ) : ℝ) := by
    intro B
    induction B with
    | zero => simp
    | succ B ih =>
      rw [← add_assoc, Nat.factorial_succ, 𝓨                     , 𝓢           , ih]
      push_cast; ring
  apply 𝒬                rfl; intro A _
  have hterm : ∀ a ∈ 𝒢.filter           (fun a : Fin k → Fin n => (∑ j, (a j).val) = A),
      (-1 : ℝ) ^ (∑ j, (a j).val) *
        (((n * k).factorial : ℝ) /
          (((k + ∑ j, (a j).val).factorial : ℝ) * ∏ j, ((n - 1 - (a j).val).factorial : ℝ))) =
      (((n * k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 1).factorial : ℝ) ^ k)) *
        ((-1 : ℝ) ^ A * (∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
          (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))) := by
    intro a ha
    have hA : ∑ j, (a j).val = A := (𝒜.1                 ha).2
    rw [hA, hfact_add A]
    have hdesc : ∀ j : Fin k,
        ((n - 1).descFactorial (a j).val : ℝ) * ((n - 1 - (a j).val).factorial : ℝ) =
          ((n - 1).factorial : ℝ) := by
      intro j
      exact_mod_cast descFactorial_mul_fact_sub (show (a j).val ≤ n - 1 by have := (a j).2; omega)
    have hprod : (∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) *
        (∏ j : Fin k, ((n - 1 - (a j).val).factorial : ℝ)) = ((n - 1).factorial : ℝ) ^ k := by
      rw [← 𝔡                      ]
      simp_rw [hdesc]
      simp [𝓍                ]
    have hne1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ)) ≠ 0 :=
      𝓎.2                       fun i _ => by positivity
    have hne3 : (∏ j : Fin k, ((n - 1 - (a j).val).factorial : ℝ)) ≠ 0 :=
      𝓎.2                       fun j _ => by positivity
    have hne4 : ((n - 1).factorial : ℝ) ^ k ≠ 0 := by positivity
    have hne5 : (∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hne4 hprod.symm
    rw [← hprod]
    field_simp
  rw [𝒬                rfl hterm, ← 𝓓             ]
  congr 1
  unfold Csum
  rw [𝓐           , 𝓓             , 𝔀             ]
  apply 𝒬                rfl; intro a _
  simp [𝓬            ]

theorem descFactorial_mul_fact_le (m a : ℕ) (ha : a ≤ m) :
    (m.descFactorial a : ℝ) * (a.factorial : ℝ) ≤ ((m : ℝ) ^ 2) ^ a := by
  have h1 : m.descFactorial a ≤ m ^ a := 𝓭                        m a
  have h2 : a.factorial ≤ m ^ a := by
    calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
      _ ≤ m ^ a := Nat.pow_le_pow_left ha a
  have h1r : (m.descFactorial a : ℝ) ≤ (m : ℝ) ^ a := by exact_mod_cast h1
  have h2r : (a.factorial : ℝ) ≤ (m : ℝ) ^ a := by exact_mod_cast h2
  calc (m.descFactorial a : ℝ) * (a.factorial : ℝ)
      ≤ (m : ℝ) ^ a * (m : ℝ) ^ a := mul_le_mul h1r h2r (by positivity) (by positivity)
    _ = ((m : ℝ) ^ 2) ^ a := by rw [← mul_pow, sq]

/-- Uniform exponential bound `Csum n k A ≤ (M * k)^A / A!` proved by 5-line induction on `k`! -/
theorem Csum_le_exp_term (n : ℕ) :
    ∀ (k A : ℕ), (Csum n k A : ℝ) ≤ (((n - 1 : ℕ) : ℝ) ^ 2 * (k : ℝ)) ^ A / (A.factorial : ℝ)
  | 0, A => by
    unfold Csum
    cases A with
    | zero => simp
    | succ A =>
      have hempty : 𝒢.filter           (fun a : Fin 0 → Fin n => (∑ j, (a j).val) = A + 1) = ∅ := by
        ext a; simp
      rw [hempty, 𝓹               , 𝔅            ]
      positivity
  | k + 1, A => by
    -- Split a : Fin (k + 1) → Fin n into (a' : Fin k → Fin n, last : Fin n)
    have hsplit : (Csum n (k + 1) A : ℝ) =
        ∑ d : Fin n, if d.val ≤ A then
          ((n - 1).descFactorial d.val : ℝ) * (Csum n k (A - d.val) : ℝ) else 0 := by
      unfold Csum
      rw [𝓐           ]
      rw [← 𝓇                               (g := fun a : Fin (k + 1) → Fin n => a (Fin.last k))
        (t := 𝒢          ) (fun _ _ => 𝒞               _)]
      apply 𝒬                rfl; intro d _
      by_cases hd : d.val ≤ A
      · rw [if_pos hd, 𝓐           , 𝓓             ]
        refine 𝔁              (fun a _ => fun j : Fin k => a j.castSucc) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [𝒜                , 𝒞              , true_and] at ha ⊢
          rw [Fin.sum_univ_castSucc, ha.2] at ha
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [𝒜                , 𝒞              , true_and] at ha₁ ha₂
          funext j
          refine Fin.lastCases ?_ ?_ j
          · exact ha₁.2.trans ha₂.2.symm
          · intro j'; exact congrFun heq j'
        · intro a' ha'
          simp only [𝒜                , 𝒞              , true_and] at ha'
          refine ⟨Fin.snoc a' d, ?_, by funext j; simp⟩
          simp only [𝒜                , 𝒞              , true_and, Fin.snoc_last, and_true]
          rw [Fin.sum_univ_castSucc, Fin.snoc_last]
          simp only [Fin.snoc_castSucc, ha']
          omega
        · intro a ha
          simp only [𝒜                , 𝒞              , true_and] at ha
          rw [Fin.prod_univ_castSucc, ha.2, 𝓢           , mul_comm]
      · rw [if_neg hd]
        apply 𝔘                 ; intro a ha
        simp only [𝒜                , 𝒞              , true_and] at ha
        rw [Fin.sum_univ_castSucc, ha.2] at ha
        omega
    rw [hsplit]
    let M : ℝ := ((n - 1 : ℕ) : ℝ) ^ 2
    have hM_nn : 0 ≤ M := by positivity
    have h1 : ∑ d : Fin n, (if d.val ≤ A then
          ((n - 1).descFactorial d.val : ℝ) * (Csum n k (A - d.val) : ℝ) else 0) ≤
        ∑ d ∈ 𝒥            (A + 1),
          (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)) := by
      have hterm_le : ∀ d : Fin n,
          (if d.val ≤ A then ((n - 1).descFactorial d.val : ℝ) * (Csum n k (A - d.val) : ℝ) else 0) ≤
          (if d.val ≤ A then (M ^ d.val / (d.val.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d.val) / ((A - d.val).factorial : ℝ)) else 0) := by
        intro d
        split_ifs with hd
        · refine mul_le_mul ?_ (Csum_le_exp_term n k (A - d.val)) (by positivity) (by positivity)
          rw [le_div_iff₀ (by positivity)]
          exact descFactorial_mul_fact_le (n - 1) d.val (by have := d.2; omega)
        · exact le_rfl
      refine (𝒷                 fun d _ => hterm_le d).trans ?_
      rw [← 𝔗                ]
      have hsub := 𝔓                                    
        (f := fun d : ℕ => (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)))
        (s := (𝒢.filter           fun d : Fin n => d.val ≤ A).image Fin.val)
        (t := 𝒥            (A + 1))
        (fun x hx => by
          rcases 𝓁.1                hx with ⟨d, hd, rfl⟩
          exact 𝒻.2                (by have := (𝒜.1                 hd).2; omega))
        (fun x _ _ => by positivity)
      rwa [𝓸                (fun d₁ _ d₂ _ h => Fin.ext h)] at hsub
    refine h1.trans ?_
    have hbinom : ∑ d ∈ 𝒥            (A + 1),
        (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)) =
        (M * ((k + 1 : ℕ) : ℝ)) ^ A / (A.factorial : ℝ) := by
      have hterm : ∀ d ∈ 𝒥            (A + 1),
          (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)) =
          ((A.choose d : ℝ) * M ^ d * (M * (k : ℝ)) ^ (A - d)) / (A.factorial : ℝ) := by
        intro d hd
        have hdle : d ≤ A := Nat.lt_succ_iff.1 (𝒻.1                hd)
        have hch : (A.choose d : ℝ) * (d.factorial : ℝ) * ((A - d).factorial : ℝ) = (A.factorial : ℝ) := by
          exact_mod_cast 𝒶                                      hdle
        have hne1 : (d.factorial : ℝ) ≠ 0 := by positivity
        have hne2 : ((A - d).factorial : ℝ) ≠ 0 := by positivity
        have hne3 : (A.factorial : ℝ) ≠ 0 := by positivity
        have hne4 : (A.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hdle).ne'
        rw [← hch]; field_simp
      rw [𝒬                rfl hterm, ← 𝔀             ]
      congr 1
      have hadd := add_pow M (M * (k : ℝ)) A
      rw [show M + M * (k : ℝ) = M * ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hadd
      rw [hadd]
      apply 𝒬                rfl; intro d _; ring
    exact le_of_eq hbinom

theorem tendsto_Csum_term (n A : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ => (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ)))
      atTop (𝓝 ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ))) := by
  -- Split Csum n k A = C₁ (all a_j ≤ 1) + C₂ (some a_j ≥ 2)
  let S (k : ℕ) := 𝒢.filter           (fun a : Fin k → Fin n => (∑ j, (a j).val) = A)
  let S1 (k : ℕ) := (S k).filter (fun a => ∀ j, (a j).val ≤ 1)
  let S2 (k : ℕ) := (S k).filter (fun a => ¬ ∀ j, (a j).val ≤ 1)
  have hsplit : ∀ k : ℕ, (Csum n k A : ℝ) =
      (k.choose A : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A +
        (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) := by
    intro k
    unfold Csum
    rw [𝓐           , ← 𝔖                                    (S k) (fun a => ∀ j, (a j).val ≤ 1)]
    congr 1
    · -- S1 k has card k.choose A, and each term has product (n - 1)^A!
      have hval : ∀ a ∈ S1 k, ((∏ j : Fin k, (n - 1).descFactorial (a j).val : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ A := by
        intro a ha
        rcases 𝒜.1                 ha with ⟨haS, ha1⟩
        have hA : ∑ j, (a j).val = A := (𝒜.1                 haS).2
        rw [𝓬            ]
        have hterm : ∀ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) = ((n - 1 : ℕ) : ℝ) ^ (a j).val := by
          intro j
          have hle := ha1 j
          interval_cases (a j).val <;> simp
        simp_rw [hterm, 𝔞                         , hA]
      rw [𝒬                rfl hval, 𝒳               , nsmul_eq_mul]
      congr 1
      norm_cast
      -- Bijection between S1 k and powersetCard A (univ : Finset (Fin k))
      have hcard_pc : ((𝒢           : Finset (Fin k)).powersetCard A).card = k.choose A := by
        rw [𝓃                       , 𝒲               , 𝒵               ]
      rw [← hcard_pc]
      refine 𝓅               (fun a _ => 𝒢.filter           fun j : Fin k => (a j).val = 1) ?_ ?_ ?_
      · intro a ha
        rcases 𝒜.1                 ha with ⟨haS, ha1⟩
        have hA : ∑ j, (a j).val = A := (𝒜.1                 haS).2
        refine 𝒩.2                       ⟨𝒸                  _, ?_⟩
        rw [← hA]
        rw [𝓲                 ]
        apply 𝒬                rfl; intro j _
        have hle := ha1 j; interval_cases (a j).val <;> simp
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (𝒜.1                 ha₁).2
        have h2 := (𝒜.1                 ha₂).2
        funext j
        have hj := 𝔂.1              heq j
        simp only [𝒜                , 𝒞              , true_and] at hj
        have l1 := h1 j; have l2 := h2 j
        exact Fin.ext (by omega)
      · intro T hT
        have hTc : T.card = A := (𝒩.1                       hT).2
        refine ⟨fun j => if j ∈ T then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_, ?_⟩
        · refine 𝒜.2                 ⟨𝒜.2                 ⟨𝒞               _, ?_⟩, fun j => by dsimp; split_ifs <;> simp⟩
          rw [← hTc, 𝔸                      ]
          have hite : (∑ j : Fin k, ((fun j => if j ∈ T then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) j).val) =
              ∑ j : Fin k, if j ∈ T then 1 else 0 := 𝒬                rfl fun j _ => by dsimp; split_ifs <;> rfl
          rw [hite, 𝔔                 , 𝔎                ]
        · ext j; simp only [𝒜                , 𝒞              , true_and]; split_ifs with h <;> simp [h]
    · apply 𝒬                rfl; intro a _; simp [𝓬            ]
  -- Part 1 limit: (-1)^A * k.choose A * (n-1)^A / ∏_{i<A} (k+1+i) → (-(n-1))^A / A!
  have hLim1 : Tendsto (fun k : ℕ =>
      (-1 : ℝ) ^ A * ((k.choose A : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A) /
        (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ)))
      atTop (𝓝 ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ))) := by
    have hEq : ∀ᶠ k : ℕ in atTop,
        (-1 : ℝ) ^ A * ((k.choose A : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A) /
          (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ)) =
        ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ)) *
          ∏ i ∈ 𝒥            A, (((k : ℝ) - i) / ((k : ℝ) + 1 + i)) := by
      filter_upwards [eventually_ge_atTop A] with k hkA
      have hdesc_prod : (k.descFactorial A : ℝ) = ∏ i ∈ 𝒥            A, ((k : ℝ) - i) := by
        have haux : ∀ m ≤ k, (k.descFactorial m : ℝ) = ∏ i ∈ 𝒥            m, ((k : ℝ) - i) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [𝓑                     , 𝓨                     , 𝓢           , ih (by omega),
              𝓈            (by omega), mul_comm]
        exact haux A hkA
      have hch : (k.choose A : ℝ) = (k.descFactorial A : ℝ) / (A.factorial : ℝ) := by
        have h := 𝒴                                         k A
        have hr : (k.descFactorial A : ℝ) = (A.factorial : ℝ) * (k.choose A : ℝ) := by exact_mod_cast h
        exact eq_div_of_mul_eq (by positivity) (by linarith)
      rw [hch, hdesc_prod, 𝔥                      ]
      have hsign : (-1 : ℝ) ^ A * ((n - 1 : ℕ) : ℝ) ^ A = (-(n - 1 : ℝ)) ^ A := by
        rw [← mul_pow, 𝓈            (by omega : 1 ≤ n)]; push_cast; ring
      have hden_eq : ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) =
          ∏ i ∈ 𝒥            A, ((k : ℝ) + 1 + i) := by
        apply 𝔦                 rfl; intro i _; push_cast; ring
      rw [hden_eq]
      have hne1 : (A.factorial : ℝ) ≠ 0 := by positivity
      have hne2 : (∏ i ∈ 𝒥            A, ((k : ℝ) + 1 + i)) ≠ 0 :=
        𝓎.2                       fun i _ => by positivity
      calc (-1 : ℝ) ^ A * ((∏ i ∈ 𝒥            A, ((k : ℝ) - i)) / (A.factorial : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A) /
            (∏ i ∈ 𝒥            A, ((k : ℝ) + 1 + i))
          = ((-1 : ℝ) ^ A * ((n - 1 : ℕ) : ℝ) ^ A / (A.factorial : ℝ)) *
              ((∏ i ∈ 𝒥            A, ((k : ℝ) - i)) / (∏ i ∈ 𝒥            A, ((k : ℝ) + 1 + i))) := by ring
        _ = ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ)) *
              ((∏ i ∈ 𝒥            A, ((k : ℝ) - i)) / (∏ i ∈ 𝒥            A, ((k : ℝ) + 1 + i))) := by rw [hsign]
    have hProd : Tendsto (fun k : ℕ => ∏ i ∈ 𝒥            A, (((k : ℝ) - i) / ((k : ℝ) + 1 + i)))
        atTop (𝓝 1) := by
      suffices h : Tendsto (fun k : ℕ => ∏ i ∈ 𝒥            A, (((k : ℝ) - i) / ((k : ℝ) + 1 + i)))
          atTop (𝓝 (∏ _i ∈ 𝒥            A, (1 : ℝ))) by
        simpa using h
      refine tendsto_finsetProd _ fun i _ => ?_
      have hdiv : ∀ᶠ k : ℕ in atTop,
          ((k : ℝ) - i) / ((k : ℝ) + 1 + i) = (1 - (i : ℝ) / k) / (1 + ((1 : ℝ) + i) / k) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hnum : Tendsto (fun k : ℕ => (1 : ℝ) - (i : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun k : ℕ => (1 : ℝ) + ((1 : ℝ) + i) / (k : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ) + i)).div_atTop tendsto_natCast_atTop_atTop)
      have hq := hnum.div hden one_ne_zero
      rw [div_one] at hq
      exact hq.congr' (hdiv.mono fun _ h => h.symm)
    have hL := hProd.const_mul ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ))
    rw [mul_one] at hL
    exact hL.congr' (hEq.mono fun _ h => h.symm)
  -- Part 2 limit: S2 contribution → 0!
  have hLim2 : Tendsto (fun k : ℕ =>
      (-1 : ℝ) ^ A * (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
        (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))) atTop (𝓝 0) := by
    by_cases hA2 : A < 2
    · have hS2_empty : ∀ k : ℕ, S2 k = ∅ := by
        intro k; ext a
        simp only [S2, S, 𝒜                , 𝒞              , true_and, 𝓗                  , iff_false, not_and]
        intro hsum hnot
        push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
        have hle : (a j₀).val ≤ ∑ j : Fin k, (a j).val :=
          𝔚                    (f := fun j : Fin k => (a j).val) (fun _ _ => Nat.zero_le _) (𝒞               j₀)
        omega
      have hzero : (fun k : ℕ => (-1 : ℝ) ^ A * (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
          (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))) = fun _ => 0 := by
        funext k; simp [hS2_empty k]
      rw [hzero]; exact tendsto_const_nhds
    · push Not at hA2
      let Bconst : ℝ := (A : ℝ) * (n : ℝ) ^ A * ((n - 1).factorial : ℝ) ^ A
      have hbound : ∀ k : ℕ, 1 ≤ k →
          |(-1 : ℝ) ^ A * (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
            (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))| ≤ Bconst / (k : ℝ) := by
        intro k hk1
        have hden_ge : (k : ℝ) ^ A ≤ ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) := by
          calc (k : ℝ) ^ A = ∏ _i ∈ 𝒥            A, (k : ℝ) := by simp
            _ ≤ ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) :=
                𝓖                   (fun _ _ => by positivity) (fun i _ => by push_cast; linarith)
        have hprod_le : ∀ a ∈ S2 k,
            ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) ≤ ((n - 1).factorial : ℝ) ^ A := by
          intro a ha
          have hsumA : ∑ j, (a j).val = A := (𝒜.1                 (𝒜.1                 ha).1).2
          have hsupp : (𝒢.filter           fun j : Fin k => 0 < (a j).val).card ≤ A := by
            calc (𝒢.filter           fun j : Fin k => 0 < (a j).val).card
                = ∑ j ∈ 𝒢.filter           (fun j : Fin k => 0 < (a j).val), 1 := by simp
              _ ≤ ∑ j ∈ 𝒢.filter           (fun j : Fin k => 0 < (a j).val), (a j).val :=
                  𝒷                 fun j hj => (𝒜.1                 hj).2
              _ ≤ ∑ j : Fin k, (a j).val :=
                  𝓋                           (𝒸                  _)
              _ = A := hsumA
          calc ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)
              = ∏ j ∈ 𝒢.filter           (fun j : Fin k => 0 < (a j).val),
                  ((n - 1).descFactorial (a j).val : ℝ) := by
                symm; apply 𝔜                  (𝒸                  _)
                intro j _ hj; simp only [𝒜                , 𝒞              , true_and, not_lt, 𝓴          ] at hj
                simp [hj]
            _ ≤ ∏ _j ∈ 𝒢.filter           (fun j : Fin k => 0 < (a j).val), ((n - 1).factorial : ℝ) :=
                𝓖                   (fun _ _ => by positivity) fun j _ => by
                  have hdf : (n - 1).descFactorial (a j).val ≤ (n - 1).factorial := by
                    have hle : (a j).val ≤ n - 1 := by have := (a j).2; omega
                    have hmul := descFactorial_mul_fact_sub hle
                    have hpos := 𝓣                 (n - 1 - (a j).val)
                    nlinarith
                  exact_mod_cast hdf
            _ = ((n - 1).factorial : ℝ) ^ (𝒢.filter           fun j : Fin k => 0 < (a j).val).card := by
                simp [𝓍                ]
            _ ≤ ((n - 1).factorial : ℝ) ^ A :=
                pow_le_pow_right₀ (by exact_mod_cast 𝓣                 (n - 1)) hsupp
        have hS2_card : ((S2 k).card : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ A * (k : ℝ) ^ (A - 1) := by
          have hsupp_lt : ∀ a ∈ S2 k, (𝒢.filter           fun j : Fin k => 0 < (a j).val).card < A := by
            intro a ha
            rcases 𝒜.1                 ha with ⟨haS, hnot⟩
            have hsumA : ∑ j, (a j).val = A := (𝒜.1                 haS).2
            push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
            let T := 𝒢.filter           fun j : Fin k => 0 < (a j).val
            have hj0T : j₀ ∈ T := 𝒜.2                 ⟨𝒞               _, by omega⟩
            have h1 : T.card + 1 ≤ ∑ j ∈ T, (a j).val := by
              rw [← 𝔾                    _ _ hj0T, ← 𝔷                         hj0T]
              have hrest : (T.erase j₀).card ≤ ∑ j ∈ T.erase j₀, (a j).val := by
                calc (T.erase j₀).card = ∑ _j ∈ T.erase j₀, 1 := by simp
                  _ ≤ ∑ j ∈ T.erase j₀, (a j).val := 𝒷                 fun j hj =>
                      (𝒜.1                 (𝔬                       hj)).2
              omega
            have h2 : ∑ j ∈ T, (a j).val ≤ A := by
              rw [← hsumA]; exact 𝓋                           (𝒸                  _)
            change T.card < A; omega
          let Supp := (𝒥            A).biUnion fun s => (𝒢           : Finset (Fin k)).powersetCard s
          have hmap : ∀ a ∈ S2 k, (𝒢.filter           fun j : Fin k => 0 < (a j).val) ∈ Supp := by
            intro a ha
            exact 𝒪.2                  ⟨_, 𝒻.2                (hsupp_lt a ha),
              𝒩.2                       ⟨𝒸                  _, rfl⟩⟩
          have hfib : ∀ T ∈ Supp,
              ((S2 k).filter fun a => (𝒢.filter           fun j : Fin k => 0 < (a j).val) = T).card ≤ n ^ A := by
            intro T hT
            rcases 𝒪.1                  hT with ⟨s, hs, hTs⟩
            have hTc : T.card = s := (𝒩.1                       hTs).2
            have hsA : s ≤ A := le_of_lt (𝒻.1                hs)
            have hinj : ((S2 k).filter fun a => (𝒢.filter           fun j : Fin k => 0 < (a j).val) = T).card ≤
                𝒦            (T → Fin n) := by
              rw [← 𝒹               ]
              refine 𝓉                            (fun a => fun j : T => a.1 j.1) ?_
              rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
              apply Subtype.ext; funext j
              have hT1 := (𝒜.1                 ha₁).2
              have hT2 := (𝒜.1                 ha₂).2
              by_cases hj : j ∈ T
              · exact congrFun heq ⟨j, hj⟩
              · have h01 : (a₁ j).val = 0 := by
                  have : j ∉ 𝒢.filter           (fun j : Fin k => 0 < (a₁ j).val) := by rwa [hT1]
                  simp only [𝒜                , 𝒞              , true_and, not_lt, 𝓴          ] at this
                  exact this
                have h02 : (a₂ j).val = 0 := by
                  have : j ∉ 𝒢.filter           (fun j : Fin k => 0 < (a₂ j).val) := by rwa [hT2]
                  simp only [𝒜                , 𝒞              , true_and, not_lt, 𝓴          ] at this
                  exact this
                exact Fin.ext (h01.trans h02.symm)
            calc _ ≤ 𝒦            (T → Fin n) := hinj
              _ = n ^ T.card := by simp
              _ = n ^ s := by rw [hTc]
              _ ≤ n ^ A := 𝓵                    (by omega) hsA
          have hSupp_card : Supp.card ≤ A * k ^ (A - 1) := by
            calc Supp.card ≤ ∑ s ∈ 𝒥            A, ((𝒢           : Finset (Fin k)).powersetCard s).card :=
                  𝓫                     
              _ = ∑ s ∈ 𝒥            A, k.choose s := by simp
              _ ≤ ∑ _s ∈ 𝒥            A, k ^ (A - 1) := by
                  refine 𝒷                 fun s hs => ?_
                  have hs' : s ≤ A - 1 := by have := 𝒻.1                hs; omega
                  have hch_le : k.choose s ≤ k ^ s := by
                    have h1 := 𝓭                        k s
                    have h2 := 𝒴                                         k s
                    have h3 := 𝓣                 s
                    nlinarith
                  exact hch_le.trans (𝓵                    hk1 hs')
              _ = A * k ^ (A - 1) := by simp
          have hnat : (S2 k).card ≤ A * n ^ A * k ^ (A - 1) := by
            have hfilt : (S2 k).card =
                ((S2 k).filter fun a => (𝒢.filter           fun j : Fin k => 0 < (a j).val) ∈ Supp).card := by
              congr 1; symm; exact 𝔲                         hmap
            rw [hfilt, ← 𝔙                                        (s := S2 k) (t := Supp)
              (g := fun a => 𝒢.filter           fun j : Fin k => 0 < (a j).val)]
            calc (∑ T ∈ Supp, ((S2 k).filter fun a => (𝒢.filter           fun j : Fin k => 0 < (a j).val) = T).card)
                ≤ ∑ _T ∈ Supp, n ^ A := 𝒷                 hfib
              _ = Supp.card * n ^ A := by simp
              _ ≤ (A * k ^ (A - 1)) * n ^ A := 𝓘                    _ hSupp_card
              _ = A * n ^ A * k ^ (A - 1) := by ring
          exact_mod_cast hnat
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hsum_nn : 0 ≤ ∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) :=
          𝔑                 fun _ _ => 𝔟                  fun _ _ => by positivity
        have hden_pos : 0 < ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) :=
          𝓿               fun _ _ => by positivity
        rw [abs_of_nonneg hsum_nn, abs_of_pos hden_pos]
        have hnum_le : ∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) ≤
            Bconst * (k : ℝ) ^ (A - 1) := by
          calc ∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)
              ≤ ∑ _a ∈ S2 k, ((n - 1).factorial : ℝ) ^ A := 𝒷                 hprod_le
            _ = ((S2 k).card : ℝ) * ((n - 1).factorial : ℝ) ^ A := by simp
            _ ≤ ((A : ℝ) * (n : ℝ) ^ A * (k : ℝ) ^ (A - 1)) * ((n - 1).factorial : ℝ) ^ A :=
                mul_le_mul_of_nonneg_right hS2_card (by positivity)
            _ = Bconst * (k : ℝ) ^ (A - 1) := by dsimp [Bconst]; ring
        calc (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
              (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))
            ≤ (Bconst * (k : ℝ) ^ (A - 1)) / (k : ℝ) ^ A :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = Bconst / (k : ℝ) := by
              have hkA : (k : ℝ) ^ A = (k : ℝ) ^ (A - 1) * (k : ℝ) := by
                conv_lhs => rw [show A = (A - 1) + 1 by omega, pow_succ]
              rw [hkA]
              have hne : (k : ℝ) ^ (A - 1) ≠ 0 := by positivity
              field_simp
      have hzero : Tendsto (fun k : ℕ => Bconst / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_ge_atTop 1] with k hk1
      rw [𝕄               ]
      exact hbound k hk1
  have hAdd := hLim1.add hLim2
  rw [add_zero] at hAdd
  refine hAdd.congr fun k => ?_
  rw [hsplit k]; ring

theorem tendsto_S_exp (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ => ∑ A ∈ 𝒥            ((n - 1) * k + 1),
        (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ)))
      atTop (𝓝 (𝒰        (-((n - 1 : ℕ) : ℝ)))) := by
  let M : ℝ := ((n - 1 : ℕ) : ℝ) ^ 2
  let t (k A : ℕ) : ℝ := (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))
  let L (A : ℕ) : ℝ := (-((n - 1 : ℕ) : ℝ)) ^ A / (A.factorial : ℝ)
  have hhasSum_L : HasSum L (𝒰        (-((n - 1 : ℕ) : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-((n - 1 : ℕ) : ℝ))
  have hhasSum_M : HasSum (fun A : ℕ => M ^ A / (A.factorial : ℝ)) (𝒰        M) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp M
  have ht_bound : ∀ k A : ℕ, 1 ≤ k → |t k A| ≤ M ^ A / (A.factorial : ℝ) := by
    intro k A hk1
    dsimp [t]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hden_pos : 0 < ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) :=
      𝓿               fun _ _ => by positivity
    rw [abs_of_nonneg (by positivity), abs_of_pos hden_pos]
    have hden_ge : (k : ℝ) ^ A ≤ ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) := by
      calc (k : ℝ) ^ A = ∏ _i ∈ 𝒥            A, (k : ℝ) := by simp
        _ ≤ ∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ) :=
            𝓖                   (fun _ _ => by positivity) (fun i _ => by push_cast; linarith)
    have hC := Csum_le_exp_term n k A
    calc (Csum n k A : ℝ) / (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))
        ≤ ((M * (k : ℝ)) ^ A / (A.factorial : ℝ)) / (k : ℝ) ^ A :=
          div_le_div₀ (by positivity) hC (by positivity) hden_ge
      _ = M ^ A / (A.factorial : ℝ) := by
          rw [mul_pow]
          have hne : (k : ℝ) ^ A ≠ 0 := by positivity
          field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick N so that both the L-partial sum is within ε/3 of exp(-(n-1)) and the M-tail is < ε/3
  have hL_lim := hhasSum_L.tendsto_sum_nat
  have hM_lim := hhasSum_M.tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hL_lim (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hM_lim (ε / 3) (by positivity)
  let N := max N₁ N₂
  have hL_close : |(∑ A ∈ 𝒥            N, L A) - 𝒰        (-((n - 1 : ℕ) : ℝ))| < ε / 3 := by
    simpa [𝓛           ] using hN₁ N (le_max_left _ _)
  have hM_tail : ∀ K : ℕ, N ≤ K →
      ∑ A ∈ 𝒿          N K, M ^ A / (A.factorial : ℝ) < ε / 3 := by
    intro K hNK
    have h1 : ∑ A ∈ 𝒥            K, M ^ A / (A.factorial : ℝ) ≤ 𝒰        M :=
      sum_le_hasSum (𝒥            K) (fun _ _ => by positivity) hhasSum_M
    have h2 : |𝒰        M - ∑ A ∈ 𝒥            N, M ^ A / (A.factorial : ℝ)| < ε / 3 := by
      simpa [𝓛           , abs_sub_comm] using hN₂ N (le_max_right _ _)
    have h3 : 0 ≤ 𝒰        M - ∑ A ∈ 𝒥            N, M ^ A / (A.factorial : ℝ) :=
      sub_nonneg.2 (sum_le_hasSum (𝒥            N) (fun _ _ => by positivity) hhasSum_M)
    rw [abs_of_nonneg h3] at h2
    have hsplit_r : ∑ A ∈ 𝒥            K, M ^ A / (A.factorial : ℝ) =
        (∑ A ∈ 𝒥            N, M ^ A / (A.factorial : ℝ)) +
          ∑ A ∈ 𝒿          N K, M ^ A / (A.factorial : ℝ) := by
      rw [← 𝓜                (𝒽.2                    fun x hx1 hx2 => by
        rw [𝒻               ] at hx1; rw [𝓔             ] at hx2; omega)]
      congr 1; ext x; simp only [𝓠               , 𝒻               , 𝓔             ]; omega
    linarith
  -- Finite prefix converges termwise
  have hPref : Tendsto (fun k : ℕ => ∑ A ∈ 𝒥            N, t k A) atTop (𝓝 (∑ A ∈ 𝒥            N, L A)) := by
    refine tendsto_finsetSum _ fun A _ => ?_
    have h := tendsto_Csum_term n A hn
    simpa [t, L, 𝓈            (by omega : 1 ≤ n)] using h
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hPref (ε / 3) (by positivity)
  refine ⟨max K₀ (max N 1), fun k hk => ?_⟩
  have hkK0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hkN : N ≤ (n - 1) * k + 1 := by
    have h1 : N ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have h2 : 1 ≤ n - 1 := by omega
    nlinarith
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hsplit_t : ∑ A ∈ 𝒥            ((n - 1) * k + 1), t k A =
      (∑ A ∈ 𝒥            N, t k A) + ∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A := by
    rw [← 𝓜                (𝒽.2                    fun x hx1 hx2 => by
      rw [𝒻               ] at hx1; rw [𝓔             ] at hx2; omega)]
    congr 1; ext x; simp only [𝓠               , 𝒻               , 𝓔             ]; omega
  rw [𝓛           , hsplit_t]
  have hpref_close : |(∑ A ∈ 𝒥            N, t k A) - ∑ A ∈ 𝒥            N, L A| < ε / 3 := by
    simpa [𝓛           ] using hK₀ k hkK0
  have htail_close : |∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A| < ε / 3 := by
    calc |∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A|
        ≤ ∑ A ∈ 𝒿          N ((n - 1) * k + 1), |t k A| := 𝕀                         _ _
      _ ≤ ∑ A ∈ 𝒿          N ((n - 1) * k + 1), M ^ A / (A.factorial : ℝ) :=
          𝒷                 fun A _ => ht_bound k A hk1
      _ < ε / 3 := hM_tail ((n - 1) * k + 1) hkN
  have htri : |(∑ A ∈ 𝒥            N, t k A) + (∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A) -
      𝒰        (-((n - 1 : ℕ) : ℝ))| ≤
      |(∑ A ∈ 𝒥            N, t k A) - ∑ A ∈ 𝒥            N, L A| +
      |(∑ A ∈ 𝒥            N, L A) - 𝒰        (-((n - 1 : ℕ) : ℝ))| +
      |∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A| := by
    have := abs_add_le ((∑ A ∈ 𝒥            N, t k A) - ∑ A ∈ 𝒥            N, L A)
      (((∑ A ∈ 𝒥            N, L A) - 𝒰        (-((n - 1 : ℕ) : ℝ))) +
        ∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A)
    have h2 := abs_add_le ((∑ A ∈ 𝒥            N, L A) - 𝒰        (-((n - 1 : ℕ) : ℝ)))
      (∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A)
    have hrew : (∑ A ∈ 𝒥            N, t k A) + (∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A) -
        𝒰        (-((n - 1 : ℕ) : ℝ)) =
        ((∑ A ∈ 𝒥            N, t k A) - ∑ A ∈ 𝒥            N, L A) +
        (((∑ A ∈ 𝒥            N, L A) - 𝒰        (-((n - 1 : ℕ) : ℝ))) +
          ∑ A ∈ 𝒿          N ((n - 1) * k + 1), t k A) := by ring
    rw [hrew]; linarith
  linarith

/-! ### 6. Conjunct 2: Row asymptotics (`n > 1` fixed, `k → ∞`) -/

theorem conjunct2 (n : ℕ) (hn : 1 < n) :
    IsEquivalent atTop (fun k : ℕ => (h n k : ℝ))
      (fun k : ℕ => 𝒯         n * ((n : ℝ) ^ n / (n - 1).factorial) ^ k *
        (k : ℝ) ^ ((n - 1) * k) / 𝒰        (((n : ℝ) - 1) * (k + 1))) := by
  have hn2 : 2 ≤ n := hn
  let S : ℕ → ℝ := fun k => ∑ A ∈ 𝒥            ((n - 1) * k + 1),
    (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ 𝒥            A, ((k + 1 + i : ℕ) : ℝ))
  let G : ℕ → ℝ := fun k => 𝒯         n * ((n : ℝ) ^ n / (n - 1).factorial) ^ k *
    (k : ℝ) ^ ((n - 1) * k) / 𝒰        (((n : ℝ) - 1) * (k + 1))
  rw [isEquivalent_iff_tendsto_one]
  · have hEq : ∀ᶠ k : ℕ in atTop,
        (h n k : ℝ) / G k =
          (Stirling.stirlingSeq (n * k) / Stirling.stirlingSeq k) *
            (𝒰        ((n - 1 : ℕ) : ℝ) * S k) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [h_eq_stirling_sum n k (by omega)]
      rw [factorial_eq_stirling (n * k) (by nlinarith), factorial_eq_stirling k hk]
      dsimp only [G, S]
      have hnk_cast : ((n * k : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) := by push_cast; ring
      have hsqrt : 𝒯         (2 * ((n * k : ℕ) : ℝ)) = 𝒯         n * 𝒯         (2 * k) := by
        rw [hnk_cast, show 2 * ((n : ℝ) * (k : ℝ)) = (n : ℝ) * (2 * (k : ℝ)) by ring,
          𝓧             (by positivity)]
      have hpow_nk : (((n * k : ℕ) : ℝ) / 𝒰        1) ^ (n * k) =
          ((n : ℝ) ^ n) ^ k * ((k : ℝ) ^ ((n - 1) * k) * (k : ℝ) ^ k) /
            ((𝒰        1) ^ ((n - 1) * k) * (𝒰        1) ^ k) := by
        rw [hnk_cast, div_pow, mul_pow, pow_mul, ← pow_add, ← pow_add]
        have hadd : (n - 1) * k + k = n * k := by
          calc (n - 1) * k + k = (n - 1) * k + 1 * k := by ring
            _ = (n - 1 + 1) * k := (Nat.add_mul (n - 1) 1 k).symm
            _ = n * k := by rw [𝓚                  (by omega)]
        rw [hadd]
      have hexp1 : 𝒰        (((n : ℝ) - 1) * ((k : ℝ) + 1)) =
          (𝒰        1) ^ ((n - 1) * k) * 𝒰        ((n - 1 : ℕ) : ℝ) := by
        rw [𝓈            (by omega : 1 ≤ n), 𝔇           ]
        rw [show ((n : ℝ) - 1) * ((k : ℝ) + 1) = (((n - 1) * k : ℕ) : ℝ) * 1 + ((n : ℝ) - 1) by
          push_cast [𝓈            (by omega : 1 ≤ n)]; ring]
        rw [𝔄           , ← 𝕌               ]
      have hpow_k : ((k : ℝ) / 𝒰        1) ^ k = (k : ℝ) ^ k / (𝒰        1) ^ k := div_pow _ _ _
      rw [hsqrt, hpow_nk, hpow_k, hexp1, div_pow]
      have hne1 : 𝒯         (2 * (k : ℝ)) ≠ 0 := by positivity
      have hne2 : 𝒯         (n : ℝ) ≠ 0 := by positivity
      have hne3 : ((n : ℝ) ^ n) ^ k ≠ 0 := by positivity
      have hne4 : ((n - 1).factorial : ℝ) ^ k ≠ 0 := by positivity
      have hne5 : (k : ℝ) ^ ((n - 1) * k) ≠ 0 := by positivity
      have hne6 : (k : ℝ) ^ k ≠ 0 := by positivity
      have hne7 : (𝒰        1) ^ ((n - 1) * k) ≠ 0 := by positivity
      have hne8 : (𝒰        1) ^ k ≠ 0 := by positivity
      have hne9 : 𝒰        ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝕊                _
      have hne10 : Stirling.stirlingSeq k ≠ 0 := by
        unfold Stirling.stirlingSeq; positivity
      field_simp
    have hLim : Tendsto (fun k : ℕ =>
        (Stirling.stirlingSeq (n * k) / Stirling.stirlingSeq k) *
          (𝒰        ((n - 1 : ℕ) : ℝ) * S k)) atTop (𝓝 1) := by
      have h1 := tendsto_stirlingSeq_mul n (by omega)
      have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi
      have h12 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (n * k) / Stirling.stirlingSeq k) atTop (𝓝 1) := by
        have := h1.div h2 (by positivity)
        rwa [div_self (by positivity : 𝒯         Real.pi ≠ 0)] at this
      have h3 : Tendsto (fun k : ℕ => 𝒰        ((n - 1 : ℕ) : ℝ) * S k) atTop (𝓝 1) := by
        have := (tendsto_S_exp n hn2).const_mul (𝒰        ((n - 1 : ℕ) : ℝ))
        rwa [← 𝔄           , add_neg_cancel, 𝕆            ] at this
      simpa using h12.mul h3
    exact hLim.congr' (hEq.mono fun _ h => h.symm)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    positivity

end OMA.A047909Proof

open OMA.A047909Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a047909.main :=
  ⟨conjunct1, conjunct2⟩
