import FormalConjectures.ErdosProblems.«392»
open Filter renaming eventually_gt_atTop → 𝒰,eventually_ge_atTop → 𝒱,eventually_atTop → 𝒸,atTop → 𝓾,map_mono → 𝕺
open Finset renaming mem_filter → 𝒢,filter → 𝒥,Ico → 𝒦,mem_Ico → 𝒩,Iic → 𝒪,mem_range → 𝒯,Icc → 𝒵,sum_congr → 𝒹,mem_Icc → 𝒻,sum_filter_add_sum_filter_not → 𝓆,mem_Iic → 𝓋,sum_nonneg → 𝓌,sum_le_sum → 𝓍,sum_eq_add_sum_sdiff_singleton_of_mem → 𝓘,sum_sub_distrib → 𝓙,sum_eq_zero → 𝓪,sum_eq_zero_iff_of_nonneg → 𝓬,mem_sdiff → 𝓮,sum_ite → 𝓳,sum_le_card_nsmul → 𝓹,sum_add_distrib → 𝓿,sum_singleton → 𝔃,single_le_sum → 𝔄,mem_singleton → 𝔅,filter_insert → 𝔇,filter_filter → 𝔈,card_le_card → 𝔑,sum_lt_sum → 𝔜,sum_filter → 𝔞,sum_const → 𝔥,image → 𝔰,univ → 𝕢,sum_mul → 𝕣,sum_ite_eq' → 𝕤,sum_insert → 𝕥,sum_eq_single → 𝕦,subset_iff → 𝕧,ssubset_def → 𝕨,range_eq_Ico → 𝕩,product → 𝕪,prod_le_pow_card → 𝕫,prod_div_distrib → 𝕬,mul_sum → 𝕭,mem_product → 𝕮,mem_image → 𝕯,insert_Icc_add_one_left_eq_Icc → 𝕰,filter_subset → 𝕱,filter_eq' → 𝕲,card_singleton → 𝕳,card_sdiff_add_card_eq_card → 𝕴,card_product → 𝕵,card_mono → 𝕶,card_lt_card → 𝕷,card_image_of_injective → 𝕸,card_image_le → 𝕹
open Function renaming comp_apply → 𝔁
open Int renaming cast_natCast → 𝓚,natAbs_pos → 𝓻,ofNat_natAbs_of_nonpos → 𝓽,le_ediv_iff_mul_le → 𝔐,mul_ediv_add_emod → 𝔖,cast_le → 𝔗,emod_lt_of_pos → 𝔧,emod_nonneg → 𝔯,cast_sum → 𝔵,cast_sub → 𝔶,cast_mul → 𝔷,cast_add → 𝔸,natAbs → 𝔹
open Multiset renaming sum_cons → 𝒽,map_cons → 𝒾,mem_filter → 𝒿,count_le_of_le → 𝓀,Ico → 𝓁,induction → 𝓈,mem_replicate → 𝓉,mem_map → 𝓏,map_add → 𝓐,mem_of_le → 𝓒,sum_singleton → 𝓖,map_singleton → 𝓗,bind → 𝓠,replicate → 𝓥,prod_cons → 𝓦,sum_add → 𝓫,le_iff_exists_add → 𝓯,mem_of_mem_erase → 𝓱,card → 𝓲,mem_cons_of_mem → 𝓴,sum_replicate → 𝓶,mem_singleton → 𝓷,mem_cons_self → 𝓸,prod_ne_zero → 𝓼,count_cons → 𝔀,mem_cons → 𝔎,mem_bind → 𝔏,mem_add → 𝔒,mem_Ico → 𝔓,map_map → 𝔔,map_id → 𝔚,filter → 𝔛,join → 𝔦,sum_nsmul → 𝕁,sum_map_le_sum_map → 𝕂,sum_map_add → 𝕃,sum_le_card_nsmul → 𝕄,sum_eq_zero → 𝕆,sort_eq → 𝕊,singleton_le → 𝕌,prod_singleton → 𝕍,prod_eq_zero_iff → 𝕎,prod_coe → 𝕏,pairwise_sort → 𝕐,mem_sort → 𝕒,mem_join → 𝕓,map_zero → 𝕔,map_replicate → 𝕕,map_nsmul → 𝕖,map_const' → 𝕗,map_congr → 𝕘,length_sort → 𝕙,le_zero → 𝕚,induction_on → 𝕛,filter_join → 𝕜,eq_zero_of_forall_notMem → 𝕝,cons_erase → 𝕞,card_map → 𝕟,card_cons → 𝕠
open Nat renaming primeCounting → 𝒲,sub_add_cancel → 𝒳,cast_nonneg → 𝒴,lt_of_lt_of_le → 𝓂,sub_pos_of_lt → 𝓃,cast_pos → 𝓇,pos_of_ne_zero → 𝓊,zero_le → 𝓑,lt_succ_iff → 𝓓,div_add_mod → 𝓜,le_div_iff_mul_le → 𝓢,factorization_mul → 𝓣,mul_pos → 𝓧,div_lt_of_lt_mul → 𝓨,div_le_div_right → 𝓩,sub_sub_self → 𝓰,div_le_self → 𝓵,mod_lt → 𝓺,ne_of_gt → 𝔉,le_of_lt → 𝔊,eq_zero_of_le_zero → 𝔍,pow_le_pow_right → 𝔙,pow_le_pow_left → 𝔡,mul_div_cancel' → 𝔢,div_mul_le_self → 𝔣,zero_lt_of_lt → 𝔨,lt_succ_of_le → 𝔩,factorial_pos → 𝔪,recOn → 𝔫,le_of_not_lt → 𝔬,one_lt_cast → 𝔭,div_lt_self → 𝔮,prime_two → 𝔱,cast_zero → 𝔲,cast_sub → 𝔴
open Order renaming lt_add_one_iff → 𝒷
open Real renaming log → 𝒜,sqrt → 𝒞,log_nonneg → 𝒬,log_le_log → 𝒶,log_pow → 𝓅,log_pos → 𝓎,sqrt_lt → 𝓔,log_div → 𝓛,lt_sqrt → 𝓭,dist_eq → 𝔂,norm_of_nonneg → 𝔘,log_two_lt_d9 → 𝔟,exp → 𝔾,sqrt_zero → 𝕻,sqrt_sq → 𝕼,sq_sqrt → 𝕽,pow_div_factorial_le_exp → 𝕾,log_rpow → 𝕿,log_mul → 𝖀,log_lt_iff_lt_exp → 𝖁,log_le_sub_one_of_pos → 𝖂,log_exp → 𝖃,exp_pos → 𝖄,exp_one_gt_d9 → 𝖅,exp_neg → 𝖆,exp_add → 𝖇,continuous_mul_log → 𝖈,add_one_le_exp → 𝖉


/-!
# Erdős Problem 392, variant with factors at most n

The factorisation argument (namespace PNT392, everything up to and including Solution_1) is
ported from the PrimeNumberTheoremAnd project, file PrimeNumberTheoremAnd/IEANTN/Erdos392.lean
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), in the standalone Mathlib v4.33.0
version distributed at
https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos392.lean .

Informal authors: Stijn Cambie, Terence Tao.
Formal authors: Aristotle, Terence Tao, Pietro Monticone, Alex Kontorovich.
Source copyright: the PrimeNumberTheoremAnd authors. Released under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). This file has been modified:
the namespace was renamed, the pairing corollary was dropped, and the bridge to the
formal-conjectures statement (namespace OMA392 and OMA.solution: the Stirling lower bound
and the sorting of a factorisation into a monotone tuple) was added.
-/

namespace LogTables

theorem log_7_lt : 𝒜        7 < 2 := by
  rw [𝖁                      (by norm_num)]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, 𝖇           ]
  nlinarith [𝖅                 ]

end LogTables

namespace PNT392


open Finset Nat Real Multiset Asymptotics

private lemma eventually_primeCounting_le_three_halves :
    ∀ᶠ x in 𝓾           ,
      (𝒲                 ⌊x⌋₊ : ℝ) ≤ 3 / 2 * x / 𝒜        x := by
  have hcheb := Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hcoef : 𝒜        4 + (1 / 10 : ℝ) ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓅           ]
    nlinarith [𝔟                 ]
  filter_upwards [hcheb, 𝒰                          (1 : ℝ)] with x hx hx_gt_one
  have hx_pos : 0 < x := by linarith
  have hx_div_nonneg : 0 ≤ x / 𝒜        x := div_nonneg hx_pos.le (𝓎            hx_gt_one).le
  calc
    (𝒲                 ⌊x⌋₊ : ℝ) ≤ (𝒜        4 + 1 / 10) * x / 𝒜        x := hx
    _ = (𝒜        4 + 1 / 10) * (x / 𝒜        x) := by ring
    _ ≤ 3 / 2 * (x / 𝒜        x) := mul_le_mul_of_nonneg_right hcoef hx_div_nonneg
    _ = 3 / 2 * x / 𝒜        x := by ring

structure Factorization (n : ℕ) where
  a : Multiset ℕ
  ha : ∀ m ∈ a, m ≤ n
  hpos : ∀ m ∈ a, 0 < m

def Factorization.sum {n : ℕ} (f : Factorization n) {R : Type*} [AddCommMonoid R]
    (F : ℕ → R) : R :=
  (f.a.map F).sum

def Factorization.prod {n : ℕ} (f : Factorization n) {R : Type*} [CommMonoid R]
    (F : ℕ → R) : R :=
  (f.a.map F).prod

noncomputable def Factorization.waste {n : ℕ} (f : Factorization n) : ℝ :=
  f.sum (fun m ↦ log (n / m : ℝ))

def Factorization.balance {n : ℕ} (f : Factorization n) (p : ℕ) : ℤ :=
  f.sum (fun m ↦ m.factorization p) - (n.factorial.factorization p : ℤ)

def Factorization.total_imbalance {n : ℕ} (f : Factorization n) : ℕ :=
  ∑ p ∈ (n+1).primesBelow, (f.balance p).natAbs

/-- The factorization of a multiset product equals the sum of factorizations. -/
private lemma factorization_multiset_prod (s : Multiset ℕ) (h : (0 : ℕ) ∉ s) (p : ℕ) :
    s.prod.factorization p = (s.map (·.factorization p)).sum := by
  induction s using 𝕛                     with
  | empty => simp
  | cons a t ih =>
    simp only [𝓦                 , 𝒾                , 𝒽                ]
    have ht : 0 ∉ t := fun h' ↦ h (mem_cons_of_mem h')
    have ha : a ≠ 0 := fun h' ↦ h (h' ▸ 𝓸                      0 t)
    rw [𝓣                     ha (𝓼                     ht), Finsupp.coe_add, Pi.add_apply, ih ht]

theorem Factorization.zero_total_imbalance {n : ℕ} (f : Factorization n)
    (hf : f.total_imbalance = 0) : f.prod id = n.factorial := by
  have h_balance_zero : ∀ p ∈ (n + 1).primesBelow, f.balance p = 0 := fun p hp ↦ by
    have := 𝓬                                (fun _ _ ↦ 𝓑           _) |>.mp hf p hp
    omega
  have h0 : (0 : ℕ) ∉ f.a := fun h ↦ (f.hpos 0 h).false
  simp only [prod, 𝔚              ]
  refine eq_of_factorization_eq (𝓼                     h0) (factorial_pos n).ne' fun p ↦ ?_
  by_cases hp : p.Prime <;> by_cases hp_le : p ≤ n
  · have hbal := h_balance_zero p (mem_primesBelow.mpr ⟨lt_succ_of_le hp_le, hp⟩)
    unfold balance sum at hbal
    simp only [factorization_multiset_prod f.a h0]
    omega
  · simp only [factorization_multiset_prod f.a h0,
      factorization_factorial_eq_zero_of_lt (lt_of_not_ge hp_le)]
    exact 𝕆                    fun x hx ↦ by
      obtain ⟨m, hm, rfl⟩ := 𝓏.mp                hx
      exact factorization_eq_zero_of_lt ((f.ha m hm).trans_lt (lt_of_not_ge hp_le))
  · aesop
  · aesop

theorem Factorization.waste_eq {n : ℕ} (f : Factorization n) (hf : f.total_imbalance = 0) :
    f.a.card * (𝒜        n) = 𝒜        n.factorial + f.waste := by
  unfold waste sum
  have hlog : log (n.factorial : ℝ) = (f.a.map (fun m : ℕ ↦ log (m : ℝ))).sum := by
    rw [← f.zero_total_imbalance hf, prod, map_id, cast_multiset_prod, log_multiset_prod,
      𝔔               ]
    · rfl
    · exact fun x hx ↦ by
        obtain ⟨m, hm, rfl⟩ := 𝓏.mp                hx; exact cast_ne_zero.mpr (f.hpos m hm).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simp [𝕝                                
       fun m hm ↦ (f.hpos m hm).ne' (le_zero.mp (f.ha m hm))]
  · have hn_pos : (0 : ℝ) < n := cast_pos.mpr (pos_of_ne_zero hn)
    rw [hlog, ← 𝕃                   ]
    conv_lhs => rw [show f.a.card * log (n : ℝ) = (f.a.map (fun _ ↦ log (n : ℝ))).sum from
      by rw [𝕗                  , 𝓶                     , nsmul_eq_mul]]
    exact congrArg _ (𝕘                  rfl fun m hm ↦ by
      rw [𝓛            hn_pos.ne' (cast_ne_zero.mpr (f.hpos m hm).ne')]; ring)

noncomputable def Factorization.score {n : ℕ} (f : Factorization n) (L : ℕ) : ℝ :=
  f.waste
  + (if f.total_imbalance > 0 then 𝒜        n else 0)
  + ∑ p ∈ (n+1).primesBelow,
    if f.balance p > 0 then (f.balance p) * (𝒜        p)
    else if p ≤ L then (-f.balance p) * (𝒜        L)
    else (-f.balance p) * (𝒜        (n/p))

theorem Factorization.score_eq {n : ℕ} {f : Factorization n}
    (hf : f.total_imbalance = 0) (L : ℕ) :
    f.score L = f.waste := by
  simp_all [total_imbalance, score]

/-- Given a factorization `f`, an element `m` in it, and a new number `m' ≤ n`,
`replace` returns a new factorization with `m` replaced by `m'`. -/
def Factorization.replace {n : ℕ} (f : Factorization n) (m m' : ℕ)
    (_hm : m ∈ f.a) (hm' : m' ≤ n) (hm'_pos : 0 < m') : Factorization n where
  a := (f.a.erase m).cons m'
  ha x hx := by
    simp only [𝔎                ] at hx
    rcases hx with rfl | hx
    · exact hm'
    · exact f.ha x (𝓱                         hx)
  hpos x hx := by
    simp only [𝔎                ] at hx
    rcases hx with rfl | hx
    · exact hm'_pos
    · exact f.hpos x (𝓱                         hx)

/-- The sum of a function `F` over a factorization after replacing `m` with `m'`
equals the original sum minus `F m` plus `F m'`. -/
lemma Factorization.replace_sum {n : ℕ} (f : Factorization n) (m m' : ℕ)
    (hm : m ∈ f.a) (hm' : m' ≤ n) (hm'_pos : 0 < m') {R : Type*} [AddCommGroup R]
    (F : ℕ → R) :
    (f.replace m m' hm hm' hm'_pos).sum F = f.sum F - F m + F m' := by
  simp only [replace, sum, 𝒾                , 𝒽                ]
  conv_rhs => rw [← cons_erase hm, 𝒾                , 𝒽                ]
  grind

/-- The balance of a prime `q` after replacing `m` with `m'` equals the original balance
minus the exponent of `q` in `m` plus the exponent of `q` in `m'`. -/
lemma Factorization.replace_balance {n : ℕ} (f : Factorization n) (m m' : ℕ)
    (hm : m ∈ f.a) (hm' : m' ≤ n) (hm'_pos : 0 < m') (q : ℕ) :
    (f.replace m m' hm hm' hm'_pos).balance q =
      f.balance q - m.factorization q + m'.factorization q := by
  simp only [balance, replace, sum, 𝒾                , 𝒽                ]
  conv_rhs => rw [← 𝕞                   hm, 𝒾                , 𝒽                ]
  grind

/-- If we replace `m` with `m/p` where `p` divides `m`, the balance of `p` decreases by 1,
and the balance of any other prime remains unchanged. -/
lemma Factorization.replace_div_balance {n : ℕ} (f : Factorization n) (m p : ℕ)
    (hm : m ∈ f.a) (h_fac_pos : 0 < m.factorization p) (hp : p.Prime) (q : ℕ) :
    let m' := m / p
    have hm' : m' ≤ n := (div_le_self m p).trans (f.ha m hm)
    have hm'_pos : 0 < m' := div_pos (le_of_dvd (f.hpos m hm)
      (hp.dvd_iff_one_le_factorization (f.hpos m hm).ne' |>.mpr h_fac_pos)) hp.pos
    (f.replace m m' hm hm' hm'_pos).balance q = if q = p then f.balance q - 1 else f.balance q := by
  have hm_pos : 0 < m := f.hpos m hm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hp_dvd : p ∣ m := hp.dvd_iff_one_le_factorization hm_ne |>.mpr h_fac_pos
  have hm'_pos : 0 < m / p := div_pos (le_of_dvd hm_pos hp_dvd) hp.pos
  simp only [replace_balance, factorization_div hp_dvd]
  split_ifs with hq
  · subst hq
    simp only [Prime.factorization_self hp, Finsupp.coe_tsub, Pi.sub_apply]
    grind
  · have : p.factorization q = 0 := by
      rw [Prime.factorization hp]
      grind
    simp only [this, Finsupp.coe_tsub, Pi.sub_apply, tsub_zero]
    grind

/-- Replacing `m` with `m/p` strictly decreases the total imbalance
when `p` has positive balance. -/
lemma Factorization.replace_div_total_imbalance {n : ℕ} (f : Factorization n) (m p : ℕ)
    (hm : m ∈ f.a) (h_fac_pos : 0 < m.factorization p) (hp : p.Prime)
    (hp_mem : p ∈ (n + 1).primesBelow) (h_bal_pos : f.balance p > 0) :
    let m' := m / p
    have hm' : m' ≤ n := (div_le_self m p).trans (f.ha m hm)
    have hm'_pos : 0 < m' := div_pos (le_of_dvd (f.hpos m hm)
      (hp.dvd_iff_one_le_factorization (f.hpos m hm).ne' |>.mpr h_fac_pos)) hp.pos
    (f.replace m m' hm hm' hm'_pos).total_imbalance < f.total_imbalance := by
  have hm_pos : 0 < m := f.hpos m hm
  have hp_dvd : p ∣ m := hp.dvd_iff_one_le_factorization hm_pos.ne' |>.mpr h_fac_pos
  have hm'_pos : 0 < m / p := div_pos (le_of_dvd hm_pos hp_dvd) hp.pos
  refine 𝔜                 (fun q _ ↦ ?_) <| ⟨p, hp_mem, by
    rw [replace_div_balance f m p hm h_fac_pos hp p, if_pos rfl]; grind⟩
  rw [replace_div_balance f m p hm h_fac_pos hp q]
  split_ifs with hq <;> grind

/-- Replacing `m` with `m/p` decreases the score (or keeps it equal) if `p` has positive balance.
The waste increases by `log p`, but the sum term decreases by `log p`,
and the imbalance term is non-increasing. -/
lemma Factorization.replace_div_score_le {n : ℕ} (f : Factorization n) (m p : ℕ)
    (hm : m ∈ f.a) (h_fac_pos : 0 < m.factorization p) (hp : p.Prime)
    (hp_mem : p ∈ (n + 1).primesBelow) (_h_bal_pos : f.balance p > 0) (L : ℕ) :
    let m' := m / p
    have hm' : m' ≤ n := (div_le_self m p).trans (f.ha m hm)
    have hm'_pos : 0 < m' := div_pos (le_of_dvd (f.hpos m hm)
      (hp.dvd_iff_one_le_factorization (f.hpos m hm).ne' |>.mpr h_fac_pos)) hp.pos
    (f.replace m m' hm hm' hm'_pos).score L ≤ f.score L := by
  simp only
  set m' := m / p with hm'_def
  have hm' : m' ≤ n := (div_le_self m p).trans (f.ha m hm)
  have hm_pos : 0 < m := f.hpos m hm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hp_dvd : p ∣ m := hp.dvd_iff_one_le_factorization hm_ne |>.mpr h_fac_pos
  have hm'_pos : 0 < m' := div_pos (le_of_dvd hm_pos hp_dvd) hp.pos
  have h_waste : (f.replace m m' hm hm' hm'_pos).waste ≤ f.waste + 𝒜        p := by
    have h_waste_eq : (f.replace m m' hm hm' hm'_pos).waste =
        f.waste - 𝒜        (n / m) + 𝒜        (n / m') :=
      replace_sum f m m' hm hm' hm'_pos (fun x ↦ 𝒜        (n / x))
    rw [h_waste_eq]
    by_cases hn : n = 0
    · simp only [hn, CharP.cast_eq_zero, zero_div, log_zero, sub_zero, add_zero,
      le_add_iff_nonneg_right, ge_iff_le]; positivity
    · have hn_pos : (0 : ℝ) < n := cast_pos.mpr (pos_of_ne_zero hn)
      have hm_pos : (0 : ℝ) < m := cast_pos.mpr (pos_of_ne_zero hm_ne)
      have hp_pos : (0 : ℝ) < p := cast_pos.mpr hp.pos
      have hm'_pos : (0 : ℝ) < m' := by
        simp only [hm'_def]
        have : p ≤ m := hp.dvd_iff_one_le_factorization hm_ne |>.mpr h_fac_pos |> le_of_dvd
          (pos_of_ne_zero hm_ne)
        exact cast_pos.mpr (div_pos this hp.pos)
      simp only [hm'_def]
      rw [𝓛            (by linarith) (by linarith),
          𝓛            (by linarith) (by linarith),
          cast_div hp_dvd (cast_ne_zero.mpr hp.ne_zero),
          𝓛            (by linarith) (by linarith)]
      ring_nf
      rfl
  have h_pointwise : ∀ q ∈ (n + 1).primesBelow,
      (if (f.replace m m' hm hm' hm'_pos).balance q > 0
       then ((f.replace m m' hm hm' hm'_pos).balance q : ℝ) * 𝒜        q
       else if q ≤ L then -((f.replace m m' hm hm' hm'_pos).balance q : ℝ) * 𝒜        L
       else -((f.replace m m' hm hm' hm'_pos).balance q : ℝ) * 𝒜        (n / q)) ≤
      (if f.balance q > 0 then (f.balance q : ℝ) * 𝒜        q
       else if q ≤ L then -(f.balance q : ℝ) * 𝒜        L
       else -(f.balance q : ℝ) * 𝒜        (n / q)) -
      (if q = p then 𝒜        p else 0) := fun q _ ↦ by
    by_cases hq_eq_p : q = p
    · have h_bal : (f.replace m m' hm hm' hm'_pos).balance q = f.balance q - 1 := by
        rw [replace_div_balance f m p hm h_fac_pos hp q, if_pos hq_eq_p]
      have hbp : 0 < f.balance q := hq_eq_p ▸ _h_bal_pos
      simp only [hq_eq_p, ↓reduceIte]
      rcases Int.lt_or_eq_of_le hbp with h1 | h1
      · split_ifs with h2 h3 <;> simp_all; nlinarith
      · rw [← hq_eq_p, h_bal, ← h1]
        simp
    · have h_bal_eq : (f.replace m m' hm hm' hm'_pos).balance q = f.balance q := by
        rw [replace_div_balance f m p hm h_fac_pos hp q, if_neg hq_eq_p]
      simp only [hq_eq_p, ↓reduceIte, sub_zero, h_bal_eq, le_refl]
  have h_sum_term := 𝓍                 h_pointwise
  simp only [𝓳             ] at h_sum_term
  simp only [𝓙                     ] at h_sum_term
  have h_sum_term' : ∑ q ∈ (n + 1).primesBelow,
      (if (f.replace m m' hm hm' hm'_pos).balance q > 0
       then ((f.replace m m' hm hm' hm'_pos).balance q : ℝ) * 𝒜        q
       else if q ≤ L then -((f.replace m m' hm hm' hm'_pos).balance q : ℝ) * 𝒜        L
       else -((f.replace m m' hm hm' hm'_pos).balance q : ℝ) * 𝒜        (n / q)) ≤
      ∑ q ∈ (n + 1).primesBelow,
      (if f.balance q > 0 then (f.balance q : ℝ) * 𝒜        q
       else if q ≤ L then -(f.balance q : ℝ) * 𝒜        L
       else -(f.balance q : ℝ) * 𝒜        (n / q)) - 𝒜        p := by
    calc _ ≤ ∑ q ∈ (n + 1).primesBelow,
        ((if f.balance q > 0 then (f.balance q : ℝ) * 𝒜        q
         else if q ≤ L then -(f.balance q : ℝ) * 𝒜        L
         else -(f.balance q : ℝ) * 𝒜        (n / q)) -
        (if q = p then 𝒜        p else 0)) := 𝓍                 h_pointwise
      _ = _ := by
        rw [𝓙                     ]
        congr 1
        rw [← 𝔞                ]
        simp only [𝕲                , hp_mem, ↓reduceIte, 𝔃                   ]
  unfold score at *
  split_ifs <;> norm_num at *
  · linarith
  · unfold total_imbalance at *
    aesop
  · have hp_ge_one : (p : ℝ) ≥ 1 := one_le_cast.mpr hp.pos
    have hp_le_n : (p : ℝ) ≤ n := by
      exact_mod_cast le_of_lt_succ (lt_of_succ_le (succ_le_of_lt
        (lt_of_mem_primesBelow hp_mem)))
    linarith [𝒬               hp_ge_one, 𝒶               (cast_pos.mpr hp.pos) hp_le_n]
  · linarith

/-- Extends a factorization by adding a new factor `m`. -/
def Factorization.addFactor {n : ℕ} (f : Factorization n)
    (m : ℕ) (hm : m ≤ n) (hm_pos : 0 < m) :
    Factorization n where
  a := cons m f.a
  ha x hx := by rcases mem_cons.mp hx with rfl | h <;> [exact hm; exact f.ha x h]
  hpos x hx := by rcases mem_cons.mp hx with rfl | h <;> [exact hm_pos; exact f.hpos x h]

/-- Adding a factor increases balance by the factor's factorization. -/
lemma Factorization.addFactor_balance {n : ℕ} (f : Factorization n) (m : ℕ) (hm : m ≤ n)
    (hm_pos : 0 < m) (p : ℕ) :
    (addFactor f m hm hm_pos).balance p = f.balance p + m.factorization p := by
  simp only [balance, sum, addFactor, 𝒾                , 𝒽                , Int.natCast_add]; ring

/-- Adding a factor increases waste by `log (n / m)`. -/
lemma Factorization.addFactor_waste {n : ℕ} (f : Factorization n) (m : ℕ) (hm : m ≤ n)
    (hm_pos : 0 < m) : (addFactor f m hm hm_pos).waste = f.waste + 𝒜        (n / m) := by
  simp only [addFactor, waste, sum, 𝒾                , 𝒽                , add_comm]

/-- The multiset of deficit primes at most `L`, each repeated `|balance p|` times. -/
def Factorization.deficitMultiset {n : ℕ} (f : Factorization n) (L : ℕ) : Multiset ℕ :=
  ((n + 1).primesBelow.filter (fun p ↦ p ≤ L ∧ f.balance p < 0)).val.bind
    fun p ↦ replicate (f.balance p).natAbs p

/-- Elements of the deficit multiset are primes at most `L`. -/
lemma Factorization.mem_deficitMultiset {n : ℕ} (f : Factorization n) (L : ℕ) (q : ℕ) :
    q ∈ deficitMultiset f L → q.Prime ∧ q ≤ L := by
  simp only [deficitMultiset, mem_bind, mem_val, 𝒢                , forall_exists_index]
  intro x ⟨⟨hx, hx_le, _⟩, hq⟩
  rw [eq_of_mem_replicate hq]
  exact ⟨prime_of_mem_primesBelow hx, hx_le⟩

/-- Given a multiset of numbers `≤ L` with product `> n`, there exists a sub-multiset
whose product `m` satisfies `n / L < m ≤ n`. -/
lemma exists_submultiset_prod_between {n L : ℕ} (D : Multiset ℕ) (hL : 0 < L) (hn : 1 ≤ n)
    (hD_le : ∀ p ∈ D, p ≤ L) (hD_prod : D.prod > n) :
    ∃ M ≤ D, n < M.prod * L ∧ M.prod ≤ n := by
  induction D using 𝓈                  with
  | empty => aesop
  | cons p D ih =>
    by_cases hD_prod' : D.prod > n
    · obtain ⟨M, hM_le, hM⟩ := ih (fun q hq ↦ hD_le q (mem_cons_of_mem hq)) hD_prod'
      exact ⟨M, hM_le.trans (le_cons_self _ _), hM⟩
    · refine ⟨D, le_cons_self _ _, ?_, by omega⟩
      simp only [𝓦                 , gt_iff_lt] at hD_prod
      nlinarith [hD_le p (mem_cons_self p D)]

/-- A prime with negative balance is at most `n`. -/
lemma Factorization.deficit_implies_le_n {n : ℕ} (f : Factorization n) (p : ℕ)
    (hp : f.balance p < 0) : p ≤ n := by
  contrapose! hp; simp_all [factorization_factorial_eq_zero_of_lt hp, balance]

/-- The factorization of a product of primes at `p` equals the count of `p` in the multiset. -/
lemma factorization_prod_eq_count {D : Multiset ℕ} (hD : ∀ p ∈ D, p.Prime) (p : ℕ) :
    D.prod.factorization p = D.count p := by
  induction D using 𝓈                  with
  | empty => simp
  | cons q D ih =>
    have hq : q.Prime := hD q (mem_cons_self q D)
    have hD' : ∀ r ∈ D, r.Prime := fun r hr ↦ hD r (𝓴                        hr)
    have hprod_ne : D.prod ≠ 0 :=
      fun h ↦ by rw [𝕎                        ] at h; exact not_prime_zero (hD' 0 h)
    simp only [𝓦                 , 𝓣                     hq.ne_zero hprod_ne, Finsupp.add_apply,
      hq.factorization, Finsupp.single_apply, 𝔀                  , ih hD']
    split_ifs <;> omega

/-- The product of the deficit multiset is positive. -/
lemma Factorization.deficitMultiset_prod_pos {n : ℕ} (f : Factorization n) (L : ℕ) :
    0 < (deficitMultiset f L).prod := by
  apply pos_of_ne_zero
  simp only [deficitMultiset, primesBelow]
  aesop

/-- The count of `p` in the deficit multiset equals `|balance p|` if `p` is a deficit prime
at most `L`, and `0` otherwise. -/
lemma Factorization.count_deficitMultiset {n : ℕ} (f : Factorization n) (L : ℕ) (p : ℕ) :
    (deficitMultiset f L).count p =
    if p ∈ (n + 1).primesBelow ∧ p ≤ L ∧ f.balance p < 0
    then (f.balance p).natAbs else 0 := by
  simp only [deficitMultiset, count_bind, count_replicate]
  split_ifs with h <;> simp_all [sum_map_eq_nsmul_single p, and_self]
  simp [count_eq_one_of_mem (n + 1).primesBelow.nodup h.1, one_mul]

/-- Adding the full deficit multiset product to a factorization with no surplus primes and all
deficit primes at most `L` results in zero balance for all primes. -/
lemma Factorization.addFactor_deficit_balance_eq_zero {n : ℕ} (f : Factorization n) (L : ℕ)
    (h_surplus : ∀ p, f.balance p ≤ 0) (h_deficit_large : ∀ p, f.balance p < 0 → p ≤ L)
    (m : ℕ) (hm : m ≤ n) (hm_pos : 0 < m) (h_m_def : m = (deficitMultiset f L).prod) :
    ∀ p, (addFactor f m hm hm_pos).balance p = 0 := fun p ↦ by
  by_cases hp : p.Prime <;> by_cases hp_le_L : p ≤ L <;> simp_all only [addFactor_balance]
  · simp_all only [CanonicallyOrderedAdd.multiset_prod_pos]
    simp only [factorization_prod_eq_count (fun q hq ↦ (mem_deficitMultiset f L q hq).1)]
    by_cases hp_def : f.balance p < 0 <;> simp_all only [cast_ite, cast_natAbs, Int.cast_eq,
      CharP.cast_eq_zero, count_deficitMultiset, abs_of_nonneg (le_of_not_gt hp_def)]
    · split_ifs <;> simp_all only [abs_of_neg hp_def, add_neg_cancel, primesBelow,
        𝒢                , 𝒯               , and_true]
      · linarith [h_deficit_large p hp_def, deficit_implies_le_n f p hp_def]
    · split_ifs <;> grind
  · simp_all only [CanonicallyOrderedAdd.multiset_prod_pos, not_le]
    have h_bal_zero : f.balance p = 0 :=
      le_antisymm (h_surplus p) (not_lt.mp fun h ↦ hp_le_L.not_ge (h_deficit_large p h))
    simp only [factorization_prod_eq_count (fun q hq ↦ (mem_deficitMultiset f L q hq).1),
      count_deficitMultiset]
    grind
  · simp_all [balance, sum]
  · simp_all [balance, sum]

/-- Case 1 of `lower_score_3`: if the product of deficit primes is `≤ n`, adding the full
deficit multiset yields a factorization with zero imbalance and lower score. -/
lemma Factorization.lower_score_3_case1 {n : ℕ} (f : Factorization n) (L : ℕ)
    (h_surplus : ∀ p, f.balance p ≤ 0) (h_deficit_large : ∀ p, f.balance p < 0 → p ≤ L)
    (hf : ∃ p ∈ (n + 1).primesBelow, p ≤ L ∧ f.balance p < 0)
    (h_prod : (deficitMultiset f L).prod ≤ n) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧
      f'.score L ≤ f.score L := by
  set f' := addFactor f (deficitMultiset f L).prod
    h_prod (deficitMultiset_prod_pos f L) with hf'
  have h_zero_bal : ∀ p, f'.balance p = 0 :=
    addFactor_deficit_balance_eq_zero f L h_surplus h_deficit_large _ h_prod
      (deficitMultiset_prod_pos f L) rfl
  have hf'_imb : f'.total_imbalance = 0 :=
    𝓪                  fun p _ ↦ by simp [h_zero_bal p]
  obtain ⟨p₀, hp₀_mem, _, hp₀_bal⟩ := hf
  have hn_pos : 0 < n := (prime_of_mem_primesBelow hp₀_mem).pos.trans_le
    (𝓓.mp               (mem_primesBelow.mp hp₀_mem).1)
  have hf'_score : f'.score L ≤ f.score L := by
    rw [score_eq (𝓪                  fun p _ ↦ by simp [h_zero_bal p])]
    unfold score
    split_ifs with h
    · rw [addFactor_waste]
      have h_log_ineq : 𝒜        (n / (deficitMultiset f L).prod) ≤ 𝒜        n :=
        𝒶               (div_pos (𝓇.mpr            hn_pos)
          (𝓇.mpr            (deficitMultiset_prod_pos f L)))
          (div_le_self (𝒴               _) (by exact_mod_cast deficitMultiset_prod_pos f L))
      have h_sum_nonneg : 0 ≤ ∑ p ∈ (n + 1).primesBelow,
          if f.balance p > 0 then (f.balance p : ℝ) * 𝒜        p
          else if p ≤ L then (-f.balance p : ℝ) * 𝒜        L
          else (-f.balance p : ℝ) * 𝒜        (n / p) :=
        𝓌                 fun p hp ↦ by
          split_ifs with h1 h2
          · linarith [h_surplus p]
          · exact mul_nonneg (by simp; linarith [h_surplus p])
              (𝒬               (by norm_cast; linarith [(prime_of_mem_primesBelow hp).two_le]))
          · have h_bal_zero : f.balance p = 0 :=
              le_antisymm (h_surplus p) (not_lt.mp fun hlt ↦ h2 (h_deficit_large p hlt))
            simp [h_bal_zero]
      linarith
    · simp_all [total_imbalance]
  have h_imb_pos : 0 < f.total_imbalance :=
    𝔄                    (fun _ _ ↦ 𝓑           _) hp₀_mem |>.trans_lt'
      (𝓻.mpr              hp₀_bal.ne)
  exact ⟨f', hf'_imb ▸ h_imb_pos, hf'_score⟩

/-- Adding a submultiset `M` of deficit primes to a factorization reduces the total imbalance
by `M.card`. -/
lemma Factorization.addFactor_submultiset_total_imbalance {n : ℕ} (f : Factorization n) (L : ℕ)
    (h_surplus : ∀ p, f.balance p ≤ 0) (M : Multiset ℕ) (hM : M ≤ deficitMultiset f L)
    (m : ℕ) (hm : m ≤ n) (hm_pos : 0 < m) (h_m_prod : m = M.prod) :
    (addFactor f m hm hm_pos).total_imbalance = f.total_imbalance - M.card := by
  have h_bal : ∀ p ∈ (n + 1).primesBelow,
      (addFactor f m hm hm_pos).balance p = f.balance p + M.count p := fun p _ ↦ by
    rw [addFactor_balance, h_m_prod, factorization_prod_eq_count]
    exact fun q hq ↦ (mem_deficitMultiset f L q (𝓒                  hM hq)).1
  have h_ptwise : ∀ p ∈ (n + 1).primesBelow,
      (f.balance p + M.count p).natAbs = (f.balance p).natAbs - M.count p := fun p _ ↦ by
    have h_count_le : M.count p ≤ (f.balance p).natAbs := by
      have := 𝓀                       p hM
      rw [count_deficitMultiset] at this
      aesop
    have h_neg : f.balance p ≤ 0 := h_surplus p
    have h1 : ((f.balance p).natAbs : ℤ) = -f.balance p := 𝓽                          h_neg
    have h2 : ((f.balance p + M.count p).natAbs : ℤ) = -(f.balance p + M.count p) :=
      𝓽                          (by omega : f.balance p + M.count p ≤ 0)
    omega
  have h_sum : ∑ p ∈ (n + 1).primesBelow, (f.balance p + M.count p).natAbs =
      ∑ p ∈ (n + 1).primesBelow, (f.balance p).natAbs -
        ∑ p ∈ (n + 1).primesBelow, M.count p := by
    have h_le : ∀ p ∈ (n + 1).primesBelow, M.count p ≤ (f.balance p).natAbs := fun p _ ↦ by
      have := 𝓀                       p hM
      rw [count_deficitMultiset] at this
      aesop
    rw [𝒹                rfl h_ptwise]
    have h_add : ∑ p ∈ (n + 1).primesBelow, ((f.balance p).natAbs - M.count p + M.count p) =
        ∑ p ∈ (n + 1).primesBelow, (f.balance p).natAbs :=
      𝒹                rfl fun x hx ↦ 𝒳                  (h_le x hx)
    rw [𝓿                     ] at h_add
    omega
  have h_card_eq : ∀ {M : Multiset ℕ}, (∀ p ∈ M, p ∈ (n + 1).primesBelow) →
      M.card = ∑ p ∈ (n + 1).primesBelow, M.count p := fun {M} hM ↦ by
    induction M using 𝓈                  with
    | empty => simp
    | cons a M ih =>
      simp only [𝕠                 , 𝔀                  ]
      rw [ih (fun p hp ↦ hM p (𝓴                        hp)), 𝓿                     ,
          𝕤                  _ a, if_pos (hM a (𝓸                      a M))]
  have hM_card : M.card = ∑ p ∈ (n + 1).primesBelow, M.count p := h_card_eq fun p hp ↦ by
      obtain ⟨a, ha, ha'⟩ := 𝔏.mp                 (𝓒                  hM hp)
      rw [𝓉                     ] at ha'
      exact ha'.2 ▸ (𝒢.mp                 ha).1
  calc
    (addFactor f m hm hm_pos).total_imbalance
        = ∑ p ∈ (n + 1).primesBelow, (f.balance p + M.count p).natAbs := by
          simp only [total_imbalance]
          exact 𝒹                rfl fun p hp ↦ congrArg 𝔹          (h_bal p hp)
    _ = ∑ p ∈ (n + 1).primesBelow, (f.balance p).natAbs -
        ∑ p ∈ (n + 1).primesBelow, M.count p := h_sum
    _ = f.total_imbalance - M.card := by rw [total_imbalance, ← hM_card]

/-- The change in the score sum when one deficit prime `p` (with `p ≤ L`) has its balance
increased by 1 (still `≤ 0`). -/
lemma Factorization.score_sum_change {n : ℕ} (f f' : Factorization n) (L p : ℕ)
    (hp_mem : p ∈ (n + 1).primesBelow) (hp_le_L : p ≤ L) (h_bal_p : f.balance p < 0)
    (h_bal_p' : f'.balance p = f.balance p + 1)
    (h_bal_eq : ∀ q ∈ (n + 1).primesBelow, q ≠ p → f'.balance q = f.balance q) :
    (∑ q ∈ (n + 1).primesBelow,
      if f'.balance q > 0 then (f'.balance q) * 𝒜        q
      else if q ≤ L then (-f'.balance q) * 𝒜        L
      else (-f'.balance q) * 𝒜        (n / q)) -
    (∑ q ∈ (n + 1).primesBelow,
      if f.balance q > 0 then (f.balance q) * 𝒜        q
      else if q ≤ L then (-f.balance q) * 𝒜        L
      else (-f.balance q) * 𝒜        (n / q)) = -𝒜        L := by
  rw [← 𝓙                     , 𝕦                    p]
  · simp only [h_bal_p', h_bal_p.not_gt, ↓reduceIte, hp_le_L, 𝔸           , Int.cast_one]
    split_ifs with h
    · omega
    · ring
  · exact fun q hq hqp ↦ by simp only [h_bal_eq q hq hqp, sub_self]
  · exact absurd hp_mem

/-- The change in the score sum when a submultiset of deficit primes `M` is added. -/
lemma Factorization.score_sum_change_multiset {n : ℕ} (f f' : Factorization n) (L : ℕ)
    (M : Multiset ℕ) (hM_le : M ≤ deficitMultiset f L)
    (h_bal_eq : ∀ p ∈ (n + 1).primesBelow, f'.balance p = f.balance p + M.count p) :
    (∑ q ∈ (n + 1).primesBelow,
      if f'.balance q > 0 then (f'.balance q) * 𝒜        q
      else if q ≤ L then (-f'.balance q) * 𝒜        L
      else ↑(-f'.balance q) * 𝒜        (↑n / ↑q)) -
    (∑ q ∈ (n + 1).primesBelow,
      if f.balance q > 0 then ↑(f.balance q) * 𝒜        ↑q
      else if q ≤ L then (-f.balance q) * 𝒜        ↑L
      else ↑(-f.balance q) * 𝒜        (↑n / ↑q)) = -↑(M.card) * 𝒜        L := by
  have h_term : ∀ p ∈ (n + 1).primesBelow,
      (if f'.balance p > 0 then (f'.balance p : ℝ) * 𝒜        p
       else if p ≤ L then (-f'.balance p : ℝ) * 𝒜        L
       else (-f'.balance p : ℝ) * 𝒜        (n / p)) -
      (if f.balance p > 0 then (f.balance p : ℝ) * 𝒜        p
       else if p ≤ L then (-f.balance p : ℝ) * 𝒜        L
       else (-f.balance p : ℝ) * 𝒜        (n / p)) = -M.count p * 𝒜        L := by
    intro p hp
    by_cases hdef : f.balance p < 0
    · by_cases hL : p ≤ L <;> simp_all
      · split_ifs <;> try linarith
        have hcnt := 𝓀                       p hM_le
        rw [count_deficitMultiset] at hcnt
        have : M.count p ≤ (f.balance p).natAbs := by grind
        linarith [abs_of_neg hdef]
      · have : M.count p = 0 := 𝔍                      <|
          (count_deficitMultiset f L p ▸ if_neg (by omega)).symm ▸
            𝓀                       _ hM_le
        aesop
    · have : M.count p = 0 := 𝔍                      <|
        (count_deficitMultiset f L p ▸ if_neg (by tauto)).symm ▸
          𝓀                       _ hM_le
      aesop
  have h_card : ∑ p ∈ (n + 1).primesBelow, M.count p = M.card := by
    have aux : ∀ {S : Multiset ℕ}, (∀ p ∈ S, p ∈ (n + 1).primesBelow) →
        ∑ p ∈ (n + 1).primesBelow, S.count p = S.card := by
      intro S hS; induction S using 𝓈                  <;> aesop
    refine aux fun p hp ↦ ?_
    have hmem := 𝓒                  hM_le hp
    simp only [deficitMultiset, filter_val, mem_bind, 𝒿                  ] at hmem ⊢
    rcases hmem with ⟨a, ⟨ha, _⟩, hp⟩
    exact (𝓉.mp                      hp).2 ▸ ha
  simp_all only [gt_iff_lt, 𝔸           , 𝓚               , neg_add_rev, neg_mul, Int.cast_neg,
    ← sum_sub_distrib, sum_neg_distrib]
  rw [← h_card, Nat.cast_sum, 𝕣             ]

/-- Adding a submultiset `M` of deficit primes reduces the score if `n < M.prod * L`. -/
lemma Factorization.score_le_of_add_submultiset {n : ℕ} (f : Factorization n) (L : ℕ)
    (M : Multiset ℕ) (hM_le : M ≤ deficitMultiset f L)
    (m : ℕ) (hm : m ≤ n) (hm_pos : 0 < m) (h_m_prod : m = M.prod)
    (h_prod_gt : n < m * L) (hM_card_pos : 0 < M.card) (hL_ge_2 : 2 ≤ L) :
    (addFactor f m hm hm_pos).score L ≤ f.score L := by
  unfold score
  let f' := addFactor f m hm hm_pos
  have h_sum_eq : (∑ p ∈ (n + 1).primesBelow,
      if f'.balance p > 0 then (f'.balance p : ℝ) * 𝒜        p
      else if p ≤ L then -(f'.balance p : ℝ) * 𝒜        L
      else -(f'.balance p : ℝ) * 𝒜        (n / p)) -
    (∑ p ∈ (n + 1).primesBelow,
      if f.balance p > 0 then (f.balance p : ℝ) * 𝒜        p
      else if p ≤ L then -(f.balance p : ℝ) * 𝒜        L
      else -(f.balance p : ℝ) * 𝒜        (n / p)) = -M.card * 𝒜        L := by
    convert score_sum_change_multiset f f' L M hM_le (fun p _ ↦ ?_) using 1
    · norm_num [𝓳             ]
    · simp only [f', addFactor_balance]
      rw [h_m_prod, factorization_prod_eq_count (fun q hq ↦
        (mem_deficitMultiset f L q (𝓒                  hM_le hq)).1)]
  have h_waste_eq : f'.waste = f.waste + 𝒜        (n / m) := addFactor_waste f m hm hm_pos
  have h_score_diff : f'.waste + (∑ p ∈ (n + 1).primesBelow,
      if f'.balance p > 0 then (f'.balance p : ℝ) * 𝒜        p
      else if p ≤ L then -(f'.balance p : ℝ) * 𝒜        L
      else -(f'.balance p : ℝ) * 𝒜        (n / p)) ≤
    (f.waste + (∑ p ∈ (n + 1).primesBelow,
      if f.balance p > 0 then (f.balance p : ℝ) * 𝒜        p
      else if p ≤ L then -(f.balance p : ℝ) * 𝒜        L
      else -(f.balance p : ℝ) * 𝒜        (n / p))) + (𝒜        n - 𝒜        m - 𝒜        L) := by
    rw [𝓛            (by norm_cast; omega) (by positivity)] at h_waste_eq
    nlinarith [show (M.card : ℝ) ≥ 1 by norm_cast,
      log_nonneg (show (L : ℝ) ≥ 1 by norm_cast; omega),
        log_le_log (by positivity) (by norm_cast : (m : ℝ) ≤ n)]
  split_ifs with h_imb_pos h_imb_zero <;> norm_num at *
  · have h_log_sum : 𝒜        m + 𝒜        L ≥ 𝒜        n := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by norm_cast; omega) (by norm_cast; omega)
    linarith
  · have h_bal_zero : ∀ p ∈ (n + 1).primesBelow, f.balance p = 0 := by
      unfold total_imbalance at h_imb_zero
      aesop
    have h_deficit_empty : deficitMultiset f L = 0 := by
      unfold deficitMultiset
      aesop
    simp [𝕚.mp                (h_deficit_empty ▸ hM_le)] at hM_card_pos
  · linarith [log_nonneg (show (m : ℝ) ≥ 1 by norm_cast),
      log_nonneg (show (L : ℝ) ≥ 1 by norm_cast; omega)]
  · refine h_score_diff.trans ?_
    norm_num [add_assoc]
    rw [← log_mul (by positivity) (by positivity), log_le_log_iff] <;> norm_cast <;> nlinarith

theorem Factorization.lower_score_1 {n : ℕ} (f : Factorization n) (L : ℕ)
    (hf : ∃ p ∈ (n + 1).primesBelow, f.balance p > 0) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧ f'.score L ≤ f.score L := by
  obtain ⟨p, hp_mem, hp_pos⟩ := hf
  obtain ⟨m, hm, h_fac_pos⟩ : ∃ m ∈ f.a, 0 < m.factorization p := by
    contrapose! hp_pos
    simp_all [balance, sum]
  exact ⟨_, replace_div_total_imbalance f m p hm h_fac_pos (prime_of_mem_primesBelow hp_mem)
    hp_mem hp_pos, replace_div_score_le f m p hm h_fac_pos (prime_of_mem_primesBelow hp_mem)
      hp_mem hp_pos L⟩

theorem Factorization.lower_score_2 {n : ℕ} (f : Factorization n) (L : ℕ)
    (hf : ∃ p ∈ (n + 1).primesBelow, p > L ∧ f.balance p < 0) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧ f'.score L ≤ f.score L := by
  obtain ⟨p, hp_mem, hp_gt_L, hp_balance⟩ := hf
  have hp := prime_of_mem_primesBelow hp_mem
  set f' : Factorization n := ⟨f.a + {p}, fun m hm => by
    simp only [𝔒               , 𝓷                     ] at hm
    rcases hm with hm | rfl
    · exact f.ha m hm
    · exact le_of_lt_succ (lt_of_mem_primesBelow hp_mem),
    fun m hm ↦ by
    simp only [𝔒               , 𝓷                     ] at hm
    rcases hm with hm | rfl
    · exact f.hpos m hm
    · exact hp.pos⟩
  have h_balance_p : f'.balance p = f.balance p + 1 := by
    unfold balance sum
    simp only [show f'.a = f.a + {p} from rfl, 𝓐               , 𝓫               ,
      𝓗                     , 𝓖                     , Prime.factorization_self hp]
    omega
  have h_balance_q : ∀ q, q ≠ p → f'.balance q = f.balance q := fun q hq ↦ by
    have hq_fac : p.factorization q = 0 := by
      rw [Prime.factorization hp]
      simp [hq.symm]
    unfold balance sum
    simp only [show f'.a = f.a + {p} from rfl, 𝓐               , 𝓫               ,
      𝓗                     , 𝓖                     , hq_fac, add_zero]
  have h_total_imbalance : f'.total_imbalance < f.total_imbalance := by
    refine 𝔜                 (fun q _ ↦ ?_) ⟨p, hp_mem, by rw [h_balance_p]; omega⟩
    by_cases hq : q = p
    · subst hq; rw [h_balance_p]; omega
    · rw [h_balance_q q hq]
  have h_waste : f'.waste ≤ f.waste + 𝒜        (n / p) := by
    unfold waste sum
    simp only [show f'.a = f.a + {p} from rfl, 𝓐               , 𝓫               ,
      𝓗                     , 𝓖                     ]
    linarith
  have h_sum_q : ∀ q ∈ (n + 1).primesBelow, q ≠ p →
      (if f'.balance q > 0 then (f'.balance q : ℝ) * 𝒜        q
       else if q ≤ L then (-f'.balance q) * 𝒜        L else (-f'.balance q) * 𝒜        (n / q)) =
      (if f.balance q > 0 then (f.balance q : ℝ) * 𝒜        q
       else if q ≤ L then (-f.balance q) * 𝒜        L
       else (-f.balance q) * 𝒜        (n / q)) := by
    intro q _ hqp
    rw [h_balance_q q hqp]
  have h_term_p : (if f'.balance p > 0 then (f'.balance p : ℝ) * 𝒜        p
      else if p ≤ L then (-f'.balance p) * 𝒜        L else (-f'.balance p) * 𝒜        (n / p)) ≤
      (if f.balance p > 0 then (f.balance p : ℝ) * 𝒜        p
      else if p ≤ L then (-f.balance p) * 𝒜        L else (-f.balance p) * 𝒜        (n / p)) -
      𝒜        (n / p) := by
    rw [h_balance_p]
    split_ifs <;> try linarith
    push_cast
    ring_nf
    norm_num
  have h_sum_term : ∑ q ∈ (n + 1).primesBelow,
      (if f'.balance q > 0 then (f'.balance q : ℝ) * 𝒜        q
       else if q ≤ L then (-f'.balance q) * 𝒜        L
       else (-f'.balance q) * 𝒜        (n / q)) ≤
      ∑ q ∈ (n + 1).primesBelow,
      (if f.balance q > 0 then (f.balance q : ℝ) * 𝒜        q
       else if q ≤ L then (-f.balance q) * 𝒜        L else (-f.balance q) * 𝒜        (n / q)) -
      𝒜        (n / p) := by
    conv_lhs =>
      rw [𝓘                                            hp_mem]
    conv_rhs =>
      rw [𝓘                                            hp_mem]
    have h_rest := 𝒹                rfl fun x hx ↦
      h_sum_q x (𝓮.mp                hx).1
        (fun h ↦ (𝓮.mp                hx).2 (𝔅.mpr                    h))
    linarith
  have h_penalty : (if f'.total_imbalance > 0 then 𝒜        n else 0) ≤
      (if f.total_imbalance > 0 then 𝒜        n else 0) := by
    split_ifs <;> first | linarith | positivity
  have h_score : f'.score L ≤ f.score L := by
    unfold score
    linarith
  exact ⟨f', h_total_imbalance, h_score⟩

/-- Case 2a of `lower_score_3`: If `L > n` and there is a deficit prime, we can add it to reduce
the score. -/
lemma Factorization.lower_score_3_case2a {n : ℕ} (f : Factorization n) (L : ℕ)
    (h_surplus : ∀ p, f.balance p ≤ 0)
    (hf : ∃ p ∈ (n + 1).primesBelow, p ≤ L ∧ f.balance p < 0) (hL_gt_n : L > n) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧ f'.score L ≤ f.score L := by
  obtain ⟨p, hp_mem, hp_le_L, hp_def⟩ := hf
  have hp_le_n : p ≤ n := 𝓓.mp               (mem_primesBelow.mp hp_mem).1
  have hp_pos : 0 < p := (prime_of_mem_primesBelow hp_mem).pos
  have hn_pos : 0 < n := hp_pos.trans_le hp_le_n
  have hp_prime : p.Prime := prime_of_mem_primesBelow hp_mem
  have h_imb : (addFactor f p hp_le_n hp_pos).total_imbalance = f.total_imbalance - 1 := by
    have hM : {p} ≤ deficitMultiset f L := 𝕌.mpr                     <|
      𝔏.mpr                 ⟨p, 𝒢.mpr                 ⟨hp_mem, hp_le_L, hp_def⟩,
        𝓉.mpr                      ⟨(𝓻.mpr              hp_def.ne).ne', rfl⟩⟩
    simpa using addFactor_submultiset_total_imbalance f L h_surplus {p} hM p
      hp_le_n hp_pos (𝕍                       (a := p)).symm
  have h_bal : (addFactor f p hp_le_n hp_pos).balance p = f.balance p + 1 := by
    rw [addFactor_balance, hp_prime.factorization, Finsupp.single_eq_same]; ring
  have h_bal_eq : ∀ q ∈ (n + 1).primesBelow, q ≠ p →
      (addFactor f p hp_le_n hp_pos).balance q = f.balance q := fun q hq hq_ne_p ↦ by
    rw [addFactor_balance, factorization_eq_zero_of_not_dvd, Int.ofNat_zero, add_zero]
    exact fun hdvd ↦
      hq_ne_p ((prime_dvd_prime_iff_eq (prime_of_mem_primesBelow hq) hp_prime).mp hdvd)
  have h_score_sum := score_sum_change f (addFactor f p hp_le_n hp_pos) L p hp_mem hp_le_L hp_def
    h_bal h_bal_eq
  have h_waste := addFactor_waste f p hp_le_n hp_pos
  have h_total_imb_pos : f.total_imbalance > 0 :=
    (𝓻.mpr              hp_def.ne).trans_le
      (𝔄                    (fun q _ ↦ (𝔹          (f.balance q)).zero_le) hp_mem)
  have h_imbalance_penalty :
      (addFactor f p hp_le_n hp_pos).score L ≤ f.score L + 𝒜        (n / p) - 𝒜        L := by
    unfold score at *
    have h_log_n : log (n : ℝ) ≥ 0 := log_nonneg (by exact_mod_cast hn_pos)
    split_ifs at * <;> linarith [h_score_sum, h_waste, h_total_imb_pos]
  refine ⟨addFactor f p hp_le_n hp_pos, ?_, h_imbalance_penalty.trans ?_⟩
  · exact h_imb ▸ sub_lt h_total_imb_pos one_pos
  · rw [add_sub_assoc]
    refine add_le_of_nonpos_right (sub_nonpos_of_le (log_le_log (by positivity) ?_))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
    have h1 : (n : ℝ) * 1 ≤ n * p := by
      exact_mod_cast mul_le_mul_left n <| one_le_iff_ne_zero.mpr hp_pos.ne'
    have h2 : (n : ℝ) * p < L * p := by exact_mod_cast mul_lt_mul_of_pos_right hL_gt_n hp_pos
    linarith

/-- Case 2b of `lower_score_3`: If `L ≤ n` and the product of deficit primes is `> n`,
we can find a submultiset to add that reduces the score. -/
lemma Factorization.lower_score_3_case2b {n : ℕ} (f : Factorization n) (L : ℕ)
    (h_surplus : ∀ p, f.balance p ≤ 0)
    (hf : ∃ p ∈ (n + 1).primesBelow, p ≤ L ∧ f.balance p < 0)
    (h_prod : n < (deficitMultiset f L).prod)
    (hL_le_n : L ≤ n) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧ f'.score L ≤ f.score L := by
  obtain ⟨p₀, hp₀_mem, hp₀_le, hp₀_bal⟩ := hf
  have hp₀ := prime_of_mem_primesBelow hp₀_mem
  obtain ⟨M, hM_sub, hM_lb, hM_ub⟩ := exists_submultiset_prod_between (deficitMultiset f L)
    (hp₀.pos.trans_le hp₀_le) ((hp₀.pos.trans_le hp₀_le).trans_le hL_le_n)
      (fun p hp ↦ (mem_deficitMultiset f L p hp).2) h_prod
  refine ⟨addFactor f M.prod hM_ub (pos_of_ne_zero fun h ↦ by grind), ?_, ?_⟩
  · have h_imb := addFactor_submultiset_total_imbalance f L h_surplus M hM_sub
      M.prod hM_ub (pos_of_ne_zero fun h ↦ by grind) rfl
    refine h_imb ▸ sub_lt ?_ <| card_pos.mpr (by grind)
    exact pos_of_ne_zero fun h ↦
      hp₀_bal.ne <| by
        have := sum_eq_zero_iff.mp h _ hp₀_mem
        grind
  · exact score_le_of_add_submultiset f L M hM_sub M.prod hM_ub (by grind) rfl hM_lb
      (card_pos.mpr (by grind)) <| hp₀.two_le.trans hp₀_le

/-- The clean case of `lower_score_3`, combining the three subcases. -/
lemma Factorization.lower_score_3_clean {n : ℕ} (f : Factorization n) (L : ℕ)
    (h_surplus : ∀ p, f.balance p ≤ 0) (h_deficit_large : ∀ p, f.balance p < 0 → p ≤ L)
    (hf : ∃ p ∈ (n + 1).primesBelow, p ≤ L ∧ f.balance p < 0) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧ f'.score L ≤ f.score L := by
  by_cases h_prod : (deficitMultiset f L).prod ≤ n
  · exact lower_score_3_case1 f L h_surplus h_deficit_large hf h_prod
  by_cases hL_gt_n : n < L
  · exact lower_score_3_case2a f L h_surplus hf hL_gt_n
  · exact lower_score_3_case2b f L h_surplus hf
      (not_le.mp h_prod) (not_lt.mp hL_gt_n)

theorem Factorization.lower_score_3 {n : ℕ} (f : Factorization n) (L : ℕ)
    (hf : ∃ p ∈ (n + 1).primesBelow, p ≤ L ∧ f.balance p < 0) :
    ∃ f' : Factorization n,
      f'.total_imbalance < f.total_imbalance ∧ f'.score L ≤ f.score L := by
  by_cases h1 : ∃ p ∈ (n + 1).primesBelow, f.balance p > 0
  · exact lower_score_1 f L h1
  by_cases h2 : ∃ p ∈ (n + 1).primesBelow, p > L ∧ f.balance p < 0
  · exact lower_score_2 f L h2
  push Not at h1 h2
  refine lower_score_3_clean f L (fun p ↦ ?_) (fun p hp ↦ ?_) hf
  · by_cases hp : p.Prime
    · by_cases hp' : p ≤ n
      · exact h1 p <| mem_primesBelow.mpr ⟨𝔩                 hp', hp⟩
      · have := fun m hm ↦ factorization_eq_zero_of_not_dvd fun h ↦ hp' <| (f.ha m hm).trans'
          (le_of_dvd (f.hpos m hm) h); simp [balance, sum, map_congr rfl this]
    · simp [balance, sum, factorization_eq_zero_of_not_prime _ hp]
  · have hp_prime : p.Prime := of_not_not fun hnp ↦ hp.ne <| by simp [balance, sum,
      factorization_eq_zero_of_not_prime _ hnp]
    exact not_lt.mp fun hpL ↦ hp.not_ge <| h2 p (mem_primesBelow.mpr ⟨𝔩                
      (deficit_implies_le_n f p hp), hp_prime⟩) hpL

theorem Factorization.lowest_score {n : ℕ} (f : Factorization n) (L : ℕ) :
    ∃ f' : Factorization n, f'.total_imbalance = 0 ∧ f'.score L ≤ f.score L := by
  induction h : f.total_imbalance using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    obtain rfl | hk := k.eq_zero_or_pos
    · exact ⟨f, h, le_refl _⟩
    · have step : ∀ g : Factorization n, g.total_imbalance < k →
          ∃ f' : Factorization n, f'.total_imbalance = 0 ∧ f'.score L ≤ g.score L :=
        fun g hg ↦ ih g.total_imbalance (h ▸ hg) g rfl
      have reduce (f₁ : Factorization n) (hlt : f₁.total_imbalance < f.total_imbalance)
          (hle : f₁.score L ≤ f.score L) :
          ∃ f' : Factorization n, f'.total_imbalance = 0 ∧ f'.score L ≤ f.score L :=
        let ⟨f', hbal, hle'⟩ := step f₁ (h ▸ hlt); ⟨f', hbal, hle'.trans hle⟩
      by_cases h1 : ∃ p ∈ (n + 1).primesBelow, f.balance p > 0
      · exact let ⟨f₁, hlt, hle⟩ := lower_score_1 f L h1; reduce f₁ hlt hle
      · by_cases h2 : ∃ p ∈ (n + 1).primesBelow, p > L ∧ f.balance p < 0
        · exact let ⟨f₁, hlt, hle⟩ := lower_score_2 f L h2; reduce f₁ hlt hle
        · have h3 : ∃ p ∈ (n + 1).primesBelow, p ≤ L ∧ f.balance p < 0 := by
            push Not at h1 h2
            by_contra hc
            push Not at hc
            exact hk.ne' <| h ▸ sum_eq_zero fun p hp ↦ by
              have := h1 p hp
              have := if hpL : p ≤ L then hc p hp hpL
                else h2 p hp (lt_of_not_ge hpL)
              omega
          exact let ⟨f₁, hlt, hle⟩ := lower_score_3 f L h3; reduce f₁ hlt hle

theorem Factorization.card_bound {n : ℕ} (f : Factorization n) (L : ℕ) : ∃ f' :
    Factorization n, f'.total_imbalance = 0 ∧ (f'.a.card : ℝ) * (𝒜        n)
      ≤ 𝒜        n.factorial + (f.score L) := by
  obtain ⟨f', hf'_bal, hf'_score⟩ := lowest_score f L
  exact ⟨f', hf'_bal, by rw [waste_eq f' hf'_bal]; linarith [score_eq hf'_bal L]⟩

structure Params where
  n : ℕ
  M : ℕ
  L : ℕ
  hM : M > 1
  hL_pos : L > 0
  hL : n > L * L
  hL' : (n / L : ℕ) > 𝒞         n
  hL'' : 2 ≤ L

def Params.initial (P : Params) : Factorization P.n := {
  a := (replicate P.M (.Ico (P.n - P.n/P.M) P.n)).join.filter
    (fun m ↦ m ∈ (P.n/P.L).smoothNumbers)
  ha := fun m hm ↦ by
    simp only [𝒿                  , mem_join, mem_replicate] at hm
    obtain ⟨⟨_, ⟨_, rfl⟩, hs⟩, _⟩ := hm
    rw [𝔓               , tsub_le_iff_right] at hs
    grind
  hpos := fun m hm ↦ by
    simp only [𝒿                  , mem_join, mem_replicate] at hm
    obtain ⟨_, hsmooth⟩ := hm
    exact pos_of_ne_zero (mem_smoothNumbers.mp hsmooth).1
}

theorem Params.initial.card (P : Params) : P.initial.a.card ≤ P.n := by
  calc 𝓲             (filter (fun m ↦ m ∈ (P.n / P.L).smoothNumbers)
      (replicate P.M (𝓁            (P.n - P.n / P.M) P.n)).join)
    _ ≤ 𝓲             (replicate P.M (𝓁            (P.n - P.n / P.M) P.n)).join :=
        card_le_card (filter_le _ _)
    _ = P.M * 𝓲             (𝓁            (P.n - P.n / P.M) P.n) := by
        rw [card_join, map_replicate, sum_replicate, smul_eq_mul]
    _ = P.M * (P.n - (P.n - P.n / P.M)) := by congr 1; simp [𝓁           ]
    _ = P.M * (P.n / P.M) := by congr 1; exact 𝓰                (div_le_self P.n P.M)
    _ ≤ P.n := mul_div_le P.n P.M

/-- Elements of the initial factorization lie in the interval `[n - n/M, n)`. -/
lemma Params.initial.mem_range (P : Params) (m : ℕ) (hm : m ∈ P.initial.a) :
    P.n - P.n / P.M ≤ m ∧ m < P.n := by
  simp only [initial, 𝒿                  , mem_join, mem_replicate] at hm
  obtain ⟨⟨_, ⟨_, rfl⟩, hs⟩, _⟩ := hm
  exact 𝔓.mp                hs

/-- For elements `m` in the initial factorization, `n/m ≤ (1 - 1/M)⁻¹`. -/
lemma Params.initial.div_le (P : Params) (m : ℕ) (hm : m ∈ P.initial.a) :
    (P.n : ℝ) / m ≤ (1 - 1 / (P.M : ℝ))⁻¹ := by
  have ⟨hlo, hhi⟩ := mem_range P m hm
  have hM_pos : (0 : ℝ) < P.M := 𝓇.mpr            (𝔨                 P.hM)
  have h_denom_pos : 0 < 1 - 1 / (P.M : ℝ) := by
    rw [sub_pos, div_lt_one hM_pos]; exact 𝔭.mpr               P.hM
  have hn_pos : (0 : ℝ) < P.n :=
    𝓇.mpr            (𝓂                  (P.initial.hpos m hm) hhi.le)
  have hlo' : (P.n : ℝ) - P.n / P.M ≤ m := by
    calc (P.n : ℝ) - P.n / P.M ≤ P.n - (P.n / P.M : ℕ) := by gcongr; exact Nat.cast_div_le
      _ = ((P.n - P.n / P.M : ℕ) : ℝ) := by rw [𝔴            (𝓵               ..)]
      _ ≤ m := by exact_mod_cast hlo
  calc (P.n : ℝ) / m ≤ P.n / (P.n - P.n / P.M) := by
        gcongr; rw [sub_pos]; exact div_lt_self hn_pos <| one_lt_cast.mpr P.hM
    _ = P.n / (P.n * (1 - 1 / (P.M : ℝ))) := by rw [mul_sub, mul_one, mul_one_div]
    _ = (1 - 1 / (P.M : ℝ))⁻¹ := by rw [div_mul_eq_div_div, div_self hn_pos.ne', one_div]

theorem Params.initial.waste (P : Params) :
    P.initial.waste ≤ P.n * log (1 - 1/(P.M : ℝ))⁻¹ := by
  unfold Factorization.waste Factorization.sum
  have hM_pos : (0 : ℝ) < P.M := cast_pos.mpr (𝔨                 P.hM)
  have h_denom_pos : 0 < 1 - 1 / (P.M : ℝ) := by
    rw [sub_pos, div_lt_one hM_pos]; exact one_lt_cast.mpr P.hM
  have h_inv_ge_one : 1 ≤ (1 - 1 / (P.M : ℝ))⁻¹ := by
    rw [one_le_inv₀ h_denom_pos]; linarith [one_div_pos.mpr hM_pos]
  have h_each : ∀ m ∈ P.initial.a, log ((P.n : ℝ) / m) ≤ log (1 - 1 / (P.M : ℝ))⁻¹ :=
    fun m hm ↦ log_le_log (div_pos (𝓇.mpr            (𝓂                  (P.initial.hpos m hm)
      (mem_range P m hm).2.le)) (𝓇.mpr            (P.initial.hpos m hm))) (div_le P m hm)
  calc (P.initial.a.map fun (m : ℕ) ↦ log ((P.n : ℝ) / m)).sum
      ≤ P.initial.a.card * log (1 - 1 / (P.M : ℝ))⁻¹ := by
        rw [← nsmul_eq_mul,
          ← 𝕟                 (fun (m : ℕ) ↦ log ((P.n : ℝ) / m)) P.initial.a]
        refine 𝕄                          _ _ fun x hx ↦ ?_
        obtain ⟨m, hm, rfl⟩ := 𝓏.mp                hx
        exact h_each m hm
    _ ≤ P.n * log (1 - 1 / (P.M : ℝ))⁻¹ := by
        gcongr
        · exact 𝒬               h_inv_ge_one
        · exact_mod_cast card P

theorem Params.initial.balance_large_prime_le (P : Params) {p : ℕ} (hp : p ≥ P.n / P.L) :
    P.initial.balance p ≤ 0 := by
  simp only [Factorization.balance, Factorization.sum, initial, sub_nonpos]
  have : (map (fun m ↦ m.factorization p)
      (filter (fun m ↦ m ∈ (P.n / P.L).smoothNumbers)
      (replicate P.M (𝓁            (P.n - P.n / P.M) P.n)).join)).sum = 0 :=
    sum_eq_zero fun x hx ↦ by
      simp only [𝓏               , 𝒿                  ] at hx
      obtain ⟨m, ⟨_, hsmooth⟩, rfl⟩ := hx
      rw [factorization_eq_zero_iff]
      rw [mem_smoothNumbers'] at hsmooth
      grind
  simp [this]

/-- For primes `p > √n`, the `p`-adic valuation of `n!` equals `⌊n/p⌋`. This follows from
Legendre's formula since `p² > n` implies all higher power terms vanish. -/
lemma Params.initial.factorial_factorization_eq_div {n p : ℕ} (hp : p.Prime)
    (h_sqrt : p > 𝒞         n) :
    (n.factorial).factorization p = n / p := by
  have h_legendre : (factorial n).factorization p =
      ∑ k ∈ 𝒦          1 (log p n + 1), n / p ^ k := by
    rw [factorization_def]
    · have := Fact.mk hp; rw [padicValNat_factorial]; simp_all
    · exact hp
  have h_floor_zero : ∀ k ≥ 2, n / p ^ k = 0 := fun k hk ↦ by
    rw [div_eq_of_lt]
    rw [gt_iff_lt, 𝓔            (𝒴               n) (𝒴               p)] at h_sqrt
    norm_cast at *
    nlinarith [𝔙                    hp.one_lt.le hk]
  rcases hlog : log p n with _ | _ | k <;> simp_all only [le_refl, Ico_eq_empty_of_le, sum_empty,
    log_eq_zero_iff, Ico_succ_singleton, 𝔃                   , pow_one, Nat.div_eq_zero_iff]
  · rw [div_eq_of_lt (hlog.resolve_right hp.one_lt.not_ge)]
  · cases h_floor_zero (‹_› + 2) (by linarith) <;> simp_all +decide [log_eq_iff]
    grind

theorem Params.initial.balance_large_prime_ge (P : Params) {p : ℕ}
    (hp : p ≥ P.n / P.L) : P.initial.balance p ≥ -(P.n / p) := by
  have hsum : (P.initial.a.map (·.factorization p)).sum = 0 := sum_eq_zero fun x hx ↦ by
    simp only [𝓏               , initial, 𝒿                  ] at hx
    obtain ⟨m, ⟨_, hsmooth⟩, rfl⟩ := hx
    rw [factorization_eq_zero_iff, mem_smoothNumbers'] at *
    by_cases hprime : p.Prime
    · by_cases hdvd : p ∣ m
      · exact ((hsmooth p hprime hdvd).not_ge hp).elim
      · exact .inr (.inl hdvd)
    · exact .inl hprime
  have hfact : (P.n.factorial.factorization p : ℤ) ≤ P.n / p := by
    rcases eq_or_ne p 0 with rfl | -; · simp
    by_cases hprime : p.Prime
    · have hn_pos : (0 : ℝ) < P.n := by
        have := 𝓂                  (𝓧           P.hL_pos P.hL_pos) P.hL.le
        exact_mod_cast this
      have hL_lt_sqrt : (P.L : ℝ) < 𝒞         P.n := by
        rw [𝓭            (𝒴               _)]; exact_mod_cast by nlinarith [P.hL]
      have hp_gt_sqrt : (p : ℝ) > 𝒞         P.n := calc
        (p : ℝ) ≥ (P.n / P.L : ℕ) := by exact_mod_cast hp
        _ > 𝒞         P.n := P.hL'
      rw [factorial_factorization_eq_div hprime hp_gt_sqrt,
        𝔐                      (by exact_mod_cast hprime.pos)]
      exact_mod_cast 𝔣                   P.n p
    · simp only [Nat.factorization_eq_zero_of_not_prime _ hprime, 𝔲            ]; positivity
  simp only [Factorization.balance, Factorization.sum, hsum, 𝔲            , zero_sub,
    neg_le_neg_iff, hfact]

/-- The number of multiples of `p` in `[A, B)` is at most `⌈(B - A)/p⌉`, computed as
`(B - A + p - 1) / p`. -/
lemma Params.initial.count_multiples_le (A B p : ℕ) (hp : p > 0) :
    (𝒥             (p ∣ ·) (𝒦          A B)).card ≤ (B - A + p - 1) / p := by
  have hsub : 𝒥             (p ∣ ·) (.Ico A B) ⊆ image (p * ·) (.Ico ((A + p - 1) / p)
      ((B + p - 1) / p)) := fun m hm ↦ by
    obtain ⟨k, hk⟩ : ∃ k, m = p * k := by aesop
    simp only [gt_iff_lt, 𝒢                , 𝒩             , mem_image] at *
    exact ⟨k, ⟨le_of_lt_succ <| 𝓨                    <|
      by rw [tsub_lt_iff_left] <;> grind,
      lt_of_succ_le <| le_div_iff_mul_le hp |>.2 <|
        by rw [Nat.le_sub_iff_add_le] <;> grind⟩, hk.symm⟩
  refine (card_le_card hsub).trans ?_
  norm_num [card_image_of_injective _ fun x y hxy ↦ mul_left_cancel₀ hp.ne' hxy, card_Ico]
  rcases le_total B A with h | h <;> simp_all only [div_le_iff_le_mul_add_pred, tsub_le_iff_right]
  · rcases p with _ | _ | p <;> simp_all +arith [Nat.div_eq_of_lt]
    linarith [𝓜               (A + p + 1) (p + 2), 𝓺          (A + p + 1) (by grind : p + 2 > 0)]
  · linarith [div_add_mod (B - A + p - 1) p, mod_lt (B - A + p - 1) hp,
      div_add_mod (A + p - 1) p, mod_lt (A + p - 1) hp, 𝒳                  h,
      𝒳                  (by grind : 1 ≤ p), 𝒳                  (by grind : 1 ≤ B - A + p),
      𝒳                  (by grind : 1 ≤ A + p)]

/-- An auxiliary bound `M · ⌈(n/M)/p⌉ ≤ ⌊n/p⌋ + M`, where the ceiling is computed as
`(n/M + p - 1) / p`. -/
lemma Params.initial.count_bound_aux (n M p : ℕ) (hp : p > 0) :
    M * ((n / M + p - 1) / p) ≤ n / p + M := by
  have h_ceil_le : (n / M + p - 1) / p ≤ n / M / p + 1 :=
    le_of_lt_succ <| 𝓨                    <| by
      linarith [𝒳                  (show 1 ≤ n / M + p from one_le_iff_ne_zero.mpr (by grind)),
        div_add_mod (n / M) p, mod_lt (n / M) hp]
  have h_mul_div : M * (n / M / p) ≤ n / p := by
    rw [𝓢                    ] <;> nlinarith [div_mul_le_self n M, div_mul_le_self (n / M) p]
  nlinarith

/-- For primes `p > √n`, the sum of `p`-adic valuations in the initial factorization is bounded by
`M` times the count of multiples of `p` in `[n - n/M, n)`. -/
lemma Params.initial.sum_valuation_le_M_mul_interval_count (P : Params) {p : ℕ}
    (hp' : (p : ℝ) > 𝒞         P.n) : (P.initial.a.map (·.factorization p)).sum ≤
      P.M * (𝒥             (p ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card := by
  set S := 𝔦             (𝓥                  P.M (𝓁            (P.n - P.n / P.M) P.n))
  have hle : P.initial.a ≤ S := by
    unfold initial
    aesop
  have hval : ∀ m ∈ S, m.factorization p ≤ if p ∣ m then 1 else 0 := fun m hm ↦ by
    have h1 : m.factorization p ≤ 1 := by
      by_cases hm_zero : m = 0
      · simp [hm_zero]
      · have hm_lt : (m : ℝ) < p ^ 2 := by
          have : (m : ℝ) < P.n := by
            simp only [S, 𝕓                , 𝓉                     ] at hm
            obtain ⟨_, ⟨_, rfl⟩, hs₂⟩ := hm
            aesop
          nlinarith [sqrt_nonneg P.n, mul_self_sqrt (cast_nonneg P.n)]
        norm_cast at hm_lt
        exact le_of_not_gt fun h ↦ hm_lt.not_ge <|
          le_of_dvd (pos_of_ne_zero hm_zero) <| dvd_trans (pow_dvd_pow _ h) (ordProj_dvd _ _)
    split_ifs <;> simp_all [factorization_eq_zero_iff]
  have hsub : (P.initial.a.map (·.factorization p)).sum ≤ (S.map (·.factorization p)).sum :=
    𝓯.mp                          hle |>.elim fun k hk ↦ by simp [hk]
  calc (P.initial.a.map (·.factorization p)).sum
      _ ≤ (S.map (·.factorization p)).sum := hsub
      _ ≤ (S.map fun m ↦ if p ∣ m then 1 else 0).sum :=
          𝕂                           _ _ hval
      _ = P.M * (𝒥             (p ∣ ·) (.Ico (P.n - P.n / P.M) P.n)).card := by
          simp only [S, map_join, sum_join, map_replicate, 𝓶                     , smul_eq_mul,
            𝓁           , card_filter, sum_eq_multiset_sum]

theorem Params.initial.balance_medium_prime_le (P : Params) {p : ℕ} (hp : p > 𝒞         P.n) :
    P.initial.balance p ≤ P.M := by
  by_cases hprime : p.Prime
  · have : (P.initial.a.map (·.factorization p)).sum ≤ P.n / p + P.M := by
      calc (P.initial.a.map (·.factorization p)).sum
        _ ≤ P.M * (𝒥             (p ∣ ·) (.Ico (P.n - P.n / P.M) P.n)).card :=
            sum_valuation_le_M_mul_interval_count P hp
        _ ≤ P.M * ((P.n / P.M + p - 1) / p) := mul_le_mul_left _ <| by
            convert count_multiples_le (P.n - P.n / P.M) P.n p hprime.pos using 1
            rw [𝓰                (div_le_self _ _)]
        _ ≤ P.n / p + P.M := by
          have := count_bound_aux P.n P.M p
          grind
    simp only [Factorization.balance, Factorization.sum, factorial_factorization_eq_div hprime hp]
    omega
  · simp_all [Factorization.balance, Factorization.sum]

/-- If `√n < p < n/L` and `p ∣ m` with `0 < m < n`, then `m` is `(n/L)`-smooth. -/
lemma Params.initial.smooth_of_multiple (P : Params) {p m : ℕ} (hp : p > 𝒞         P.n)
    (hps : p < P.n / P.L) (hm : m < P.n) (hm0 : m ≠ 0) (hpm : p ∣ m) :
    m ∈ smoothNumbers (P.n / P.L) := by
  contrapose! hps
  refine le_of_not_gt fun h ↦ hps ?_
  obtain ⟨q, hq, hqm, hqn⟩ : ∃ q, Prime q ∧ q ∣ m ∧ q ≥ P.n / P.L := by
    simp_all [smoothNumbers]
  have : p * q > P.n := by
    rw [gt_iff_lt, 𝓔           ] at hp <;> norm_cast at * <;> nlinarith
  exact absurd (le_of_dvd (pos_of_ne_zero hm0) (Coprime.mul_dvd_of_dvd_of_dvd
    (coprime_comm.mp <| hq.coprime_iff_not_dvd.mpr <| not_dvd_of_pos_of_lt
      (pos_of_ne_zero <| by grind) <| by nlinarith [div_mul_le_self P.n P.L])
        hpm hqm)) (by omega)

/-- For `√n < p` prime and `p ∣ m` with `0 < m < n`,
we have `ν_p(m) = 1` since `p² > n ≥ m`. -/
lemma Params.initial.valuation_eq_one (P : Params) {p m : ℕ} (hp : p.Prime)
    (hp' : p > 𝒞         P.n) (hm : m < P.n) (hm0 : m ≠ 0) (hpm : p ∣ m) :
    m.factorization p = 1 := by
  have : p ^ 2 ∣ m → False := fun h ↦ by
    have := le_of_dvd (pos_of_ne_zero hm0) h
    rw [gt_iff_lt, 𝓔           ] at hp' <;> norm_cast at * <;> grind
  exact le_antisymm (𝔬                fun h ↦
    this <| dvd_trans (pow_dvd_pow _ h) <| ordProj_dvd _ _)
      (𝓊                  <| Finsupp.mem_support_iff.mp <| by aesop)

/-- The interval `[n - n/M, n)` contains at least `⌊n/M⌋/p` multiples of `p`. -/
lemma Params.initial.count_multiples_lower_bound (n M p : ℕ) (hM : M > 0) (hp : p > 0) :
    M * (𝒥             (p ∣ ·) (𝒦          (n - n / M) n)).card + M ≥ n / p := by
  have h1 : (𝒥             (p ∣ ·) (𝒦          (n - n / M) n)).card ≥ (n / M) / p := by
    have hsup : 𝒥             (p ∣ ·) (𝒦          (n - n / M) n) ⊇
        𝔰            (p * ·) (𝒦          ((n - n / M + p - 1) / p)
          ((n + p - 1) / p)) := fun _ hx ↦ by
      simp +zetaDelta only [gt_iff_lt, mem_image, 𝒩             , 𝒢                ,
        tsub_le_iff_right] at *
      obtain ⟨a, ⟨ha₁, ha₂⟩, rfl⟩ := hx
      refine ⟨⟨?_, ?_⟩, by norm_num⟩
      · nlinarith [div_add_mod (n - n / M + p - 1) p, mod_lt (n - n / M + p - 1) hp,
          𝒳                  (div_le_self n M), 𝒳                  (succ_le_of_lt (by omega :
            0 < n - n / M + p))]
      · nlinarith [div_mul_le_self (n + p - 1) p, 𝒳                  (by omega : 1 ≤ n + p)]
    refine le_trans ?_ (𝕶                hsup)
    rw [𝕸                              _ fun _ _ h ↦ mul_left_cancel₀ hp.ne' h]
    simp +arith only [card_Ico, div_le_iff_le_mul_add_pred hp]
    zify
    repeat rw [𝔴           ] <;> push_cast <;> try omega
    · nlinarith [𝔖                     (n + p - 1) p,
        𝔯               (n + p - 1) (by omega : (p : ℤ) ≠ 0),
        𝔧                  (n + p - 1) (by omega : (p : ℤ) > 0),
        𝔖                     (p + (n - n / M) - 1) p,
        𝔯               (p + (n - n / M) - 1) (by omega : (p : ℤ) ≠ 0),
        𝔧                  (p + (n - n / M) - 1) (by omega : (p : ℤ) > 0),
        div_mul_le_self n M]
    · exact div_le_self _ _
    · rw [div_le_iff_le_mul_add_pred hp]
      rcases p with _ | _ | p <;> simp_all [succ_mul]
      nlinarith [div_add_mod (n + (p + 1)) (p + 1 + 1), mod_lt (n + (p + 1)) (by omega :
        p + 1 + 1 > 0), sub_le n (n / M), div_mul_le_self n M]
  have h2 : n / p ≤ M * ((n / M) / p) + M := le_of_lt_succ (𝓨                    <| by
    nlinarith [div_add_mod n M, mod_lt n hM, div_add_mod (n / M) p, mod_lt (n / M) hp])
  exact h2.trans (by gcongr)

/-- For `√n < p < n/L` and `0 < m < n`: smooth `m` has `ν_p(m) = 1` iff `p ∣ m`. -/
lemma Params.initial.valuation_eq_indicator (P : Params) {p m : ℕ} (hp : p.Prime)
    (hp' : p > 𝒞         P.n) (hps : p < P.n / P.L) (hm : m < P.n) (hm0 : m ≠ 0) :
    (if m ∈ smoothNumbers (P.n / P.L) then m.factorization p else 0) =
      if p ∣ m then 1 else 0 := by
  split_ifs with hs hd hd' <;> simp_all only [gt_iff_lt, factorization_eq_zero_iff,
    not_false_eq_true, or_false, or_true]
  · exact valuation_eq_one P hp hp' hm hm0 hd
  · exact hs <| smooth_of_multiple P hp' hps hm hm0 hd'

/-- For `√n < p < n/L`, `∑_{a ∈ initial.a} ν_p(a) = M · #{m ∈ [n-n/M, n) : p ∣ m}`. -/
lemma Params.initial.sum_valuation_eq (P : Params) {p : ℕ} (hp : p.Prime)
    (hp' : p > 𝒞         P.n) (hps : p < P.n / P.L) : (P.initial.a.map (·.factorization p)).sum =
    P.M * (𝒥             (p ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card := by
  have h1 : ∀ m ∈ 𝒦          (P.n - P.n / P.M) P.n, (if m ∈ smoothNumbers (P.n / P.L)
      then m.factorization p else 0) = if p ∣ m then 1 else 0 := fun m hm ↦ by
    by_cases m = 0
    · simp_all only [𝒩             , nonpos_iff_eq_zero]
      exact absurd hm.1
        (𝔉            (𝓃                
          (𝔮               hm.2 (by linarith [P.hM]))))
    · simp_all [valuation_eq_indicator]
  have h2 : (P.initial.a.map (·.factorization p)).sum =
      P.M * ∑ m ∈ 𝒦          (P.n - P.n / P.M) P.n,
        if m ∈ smoothNumbers (P.n / P.L) then m.factorization p else 0 := by
    have : (P.initial.a.map (·.factorization p)).sum =
        (map (fun m ↦ if m ∈ smoothNumbers (P.n / P.L) then m.factorization p else 0)
          (join (replicate P.M (𝒦          (P.n - P.n / P.M) P.n).val))).sum := by
      conv_lhs => rw [show P.initial.a = filter (· ∈ smoothNumbers (P.n / P.L))
          (join (replicate P.M (𝒦          (P.n - P.n / P.M) P.n).val)) from rfl]
      induction (replicate P.M (𝒦          (P.n - P.n / P.M) P.n).val).join
        using 𝓈                  <;> aesop
    simp_all
  simp_all [sum_congr rfl h1]

theorem Params.initial.balance_medium_prime_ge (P : Params) {p : ℕ} (hp : p < P.n / P.L)
    (hp' : p > 𝒞         P.n) : P.initial.balance p ≥ -P.M := by
  by_cases hp_prime : p.Prime
  · have : (P.initial.a.map (·.factorization p)).sum ≥ P.n / p - P.M :=
      (initial.sum_valuation_eq P hp_prime hp' hp).symm ▸ sub_le_of_le_add
        (initial.count_multiples_lower_bound P.n P.M p (by linarith [P.hM]) hp_prime.pos)
    simp only [Factorization.balance, Factorization.sum,
      factorial_factorization_eq_div hp_prime hp']
    omega
  · simp_all [Factorization.balance, Factorization.sum]

/-- The sum of `p`-adic valuations of numbers in an interval equals the sum over `k` of the count of
multiples of `p^k` in that interval. -/
lemma sum_factorization_eq_sum_multiples {A B p : ℕ} (hp : p.Prime) (hA : 0 < A) :
    ∑ m ∈ .Ico A B, m.factorization p =
      ∑ k ∈ .Ico 1 B, ((𝒦          A B).filter (p ^ k ∣ ·)).card := by
  have h_factorization : ∀ m ∈ 𝒦          A B, m.factorization p = ∑ k ∈ .Ico 1 B,
      if p^k ∣ m then 1 else 0 := fun m hm ↦ by
    have hm' : m ≠ 0 := (hA.trans_le (𝒩.mp              hm).1).ne'
    have : (𝒦          1 B).filter (p^· ∣ m) = 𝒦          1 (m.factorization p + 1) := by
      ext k
      simp only [𝒢                , 𝒩             ]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, 𝓓.mpr               <| le_of_not_gt fun h ↦
        pow_succ_factorization_not_dvd hm' hp <| (pow_dvd_pow p h).trans h2⟩,
        fun ⟨h1, h2⟩ ↦
          ⟨⟨h1, (le_of_lt_succ h2).trans_lt
            (factorization_lt p hm') |>.trans_le
            (𝒩.mp              hm).2.le⟩,
            (pow_dvd_pow p (le_of_lt_succ h2)).trans (ordProj_dvd m p)⟩⟩
    simp [sum_boole, this]
  rw [sum_congr rfl h_factorization, sum_comm]
  simp [sum_boole]

private lemma sum_factorization_eq_sum_multiples_log {A B p : ℕ} (hp : p.Prime) (hA : 0 < A) :
    ∑ m ∈ .Ico A B, m.factorization p =
      ∑ k ∈ .Ico 1 (Nat.log p B + 1), ((𝒦          A B).filter (p ^ k ∣ ·)).card := by
  by_cases hB : B = 0
  · simp [hB]
  · have h_zero : ∀ k > Nat.log p B,
        ((𝒦          A B).filter (p ^ k ∣ ·)).card = 0 := fun k hk ↦ by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hdiv ↦ ?_)
      have hx_pos : 0 < x := hA.trans_le (𝒩.mp              hx).1
      exact not_lt.mpr (le_of_dvd hx_pos hdiv) <| (𝒩.mp              hx).2.trans_le
        (lt_pow_of_log_lt hp.one_lt hk).le
    rw [sum_factorization_eq_sum_multiples hp hA]
    rw [← sum_subset (Ico_subset_Ico_right (succ_le_of_lt
      (log_lt_of_lt_pow hB (show B < p ^ B from 𝔫         B (by norm_num)
        fun n ihn ↦ by rw [_root_.pow_succ']; nlinarith [hp.one_lt, ihn]))))]
    aesop

/-- The contribution of the `k`-th power of `p` to the balance is bounded by `M`.
Specifically, `M * count(p^k) ≤ floor(n/p^k) + M`. -/
lemma Params.initial.term_bound (P : Params) {p k : ℕ} (hp : p.Prime) :
    P.M * ((𝒦          (P.n - P.n / P.M) P.n).filter (p ^ k ∣ ·)).card ≤
      P.n / p ^ k + P.M := by
  calc
    _ ≤ P.M * ((P.n / P.M + p ^ k - 1) / p ^ k) := Nat.mul_le_mul_left _ (by
        convert initial.count_multiples_le (P.n - P.n / P.M) P.n (p ^ k) <|
          pow_pos hp.pos k using 1
        rw [𝓰                (div_le_self _ _)])
    _ ≤ P.M * (P.n / P.M / p ^ k + 1) := mul_le_mul_left _
      (by rw [← add_div_right _ <| pow_pos hp.pos k]; exact 𝓩                    <| sub_le ..)
    _ ≤ P.n / p ^ k + P.M := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (le_trans (mul_div_le_mul_div_assoc ..)
          (𝓩                    <| by rw [mul_comm]; exact div_mul_le_self ..)) ..

/-- The sum of valuations in the initial factorization is bounded by `M` times the sum of
valuations in the interval. This is because the initial factorization is a subset of `M` copies
of the interval. -/
lemma Params.initial.sum_valuation_le (P : Params) (p : ℕ) :
    (initial P).sum (fun m ↦ m.factorization p) ≤
      P.M * ∑ m ∈ .Ico (P.n - P.n / P.M) P.n, m.factorization p := by
  have h_subset : P.initial.a ≤ 𝓠             (replicate P.M (𝒦          (P.n - P.n / P.M) P.n))
      (fun s ↦ s.val) := by
    simp only [initial, le_iff_count]
    intro a
    by_cases a ∈ (P.n / P.L).smoothNumbers
    · simp_all only [join, count_filter_of_pos]
      simp only [sum_replicate, count_nsmul, count_bind, map_replicate]
      rfl
    · simp_all [join]
  have h_sum_le : ∀ {s t : Multiset ℕ}, s ≤ t →
      (s.map (fun m ↦ m.factorization p)).sum ≤ (t.map (fun m ↦ m.factorization p)).sum := by
    intro s t hst
    obtain ⟨u, rfl⟩ := 𝓯.mp                          hst
    simp
  calc
    (initial P).sum (fun m ↦ m.factorization p)
        ≤ ((𝓠             (replicate P.M (𝒦          (P.n - P.n / P.M) P.n))
            (fun s ↦ s.val)).map (fun m ↦ m.factorization p)).sum := h_sum_le h_subset
    _ = P.M * ∑ m ∈ .Ico (P.n - P.n / P.M) P.n, m.factorization p := by
      induction P.M with
      | zero => simp [𝓠            ]
      | succ M ih =>
          simp [𝓠            , Nat.succ_mul, add_comm]

theorem Params.initial.balance_small_prime_le (P : Params) {p : ℕ} :
    P.initial.balance p ≤ P.M * (𝒜        P.n) / (𝒜        2) := by
  have h_sum_valuation_le_M_sum_multiples :
      (initial P).sum (fun m ↦ m.factorization p) ≤
        P.M * (∑ m ∈ 𝒦          (P.n - P.n / P.M) P.n, m.factorization p) := by
    exact sum_valuation_le P p
  by_cases hp_prime : Nat.Prime p
  · have h_sum_multiples : ∑ m ∈ 𝒦          (P.n - P.n / P.M) P.n, m.factorization p =
        ∑ k ∈ .Ico 1 (Nat.log p P.n + 1),
          ((𝒦          (P.n - P.n / P.M) P.n).filter (p ^ k ∣ ·)).card := by
      have h_sum_multiples_aux : ∀ m ∈ 𝒦          (P.n - P.n / P.M) P.n, m.factorization p =
          ∑ k ∈ .Ico 1 (Nat.log p P.n + 1), (if p ^ k ∣ m then 1 else 0) := by
        intro m hm
        have h_factorization_eq : m.factorization p =
            ∑ k ∈ .Ico 1 (m.factorization p + 1), 1 := by simp
        rw [h_factorization_eq, ← 𝔞                ]
        refine sum_bij (fun k hk ↦ k) ?_ ?_ ?_ ?_ <;> norm_num
        · refine fun a ha₁ ha₂ ↦
            ⟨⟨ha₁, Nat.le_log_of_pow_le (y := P.n) hp_prime.one_lt ?_⟩, ?_⟩
          · refine le_trans (𝔙                    hp_prime.pos ha₂) ?_
            refine le_trans (le_of_dvd (pos_of_ne_zero (by aesop)) (ordProj_dvd ..)) ?_
            linarith [𝒩.mp              hm]
          · exact dvd_trans (pow_dvd_pow _ ha₂) <| ordProj_dvd ..
        · refine fun b hb₁ hb₂ hb₃ ↦ ⟨hb₁, Nat.le_of_not_gt fun hb₄ ↦
            absurd (dvd_trans (pow_dvd_pow _ hb₄) hb₃) <|
              pow_succ_factorization_not_dvd ?_ hp_prime⟩
          linarith [𝒩.mp              hm, 𝓃                 (show P.n / P.M < P.n from
            div_lt_self (pos_of_ne_zero (by grind)) (by linarith [P.hM]))]
      rw [sum_congr rfl h_sum_multiples_aux, sum_comm]; simp_all
    have h_factorial_factorization : (P.n.factorial.factorization p : ℤ) =
        ∑ k ∈ Ico 1 (log p P.n + 1), (P.n / p ^ k : ℤ) := by
      rw [factorization_def]
      · have := Fact.mk hp_prime
        rw [padicValNat_factorial] <;> aesop
      · assumption
    have h_balance_bound : (P.initial.balance p : ℤ) ≤ ∑ k ∈ .Ico 1 (Nat.log p P.n + 1),
        (P.M * ((𝒦          (P.n - P.n / P.M) P.n).filter (p ^ k ∣ ·)).card -
          (P.n / p ^ k : ℤ)) := by
      simp_all only [Factorization.balance, sum_sub_distrib, ← mul_sum ..,
        tsub_le_iff_right, sub_add_cancel]
      exact_mod_cast h_sum_valuation_le_M_sum_multiples
    have h_term_bound : ∀ k ∈ 𝒦          1 (Nat.log p P.n + 1),
        (P.M * ((𝒦          (P.n - P.n / P.M) P.n).filter (p ^ k ∣ ·)).card -
          (P.n / p ^ k : ℤ)) ≤ P.M :=
      fun k hk ↦ sub_le_iff_le_add'.mpr (mod_cast initial.term_bound P hp_prime (k := k))
    have h_num_terms_bound : (Nat.log p P.n : ℤ) ≤ 𝒜        P.n / 𝒜        p := by
      rw [le_div_iff₀ (log_pos <| 𝔭.mpr               hp_prime.one_lt)]
      simpa using log_le_log (by norm_cast; exact Nat.Prime.pos hp_prime |> fun h ↦ pow_pos h _)
        (show (p ^ Nat.log p P.n : ℝ) ≤ P.n from mod_cast pow_log_le_self p <| by
          linarith [show P.n > 0 from pos_of_ne_zero <| by rintro h; have := P.hL; grind])
    have : 𝒜        p ≥ 𝒜        2 := log_le_log (by norm_num) (mod_cast hp_prime.two_le)
    refine le_trans (𝔗.mpr           h_balance_bound) <|
      le_trans (𝔗.mpr           <| sum_le_sum h_term_bound) ?_
    norm_num [mul_div_assoc, mul_comm] at *
    gcongr
    exact h_num_terms_bound.trans (div_le_div_of_nonneg_left (log_nonneg <|
      mod_cast Nat.one_le_iff_ne_zero.mpr <| by rintro h; have := P.hL; grind)
        (log_pos <| by norm_num) this)
  · field_simp
    rw [show P.initial.balance p = 0 from ?_] <;> norm_num
    · exact mul_nonneg (cast_nonneg _) <| log_natCast_nonneg _
    · simp_all [Factorization.balance]

/-- If `p` is a small prime (`L < p ≤ √n`) and `m` is in the
initial interval and divisible by `p`,
then `m` is `(n/L)`-smooth. -/
lemma Params.initial.smooth_of_dvd_small_prime (P : Params) {p m : ℕ} (hp : p ≤ 𝒞         P.n)
    (hpL : p > P.L) (hm : m ∈ 𝒦          (P.n - P.n / P.M) P.n) (hpm : p ∣ m) :
    m ∈ (P.n / P.L).smoothNumbers := by
  by_contra h_not_smooth
  have hm_ne_zero : m ≠ 0 := by
    intro h
    rw [𝒩             , h, nonpos_iff_eq_zero, Nat.sub_eq_zero_iff_le] at hm
    nlinarith [div_mul_le_self P.n P.M, P.hM, P.hL_pos, P.hL, P.hL']
  obtain ⟨q, hq_prime, hq_div, hq_ge⟩ : ∃ q, q.Prime ∧ q ∣ m ∧ q ≥ P.n / P.L := by
    simp only [smoothNumbers] at h_not_smooth
    simp_all
  have hp_div_mq : p ∣ m / q := by
    refine dvd_div_of_mul_dvd <| Coprime.mul_dvd_of_dvd_of_dvd
      (hq_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_) hq_div hpm
    rw [le_sqrt (cast_nonneg _) (cast_nonneg _)] at hp
    norm_cast at hp
    nlinarith [le_of_dvd (lt_trans P.hL_pos hpL) h, div_add_mod P.n P.L, mod_lt P.n P.hL_pos]
  have hm_gt_n : P.n < m := by
    rw [(𝔢                   hq_div).symm]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul hq_ge <| lt_of_lt_of_le hpL <| le_of_dvd (div_pos
      (le_of_dvd (pos_of_ne_zero hm_ne_zero) hq_div) hq_prime.pos) hp_div_mq)
    nlinarith only [div_add_mod P.n P.L, mod_lt P.n (pos_of_ne_zero
      (by linarith [P.hL_pos] : P.L ≠ 0)), P.hL_pos, P.hL]
  linarith [𝒩.mp              hm]

/-- For a small prime `p`, the sum of `p`-adic valuations in the initial factorization equals `M`
times the sum over `k` of the count of multiples of `p^k` in the interval. -/
lemma Params.initial.sum_valuation_eq_small (P : Params) {p : ℕ} (hp : p.Prime)
    (hp_le : p ≤ 𝒞         P.n) (hp_gt : p > P.L) :
    (P.initial.a.map (·.factorization p)).sum =
    P.M * ∑ k ∈ 𝒦          1 (Nat.log p P.n + 1),
      (𝒥             (p^k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card := by
  have h_sum_factorizations : (P.initial.a.map (·.factorization p)).sum =
      P.M * (∑ m ∈ 𝒦          (P.n - P.n / P.M) P.n, m.factorization p) := by
    have h_sum_smooth : (P.initial.a.map (·.factorization p)).sum =
        P.M * (∑ m ∈ filter (fun m ↦ m ∈ smoothNumbers (P.n / P.L))
          (Ico (P.n - P.n / P.M) P.n), m.factorization p) := by
      simp only [initial, join, sum_replicate, sum_filter, filter_nsmul]
      simp only [𝓳             , sum_const_zero, add_zero]
      induction P.M with
      | zero => simp_all
      | succ n ih =>
        simp_all only [gt_iff_lt, add_smul, one_smul, 𝓐               , sum_add, succ_mul]
        congr! 1
        rw [𝕖                 ]
        induction n with
        | zero => simp_all
        | succ n' ih' =>
          simp_all only [𝕁                 , smul_eq_mul, succ_mul]
          congr! 1
    rw [h_sum_smooth, sum_filter_of_ne]
    intro m hm hmp
    specialize hmp
    contrapose! hmp
    simp_all +decide only [𝒩             , factorization_eq_zero_iff, false_or]
    refine Or.inl fun h ↦ hmp <| initial.smooth_of_dvd_small_prime P hp_le (by grind)
      (𝒩.mpr              ⟨by grind, by grind⟩) h
  rw [h_sum_factorizations]
  congr 1
  exact sum_factorization_eq_sum_multiples_log hp
    (𝓃                 (div_lt_self (by nlinarith [P.hL, P.hL_pos] : 0 < P.n) P.hM))

/-- The balance of a small prime `p` is at least `-M * floor(log_p n)`. -/
lemma Params.initial.balance_ge_neg_M_mul_log (P : Params) {p : ℕ} (hp : p.Prime)
    (hp_le : p ≤ 𝒞         P.n) (hp_gt : p > P.L) :
    P.initial.balance p ≥ - (P.M * (Nat.log p P.n) : ℤ) := by
  have := Fact.mk hp
  rw [Factorization.balance, Factorization.sum, initial.sum_valuation_eq_small P hp hp_le hp_gt,
    factorization_def _ hp, padicValNat_factorial]
  · simp only [cast_mul, cast_sum, Int.natCast_ediv, cast_pow, ge_iff_le, neg_le_sub_iff_le_add]
    calc
      _ ≤ ∑ k ∈ Ico 1 (Nat.log p P.n + 1), ((P.M : ℤ) *
          (𝒥             (p^k ∣ ·) (Ico (P.n - P.n / P.M) P.n)).card + P.M) :=
        sum_le_sum fun k _ ↦ by
          exact_mod_cast initial.count_multiples_lower_bound P.n P.M (p^k)
            (by linarith [P.hM]) (pow_pos hp.pos _)
      _ = _ := by simp [sum_add_distrib, mul_sum, mul_comm]
  · exact lt_succ_self _

theorem Params.initial.balance_small_prime_ge (P : Params) {p : ℕ} (hp : p ≤ 𝒞         P.n)
    (hp' : p > P.L) : P.initial.balance p ≥ - P.M * (𝒜        P.n) / (𝒜        2) := by
  have h_bound_ℝ : (P.initial.balance p : ℝ) ≥ -(P.M * (𝒜        P.n / 𝒜        p)) := by
    refine le_trans (b := - (P.M * (Nat.log p P.n : ℝ))) ?_ ?_
    · gcongr
      have h_p_gt_1 : 1 < p := lt_of_le_of_lt (succ_le_of_lt P.hL_pos) hp'
      have hn_pos : 0 < P.n := by
        refine pos_iff_ne_zero.mpr fun h ↦ ?_
        simp only [h, CharP.cast_eq_zero, 𝕻             , cast_nonpos] at hp
        linarith [hp, hp', P.hL_pos]
      rw [le_div_iff₀ (log_pos (by exact_mod_cast lt_of_le_of_lt (succ_le_of_lt P.hL_pos) hp'))]
      nth_rw 1 [← 𝓅           ]
      exact log_le_log (by positivity) <|
        by norm_cast; exact pow_log_le_self p (𝔉            hn_pos)
    norm_cast
    by_cases hp_prime : p.Prime
    · simpa using initial.balance_ge_neg_M_mul_log P hp_prime hp hp'
    · simp only [cast_mul, Factorization.balance, hp_prime, not_false_eq_true,
        factorization_eq_zero_of_not_prime, CharP.cast_eq_zero, sub_zero]
      rw [neg_le_iff_add_nonneg']
      positivity
  exact le_trans (by
    rw [mul_div]; ring_nf; gcongr; norm_cast; linarith [P.hL_pos]) h_bound_ℝ

/-- The factorization consisting of `M` copies of `[n - n/M, n)`, without filtering for smooth
numbers. -/
def Params.initial_full (P : Params) : Factorization P.n where
  a := (replicate P.M (𝒦          (P.n - P.n / P.M) P.n).val).join
  ha m hm := by
    simp only [mem_join] at *
    obtain ⟨s, hs₁, hs₂⟩ := hm
    rw [eq_of_mem_replicate hs₁] at hs₂
    exact (𝒩.mp              hs₂).2.le
  hpos m hm := by
    simp_all only [join, sum_replicate, mem_nsmul, mem_val, 𝒩             , tsub_le_iff_right]
    nlinarith [div_mul_le_self P.n P.M, P.hM]

/-- The set of numbers in `[n - n/M, n)` that are not `(n/L)`-smooth. -/
def Params.rough_set (P : Params) : Finset ℕ :=
  (𝒦          (P.n - P.n / P.M) P.n).filter (· ∉ (P.n / P.L).smoothNumbers)

/-- The balance of `initial_full` at prime `p` is `M` times the sum of valuations in the interval,
minus the valuation of `n!`. -/
lemma Params.initial_full_balance_eq (P : Params) (p : ℕ) :
    (initial_full P).balance p =
      (P.M : ℤ) * (∑ m ∈ 𝒦          (P.n - P.n / P.M) P.n, (m.factorization p : ℤ)) -
        (P.n.factorial.factorization p : ℤ) := by
  simp_all [Factorization.balance, Factorization.sum, initial_full]

/-- The number of multiples of `p^k` in `[n - n/M, n)` times `M` is at least `n / p^k - M`. -/
lemma Params.initial.count_multiples_lower_bound_pow (n M p k : ℕ) (hM : M > 0) (hp : p > 0) :
    M * (filter (p ^ k ∣ ·) (𝒦          (n - n / M) n)).card + M ≥ n / p ^ k :=
  initial.count_multiples_lower_bound n M (p ^ k) hM <| pow_pos hp _

/-- The term-wise bound `M · Cₖ - ⌊n/p^k⌋ ≥ -M`. -/
lemma Params.initial_full_term_bound (P : Params) (p k : ℕ) (hp : p > 0) :
    (P.M : ℤ) * (filter (p ^ k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card -
      (P.n / p ^ k : ℤ) ≥ -P.M := by
  have := initial.count_multiples_lower_bound_pow P.n P.M p k (by linarith [P.hM]) hp
  have h : (P.n / p ^ k : ℤ) ≤ P.M * (filter (p ^ k ∣ ·)
      (𝒦          (P.n - P.n / P.M) P.n)).card + P.M := ToInt.of_le rfl rfl this
  linarith

/-- The sum of valuations in `[n - n/M, n)` equals
`∑ k ∈ [1, log_p n], #{m ∈ I | p^k ∣ m}`. -/
lemma Params.initial_full_sum_valuation_eq (P : Params) (p : ℕ) (hp : p.Prime) :
    ∑ m ∈ 𝒦          (P.n - P.n / P.M) P.n, (m.factorization p : ℤ) =
    ∑ k ∈ 𝒦          1 (Nat.log p P.n + 1),
      ((filter (p ^ k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card : ℤ) := by
  by_cases hPn : P.n = 0
  · simp_all
  · have h_zero : ∀ k > log p P.n,
        (filter (p ^ k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card = 0 :=
      fun k hk ↦ card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hdiv ↦ by
        have hx_pos : 0 < x := pos_of_ne_zero fun h ↦ by
          rw [𝒩             , h] at hx
          exact not_lt.mpr hx.1 (𝓃                 (div_lt_self hx.2 P.hM))
        exact not_lt.mpr (le_of_dvd hx_pos hdiv) <| (𝒩.mp              hx).2.trans_le
          (lt_pow_of_log_lt hp.one_lt hk).le)
    rw_mod_cast [sum_factorization_eq_sum_multiples]
    · rw [← sum_subset (Ico_subset_Ico_right (succ_le_of_lt
        (log_lt_of_lt_pow hPn (show P.n < p ^ P.n from 𝔫         P.n (by norm_num)
          fun n ihn ↦ by rw [_root_.pow_succ']; nlinarith [hp.one_lt, ihn]))))]
      aesop
    · assumption
    · exact 𝓃                 (div_lt_self (pos_of_ne_zero hPn) P.hM)

/-- The balance of `initial_full` is at least `-M · log n / log 2`. -/
lemma Params.initial_full_balance_ge (P : Params) (p : ℕ) (hp : p.Prime) :
    (initial_full P).balance p ≥ -P.M * 𝒜        P.n / 𝒜        2 := by
  have h_balance : (initial_full P).balance p = P.M * (∑ k ∈ 𝒦          1 (Nat.log p P.n + 1),
    ((filter (p ^ k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card : ℤ)) -
      (∑ k ∈ 𝒦          1 (Nat.log p P.n + 1), (P.n / p ^ k : ℤ)) := by
    convert initial_full_balance_eq P p using 1
    congr! 2
    · exact (initial_full_sum_valuation_eq P p hp).symm
    · rw [factorization_def]
      · have := Fact.mk hp; rw [padicValNat_factorial] <;> aesop
      · assumption
  have h_term : ∀ k ∈ 𝒦          1 (log p P.n + 1),
      (P.M : ℤ) * ((filter (p ^ k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card : ℤ) -
      (P.n / p ^ k : ℤ) ≥ -P.M := fun k _ ↦ initial_full_term_bound P p k hp.pos
  have h_sum : (P.M : ℤ) * (∑ k ∈ 𝒦          1 (log p P.n + 1),
      ((filter (p ^ k ∣ ·) (𝒦          (P.n - P.n / P.M) P.n)).card : ℤ)) -
      (∑ k ∈ 𝒦          1 (log p P.n + 1), (P.n / p ^ k : ℤ)) ≥ -P.M * log p P.n := by
    simpa [mul_comm, mul_sum, sum_mul] using sum_le_sum h_term
  have hn_pos : P.n > 0 := by nlinarith [P.hL, P.hL_pos]
  have h_log : (log p P.n : ℝ) ≤ 𝒜        P.n / 𝒜        2 := by
    rw [le_div_iff₀ (log_pos one_lt_two), ← 𝓅           ]
    gcongr
    norm_cast
    exact (pow_le_pow_left' hp.two_le _).trans (Nat.pow_log_le_self _ hn_pos.ne')
  simp_all only [𝒩             , 𝒷                   , ge_iff_le, neg_le_sub_iff_le_add,
    and_imp, neg_mul, 𝔶           , 𝔷           , 𝓚               , 𝔵           ]
  rw [div_le_iff₀ (by positivity)] at *
  rw [le_div_iff₀ (log_pos (by norm_num))] at h_log
  norm_num [← @𝔗           ℝ] at *
  nlinarith [𝓎            one_lt_two]

/-- The balance of `initial` equals that of `initial_full` minus `M` times the sum of valuations
in `rough_set`. -/
lemma Params.initial_balance_eq (P : Params) (p : ℕ) :
    P.initial.balance p = (initial_full P).balance p -
      (P.M : ℤ) * ∑ m ∈ rough_set P, (m.factorization p : ℤ) := by
  unfold Factorization.balance rough_set
  simp only [initial, initial_full]
  unfold Factorization.sum
  simp only [cast_multiset_sum, 𝔔               , 𝔁                  , map_join, map_replicate,
    sum_join, sum_map_val, sum_replicate, smul_eq_mul, cast_mul, cast_sum, sum_filter, ite_not]
  induction P.M with
  | zero => simp_all only [Nat.div_zero, tsub_zero, le_refl, Ico_eq_zero_of_le, replicate_zero,
    join_zero, filter_zero, 𝕔                , sum_zero, zero_sub, CharP.cast_eq_zero,
    Ico_eq_empty_of_le, sum_empty, mul_zero]
  | succ M ih =>
    simp_all only [replicate_succ, join_cons, filter_add, 𝓐               , sum_add, cast_add,
      cast_one, add_mul, one_mul]
    rw [show (𝔛               (· ∈ (P.n / P.L).smoothNumbers)
        (𝓥                  M (𝓁            (P.n - P.n / (M + 1)) P.n)).join) =
        𝔦             (𝓥                  M (𝔛               (· ∈ (P.n / P.L).smoothNumbers)
        (𝓁            (P.n - P.n / (M + 1)) P.n))) from ?_]
    · simp_all only [mul_sum, sum_ite, sum_const_zero, zero_add, sub_eq_iff_eq_add, map_join,
      map_replicate, sum_join, sum_replicate, Int.nsmul_eq_mul]
      simp only [add_comm, sub_eq_add_neg, filter_not, 𝕱                   , sum_sdiff_eq_sub,
        add_assoc, neg_add_rev, neg_neg, add_left_comm, add_neg_cancel, zero_add,
        add_neg_cancel_left]
      rw [← 𝕭             ]
      congr
    · rw [𝕜                   , 𝕕                     ]

/-- If `m` is in the rough set, it has a prime factor `q ≥ n / L`. -/
lemma Params.exists_large_prime_of_rough (P : Params) (m : ℕ) (hm : m ∈ rough_set P) :
    ∃ q, q.Prime ∧ q ≥ P.n / P.L ∧ q ∣ m := by
  have h_not_smooth : m ∉ (P.n / P.L).smoothNumbers :=
    (𝒢.mp                 hm).2
  rw [mem_smoothNumbers'] at h_not_smooth
  push Not at h_not_smooth
  obtain ⟨q, hq_prime, hq_dvd, hq_ge⟩ := h_not_smooth
  exact ⟨q, hq_prime, hq_ge, hq_dvd⟩

/-- If a prime `q ≥ n / L` divides `m < n`, then its valuation in `m` is `1`. -/
lemma Params.valuation_eq_one_of_large_prime (P : Params) (m q : ℕ) (hm : m < P.n)
    (hm_pos : m ≠ 0) (hq : q.Prime) (hq_ge : q ≥ P.n / P.L) (hdiv : q ∣ m) :
    m.factorization q = 1 := by
  have hq_sq_gt_m : q ^ 2 > m := by
    have hq_gt_sqrt_n : q > 𝒞         P.n := P.hL'.trans_le (Nat.cast_le.mpr hq_ge)
    rw [gt_iff_lt, 𝓔           ] at hq_gt_sqrt_n <;> norm_cast at * <;> nlinarith
  exact le_antisymm (𝔬                fun h ↦ not_le.mpr hq_sq_gt_m <|
    le_of_dvd (pos_of_ne_zero hm_pos) <| dvd_trans (pow_dvd_pow _ h) <|
      ordProj_dvd m q) (𝓊                  <| Finsupp.mem_support_iff.mp <| by aesop)

/-- Any `m` in the rough set can be written as `q * k` where `q` is a prime `≥ n / L` and
`k ≤ L`, with `m.factorization q = 1`. -/
lemma Params.rough_set_structure (P : Params) (m : ℕ) (hm : m ∈ rough_set P) :
    ∃ q k, q.Prime ∧ q ≥ P.n / P.L ∧ k ≤ P.L ∧ m = q * k ∧ m.factorization q = 1 := by
  obtain ⟨q, hq_prime, hq_ge, hq_div⟩ := exists_large_prime_of_rough P m hm
  use q
  have hk_le : m / q ≤ P.L := by
    have h_div : m ≤ P.n - 1 :=
      Nat.le_sub_one_of_lt (𝒩.mp              (𝒢.mp                 hm |>.1) |>.2)
    have h_div' : m / q ≤ (P.n - 1) / q := 𝓩                    h_div
    refine le_trans h_div' (Nat.le_of_lt_succ ?_)
    rw [Nat.div_lt_iff_lt_mul hq_prime.pos, tsub_lt_iff_left] <;>
      nlinarith [𝓜               P.n P.L, 𝓺          P.n P.hL_pos, P.hL]
  refine ⟨m / q, hq_prime, hq_ge, hk_le, (𝔢                   hq_div).symm, ?_⟩
  have hm_pos : m ≠ 0 := by
    intro h
    simp only [h, rough_set, 𝒢                , 𝒩             , nonpos_iff_eq_zero] at hm
    have : P.n - P.n / P.M > 0 := 𝓃                 (𝔮               (by linarith) P.hM)
    omega
  exact valuation_eq_one_of_large_prime P m q
    (𝒩.mp              (𝒢.mp                 hm |>.1) |>.2) hm_pos hq_prime hq_ge hq_div

/-- The prime factor `q ≥ n / L` of an element of `rough_set`,
chosen via `rough_set_structure`. -/
noncomputable def Params.rough_q (P : Params) (m : ℕ) : ℕ :=
  if h : m ∈ rough_set P then (rough_set_structure P m h).choose else 0

/-- The cofactor `k ≤ L` of an element of `rough_set`, chosen via `rough_set_structure`. -/
noncomputable def Params.rough_k (P : Params) (m : ℕ) : ℕ :=
  if h : m ∈ rough_set P then (rough_set_structure P m h).choose_spec.choose else 0

/-- Properties of `rough_q` and `rough_k`: the prime `q` satisfies `q ≥ n / L`, the cofactor `k`
satisfies `k ≤ L`, we have `m = q * k`, and `m.factorization q = 1`. -/
lemma Params.rough_qk_prop (P : Params) (m : ℕ) (h : m ∈ rough_set P) :
    let q := rough_q P m
    let k := rough_k P m
    q.Prime ∧ q ≥ P.n / P.L ∧ k ≤ P.L ∧ m = q * k ∧ m.factorization q = 1 := by
  simp only [rough_q, rough_k, dif_pos h]
  exact (rough_set_structure P m h).choose_spec.choose_spec

/-- The cardinality of `rough_set` is at most `π(n) * L`. -/
lemma Params.rough_set_card_le (P : Params) :
    (rough_set P).card ≤ (𝒲                 P.n) * P.L := by
  have h_struct : ∀ m ∈ rough_set P,
      ∃ q k, q.Prime ∧ q ≥ P.n / P.L ∧ k ≤ P.L ∧ m = q * k ∧ m.factorization q = 1 :=
    fun m hm => rough_set_structure P m hm
  have h_subset : rough_set P ⊆ 𝔰            (fun p : ℕ × ℕ => p.1 * p.2)
      (𝕪              (𝒥             Nat.Prime (𝒵          1 P.n)) (𝒵          1 P.L)) := by
    intro m hm
    obtain ⟨q, k, hq, hq', hk, rfl, _⟩ := h_struct m hm
    exact 𝕯.mpr                ⟨(q, k), 𝕮.mpr                 
      ⟨𝒢.mpr                 ⟨𝒻.mpr              ⟨hq.pos, by
        have := 𝒩.mp              (𝒢.mp                 hm |>.1)
        nlinarith [𝓊                  (show k ≠ 0 from by aesop)]⟩, hq⟩,
      𝒻.mpr              ⟨𝓊                  (by aesop), hk⟩⟩, rfl⟩
  refine le_trans (𝔑                   h_subset) (le_trans 𝕹                    ?_)
  erw [𝕵                  , 𝒲                , Nat.primeCounting', Nat.count_eq_card_filter_range]
  simp only [𝕩                  , Nat.card_Icc, add_tsub_cancel_right]
  have h1 : 𝒥             Nat.Prime (𝒵          1 P.n) =
      𝒥             Nat.Prime (𝒵          0 P.n) := by
    ext p
    simp only [𝒢                , 𝒻             ]
    constructor <;> intro ⟨⟨hl, hr⟩, hp⟩
    · exact ⟨⟨𝓑           _, hr⟩, hp⟩
    · exact ⟨⟨hp.one_le, hr⟩, hp⟩
  have h2 : 𝒥             Nat.Prime (𝒦          0 (P.n + 1)) =
      𝒥             Nat.Prime (𝒵          0 P.n) := by congr 1
  rw [h1, h2, mul_comm]

/-- For `m ∈ rough_set` and `p ≤ L`, `vₚ(m) = vₚ(k)`. -/
lemma Params.rough_valuation_eq_k_valuation (P : Params) (m : ℕ) (hm : m ∈ rough_set P)
    (p : ℕ) (hp : p ≤ P.L) : m.factorization p = (rough_k P m).factorization p := by
  set q := rough_q P m
  set k := rough_k P m
  have hp_ne_q : p ≠ q := by
    have := rough_qk_prop P m hm
    have := this.2.1
    rw [ge_iff_le, Nat.div_le_iff_le_mul_add_pred] at this <;> norm_num at *
    · have := P.hL'
      rw [gt_iff_lt, 𝓔           ] at this <;> norm_cast at * <;>
        nlinarith [div_add_mod P.n P.L, mod_lt P.n P.hL_pos, P.hL]
    · exact P.hL_pos
  have := rough_qk_prop P m hm
  rw [this.2.2.2.1, 𝓣                    ] <;> norm_num [this.1.ne_zero, hp_ne_q]
  · simp +zetaDelta only [ne_eq, ge_iff_le, Nat.add_eq_right] at *
    rw [this.1.factorization]
    norm_num [hp_ne_q]
  · exact 𝔉            (𝓊                  fun h => by
      have := this.2.2.2.1; simp_all +singlePass)

/-- For `m ∈ rough_set` and `p ≤ L`, `vₚ(m) ≤ logₚ L`. -/
lemma Params.rough_valuation_le_log (P : Params) (m : ℕ) (hm : m ∈ rough_set P) (p : ℕ)
    (hp : p ≤ P.L) (hp_prime : p.Prime) : m.factorization p ≤ Nat.log p P.L := by
  have hk_le_L : rough_k P m ≤ P.L := (rough_qk_prop P m hm).2.2.1
  have h_val_k_le_log_p_L : (rough_k P m).factorization p ≤ Nat.log p P.L := by
    by_cases h : rough_k P m = 0
    · simp_all
    · exact le_log_of_pow_le hp_prime.one_lt <|
        le_trans (le_of_dvd (pos_of_ne_zero h) (ordProj_dvd ..)) hk_le_L
  convert h_val_k_le_log_p_L using 1
  exact rough_valuation_eq_k_valuation P m hm p hp

/-- The sum of valuations of `p` in `rough_set` is at most `π(n) * L * logₚ L`. -/
lemma Params.rough_valuation_sum_le (P : Params) (p : ℕ) (hp : p ≤ P.L) (hp_prime : p.Prime) :
    ∑ m ∈ rough_set P, m.factorization p ≤ primeCounting P.n * P.L * log p P.L := by
  have h_card : (rough_set P).card ≤ primeCounting P.n * P.L := rough_set_card_le P
  have h_val : ∀ m ∈ rough_set P, m.factorization p ≤ Nat.log p P.L :=
    fun m a ↦ rough_valuation_le_log P m a p hp hp_prime
  exact le_trans (sum_le_sum h_val) (by simpa using mul_le_mul_right _ h_card)

/-- Since `p ≥ 2` and `L ≥ 1`, `logₚ L < L`, so `L - logₚ L ≥ 1`. -/
lemma Params.L_sub_log_ge_one (P : Params) (p : ℕ) (hp : p.Prime) :
    (P.L : ℝ) - log p P.L ≥ 1 := by
  refine le_tsub_of_add_le_left ?_
  norm_cast
  exact log_lt_of_lt_pow (by linarith [P.hL_pos]) (𝔫         P.L (by grind) fun n ihn ↦ by
    rw [pow_succ']; nlinarith [hp.one_lt, ihn])

/-- `π(n) ≥ log n` for `n ≥ 2`. -/
lemma Params.primeCounting_ge_log (n : ℕ) (hn : n ≥ 2) :
    (n.primeCounting : ℝ) ≥ 𝒜        n := by
  have h_prod_le : ∀ k : ℕ, 𝒲                 (2 ^ k) ≥ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      obtain ⟨p, hp_prime, hp_bounds⟩ : ∃ p, p.Prime ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1) := by
        obtain ⟨p, hp₁, hp₂⟩ := bertrand (2 ^ k) (by positivity)
        exact ⟨p, hp₁, by linarith, by rw [_root_.pow_succ']; linarith⟩
      rw [primeCounting] at *
      rw [primeCounting', count_eq_card_filter_range] at *
      refine le_trans (succ_le_succ ih) (𝕷                   ?_)
      norm_num [𝕨                 , 𝕧                ]
      exact ⟨fun x hx₁ hx₂ => ⟨by linarith, hx₂⟩,
        p, by linarith, hp_prime, fun hx₃ => by linarith⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) :=
    ⟨log 2 n, pow_le_of_le_log (ne_zero_of_lt hn)
        (log_anti_left (h_prod_le (succ 1)) (h_prod_le 2)),
      lt_pow_of_log_lt (one_lt_two) (Nat.lt_add_of_pos_right (h_prod_le (succ 0)))⟩
  have h_pi_ge_k : primeCounting n ≥ k := le_trans (h_prod_le k) (monotone_primeCounting hk.1)
  have h_log_le : 𝒜        n ≤ (k + 1) * 𝒜        2 := by
    rw [← 𝕿             zero_lt_two]
    gcongr
    norm_cast
    linarith [pow_succ' 2 k]
  have h_k_ge_5 : 5 ≤ k → (k + 1) * 𝒜        2 ≤ k := fun hk => by
    have := 𝔟                 
    norm_num1 at *
    nlinarith [show (k : ℝ) ≥ 5 by norm_cast]
  by_cases hk_ge_5 : 5 ≤ k
  · exact le_trans h_log_le (le_trans (h_k_ge_5 hk_ge_5) (mod_cast h_pi_ge_k))
  · interval_cases k <;> norm_num at *
    · grind
    · rcases hk with ⟨hk₁, hk₂⟩; interval_cases n <;> norm_num at *
      · exact le_trans log_two_lt_d9.le
          (by norm_num; linarith [show (primeCounting 2 : ℝ) ≥ 1 by exact_mod_cast h_pi_ge_k])
      · rw [show primeCounting 3 = 2 by rfl]; norm_num
        linarith [log_le_sub_one_of_pos zero_lt_three]
    · rcases hk with ⟨hk₁, hk₂⟩; interval_cases n <;> norm_num at *
      · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓅           ]; norm_num
        exact le_trans (mul_le_mul_of_nonneg_left log_two_lt_d9.le zero_le_two)
          (by norm_num; linarith [show (primeCounting 4 : ℝ) ≥ 2 by exact_mod_cast h_pi_ge_k])
      · rw [show (primeCounting 5 : ℝ) = 3 by norm_cast]
        have := log_two_lt_d9; norm_num at *
        linarith [log_le_sub_one_of_pos (show 0 < 5 / 4 by norm_num)]
      · rw [show primeCounting 6 = 3 by rfl]; norm_num
        have := log_two_lt_d9; have := log_lt_sub_one_of_pos zero_lt_three
        norm_num at *
        linarith
      · rw [show primeCounting 7 = 4 by rfl]; norm_num
        linarith [LogTables.log_7_lt]
    · grw [h_log_le, log_two_lt_d9, ← h_pi_ge_k]; norm_num
    · grw [h_log_le, log_two_lt_d9, ← h_pi_ge_k]; norm_num

/-- `π(n) * L * (L - logₚ L) ≥ log n * (1 / log 2 - 1)`. -/
lemma Params.balance_inequality_aux (P : Params) (p : ℕ) (hp_prime : p.Prime) :
    (P.n.primeCounting : ℝ) * P.L * (P.L - Nat.log p P.L) ≥
      𝒜        P.n * (1 / 𝒜        2 - 1) := by
  have h_pi : (P.n).primeCounting ≥ 𝒜        P.n := by
    have := primeCounting_ge_log P.n (show 2 ≤ P.n from ?_)
    · exact this
    · nlinarith [P.hL_pos, P.hL, P.hL'.le]
  have h1 : (1 / 𝒜        2 - 1) ≤ 1 := by
    rw [div_sub_one, div_le_iff₀] <;>
      nlinarith [log_two_gt_d9, log_le_sub_one_of_pos zero_lt_two]
  have h2 := L_sub_log_ge_one P p hp_prime
  have h3 : (0 : ℝ) ≤ P.n.primeCounting := by positivity
  exact le_trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))
    (by nlinarith [mul_le_mul_of_nonneg_left h2 h3])

theorem Params.initial.balance_tiny_prime_ge (P : Params) {p : ℕ} (hp : p ≤ P.L) :
    P.initial.balance p ≥ -P.M * 𝒜        P.n - P.M * P.L ^ 2 * primeCounting P.n := by
  have h_full := initial_full_balance_ge P
  by_cases hprime : p.Prime
  · have h_eq := initial_balance_eq P p
    have h_sum := rough_valuation_sum_le P p hp hprime
    have h_aux := balance_inequality_aux P p hprime
    simp_all only [neg_mul, div_eq_mul_inv, ge_iff_le, one_mul, 𝔶           , 𝔷           ,
      𝓚               , 𝔵           , tsub_le_iff_right]
    norm_num [← @Int.cast_inj ℝ] at *
    nlinarith [h_full p hprime,
      (by norm_cast : (∑ m ∈ rough_set P, (m.factorization p : ℕ) : ℝ) ≤
        P.n.primeCounting * P.L * Nat.log p P.L),
      𝓎            one_lt_two, mul_inv_cancel₀
          (ne_of_gt (log_pos one_lt_two))]
  · simp only [Factorization.balance, hprime, not_false_eq_true,
      factorization_eq_zero_of_not_prime,
      CharP.cast_eq_zero, sub_zero, 𝓚               ,
      neg_mul, ge_iff_le, tsub_le_iff_right]
    exact le_trans (neg_nonpos_of_nonneg (by positivity)) (by positivity)

private lemma Params.initial.score_bound_aux_balanced (P : Params)
    (hImb : P.initial.total_imbalance = 0) :
    (if P.initial.total_imbalance > 0 then 𝒜        P.n else 0) +
    ∑ p ∈ (P.n + 1).primesBelow,
      (if P.initial.balance p > 0 then (P.initial.balance p : ℝ) * 𝒜        p
       else if p ≤ P.L then -(P.initial.balance p : ℝ) * 𝒜        P.L
       else -(P.initial.balance p : ℝ) * 𝒜        (P.n / p)) ≤
    ∑ _ ∈ 𝒥             (·.Prime) (𝒪          (P.n / P.L)), P.M * 𝒜        P.n +
    (∑ _ ∈ 𝒥             (·.Prime) (𝒪          ⌊(𝒞         P.n)⌋₊),
        P.M * 𝒜        P.n * 𝒜        P.n / 𝒜        2 +
    (∑ p ∈ 𝒥             (·.Prime) (𝒵          (P.n / P.L) P.n),
        (P.n / p) * 𝒜        (P.n / p) +
    ∑ _ ∈ 𝒥             (·.Prime) (𝒪          P.L),
        (P.M * 𝒜        P.n + P.M * P.L^2 * primeCounting P.n) * 𝒜        P.L)) := by
  have hbal : ∀ x ∈ (P.n + 1).primesBelow, P.initial.balance x = 0 := fun x hx ↦
    Int.natAbs_eq_zero.mp
      (𝓬                               
        (fun _ _ ↦ 𝓑           _) |>.mp hImb x hx)
  have hImb' : ¬(P.initial.total_imbalance > 0) := by omega
  simp only [hImb', ite_false, zero_add]
  have : ∑ p ∈ (P.n + 1).primesBelow,
      (if P.initial.balance p > 0 then (P.initial.balance p : ℝ) * 𝒜        p
       else if p ≤ P.L then -(P.initial.balance p : ℝ) * 𝒜        P.L
       else -(P.initial.balance p : ℝ) * 𝒜        (P.n / p)) = 0 :=
    𝓪                  fun x hx ↦ by simp [hbal x hx]
  rw [this]
  have hn1 : (1 : ℝ) ≤ P.n := by
    exact_mod_cast 𝓂                 
      (𝓧           P.hL_pos P.hL_pos) P.hL.le
  have hlogn := 𝒬               hn1
  exact add_nonneg
    (𝓌                 fun _ _ ↦ mul_nonneg (𝒴               _) hlogn)
    (add_nonneg
      (𝓌                 fun _ _ ↦
        div_nonneg (mul_nonneg (mul_nonneg (𝒴               _) hlogn) hlogn)
          (𝒬               one_le_two))
      (add_nonneg
        (𝓌                 fun p hp ↦
          mul_nonneg (div_nonneg (𝒴               _) (𝒴               _))
            (𝒬               ((le_div_iff₀
              (𝓇.mpr            (𝒢.mp                 hp).2.pos)).mpr
              (by simpa using (show (p : ℝ) ≤ P.n from by
                exact_mod_cast
                  (𝒻.mp              (𝒢.mp                 hp).1).2)))))
        (𝓌                 fun _ _ ↦ mul_nonneg
          (add_nonneg (mul_nonneg (𝒴               _) hlogn)
            (mul_nonneg (mul_nonneg (𝒴               _) (sq_nonneg _)) (𝒴               _)))
          (𝒬               (by exact_mod_cast P.hL_pos)))))

private lemma Params.initial.score_bound_aux_imbalanced (P : Params)
    (hImb : P.initial.total_imbalance > 0) :
    (if P.initial.total_imbalance > 0 then 𝒜        P.n else 0) +
    ∑ p ∈ (P.n + 1).primesBelow,
      (if P.initial.balance p > 0 then (P.initial.balance p : ℝ) * 𝒜        p
       else if p ≤ P.L then -(P.initial.balance p : ℝ) * 𝒜        P.L
       else -(P.initial.balance p : ℝ) * 𝒜        (P.n / p)) ≤
    ∑ _ ∈ 𝒥             (·.Prime) (𝒪          (P.n / P.L)), P.M * 𝒜        P.n +
    (∑ _ ∈ 𝒥             (·.Prime) (𝒪          ⌊(𝒞         P.n)⌋₊),
        P.M * 𝒜        P.n * 𝒜        P.n / 𝒜        2 +
    (∑ p ∈ 𝒥             (·.Prime) (𝒵          (P.n / P.L) P.n),
        (P.n / p) * 𝒜        (P.n / p) +
    ∑ _ ∈ 𝒥             (·.Prime) (𝒪          P.L),
        (P.M * 𝒜        P.n + P.M * P.L^2 * primeCounting P.n) * 𝒜        P.L)) := by
  classical
  set L := P.L with hL_def
  set n := P.n with hn_def
  set M := P.M with hM_def
  have Mbnd : 1 < M := by simp [P.hM, M]
  have hL_pos : 0 < L := by simp [P.hL_pos, L]
  have hLbnd : L * L < n := by simp [P.hL, L, n]
  have h2 := @Params.initial.balance_large_prime_le P
  have h3 := @Params.initial.balance_large_prime_ge P
  have h4 := @Params.initial.balance_medium_prime_le P
  have h5 := @Params.initial.balance_medium_prime_ge P
  have h6 := @Params.initial.balance_small_prime_le P
  have h7 := @Params.initial.balance_small_prime_ge P
  have h8 := @Params.initial.balance_tiny_prime_ge P
  change ∀ {p : ℕ}, n / L ≤ p → P.initial.balance p ≤ 0 at h2
  change ∀ {p : ℕ}, n / L ≤ p → -(↑n / ↑p) ≤ P.initial.balance p at h3
  change ∀ {p : ℕ}, √n < p → P.initial.balance p ≤ M at h4
  change ∀ {p : ℕ}, p < n / L → √n < p → -M ≤ P.initial.balance p at h5
  change ∀ {p : ℕ}, P.initial.balance p ≤ M * 𝒜        n / 𝒜        2 at h6
  change ∀ {p : ℕ}, ↑p ≤ √n → L < p →
    -M * 𝒜        n / 𝒜        2 ≤ (P.initial.balance p) at h7
  change ∀ {p : ℕ}, p ≤ L → -M * 𝒜        n - M * L ^ 2 * n.primeCounting
    ≤ (P.initial.balance p) at h8
  have hL' : 𝒞         n < (n / L : ℕ) := by simp [P.hL', L, n]
  have hL_lt_NL : L < n / L := by
    have hL_lt_sqrt : (L : ℝ) < 𝒞         n := by
      rw [𝓭            (by positivity)]
      ring_nf at hLbnd
      exact_mod_cast hLbnd
    exact_mod_cast hL_lt_sqrt.trans hL'
  simp only [gt_iff_lt, hImb, ↓reduceIte, neg_mul, sum_const, nsmul_eq_mul, ge_iff_le]
  set g : ℕ → ℝ := fun x =>
    if 0 < P.initial.balance x then (P.initial.balance x : ℝ) * 𝒜        (x : ℝ)
    else if x ≤ L then -((P.initial.balance x : ℝ) * 𝒜        (L : ℝ))
    else -((P.initial.balance x : ℝ) * 𝒜        ((n : ℝ) / (x : ℝ)))
  have split_sum {f : ℕ → ℝ} :
      ∑ p ∈ (n + 1).primesBelow, f p =
        ∑ p ∈ (n + 1).primesBelow with p ≤ L, f p +
        ∑ p ∈ (n + 1).primesBelow with L < p ∧ (p : ℝ) ≤ 𝒞         n, f p +
        ∑ p ∈ (n + 1).primesBelow with 𝒞         n < ((p : ℕ) : ℝ) ∧ p < n / L, f p +
        ∑ p ∈ (n + 1).primesBelow with n / L ≤ p, f p := by
    have step1 : ∑ p ∈ (n + 1).primesBelow, f p =
        ∑ p ∈ (n + 1).primesBelow with p ≤ L, f p +
        ∑ p ∈ (n + 1).primesBelow with L < p, f p := by
      rw [← 𝓆                                    _ (· ≤ L) f]
      congr 1
      apply 𝒹                _ (fun _ _ => rfl)
      ext p; simp
    have step2 : ∑ p ∈ (n + 1).primesBelow with L < p, f p =
        ∑ p ∈ (n + 1).primesBelow with L < p ∧ (p : ℝ) ≤ 𝒞         n, f p +
        ∑ p ∈ (n + 1).primesBelow with L < p ∧ 𝒞         n < (p : ℝ), f p := by
      rw [← 𝓆                                   
        (((n + 1).primesBelow).filter (L < ·)) (fun p => (p : ℝ) ≤ 𝒞         n) f]
      simp only [𝔈                   ]
      congr 1
      apply 𝒹                _ (fun _ _ => rfl)
      ext p; simp only [𝒢                , not_le]
    have step3 : ∑ p ∈ (n + 1).primesBelow with L < p ∧ 𝒞         n < (p : ℝ), f p =
        ∑ p ∈ (n + 1).primesBelow with 𝒞         n < ((p : ℕ) : ℝ) ∧ p < n / L, f p +
        ∑ p ∈ (n + 1).primesBelow with n / L ≤ p, f p := by
      rw [← 𝓆                                   
        (((n + 1).primesBelow).filter (fun p => L < p ∧ 𝒞         n < (p : ℝ)))
        (fun p => p < n / L) f]
      simp only [𝔈                   ]
      congr 1
      · apply 𝒹                _ (fun _ _ => rfl)
        ext p; simp only [𝒢                ]
        constructor
        · rintro ⟨hmem, ⟨-, hsq⟩, hle⟩; exact ⟨hmem, hsq, hle⟩
        · rintro ⟨hmem, hsq, hle⟩
          exact ⟨hmem, ⟨by
            have hL_lt_sqrt : (L : ℝ) < √↑n := by
              rw [𝓭            (by positivity)]
              ring_nf at hLbnd
              exact_mod_cast hLbnd
            exact_mod_cast hL_lt_sqrt.trans hsq, hsq⟩, hle⟩
      · apply 𝒹                _ (fun _ _ => rfl)
        ext p
        simp only [𝒢                ]
        constructor
        · rintro ⟨hmem, ⟨-, -⟩, hnot_lt⟩
          exact ⟨hmem, by
            push Not at hnot_lt
            exact hnot_lt⟩
        · rintro ⟨hmem, hge⟩
          refine ⟨hmem, ⟨?_, ?_⟩, ?_⟩
          · exact lt_of_lt_of_le hL_lt_NL hge
          · calc √↑n < ↑(n / L) := by exact hL'
                  _ ≤ ↑p := by exact_mod_cast hge
          · exact not_lt.mpr hge
    rw [step1, step2, step3]
    ring
  rw [split_sum (f := g)]
  simp only [ge_iff_le]
  set A1 : ℝ := ∑ x ∈ (n + 1).primesBelow with x ≤ L, g x
  set A2 : ℝ :=
    ∑ x ∈ (n + 1).primesBelow with L < x ∧ (x : ℝ) ≤ 𝒞         (n : ℝ), g x
  let A3prop : ℕ → Prop := fun x ↦ ((𝒞         (n : ℝ) < (x : ℝ)) ∧ (x < n / L))
  set A3 : ℝ := ∑ x ∈ (n + 1).primesBelow with A3prop x, g x
  set A4 : ℝ := ∑ x ∈ (n + 1).primesBelow with n / L ≤ x, g x
  set NoverL_primes : ℕ := #({x ∈ 𝒪          (n / L) | Nat.Prime x}) with hNoverL_primes
  set sqrtN_primes : ℕ :=
    #({x ∈ 𝒪          ⌊𝒞         ↑n⌋₊ | Nat.Prime x}) with hsqrtN_primes
  set L_primes      : ℕ := #({x ∈ 𝒪          L | Nat.Prime x}) with hL_primes
  set RHS1 : ℝ := (↑NoverL_primes) * (↑M * 𝒜        ↑n) with hRHS1
  set RHS2 : ℝ :=
    (↑sqrtN_primes) * (↑M * 𝒜        ↑n * 𝒜        ↑n / 𝒜        2) with hRHS2
  set RHS3 : ℝ :=
      (∑ p ∈ 𝒵          (n / L) n with Nat.Prime p,
        ↑n / ↑p * 𝒜        (↑n / ↑p)) with hRHS3
  set RHS4 : ℝ :=
      (↑L_primes) *
        ((↑M * 𝒜        ↑n + ↑M * ↑L ^ 2 * ↑n.primeCounting) * 𝒜        ↑L) with hRHS4
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast 𝓂                  (𝓧           hL_pos hL_pos) hLbnd.le
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.one_le_of_lt (lt_trans (𝓧           hL_pos hL_pos) hLbnd)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast Mbnd.le
  have hM_nn : (0 : ℝ) ≤ M := by linarith
  have hlogn_nn : 0 ≤ 𝒜        (n : ℝ) := 𝒬               hn1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
  have hlogL_nn : 0 ≤ 𝒜        (L : ℝ) := 𝒬               hL1
  have hL_le_NL : L ≤ n / L := 𝓢                     hL_pos |>.mpr (by linarith)
  have h3_real : ∀ x : ℕ, 0 < x → n / L ≤ x → -(n : ℝ) / x ≤ P.initial.balance x := by
    intro x xpos hx
    have := h3 hx
    rw [show -(n : ℝ) / ↑x = -(↑n / ↑x) by ring]
    rw [neg_le] at this ⊢
    rw [le_div_iff₀ (by exact_mod_cast xpos)]
    rw [𝔐                      (by exact_mod_cast xpos)] at this
    exact_mod_cast this
  have hA1 : A1 ≤ RHS4 := by
    apply le_trans _ (le_refl RHS4)
    rw [hRHS4]
    apply le_trans (𝓹                        _ _ ((M * 𝒜        n +
        M * L^2 * n.primeCounting) * 𝒜        L) _)
    · simp only [nsmul_eq_mul, L_primes]
      gcongr
      intro q hq
      simp only [𝒢                , 𝓋             ] at hq ⊢
      have := hq.1
      simp only [primesBelow, 𝒢                , 𝒯               , 𝒷                   ] at this
      refine ⟨hq.2, this.2⟩
    · intro x hx
      simp only [𝒢                , primesBelow, 𝒯               ] at hx
      simp only [g]
      split_ifs with hpos hle
      · have hbal_le : (P.initial.balance x : ℝ) ≤ M * 𝒜        n / 𝒜        2 :=
          by exact_mod_cast h6
        have hlogx_le : 𝒜        x ≤ 𝒜        L := by
          apply 𝒶              
          · norm_cast; exact Nat.Prime.pos hx.1.2
          · exact_mod_cast hx.2
        calc (P.initial.balance x : ℝ) * 𝒜        x
            ≤ (M * 𝒜        n / 𝒜        2) * 𝒜        L :=
              mul_le_mul hbal_le hlogx_le (by positivity) (by positivity)
          _ ≤ (M * 𝒜        n + M * L^2 * n.primeCounting) * 𝒜        L := by
              refine mul_le_mul ?_ (by simp) (by positivity) (by positivity)
              have haux := balance_inequality_aux P 2 𝔱            
              have hlog2 : 𝒜        2 ≤ 1 := 𝖂                          two_pos |>.trans
                (by norm_num)
              rw [show ↑M * 𝒜        ↑n + ↑M * ↑L ^ 2 * ↑n.primeCounting =
                ↑M * (𝒜        ↑n + ↑L ^ 2 * ↑n.primeCounting) by ring]
              rw [show M * 𝒜        ↑n / 𝒜        2 = M * (𝒜        ↑n / 𝒜        2)
                by ring]
              apply mul_le_mul (by simp) ?_ (by positivity) (by positivity)
              calc _ = 𝒜        ↑n * (1 / 𝒜        2 - 1) + 𝒜        n := by ring
                   _ ≤ ↑n.primeCounting * ↑L * (↑L - ↑(Nat.log 2 L)) + 𝒜        n := by
                    gcongr
                   _ ≤ 𝒜        ↑n + ↑L ^ 2 * ↑n.primeCounting := by
                    ring_nf
                    gcongr
                    conv =>
                      enter [2]
                      equals (0 : ℝ) + n.primeCounting * L^2 => ring
                    gcongr
                    simp only [Left.neg_nonpos_iff]
                    positivity
      · have hbal_ge : -(M * 𝒜        n + M * L^2 * n.primeCounting) ≤
            (P.initial.balance x : ℝ) := by
              linarith [h8 (p := x) hx.2]
        rw [show -((P.initial.balance x) * 𝒜        L) =
          (-(P.initial.balance x)) * 𝒜        L by ring]
        apply mul_le_mul (by linarith) (by simp) (by positivity) (by positivity)
      · omega
  have hA2 : A2 ≤ RHS2 := by
    rw [hRHS2]
    apply le_trans (𝓹                        _ _
      (↑M * 𝒜        ↑n * 𝒜        ↑n / 𝒜        2) _)
    · simp only [nsmul_eq_mul, sqrtN_primes]
      gcongr
      intro x hx
      simp only [𝒢                , 𝓋             , 𝒢                ] at hx ⊢
      have := hx.1
      simp only [primesBelow, 𝒢                , 𝒯               , 𝒷                   ] at this
      exact ⟨Nat.le_floor hx.2.2, this.2⟩
    · intro x hx
      simp only [primesBelow, 𝒢                , 𝒯               , 𝒷                   ] at hx
      dsimp [g]
      split_ifs with hpos
      · have hlogx : 𝒜        x ≤ 𝒜        n := 𝒶               (by exact_mod_cast hx.1.2.pos)
          (by exact_mod_cast hx.1.1)
        calc (P.initial.balance x : ℝ) * 𝒜        x
            ≤ (M * 𝒜        n / 𝒜        2) * 𝒜        n :=
              mul_le_mul h6 hlogx (by positivity) (by positivity)
          _ = M * 𝒜        n * 𝒜        n / 𝒜        2 := by ring
      · have := hx.2.1
        linarith
      · have hbal_ge := h7 hx.2.2 (by exact_mod_cast hx.2.1)
        have hneg_bal : -(P.initial.balance x : ℝ) ≤ M * 𝒜        n / 𝒜        2 := by
          have : -M * 𝒜        n / 𝒜        2 = -(M * 𝒜        n / 𝒜        2) := by ring
          linarith
        have hx_pos : (0 : ℝ) < x := by exact_mod_cast hx.1.2.pos
        have hx_le_n : (x : ℝ) ≤ n := by exact_mod_cast hx.1.1
        have hnp_ge1 : 1 ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx_pos]; linarith
        have hlog_np_nn : 0 ≤ 𝒜        (n / x) := 𝒬               hnp_ge1
        have hlog_np : 𝒜        ((n : ℝ) / x) ≤ 𝒜        n :=
          𝒶               (by linarith) (div_le_self (by linarith) (by norm_cast; omega))
        calc -(↑(P.initial.balance x) * 𝒜        (↑n / ↑x))
            = (-↑(P.initial.balance x)) * 𝒜        (↑n / ↑x) := by ring
          _ ≤ (M * 𝒜        n / 𝒜        2) * 𝒜        n :=
              mul_le_mul hneg_bal hlog_np hlog_np_nn (by positivity)
          _ = M * 𝒜        n * 𝒜        n / 𝒜        2 := by ring
  have hA4 : A4 ≤ RHS3 := by
    rw [hRHS3]
    have hA4_pointwise : ∀ x ∈ (n + 1).primesBelow.filter (fun x => n / L ≤ x),
        g x ≤ (↑n / ↑x) * 𝒜        (↑n / ↑x) := by
      intro x hx
      simp only [𝒢                , primesBelow, 𝒯               , 𝒷                   ] at hx
      have hx_ge_NL : n / L ≤ x := hx.2
      have hx_le_n : x ≤ n := hx.1.1
      have hx_prime : x.Prime := hx.1.2
      have hx_pos : 0 < x := hx_prime.pos
      have hx_pos' : (0 : ℝ) < x := by exact_mod_cast hx_pos
      have hbal_le : P.initial.balance x ≤ 0 := h2 hx_ge_NL
      have hbal_not_pos : ¬ 0 < P.initial.balance x := by exact not_lt.mpr hbal_le
      have hx_gt_L : L < x := lt_of_lt_of_le hL_lt_NL hx_ge_NL
      have hx_not_le_L : ¬ x ≤ L := by exact not_le.mpr hx_gt_L
      simp only [g, hbal_not_pos, hx_not_le_L, ↓reduceIte, ge_iff_le]
      have hneg_bal : -(P.initial.balance x : ℝ) ≤ (n : ℝ) / x := by
        simpa [neg_div] using neg_le_neg (h3_real x hx_pos hx_ge_NL)
      have hlog_np_nn : 0 ≤ 𝒜        ((n : ℝ) / x) := by
        apply 𝒬              
        rw [le_div_iff₀ hx_pos']
        simpa [one_mul] using (show (x : ℝ) ≤ n by exact_mod_cast hx_le_n)
      have hmul := mul_le_mul_of_nonneg_right hneg_bal hlog_np_nn
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hA4_le' :
        A4 ≤ ∑ x ∈ (n + 1).primesBelow.filter (fun x => n / L ≤ x),
          (↑n / ↑x) * 𝒜        (↑n / ↑x) := by
      simpa [A4] using 𝓍                 hA4_pointwise
    have hset :
        (n + 1).primesBelow.filter (fun x => n / L ≤ x) =
          𝒥             Nat.Prime (𝒵          (n / L) n) := by
      ext x
      simp [primesBelow, _root_.and_assoc, _root_.and_left_comm, _root_.and_comm]
    simpa [hset] using hA4_le'
  have hA3log : 𝒜        ↑n + A3 ≤ RHS1 := by
    have hgA3 : ∀ x ∈ (n + 1).primesBelow.filter (fun x => A3prop x),
        g x ≤ ↑M * 𝒜        ↑n := by
      intro x hx
      simp only [𝒢                , primesBelow, 𝒢                ,
        𝒯               , 𝒷                   , A3prop] at hx
      have hx_le_n : x ≤ n := hx.1.1
      have hx_prime : x.Prime := hx.1.2
      have hx_sqrt : 𝒞         n < x := hx.2.1
      have hx_lt : x < n / L := hx.2.2
      have hbal_le : (P.initial.balance x : ℝ) ≤ M := by exact_mod_cast h4 hx_sqrt
      have hbal_ge : -(↑M : ℝ) ≤ P.initial.balance x := by exact_mod_cast h5 hx_lt hx_sqrt
      have hneg_bal : -(P.initial.balance x : ℝ) ≤ M := by linarith
      have hx_ge1 : (1 : ℝ) ≤ x := by exact_mod_cast hx_prime.one_le
      have hlog_div_nn : 0 ≤ 𝒜        (↑n / ↑x) := by
        apply 𝒬              
        rw [le_div_iff₀ (by positivity)]
        simpa [one_mul] using (show (x : ℝ) ≤ n by exact_mod_cast hx_le_n)
      have hlog_div : 𝒜        (↑n / ↑x) ≤ 𝒜        ↑n :=
        𝒶               (by positivity) (div_le_self (by linarith) hx_ge1)
      have hlogx : 𝒜        x ≤ 𝒜        n :=
        𝒶               (by linarith) (by exact_mod_cast hx_le_n)
      simp only [g]
      split_ifs with hpos hle
      · exact mul_le_mul hbal_le hlogx (by positivity) (by positivity)
      · exfalso
        have hL_lt_sqrt : (L : ℝ) < 𝒞         n := by
          rw [𝓭            (by positivity)]
          ring_nf at hLbnd
          exact_mod_cast hLbnd
        exact absurd (by exact_mod_cast hle : (x : ℝ) ≤ L)
          (not_le.mpr (hL_lt_sqrt.trans hx_sqrt))
      · rw [show  -(↑(P.initial.balance x) * 𝒜        (↑n / ↑x))
          = (-↑(P.initial.balance x)) * 𝒜        (↑n / ↑x) by ring]
        apply mul_le_mul (by linarith) hlog_div hlog_div_nn (by positivity)
    have hA3_sum : A3 ≤ ((n + 1).primesBelow.filter (fun x => A3prop x)).card *
        (↑M * 𝒜        ↑n) := by
      simp only [A3]
      calc ∑ x ∈ (n + 1).primesBelow.filter (fun x => A3prop x), g x
          ≤ ∑ _ ∈ (n + 1).primesBelow.filter (fun x => A3prop x), ↑M * 𝒜        ↑n :=
            𝓍                 hgA3
        _ = _ := by simp [𝔥               , nsmul_eq_mul]
    have hlogn : 𝒜        ↑n ≤ ↑M * 𝒜        ↑n := by
      nlinarith [hlogn_nn, hM_ge1]
    have hL2 : 2 ≤ L := P.hL''
    have h2_le_NL : 2 ≤ n / L := le_trans hL2 hL_le_NL
    have h2_not_A3 : ¬ A3prop 2 := by
      simp only [A3prop, not_and, not_lt]
      intro h
      rw [𝓔            (by positivity) (by positivity)] at h
      norm_num at h
      rw [Nat.div_le_iff_le_mul (by positivity)]
      omega
    have h2_in_NoverL : 2 ∈ ({x ∈ 𝒪          (n / L) | Nat.Prime x} : Finset ℕ) := by
      simp [𝒢                , 𝓋             , h2_le_NL, 𝔱            ]
    have hcard : ((n + 1).primesBelow.filter (fun x => A3prop x)).card + 1 ≤ NoverL_primes := by
      have hA3_sub : (n + 1).primesBelow.filter (fun x => A3prop x) ⊆
          {x ∈ 𝒪          (n / L) | Nat.Prime x} \ {2} := by
        intro x hx
        simp only [𝒢                , primesBelow, 𝒢                ,
          𝒯               , 𝒷                   , A3prop] at hx
        simp only [𝓮               , 𝒢                , 𝓋             , 𝔅                   ]
        exact ⟨⟨𝔊            hx.2.2, hx.1.2⟩, by
          intro hx2
          exact h2_not_A3 (hx2 ▸ hx.2)⟩
      have hsub2 : ({2} : Finset ℕ) ⊆ {x ∈ 𝒪          (n / L) | Nat.Prime x} := by
        simp [h2_in_NoverL]
      have hcard_sdiff : ({x ∈ 𝒪          (n / L) | Nat.Prime x} \ {2}).card + 1 ≤
          NoverL_primes := by
        dsimp only [NoverL_primes]
        rw [← 𝕴                                  hsub2]
        simp only [𝕳                    , le_refl]
      linarith [𝔑                   hA3_sub, hcard_sdiff]
    calc 𝒜        ↑n + A3
        ≤ ↑M * 𝒜        ↑n +
          ((n + 1).primesBelow.filter (fun x => A3prop x)).card * (↑M * 𝒜        ↑n) := by
            linarith [hA3_sum, hlogn]
      _ = (((n + 1).primesBelow.filter (fun x => A3prop x)).card + 1 : ℕ) *
          (↑M * 𝒜        ↑n) := by push_cast; ring
      _ ≤ ↑NoverL_primes * (↑M * 𝒜        ↑n) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = RHS1 := by simp [RHS1]
  linarith [hA1, hA2, hA3log, hA4]

theorem Params.initial.score_bound (P : Params) :
    P.initial.score P.L ≤ P.n * log (1 - 1 / (P.M : ℝ))⁻¹ +
      ∑ _ ∈ 𝒥             (·.Prime) (𝒪          (P.n / P.L)), P.M * 𝒜        P.n +
      ∑ _ ∈ 𝒥             (·.Prime) (𝒪          ⌊(𝒞         P.n)⌋₊),
        P.M * 𝒜        P.n * 𝒜        P.n / 𝒜        2 +
      ∑ p ∈ 𝒥             (·.Prime) (𝒵          (P.n / P.L) P.n),
        (P.n / p) * 𝒜        (P.n / p) +
      ∑ _ ∈ 𝒥             (·.Prime) (𝒪          P.L),
        (P.M * 𝒜        P.n + P.M * P.L^2 * primeCounting P.n) * 𝒜        P.L := by
  simp only [Factorization.score]
  have := Params.initial.waste P
  rcases Nat.eq_zero_or_pos P.initial.total_imbalance with h | h
  · have := score_bound_aux_balanced P h; linarith
  · have := score_bound_aux_imbalanced P h; linarith

theorem Params.initial.bound_score_1 (ε : ℝ) (hε : ε > 0) :
    ∀ᶠ M in .atTop, ∀ P : Params,
      P.M = M → P.n * log (1 - 1 / (P.M : ℝ))⁻¹ ≤ ε * P.n := by
  have h_tendsto : Filter.Tendsto
      (fun M : ℕ ↦ log (1 - 1 / (M : ℝ))⁻¹) .atTop (nhds 0) := by
    have : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / M) .atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have : Filter.Tendsto (fun M : ℕ ↦ 1 - 1 / (M : ℝ)) .atTop (nhds 1) := by
      simpa only [one_div, sub_zero] using tendsto_const_nhds.sub this
    have : Filter.Tendsto (fun M : ℕ ↦ (1 - 1 / (M : ℝ))⁻¹) .atTop (nhds 1) := by
      simpa using this.inv₀ one_ne_zero
    have h : Filter.Tendsto (fun x : ℝ ↦ log x) (nhds 1) (nhds 0) := by
      simpa [ContinuousAt, log_one] using continuousAt_log (x := (1 : ℝ)) one_ne_zero
    exact h.comp this
  rw [Metric.tendsto_atTop] at h_tendsto
  obtain ⟨N, hN⟩ := h_tendsto ε hε
  filter_upwards [𝒱                          N] with M hM P hPM
  rcases eq_or_ne P.n 0 with hn | hn
  · simp [hn]
  have hM_pos : (0 : ℝ) < M := cast_pos.mpr (zero_lt_of_lt <| hPM ▸ P.hM)
  have h_one_sub_pos : 0 < 1 - 1 / (M : ℝ) := by
    rw [sub_pos, div_lt_one hM_pos]; exact one_lt_cast.mpr <| hPM ▸ P.hM
  have h_inv_ge_one : 1 ≤ (1 - 1 / (M : ℝ))⁻¹ := by
    rw [one_le_inv_iff₀]; exact ⟨h_one_sub_pos, by linarith [div_nonneg one_pos.le hM_pos.le]⟩
  have h_log_lt : log (1 - 1 / (M : ℝ))⁻¹ < ε := by
    have := hN M hM
    rw [𝔂           , log_inv, sub_zero, abs_neg] at this
    rw [log_inv]
    rwa [abs_of_neg (log_neg h_one_sub_pos (by linarith [div_pos one_pos hM_pos]))] at this
  calc P.n * log (1 - 1 / (P.M : ℝ))⁻¹ = P.n * log (1 - 1 / (M : ℝ))⁻¹ := by rw [hPM]
    _ ≤ P.n * ε := by gcongr
    _ = ε * P.n := mul_comm ..

theorem Params.initial.bound_score_2 (ε : ℝ) (hε : ε > 0) (M : ℕ) :
    ∀ᶠ L in .atTop, ∀ᶠ n in .atTop, ∀ P : Params,
      P.L = L → P.n = n → P.M = M →
        ∑ _p ∈ 𝒥             (·.Prime) (𝒪          (P.n / P.L)),
        P.M * 𝒜        P.n ≤ ε * P.n := by
  obtain ⟨N₀, hN₀⟩ := 𝒸.mp                       eventually_primeCounting_le_three_halves
  filter_upwards [𝒱                         
    (max 2 (max (⌈N₀⌉₊ + 1) (⌈4 * M / ε⌉₊ + 1)))] with L hL
  have hL2 : L ≥ 2 := le_of_max_le_left hL
  have hLN₀ : (L : ℝ) > N₀ :=
    (le_ceil N₀).trans_lt (by exact_mod_cast (le_max_left _ _).trans (le_of_max_le_right hL))
  have hL4Mε : (L : ℝ) > 4 * M / ε :=
    (le_ceil _).trans_lt (by exact_mod_cast (le_max_right _ _).trans (le_of_max_le_right hL))
  have hLpos : (L : ℝ) > 0 := by positivity
  filter_upwards [𝒱                          (4 * L ^ 2)] with n hn P hPL hPn hPM
  simp only [hPM, hPL, hPn]
  have hnL2 : n ≥ L ^ 2 := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)).trans hn
  have hnLge : n / L ≥ L := le_div_iff_mul_le (by omega) |>.mpr (by rw [sq] at hnL2; exact hnL2)
  have hnLN₀ : ((n / L : ℕ) : ℝ) > N₀ := hLN₀.trans_le (by exact_mod_cast hnLge)
  conv_lhs => rw [𝔥               , nsmul_eq_mul]
  have hcard : (filter Prime (𝒪          (n / L))).card = primeCounting (n / L) := by
    simp only [primeCounting, primeCounting', card_filter, count_eq_card_filter_range]
    congr 1; ext p
    rw [𝓋             , 𝒯               , 𝓓              ]
  rw [hcard]
  rcases eq_or_ne M 0 with rfl | hMne
  · simp [mul_nonneg (hε.le) (cast_nonneg _)]
  have hnLgt1 : (1 : ℝ) < (n / L : ℕ) := by exact_mod_cast hL2.trans hnLge
  have hlogPos : 𝒜        (n / L : ℕ) > 0 := 𝓎            hnLgt1
  have hdivPos : (0 : ℝ) < (n / L : ℕ) / 𝒜        (n / L : ℕ) := div_pos (by grind) hlogPos
  have hπ : (primeCounting (n / L) : ℝ) ≤
      3 / 2 * ((n / L : ℕ) / 𝒜        (n / L : ℕ)) := by
    have h := hN₀ ((n / L : ℕ) : ℝ) hnLN₀.le
    rwa [floor_natCast, mul_div_assoc] at h
  have hn4 : n ≥ 4 := (𝔡                   hL2 2).trans hnL2
  have hnpos : (n : ℝ) > 0 := cast_pos.mpr (by positivity)
  have hn_gt_1 : (1 : ℝ) < n := by exact_mod_cast (by grind)
  have hlogN : 𝒜        (n / L : ℕ) ≥ 𝒜        n / 2 := by
    have hsqrt : ((n / L : ℕ) : ℝ) ≥ 𝒞         n := by
      have h1 : 𝒞         n ≤ n / (2 * L) := by
        rw [sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hn4L2 : (4 : ℝ) * L ^ 2 ≤ n := by exact_mod_cast hn
        have h2L_sq : ((2 : ℝ) * L) ^ 2 = 4 * L ^ 2 := by ring
        nlinarith [h2L_sq, sq_nonneg ((n : ℝ) - 4 * L ^ 2)]
      have h2 : (n : ℝ) / L - 𝒞         n ≥ 1 := by
        have hL_ne : (L : ℝ) ≠ 0 := by positivity
        calc (n : ℝ) / L - 𝒞         n ≥ n / L - n / (2 * L) := by grind
          _ = n / (2 * L) := by grind
          _ ≥ 4 * L ^ 2 / (2 * L) := by gcongr; exact_mod_cast hn
          _ = 2 * L := by grind
          _ ≥ 4 := by
            have hL2' : (2 : ℝ) ≤ L := ofNat_le_cast.mpr hL2
            grind
          _ ≥ 1 := by grind
      have h3 : ((n / L : ℕ) : ℝ) ≥ (n : ℝ) / L - 1 := by
        have hlt := sub_one_lt_floor (a := (n : ℝ) / L)
        rw [floor_div_eq_div] at hlt
        grind
      grind
    calc
      𝒜        (n / L : ℕ) ≥ 𝒜        (𝒞         n) := log_le_log (sqrt_pos.mpr hnpos) hsqrt
      _ = 𝒜        n / 2 := log_sqrt hnpos.le
  calc
    (primeCounting (n / L) : ℝ) * (M * 𝒜        n)
      ≤ 3 / 2 * ((n / L : ℕ) / 𝒜        (n / L : ℕ)) * (M * 𝒜        n) := by gcongr
    _ ≤ 3 / 2 * ((n : ℝ) / L / 𝒜        (n / L : ℕ)) * (M * 𝒜        n) := by
        have : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / L := cast_div_le
        gcongr
    _ ≤ 3 / 2 * ((n : ℝ) / L / (𝒜        n / 2)) * (M * 𝒜        n) := by
        have : 0 < 𝒜        n / 2 := div_pos (log_pos hn_gt_1) (by grind)
        gcongr
    _ = 3 * M * n / L := by field_simp [log_ne_zero_of_pos_of_ne_one hnpos <| ne_of_gt hn_gt_1]
    _ ≤ ε * n := by
        rw [div_le_iff₀ hLpos]
        have : 4 * M < ε * L := by linarith [(div_lt_iff₀ hε).mp hL4Mε]
        calc 3 * M * n ≤ ε * L * n := by nlinarith
          _ = ε * n * L := by ring

theorem Params.initial.bound_score_3 (ε : ℝ) (hε : ε > 0) (M : ℕ) :
    ∀ᶠ n in .atTop, ∀ P : Params,
      P.M = M → P.n = n → ∑ _p ∈ filter (·.Prime) (𝒪          ⌊(𝒞         P.n)⌋₊),
          P.M * 𝒜        P.n * 𝒜        P.n / 𝒜        2 ≤ ε * P.n := by
  have h_littleO : (fun x : ℝ ↦ 𝒞         x * 𝒜        x) =o[𝓾           ] (fun x ↦ x) :=
    (isLittleO_mul_iff_isLittleO_div (hf := by
      filter_upwards [𝒰                          0] with x hx; exact sqrt_ne_zero'.mpr hx)).mpr
      (by simp_rw [div_sqrt, sqrt_eq_rpow]; exact isLittleO_log_rpow_atTop one_half_pos)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (h_littleO.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
      (ε * 𝒜        2 / (8 * (M + 1))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := 𝒸.mp                       eventually_primeCounting_le_three_halves
  filter_upwards [𝒱                         
    (max 16 (max N₀ ((⌈N₁⌉₊ + 1) ^ 2)))] with n hn P hPM hPn
  simp only [hPM, hPn]; have hn16 : n ≥ 16 := le_of_max_le_left hn
  have hnpos : (n : ℝ) > 0 := by positivity
  have hlogn_pos : 𝒜        n > 0 := log_pos (by exact_mod_cast lt_of_add_left_lt hn16)
  have hsqrt_pos : 𝒞         n > 0 := sqrt_pos.mpr hnpos
  have hn16' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hsqrt_ge_4 : 𝒞         n ≥ 4 := by
    nlinarith [𝕽            hnpos.le, sq_nonneg (𝒞         n - 4)]
  have hfloor_gt_1 : (1 : ℝ) < ⌊𝒞         n⌋₊ := by
    exact_mod_cast lt_of_add_left_lt (le_floor (by linarith : (3 : ℝ) ≤ 𝒞         n))
  conv_lhs => rw [sum_const, nsmul_eq_mul]
  rw [show (filter Nat.Prime (𝒪          ⌊𝒞         n⌋₊)).card =
    primeCounting ⌊𝒞         n⌋₊ by
    simp only [primeCounting, primeCounting', card_filter, count_eq_card_filter_range]
    congr 1; ext p; simp only [𝓋             , 𝒯               , 𝓓              ]]
  rcases eq_or_ne M 0 with rfl | hMne; · simp [mul_nonneg hε.le (cast_nonneg _)]
  have hsqrt_N₁ : (⌊𝒞         n⌋₊ : ℝ) > N₁ := by
    have hnsq : n ≥ (⌈N₁⌉₊ + 1) ^ 2 := (le_max_right _ _).trans (le_of_max_le_right hn)
    have : 𝒞         n ≥ ⌈N₁⌉₊ + 1 := by
      calc (⌈N₁⌉₊ : ℝ) + 1 = 𝒞         (((⌈N₁⌉₊ + 1 : ℕ) : ℝ) ^ 2) := by
            rw [𝕼            (cast_nonneg' (⌈N₁⌉₊ + 1))]; simp
        _ ≤ 𝒞         n := sqrt_le_sqrt (by exact_mod_cast hnsq)
    linarith [le_ceil N₁, sub_one_lt_floor (𝒞         n)]
  have hlog_floor_pos : 𝒜        ⌊𝒞         n⌋₊ > 0 := log_pos hfloor_gt_1
  have hπ : (primeCounting ⌊𝒞         n⌋₊ : ℝ) ≤
      3 / 2 * (⌊𝒞         n⌋₊ / 𝒜        ⌊𝒞         n⌋₊) := by
    have h := hN₁ (⌊𝒞         n⌋₊ : ℝ) hsqrt_N₁.le
    rwa [floor_natCast, mul_div_assoc] at h
  have hlog_floor_ge : 𝒜        ⌊𝒞         n⌋₊ ≥ 𝒜        n / 4 := by
    have hfloor_ge : (⌊𝒞         n⌋₊ : ℝ) ≥ 𝒞         n / 2 := by
      linarith [sub_one_lt_floor (𝒞         n)]
    calc 𝒜        ⌊𝒞         n⌋₊
        ≥ log (𝒞         n / 2) := log_le_log (by positivity) hfloor_ge
      _ = 𝒜        n / 2 - 𝒜        2 := by
          rw [log_div hsqrt_pos.ne' two_ne_zero, log_sqrt hnpos.le]
      _ ≥ 𝒜        n / 4 := by
          have : 𝒜        n ≥ 4 * 𝒜        2 := by
            calc 𝒜        n ≥ 𝒜        16 := log_le_log ofNat_pos' <| ofNat_le_cast.mpr hn16
              _ = 4 * 𝒜        2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, 𝓅           ]; ring
          linarith
  have hbound := hN₀ n ((le_max_left ..).trans (le_of_max_le_right hn))
  simp only [𝔁                  , 𝔂           , sub_zero] at hbound
  have h_sqrt_log : 𝒞         n * 𝒜        n < ε * 𝒜        2 * n / (8 * (M + 1)) := by
    have : 𝒞         n * 𝒜        n / n < ε * 𝒜        2 / (8 * (M + 1)) := by
      linarith [(abs_lt.mp hbound).2, (by positivity : 𝒞         n * 𝒜        n / n ≥ 0)]
    calc 𝒞         n * 𝒜        n = 𝒞         n * 𝒜        n / n * n := by field_simp
      _ < ε * 𝒜        2 / (8 * (M + 1)) * n := by gcongr
      _ = _ := by ring
  calc (primeCounting ⌊𝒞         n⌋₊ : ℝ) * (M * 𝒜        n * 𝒜        n / 𝒜        2)
      ≤ 3 / 2 * (⌊𝒞         n⌋₊ / 𝒜        ⌊𝒞         n⌋₊) *
          (M * 𝒜        n * 𝒜        n / 𝒜        2) := by gcongr
    _ ≤ 3 / 2 * (𝒞         n / (𝒜        n / 4)) *
          (M * 𝒜        n * 𝒜        n / 𝒜        2) := by gcongr; exact floor_le hsqrt_pos.le
    _ = 6 * M * 𝒞         n * 𝒜        n / 𝒜        2 := by field_simp; ring
    _ ≤ 8 * (M + 1) * 𝒞         n * 𝒜        n / 𝒜        2 := by
        have h6le8 : (6 : ℝ) * M ≤ 8 * (M + 1) := by
          exact_mod_cast (by omega : 6 * M ≤ 8 * (M + 1))
        have := hlogn_pos; gcongr
    _ ≤ ε * n := by
        rw [div_le_iff₀ (log_pos one_lt_two)]
        calc 8 * (M + 1) * 𝒞         n * 𝒜        n
          ≤ 8 * (M + 1) * (ε * 𝒜        2 * n / (8 * (M + 1))) :=
            le_of_lt (by nlinarith [h_sqrt_log])
        _ = ε * n * 𝒜        2 := by field_simp

/-- The product `∏ p ≤ n, (1 - 1/p)` over primes tends to zero as `n → ∞`. -/
lemma prod_one_sub_one_div_prime_tendsto_zero :
    Filter.Tendsto
      (fun n ↦ ∏ p ∈ filter Prime (range n), (1 - 1 / (p : ℝ)))
      .atTop (nhds 0) := by
  have h_exp_neg_sum : Filter.Tendsto
      (fun n : ℕ ↦ 𝔾       
        (-∑ p ∈ filter Prime (range n), (1 / p : ℝ)))
      .atTop (nhds 0) := by
    have h_not_summable : ¬Summable (fun p : ℕ ↦ if p.Prime then (1 / p : ℝ) else 0) := by
      have h_primes : ¬Summable (fun p : Nat.Primes ↦ (1 / p : ℝ)) := by
        convert Primes.not_summable_one_div
      contrapose! h_primes
      exact (h_primes.comp_injective (fun a b h ↦ Subtype.ext h)).congr fun p ↦ by
        simp [p.property]
    have h_diverge : Filter.Tendsto
        (fun n : ℕ ↦ ∑ p ∈ range n, if p.Prime then (1 / p : ℝ) else 0) .atTop .atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity)).mp h_not_summable
    simpa [sum_filter] using h_diverge
  refine squeeze_zero (fun n ↦ prod_nonneg fun _ hx ↦
    sub_nonneg.mpr <| div_le_self zero_le_one <| mod_cast (mem_filter.mp hx).2.pos) ?_ h_exp_neg_sum
  intro n
  rw [exp_neg, exp_sum, ← prod_inv_distrib]
  refine prod_le_prod (fun _ hx ↦ sub_nonneg.mpr <| div_le_self zero_le_one <|
    mod_cast (mem_filter.mp hx).2.pos) fun _ _ ↦ ?_
  rw [← 𝖆           ]
  exact (𝖉                   _).trans' (by norm_num)

/-- For any `ε > 0`, there exists `a ≠ 0` with `φ(a)/a < ε`. -/
lemma exists_phi_div_self_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, a ≠ 0 ∧ (a.totient : ℝ) / a < ε := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∏ p ∈ filter Prime (range n), (1 - 1 / (p : ℝ)) < ε :=
    (prod_one_sub_one_div_prime_tendsto_zero.eventually (gt_mem_nhds hε)).exists
  use ∏ p ∈ filter Prime (range n), p
  rw [totient_eq_div_primeFactors_mul, primeFactors_prod]
  · rw [Nat.div_self] <;> norm_num
    · rw [← 𝕬                      ]
      refine ⟨prod_ne_zero_iff.mpr fun p hp ↦ (mem_filter.mp hp).2.ne_zero, ?_⟩
      convert hn using 1
      exact prod_congr rfl fun x hx ↦ by
        rw [cast_sub <| succ_le_of_lt (mem_filter.mp hx).2.pos]
        simp [sub_div, (mem_filter.mp hx).2.ne_zero]
    · exact fun _ _ hi' ↦ hi'.pos
  · aesop

lemma primeCounting_is_o_id :
    IsLittleO .atTop (fun n ↦ (primeCounting n : ℝ)) (fun n ↦ (n : ℝ)) := by
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨a, ha_ne_zero, ha_bound⟩ : ∃ a : ℕ, a ≠ 0 ∧ (a.totient : ℝ) / a < ε / 2 :=
    exists_phi_div_self_lt (half_pos hε)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N,
      (primeCounting' n : ℝ) ≤
        (a.totient : ℝ) / a * n + (a.totient : ℝ) +
        primeCounting' (a + 1) := by
    refine ⟨a + 1 + 1, fun n hn ↦ ?_⟩
    have := primeCounting'_add_le ha_ne_zero (lt_succ_self a) (n - (a + 1))
    simp only [ne_eq, ge_iff_le, primeCounting'] at *
    rw [div_mul_eq_mul_div, div_add', div_add', le_div_iff₀] <;> norm_cast <;> try positivity
    rw [show a + 1 + (n - (a + 1)) = n by rw [add_tsub_cancel_of_le (by linarith)]] at this
    nlinarith [𝓑           (φ a), 𝓑           (count Nat.Prime (a + 1)),
      𝓑           ((n - (a + 1)) / a), 𝔣                   (n - (a + 1)) a,
      𝒳                  (by linarith : a + 1 ≤ n)]
  have hN_primeCounting : ∀ᶠ n in .atTop, (primeCounting n : ℝ) ≤
      (totient a : ℝ) / a * (n : ℝ) + (totient a : ℝ) + primeCounting' (a + 1) + 1 := by
    simp only [ne_eq, ge_iff_le, primeCounting', primeCounting, 𝒸                      ] at *
    refine ⟨N + 1, fun b hb ↦ ?_⟩
    specialize hN (b + 1) (by linarith)
    simp_all only [count_succ, cast_add, cast_ite, cast_one, CharP.cast_eq_zero]
    have h_phi_le : (φ a : ℝ) / a ≤ 1 := by
      rw [div_le_iff₀ (cast_pos.mpr <| pos_of_ne_zero ha_ne_zero)]
      simp [one_mul, totient_le a]
    nlinarith
  norm_num at *
  obtain ⟨M, hM⟩ := hN_primeCounting
  let C := (φ a : ℝ) + primeCounting' (a + 1) + 1
  refine ⟨M + ⌈C / (ε / 2)⌉₊ + 1, fun n hn ↦ ?_⟩
  have h_ceil := le_ceil (C / (ε / 2))
  have h_cancel := mul_div_cancel₀ C (by positivity : ε / 2 ≠ 0)
  have h_n_ge : (n : ℝ) ≥ M + ⌈C / (ε / 2)⌉₊ + 1 := by exact_mod_cast hn
  nlinarith [hM n (by linarith)]

lemma large_range_split (n L : ℕ) :
    𝒵          (n / L) n = insert (n / L) (𝒵          (n / L + 1) n) := by
  simpa using (𝕰                                    
    (a := n / L) (b := n) (𝓵               n L)).symm

lemma large_prime_sum_split (n L : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒥             Nat.Prime (𝒵          (n / L) n), f p =
      (if (n / L).Prime then f (n / L) else 0) +
      ∑ p ∈ 𝒥             Nat.Prime (𝒵          (n / L + 1) n), f p := by
  classical
  have hnot_mem : n / L ∉ 𝒥             Nat.Prime (𝒵          (n / L + 1) n) := by
    simp
  by_cases hprime : (n / L).Prime
  · rw [large_range_split, 𝔇                   , if_pos hprime, 𝕥                 hnot_mem]
    simp [hprime]
  · rw [large_range_split, 𝔇                   , if_neg hprime]
    simp [hprime]

lemma boundary_term_le (P : Params) :
    (if (P.n / P.L).Prime then
      ((P.n : ℝ) / (P.n / P.L : ℕ)) * 𝒜        ((P.n : ℝ) / (P.n / P.L : ℕ))
    else 0) ≤ (P.L + 1) * 𝒜        (P.L + 1) := by
  by_cases hprime : (P.n / P.L).Prime
  · have hL_le_div : P.L ≤ P.n / P.L := by
      exact (𝓢                     P.hL_pos).2 (𝔊            P.hL)
    have hdiv_pos_nat : 0 < P.n / P.L := lt_of_lt_of_le P.hL_pos hL_le_div
    have hq_pos : (0 : ℝ) < (P.n / P.L : ℕ) := by exact_mod_cast hdiv_pos_nat
    have hmod_lt_div : P.n % P.L < P.n / P.L := lt_of_lt_of_le (𝓺          _ P.hL_pos) hL_le_div
    have hdecomp : P.n = (P.n / P.L) * P.L + P.n % P.L := by
      simpa [Nat.mul_comm] using (𝓜               P.n P.L).symm
    have hn_lt : P.n < (P.L + 1) * (P.n / P.L) := by
      have haux : (P.n / P.L) * P.L + P.n % P.L < (P.n / P.L) * P.L + (P.n / P.L) :=
        Nat.add_lt_add_left hmod_lt_div ((P.n / P.L) * P.L)
      calc P.n = (P.n / P.L) * P.L + P.n % P.L := hdecomp
        _ < (P.n / P.L) * P.L + (P.n / P.L) := haux
        _ = (P.n / P.L) * (P.L + 1) := by ring
        _ = (P.L + 1) * (P.n / P.L) := by ring
    have hdiv_le : (P.n : ℝ) / (P.n / P.L : ℕ) ≤ P.L + 1 := by
      exact le_of_lt ((div_lt_iff₀ hq_pos).2 (by exact_mod_cast hn_lt))
    have hdiv_ge1 : (1 : ℝ) ≤ (P.n : ℝ) / (P.n / P.L : ℕ) := by
      rw [le_div_iff₀ hq_pos]
      simpa [one_mul] using
        (show ((P.n / P.L : ℕ) : ℝ) ≤ P.n by exact_mod_cast (𝓵               P.n P.L))
    have hlog_nonneg : 0 ≤ 𝒜        ((P.n : ℝ) / (P.n / P.L : ℕ)) := 𝒬               hdiv_ge1
    have hlog_le : 𝒜        ((P.n : ℝ) / (P.n / P.L : ℕ)) ≤ 𝒜        (P.L + 1) := by
      have hdiv_pos' : 0 < (P.n : ℝ) / (P.n / P.L : ℕ) := by
        have hn_pos : (0 : ℝ) < P.n := by
          exact_mod_cast 𝓂                  (𝓧           P.hL_pos P.hL_pos) (𝔊            P.hL)
        exact div_pos hn_pos hq_pos
      apply 𝒶               hdiv_pos'
      exact hdiv_le
    rw [if_pos hprime]
    exact mul_le_mul hdiv_le hlog_le hlog_nonneg (by positivity)
  · have hRHS_nonneg : 0 ≤ (P.L + 1 : ℝ) * 𝒜        (P.L + 1) := by
      have hL1 : (1 : ℝ) ≤ P.L + 1 := by nlinarith
      exact mul_nonneg (by positivity) (𝒬               hL1)
    simpa [hprime] using hRHS_nonneg

theorem Params.initial.bound_score_4 (ε : ℝ) (hε : ε > 0) (L : ℕ) :
    ∀ᶠ n in .atTop, ∀ P : Params, P.L = L → P.n = n →
      ∑ p ∈ filter (·.Prime) (Icc (P.n / P.L + 1) P.n),
      (P.n / p) * 𝒜        (P.n / p) ≤ ε * P.n := by
  have h_term_bound : ∀ (n L : ℕ), 0 < n → 0 < L →
      ∀ p ∈ 𝒥             (·.Prime) (Icc (n / L + 1) n),
      ((n : ℝ) / p) * 𝒜        (n / p) ≤ L * 𝒜        L := by
    intro n L hn hL p hp
    have hp_Icc := 𝒻.mp              (mem_filter.mp hp).1
    have hp_prime : p.Prime := (mem_filter.mp hp).2
    have h_div_bound : (n / p : ℝ) ≤ L := by
      rw [div_le_iff₀ (cast_pos.mpr hp_prime.pos)]
      norm_cast
      nlinarith [𝓜               n L, 𝓺          n hL, hp_Icc.1, hp_Icc.2]
    gcongr
    · exact log_nonneg <| by
        rw [le_div_iff₀ (cast_pos.mpr hp_prime.pos)]
        norm_cast
        grind
    · exact div_pos (cast_pos.mpr hn) (cast_pos.mpr hp_prime.pos)
  have h_num_terms : ∀ (n L : ℕ), 0 < n → 0 < L →
      (𝒥             (·.Prime) (Icc (n / L + 1) n)).card ≤ primeCounting n := by
    intro n L _ _
    rw [primeCounting, primeCounting', count_eq_card_filter_range]
    exact card_mono fun x hx ↦ 𝒢.mpr                 ⟨𝒯.mpr                (by
      linarith [𝒻.mp              (𝒢.mp                 hx).1]), (mem_filter.mp hx).2⟩
  have h_bound : ∀ᶠ n in .atTop, ∀ P : Params, P.L = L → P.n = n →
      (∑ p ∈ filter (·.Prime) (Icc (P.n / P.L + 1) P.n),
        ((P.n : ℝ) / p) * 𝒜        (P.n / p))
        ≤ (primeCounting P.n) * L * 𝒜        L := by
    filter_upwards [𝒰                          0] with n hn P hP₁ hP₂
    refine le_trans (𝓍                 fun x hx ↦ h_term_bound _ _ (by linarith) P.hL_pos _ hx) ?_
    · simp_all only [gt_iff_lt, 𝒢                , 𝒻             ,
        and_imp, sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (mod_cast h_num_terms n L hn (by linarith [P.hL_pos]))
        (mul_nonneg (cast_nonneg _) (log_natCast_nonneg _))
  have h_tendsto : Filter.Tendsto
      (fun n ↦ (primeCounting n : ℝ) * L * 𝒜        L / n)
      .atTop (nhds 0) := by
    have := primeCounting_is_o_id
    rw [isLittleO_iff_tendsto] at this
    · convert this.const_mul (L * 𝒜        L) using 2 <;> ring
    · aesop
  have h_pi_bound : ∀ᶠ n in .atTop, (primeCounting n : ℝ) * L * 𝒜        L ≤ ε * n := by
    filter_upwards [h_tendsto.eventually (gt_mem_nhds (show 0 < ε by positivity)),
      𝒰                          0] with n hn hn'
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)] at hn
    linarith
  filter_upwards [h_bound, h_pi_bound] with n hn hn' P hP hP'
  exact le_trans (hn P hP hP') (by simpa [hP'] using hn')

lemma primeCounting_le_bound (n : ℕ) (hn : 2 ≤ n) :
    (𝒲                 n : ℝ) ≤ 𝒞         n + (2 * n * 𝒜        4) / 𝒜        n := by
  have h_sum_log_bound :
      (∑ p ∈ filter Prime (Icc 1 n), 𝒜        p) ≤ n * 𝒜        4 := by
    have h_prod_le : (∏ p ∈ filter Prime (Icc 1 n), p : ℕ) ≤ 4 ^ n := by
      convert primorial_le_four_pow n using 1; congr 1 with (_ | p) <;> aesop
    have h_prod_le_real : (∏ p ∈ filter Prime (Icc 1 n), (p : ℝ)) ≤ 4 ^ n := by
      rw [← cast_prod]; exact_mod_cast h_prod_le
    rw [← log_prod fun x hx ↦ cast_ne_zero.mpr <| Nat.Prime.ne_zero <| by aesop]
    have h_prod_pos : 0 < ∏ p ∈ filter Prime (Icc 1 n), (p : ℝ) :=
      prod_pos fun p hp ↦ cast_pos.mpr <| Prime.pos <| by aesop
    simpa using log_le_log h_prod_pos h_prod_le_real
  have h_large_primes :
      (∑ p ∈ filter Prime (Icc (⌊𝒞         n⌋₊ + 1) n), 𝒜        p) ≥
      (primeCounting n - primeCounting ⌊𝒞         n⌋₊) * 𝒜        (𝒞         n) := by
    have h_log_lower : ∀ p ∈ 𝒥             Prime (Icc (⌊𝒞         n⌋₊ + 1) n),
        𝒜        p ≥ 𝒜        (𝒞         n) := fun p hp ↦ log_le_log (by positivity)
        (le_trans (lt_floor_add_one _ |> le_of_lt)
          (mod_cast (𝒻.mp              (mem_filter.mp hp).1).1))
    refine le_trans ?_ (sum_le_sum h_log_lower)
    norm_num [primeCounting, primeCounting', count_eq_card_filter_range]
    rw [show 𝒥             Prime (Icc (n.sqrt + 1) n) =
      𝒥             Prime (range (n + 1)) \
        filter Nat.Prime (range (n.sqrt + 1)) from ?_, card_sdiff]
    · rw [cast_sub]
      · rw [inter_eq_left.mpr
          (filter_subset_filter _ <| range_mono <| succ_le_succ <| sqrt_le_self _)]
      · exact card_mono inter_subset_right
    · ext
      simp [𝒻             , 𝒯               , mem_sdiff]
      grind
  have h_combined :
      (𝒲                 n - 𝒲                 ⌊𝒞         n⌋₊) * 𝒜        (𝒞         n) ≤
      n * 𝒜        4 := by
    refine le_trans h_large_primes <| h_sum_log_bound.trans' <| sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ log_nonneg <| one_le_cast.mpr <| Prime.pos <| by aesop)
    exact filter_subset_filter _ <| Icc_subset_Icc (succ_pos _) le_rfl
  have h_trivial : primeCounting ⌊𝒞         n⌋₊ ≤ 𝒞         n := by
    have : primeCounting ⌊𝒞         n⌋₊ ≤ ⌊𝒞         n⌋₊ := by
      rw [primeCounting, primeCounting', count_eq_card_filter_range]
      calc (𝒥             Prime (range (⌊𝒞         n⌋₊ + 1))).card
          ≤ (𝒦          2 (⌊𝒞         n⌋₊ + 1)).card :=
            card_le_card fun x hx ↦ 𝒩.mpr             
            ⟨Prime.two_le (mem_filter.mp hx).2, 𝒯.mp                (mem_filter.mp hx).1⟩
        _ ≤ ⌊𝒞         n⌋₊ := by simp
    exact le_trans (cast_le.mpr this) (floor_le (sqrt_nonneg _))
  rw [log_sqrt (cast_nonneg _)] at h_combined
  rw [add_div', le_div_iff₀] <;> nlinarith [log_pos <| show (n : ℝ) > 1 by norm_cast,
    log_le_sub_one_of_pos <| show (n : ℝ) > 0 by positivity]

/-- The ratio `π(n) / n → 0` as `n → ∞`. -/
lemma tendsto_primeCounting_div_id_zero :
    Filter.Tendsto (fun n ↦ (𝒲                 n : ℝ) / n) .atTop (nhds 0) := by
  have h_upper_bound : ∀ n : ℕ, 2 ≤ n →
      (primeCounting n : ℝ) / n ≤
        𝒞         n / n + (2 * 𝒜        4) / 𝒜        n := by
    intro n hn
    rw [div_le_iff₀ (by positivity)]
    calc
      (primeCounting n : ℝ) ≤ 𝒞         n + (2 * n * 𝒜        4) / 𝒜        n :=
        primeCounting_le_bound n hn
      _ = (𝒞         n / n + (2 * 𝒜        4) / 𝒜        n) * n := by
        symm
        rw [add_mul, div_mul_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]
        ring
  have h_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ .sqrt n / n + (2 * 𝒜        4) / 𝒜        n)
      .atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 𝒞         n / n) .atTop (nhds 0) := by
      simpa [sqrt_div_self] using tendsto_inv_atTop_nhds_zero_nat.sqrt
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 * 𝒜        4) / 𝒜        n) .atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.add h2
  exact squeeze_zero_norm' (𝒸.mpr                       ⟨2, fun n hn ↦ by
    rw [norm_of_nonneg (by positivity)]; exact h_upper_bound n hn⟩) h_tendsto

theorem Params.initial.bound_score_5 (ε : ℝ) (hε : ε > 0) (M L : ℕ) :
    ∀ᶠ n in 𝓾           , ∀ P : Params,
      P.M = M → P.L = L → P.n = n → ∑ _p ∈ 𝒥             (·.Prime) (𝒪          P.L),
          (P.M * 𝒜        P.n + P.M * P.L^2 * primeCounting P.n) * 𝒜        P.L ≤ ε * P.n := by
  have tendsto_log_div_atTop : Filter.Tendsto
      (fun n : ℕ ↦ 𝒜        n / (n : ℝ)) .atTop (nhds 0) := by
    suffices h : Filter.Tendsto
        (fun y : ℝ ↦ y * 𝒜        (1 / y))
        (.map (1 / ·) .atTop) (nhds 0) by
      exact (h.comp (𝕺               tendsto_natCast_atTop_atTop)).congr fun _ ↦ by grind
    norm_num at *
    exact tendsto_nhdsWithin_of_tendsto_nhds (by
      have h := 𝖈.tendsto                       0
      simpa using h.neg)
  have h_pi_div_n_zero : Filter.Tendsto (fun n : ℕ ↦ (𝒲                 n : ℝ) / n)
      .atTop (nhds 0) := tendsto_primeCounting_div_id_zero
  have h_sum_bound : Filter.Tendsto (fun n : ℕ ↦
      ((𝒲                 L : ℝ) * (M * 𝒜        n + M * L ^ 2 * (𝒲                 n : ℝ)) *
        𝒜        L) / n) .atTop (nhds 0) := by
    convert Filter.Tendsto.const_mul ((primeCounting L : ℝ) * M * 𝒜        L)
      ((tendsto_log_div_atTop.const_mul 1).add
        (h_pi_div_n_zero.const_mul (L ^ 2 : ℝ))) using 2 <;>
      ring
  filter_upwards [h_sum_bound.eventually (gt_mem_nhds hε),
    𝒰                          0] with n hn hn' P hM hL hn''
  rw [div_lt_iff₀ (by positivity)] at hn
  simp_all only [gt_iff_lt, mul_comm, mul_left_comm, mul_add, mul_assoc, sum_const]
  have hcard : #({x ∈ 𝒪          L | Nat.Prime x}) = L.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting L]
    congr 1
    ext x
    simp [Nat.mem_primesLE]
  calc
    #({x ∈ 𝒪          L | Nat.Prime x}) •
        (↑M * (𝒜        ↑L * 𝒜        ↑n) +
          ↑M * (↑n.primeCounting * (↑L ^ 2 * 𝒜        ↑L)))
        = ↑M * (↑L.primeCounting * (𝒜        ↑L * 𝒜        ↑n)) +
          ↑M * (↑L.primeCounting * (↑n.primeCounting * (↑L ^ 2 * 𝒜        ↑L))) := by
          rw [hcard]
          simp [nsmul_eq_mul]
          ring
    _ ≤ ε * ↑n := hn.le

theorem Params.initial.score (ε : ℝ) (hε : ε > 0) :
    ∀ᶠ n in .atTop, ∃ P : Params, P.n = n ∧ P.initial.score P.L ≤ ε * n := by
  have h_bound_score_1 : ∀ᶠ M in .atTop, ∀ P : Params,
      P.M = M → P.n * log (1 - 1 / (P.M : ℝ))⁻¹ ≤ ε * P.n / 5 :=
    (initial.bound_score_1 (ε := ε / 5) (by positivity)).mono
      fun M hM P hP ↦ by linarith [hM P hP]
  obtain ⟨M₀, hM₀⟩ := 𝒸.mp                       h_bound_score_1
  let M := max M₀ 2
  have hM : M > 1 ∧
      ∀ P : Params, P.M = M →
        P.n * log (1 - 1 / (P.M : ℝ))⁻¹ ≤ ε * P.n / 5 :=
    ⟨by omega, fun P hP ↦ hM₀ _ (le_max_left _ _) _ hP⟩
  have h_bound_score_2 : ∀ᶠ L in .atTop, ∀ᶠ n in .atTop, ∀ P : Params,
      P.L = L → P.n = n → P.M = M →
        ∑ _p ∈ 𝒥             (·.Prime) (𝒪          (P.n / P.L)),
          P.M * 𝒜        P.n ≤ ε * P.n / 5 :=
    (initial.bound_score_2 (ε / 5) (by positivity) M).mono fun L hL ↦
      hL.mono fun n hn P hPL hPn hPM ↦ by linarith [hn P hPL hPn hPM]
  obtain ⟨L₀, hL₀⟩ := 𝒸.mp                       h_bound_score_2
  let L := max L₀ 2
  have hL'' : 2 ≤ L := by omega
  have h_bound_score_3 : ∀ᶠ n in .atTop, ∀ P : Params,
      P.M = M → P.n = n →
        ∑ _p ∈ 𝒥             (·.Prime) (𝒪          ⌊(𝒞         P.n)⌋₊),
          P.M * 𝒜        P.n * 𝒜        P.n / 𝒜        2 ≤ ε * P.n / 5 :=
    (initial.bound_score_3 (ε / 5) (by positivity) M).mono fun n hn P hPM hPn ↦ by grind
  have h_bound_score_4 : ∀ᶠ n in .atTop, ∀ P : Params,
      P.L = L → P.n = n → ∑ p ∈ 𝒥             (·.Prime) (𝒵          (P.n / P.L + 1) P.n),
        (P.n / p) * 𝒜        (P.n / p) ≤ ε * P.n / 10 :=
    (initial.bound_score_4 (ε / 10) (by positivity) L).mono fun n hn P hPL hPn ↦ by grind
  have h_bound_score_5 : ∀ᶠ n in .atTop, ∀ P : Params,
      P.M = M → P.L = L → P.n = n → ∑ _p ∈ filter (·.Prime) (𝒪          P.L),
        (P.M * 𝒜        P.n + P.M * P.L^2 * primeCounting P.n) * 𝒜        P.L ≤ ε * P.n / 5 :=
    (initial.bound_score_5 (ε / 5) (by positivity) M L).mono fun n hn P hPM hPL hPn ↦ by grind
  have h_boundary_small :
      ∀ᶠ n : ℕ in .atTop, (L + 1 : ℝ) * 𝒜        (L + 1) ≤ ε * n / 10 := by
    filter_upwards [𝒱                         
      (⌈((10 : ℝ) * ((L + 1 : ℝ) * 𝒜        (L + 1))) / ε⌉₊)]
      with n hn
    have hceil : ((10 : ℝ) * ((L + 1 : ℝ) * 𝒜        (L + 1))) / ε ≤ n := by
      exact (le_ceil _).trans (by exact_mod_cast hn)
    have hmul' : ((10 : ℝ) * ((L + 1 : ℝ) * 𝒜        (L + 1))) ≤ n * ε := by
      exact (div_le_iff₀ hε).1 hceil
    have hmul : ((10 : ℝ) * ((L + 1 : ℝ) * 𝒜        (L + 1))) ≤ ε * n := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul'
    nlinarith [hmul]
  have h_exists_n₀ : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      n > L * L ∧ (n / L : ℕ) > 𝒞         n := by
    refine ⟨L^2 + L^2 + 1, fun n hn ↦ ⟨by grind, ?_⟩⟩
    have hmod : n % L < L := mod_lt n (by positivity)
    rw [gt_iff_lt, sqrt_lt' (𝓇.mpr            <| by nlinarith [div_add_mod n L, hmod])]
    have : n < (n / L)^2 := by
      have : n ≤ L * (n / L) + (L - 1) := by
        calc n = L * (n / L) + n % L := (div_add_mod n L).symm
          _ ≤ L * (n / L) + (L - 1) := by omega
      have : (n / L)^2 ≥ (L + 1)^2 := 𝔡                   (by nlinarith [div_add_mod n L, hmod]) 2
      nlinarith [div_add_mod n L, hmod]
    exact_mod_cast this
  filter_upwards [𝒱                          h_exists_n₀.choose, hL₀ L (le_max_left _ _),
    h_bound_score_3, h_bound_score_4, h_bound_score_5,
    h_boundary_small] with n hn hn2 hn3 hn4 hn5 hn6
  obtain ⟨hn_LL, hn_sqrt⟩ := h_exists_n₀.choose_spec n hn
  let P : Params := ⟨n, M, L, hM.1, by positivity, hn_LL, hn_sqrt, hL''⟩
  have h_large_split := large_prime_sum_split P.n P.L (fun p => (P.n / p) * 𝒜        (P.n / p))
  have h_boundary_term :
      (if (P.n / P.L).Prime then
        ((P.n : ℝ) / (P.n / P.L : ℕ)) * 𝒜        ((P.n : ℝ) / (P.n / P.L : ℕ))
      else 0) ≤ ε * P.n / 10 := by
    exact (boundary_term_le P).trans (by simpa [P] using hn6)
  have h_large_tail : ∑ p ∈ 𝒥             (·.Prime) (𝒵          (P.n / P.L + 1) P.n),
      (P.n / p) * 𝒜        (P.n / p) ≤ ε * P.n / 10 := hn4 P rfl rfl
  have h_large : ∑ p ∈ 𝒥             (·.Prime) (𝒵          (P.n / P.L) P.n),
      (P.n / p) * 𝒜        (P.n / p) ≤ ε * P.n / 10 + ε * P.n / 10 := by
    rw [h_large_split]
    exact add_le_add h_boundary_term h_large_tail
  refine ⟨P, rfl, ?_⟩
  calc P.initial.score P.L ≤ _ := initial.score_bound P
    _ ≤ ε * P.n / 5 + ε * P.n / 5 + ε * P.n / 5 +
          (ε * P.n / 10 + ε * P.n / 10) + ε * P.n / 5 := by
        gcongr <;> first | exact hM.2 P rfl | exact hn2 P rfl rfl rfl |
          exact hn3 P rfl rfl | exact h_large | exact hn5 P rfl rfl rfl
    _ = ε * n := by ring

theorem Solution_1 (ε : ℝ) (hε : ε > 0) : ∀ᶠ n in .atTop, ∃ f : Factorization n,
    f.total_imbalance = 0 ∧ f.a.card ≤ n - n / 𝒜        n + ε * n / 𝒜        n := by
  have h_stirling : ∀ᶠ n : ℕ in .atTop,
      log (n ! : ℝ) ≤ n * 𝒜        n - n + (ε / 4) * n := by
    have h_ratio : Filter.Tendsto
        (fun n : ℕ ↦ (n ! : ℝ) / (sqrt (2 * n * π) * (n / exp 1) ^ n))
        .atTop (nhds 1) := by
      have h := Stirling.factorial_isEquivalent_stirling
      rw [isEquivalent_iff_tendsto_one] at h
      · exact h
      · filter_upwards [𝒰                          0] with n hn; positivity
    have h_ratio_le : ∀ᶠ n : ℕ in .atTop,
        (n ! : ℝ) / (sqrt (2 * n * π) * (n / exp 1) ^ n) ≤ 2 :=
      h_ratio.eventually (Metric.ball_mem_nhds 1 one_pos) |>.mono fun n hn ↦ by
        simp only [𝔂           ] at hn; linarith [abs_sub_lt_iff.mp hn]
    have h_log_o := isLittleO_log_id_atTop.def (by linarith : (0 : ℝ) < ε / 16)
    have h_const : ∀ᶠ n : ℕ in .atTop, 𝒜        2 + log (2 * π) / 2 ≤ (ε / 16) * n := by
      let c := 𝒜        2 + log (2 * π) / 2
      filter_upwards [𝒱                          (ceil (c / (ε / 16)) + 1)] with n hn
      calc c = (ε / 16) * (c / (ε / 16)) := by field_simp
        _ ≤ (ε / 16) * (ceil (c / (ε / 16)) + 1) := by
            gcongr; exact (le_ceil _).trans (le_add_of_nonneg_right (by norm_num))
        _ ≤ (ε / 16) * n := by gcongr; exact_mod_cast hn
    filter_upwards [h_ratio_le, h_log_o.natCast_atTop, h_const, 𝒰                          0]
      with n h_rat h_logn h_c hn_pos
    have hn : (0 : ℝ) < n := cast_pos.mpr hn_pos
    have h_fact : (n ! : ℝ) ≤ 2 * sqrt (2 * n * π) * (n / exp 1) ^ n := by
      calc (n ! : ℝ) = (n ! : ℝ) / (sqrt (2 * n * π) * (n / exp 1) ^ n) *
      have h_denom_pos : sqrt (2 * n * π) * (n / exp 1) ^ n > 0 := by positivity
              (sqrt (2 * n * π) * (n / exp 1) ^ n) := by field_simp
        _ ≤ 2 * (sqrt (2 * n * π) * (n / exp 1) ^ n) := by gcongr
        _ = 2 * sqrt (2 * n * π) * (n / exp 1) ^ n := by ring
    simp only [id, norm_eq_abs] at h_logn
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast one_le_iff_ne_zero.mpr (pos_iff_ne_zero.mp hn_pos)
    rw [abs_of_nonneg (𝒬               hn1), abs_of_nonneg hn.le] at h_logn
    have h2npi : (0 : ℝ) < 2 * n * π := by positivity
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hsqrt : sqrt (2 * n * π) > 0 := by positivity
    have hpow : (n / exp 1 : ℝ) ^ n > 0 := by positivity
    calc 𝒜        (n ! : ℝ)
        ≤ log (2 * sqrt (2 * n * π) * (n / exp 1) ^ n) := log_le_log (by positivity) h_fact
      _ = 𝒜        2 + log (2 * n * π) / 2 + n * 𝒜        n - n := by
        rw [show (2 : ℝ) * sqrt (2 * n * π) * (n / exp 1) ^ n =
              2 * (sqrt (2 * n * π) * (n / exp 1) ^ n) by ring, log_mul (by norm_num)
                (mul_pos hsqrt hpow).ne', log_mul hsqrt.ne' hpow.ne', sqrt_eq_rpow, log_rpow h2npi,
                  𝓅           , log_div hn.ne' (exp_pos 1).ne', log_exp]
        ring
      _ = 𝒜        2 + 𝒜        (2 * π) / 2 + 𝒜        n / 2 + n * 𝒜        n - n := by
          have : 𝒜        (2 * n * π) = 𝒜        (2 * π) + 𝒜        n := by
            rw [show (2 : ℝ) * n * π = 2 * π * n by ring, log_mul h2pi.ne' hn.ne']
          linarith [this]
      _ ≤ (ε / 16) * n + (ε / 16) * n / 2 + n * 𝒜        n - n := by gcongr
      _ = n * 𝒜        n - n + (3 * ε / 32) * n := by ring
      _ ≤ n * 𝒜        n - n + (ε / 4) * n := by nlinarith
  filter_upwards [Params.initial.score (ε / 2) (by linarith),
    h_stirling, 𝒰                          1]
    with n ⟨P, hPn, hP_score⟩ h_stir hn
  obtain ⟨f, hf_bal, hf_card⟩ := Factorization.card_bound P.initial P.L
  subst hPn
  refine ⟨f, hf_bal, ?_⟩
  have hlogn_pos : 𝒜        P.n > 0 := 𝓎            (by exact_mod_cast hn)
  calc (f.a.card : ℝ)
      ≤ (𝒜        P.n.factorial + P.initial.score P.L) / 𝒜        P.n := by
          rw [le_div_iff₀ hlogn_pos]; exact hf_card
    _ ≤ (P.n * 𝒜        P.n - P.n + (ε / 4) * P.n + (ε / 2) * P.n) / 𝒜        P.n := by gcongr
    _ = P.n - P.n / 𝒜        P.n + (3 * ε / 4) * P.n / 𝒜        P.n := by field_simp; ring
    _ ≤ P.n - P.n / 𝒜        P.n + ε * P.n / 𝒜        P.n := by gcongr; linarith


end PNT392

namespace OMA392

theorem exists_mono_fn (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (t : ℕ) (ht : l.length = t + 1) :
    ∃ a : Fin (t + 1) → ℕ, l.prod = ∏ i, a i ∧ Monotone a ∧ a (Fin.last t) ∈ l := by
  refine ⟨fun i => l.get (Fin.cast ht.symm i), ?_, ?_, ?_⟩
  · have h1 : l.prod = ∏ j : Fin l.length, l.get j := by
      rw [← List.prod_ofFn, List.ofFn_get]
    rw [h1]
    exact (Fintype.prod_equiv (finCongr ht.symm) _ _ (fun i => rfl)).symm
  · intro i j hij
    exact hl.rel_get_of_le (by exact hij)
  · exact List.get_mem _ _

theorem log_factorial_ge (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * 𝒜        n - n ≤ 𝒜        (n.factorial : ℝ) := by
  have h := 𝕾                             (x := (n : ℝ)) (𝒴               n) n
  have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast 𝔪                 n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ n ≤ 𝔾        n * n.factorial := by
    rwa [div_le_iff₀ hfpos] at h
  have h3 := 𝒶               (by positivity) h2
  rw [𝖀            (𝖄            _).ne' hfpos.ne', 𝖃           , 𝓅           ] at h3
  linarith

theorem lower_aux (n t : ℕ) (hn : 3 ≤ n) (a : Fin (t + 1) → ℕ)
    (hprod : n.factorial = ∏ i, a i) (hmono : Monotone a) (hlast : a (Fin.last t) ≤ n) :
    (n : ℝ) - n / 𝒜        n ≤ ((t + 1 : ℕ) : ℝ) := by
  have hle : ∀ i, a i ≤ n := fun i => (hmono (Fin.le_last i)).trans hlast
  have h1 : n.factorial ≤ n ^ (t + 1) := by
    rw [hprod]
    have := 𝕫                       (𝕢           : Finset (Fin (t + 1))) a n (fun i _ => hle i)
    simpa using this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < 𝒜        (n : ℝ) := 𝓎            (by exact_mod_cast (by omega : 1 < n))
  have h2 : (n.factorial : ℝ) ≤ (n : ℝ) ^ (t + 1) := by exact_mod_cast h1
  have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast 𝔪                 n
  have h3 := 𝒶               hfpos h2
  rw [𝓅           ] at h3
  have h4 := log_factorial_ge n (by omega)
  rw [show (n : ℝ) - n / 𝒜        n = ((n : ℝ) * 𝒜        n - n) / 𝒜        n by
    field_simp, div_le_iff₀ hlog]
  linarith

theorem upper_aux (A : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hA : IsLeast { t + 1 | (t) (_ : ∃ a : Fin (t + 1) → ℕ, n.factorial = ∏ i, a i ∧
        Monotone a ∧ a (Fin.last t) ≤ n) } (A n))
    (f : PNT392.Factorization n) (hf : f.total_imbalance = 0) : A n ≤ f.a.card := by
  have hprod : f.prod id = n.factorial := f.zero_total_imbalance hf
  simp only [PNT392.Factorization.prod, 𝔚              ] at hprod
  have hlen : (f.a.sort (· ≤ ·)).length = f.a.card := 𝕙                    _
  have hlprod : (f.a.sort (· ≤ ·)).prod = n.factorial := by
    rw [← hprod, ← 𝕏                , 𝕊               ]
  have hne : (f.a.sort (· ≤ ·)).length ≠ 0 := by
    intro h0
    have hnil : f.a.sort (· ≤ ·) = [] := List.length_eq_zero_iff.mp h0
    rw [hnil] at hlprod
    have := Nat.self_le_factorial n
    simp at hlprod
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hne
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_mono_fn _ (𝕐                      _ _) t ht
  have hmem : t + 1 ∈ { t + 1 | (t) (_ : ∃ a : Fin (t + 1) → ℕ, n.factorial = ∏ i, a i ∧
        Monotone a ∧ a (Fin.last t) ≤ n) } :=
    ⟨t, ⟨a, by rw [← ha1, hlprod], ha2, f.ha _ ((𝕒                 _).mp ha3)⟩, rfl⟩
  have := hA.2 hmem
  omega

end OMA392

theorem OMA.solution : type_of% @Erdos392.erdos_392.variants.lower := by
  intro A hA
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [PNT392.Solution_1 c hc, 𝒱                          3] with n hsol hn
  obtain ⟨f, hf0, hcard⟩ := hsol
  have hlog : 0 < 𝒜        (n : ℝ) := 𝓎            (by exact_mod_cast (by omega : 1 < n))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hup : A n ≤ f.a.card := OMA392.upper_aux A n (by omega) (hA n (by omega)) f hf0
  obtain ⟨t, ⟨a, hprod, hmono, hlast⟩, htA⟩ := (hA n (by omega)).1
  have hlow := OMA392.lower_aux n t hn a hprod hmono hlast
  rw [htA] at hlow
  have hupR : (A n : ℝ) ≤ f.a.card := by exact_mod_cast hup
  have hnonneg : 0 ≤ (A n : ℝ) - n + n / 𝒜        n := by linarith
  rw [𝔘                   hnonneg, 𝔘                   (by positivity)]
  have : c * ((n : ℝ) / 𝒜        n) = c * n / 𝒜        n := by ring
  linarith
