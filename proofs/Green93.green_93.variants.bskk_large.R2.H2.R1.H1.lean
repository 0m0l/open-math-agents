import OMAReductions.R_Green93_green_93_variants_bskk_large_R2_H2_R1
import Mathlib
open Complex renaming norm_intCast → 𝓌,isPrimitiveRoot_exp → 𝔈,norm_natCast → 𝖁,exp → 𝖂
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_univ → 𝒥,card_univ → 𝒳,sum_le_sum → 𝒵,sum_congr → 𝒹,sum_const → 𝒽,mem_image → 𝓃,mem_of_mem_erase → 𝓅,card_le_card_of_injOn → 𝓈,mem_Icc → 𝓍,range → 𝓏,prod_eq_zero → 𝓑,sum_add_sum_compl → 𝓒,not_nonempty_iff_eq_empty → 𝓘,Icc → 𝓜,card_le_card → 𝓣,mem_biUnion → 𝓦,card_compl → 𝓪,mem_range → 𝓭,mem_compl → 𝓮,prod_ne_zero_iff → 𝓰,card_biUnion_le → 𝓱,card_biUnion → 𝓹,prod_const → 𝓾,card_val → 𝔇,card_powersetCard → 𝔒,card_erase_of_mem → 𝔓,mem_powersetCard → 𝔘,ne_of_mem_erase → 𝔛,disjoint_filter → 𝔜,card_image_le → 𝔣,card_le_univ → 𝔦,mem_product → 𝔪,sum_insert → 𝔭,card_range → 𝔮,card_bij → 𝔴,mul_sum → 𝔶,mem_coe → 𝔷,val → 𝖄,sum_subset → 𝖅,sum_sub_distrib → 𝖆,sum_mul → 𝖇,sum_le_sum_of_subset_of_nonneg → 𝖈,sum_ite_eq' → 𝖉,sum_ite → 𝖊,sum_image → 𝖋,sum_eq_zero → 𝖌,sum_eq_single → 𝖍,sum_eq_multiset_sum → 𝖎,sum_const_zero → 𝖏,sum_coe_sort → 𝖐,sum_add_distrib → 𝖑,subset_univ → 𝖒,single_le_sum → 𝖓,prod_le_prod → 𝖔,prod_eq_zero_iff → 𝖕,prod_eq_multiset_prod → 𝖖,prod_congr → 𝖗,powersetCard → 𝖘,notMem_empty → 𝖙,mul_prod_erase → 𝖚,mem_union_right → 𝖛,mem_union_left → 𝖜,mem_image_of_mem → 𝖝,mem_erase → 𝖞,mem_antidiagonal → 𝖟,max'_mem → Ā,le_max' → ā,induction_on → Ă,filter_subset → ă,ext_iff → Ą,disjoint_left → ą,card_union_le → Ć,card_product → ć,card_image_of_injective → Ĉ,card_filter_le → ĉ,add_sum_erase → Ċ
open Fintype renaming card_fin → 𝒯,card_fun → 𝓛,piFinset → 𝔁,card_coe → 𝔂,card_piFinset → 𝔚,mem_piFinset → 𝔞,card_bool → 𝔩,sum_equiv → 𝕾,equivFinOfCardEq → 𝕿,card → 𝖀
open Int renaming castRingHom → 𝒢,one_le_abs → 𝕊
open Multiset renaming card_map → 𝓻,map_map → 𝓽,prod_coe → 𝕲,powersetCard_map → 𝕳,pmap_eq_map → 𝕴,ofList → 𝕵,map_pmap → 𝕶,map_congr → 𝕷,map_coe → 𝕸,length_toList → 𝕹,esymm → 𝕺,coe_toList → 𝕻
open MvPolynomial renaming aeval → 𝒦,psum → 𝒱,esymm → 𝒲,C → 𝒷,rename → 𝓀,X → 𝓁,psum_isSymmetric → 𝓂,aeval_X → 𝓗,map → 𝓥,coeff_zero → 𝔄,aeval_C → 𝔊,coeff → 𝔑,eval → 𝔗,rename_C → 𝕔,notMem_support_iff → 𝕕,mul_esymm_eq_sum → 𝕖,monomial → 𝕗,induction_on → 𝕘,eval_X → 𝕙,eval_C → 𝕚,esymm_zero → 𝕛,esymmAlgHom → 𝕜,esymmAlgEquiv_apply → 𝕝,esymmAlgEquiv → 𝕞,coeff_sum → 𝕟,coeff_monomial → 𝕠,coeff_map → 𝕡,coeff_C_mul → 𝕢,coeff_C → 𝕣
open Nat renaming choose → 𝒬,mod_eq_of_lt → 𝒴,choose_mul_factorial_mul_factorial → 𝒻,sub_add_cancel → 𝒿,mul_div_cancel' → 𝓆,clog → 𝓊,pow_le_pow_left → 𝓓,factorial_succ → 𝓖,pow_le_pow_right → 𝓢,add_sub_of_le → 𝓬,mul_comm → 𝓴,mod_lt → 𝔀,lt_succ_iff → 𝔍,div_add_mod → 𝔎,mul_le_mul → 𝔔,eq_of_mul_eq_mul_right → 𝔖,strong_induction_on → 𝔡,mul_div_cancel_left → 𝔢,mod_self → 𝔤,totient_prime_pow → 𝔧,lt_div_iff_mul_lt → 𝔨,pow_lt_pow_right → 𝔫,div_le_of_le_mul → 𝔬,mul_le_mul_left → 𝔲,add_sub_cancel → 𝔳,floor → 𝔸,sub_sub_self → 𝔾,cast_ne_zero → 𝕀,totient_mul → 𝕁,prime_two → 𝕐,le_floor → 𝕒,floor_le → 𝕓
open Nat.Coprime renaming pow_left → 𝔏
open Polynomial renaming eval_prod → 𝒾,coeff_eq_zero_of_natDegree_lt → 𝓇,coeff_eq_esymm_roots_of_card → 𝓉,eval_map → 𝓎,monic_X_sub_C → 𝓐,aeval_def → 𝓚,X_sub_C_ne_zero → 𝓠,roots_X_sub_C → 𝓧,aeval → 𝓨,roots_prod → 𝓯,eval_mul → 𝓳,map_mul → 𝓶,natDegree_prod_of_monic → 𝓷,splits_iff_card_roots → 𝓺,monic_prod_of_monic → 𝓼,coeff_C_mul_X_pow → 𝓿,map_cyclotomic → 𝔃,coeff_map → 𝔐,map_map → 𝔙,prod_multiset_X_sub_C_of_monic_of_roots_card_eq → 𝕤,natDegree_neg → 𝕥,natDegree_le_of_dvd → 𝕦,natDegree_cyclotomic → 𝕧,mul_coeff_zero → 𝕨,leadingCoeff_neg → 𝕩,leadingCoeff_mul → 𝕪,leadingCoeff → 𝕫,finset_sum_coeff → 𝕬,coeff_zero_eq_eval_zero → 𝕭,coeff_add → 𝕮,coeff_X_pow → 𝕯,Monic → 𝕰
open Polynomial.cyclotomic renaming monic → 𝔯,irreducible_rat → 𝔰
open Real renaming sqrt → 𝒩,log → 𝒪,rpow_natCast → 𝒰,rpow_mul → 𝒶,rpow_le_rpow_of_exponent_le → 𝒸,rpow_le_rpow → 𝓋,rpow_add → 𝓔,sqrt_le_sqrt → 𝓙,log_le_sub_one_of_pos → 𝓩,sqrt_pos → 𝓫,log_pow → 𝓲,log_le_log → 𝓵,exp → 𝓸,one_le_rpow → 𝔅,le_log_iff_exp_le → 𝔟,exp_one_lt_d9 → 𝔱,exp_nat_mul → 𝔵,log_nonneg → 𝔹,sqrt_mul → 𝕂,sqrt_div → 𝕃,rpow_one → 𝕄,log_rpow → 𝕆,log_pos → 𝕌,log_mul → 𝕍,exp_pos → 𝕎,exp_log → 𝕏,sqrt_sq → Č,sqrt_one → č,sqrt_le_left → Ď,sqrt_eq_rpow → ď,rpow_sub_one → Đ,rpow_neg_one → đ,exp_le_exp → Ē
open Set renaming InjOn → 𝔉


/-!
# Proof of `Green93.green_93.variants.bskk_large.R2.H2.R1.H1`

Elementary self-contained bound on monic integer polynomials of degree `n` with coefficients in
`{0, ..., M}` (`1 <= M`, `(log M)^3 <= n`, `a_0 != 0`) admitting a divisor `g in Z[X]` with
`1 <= deg g <= n^(1/10)`.

Adapts the quantitative Kronecker, sparse-coefficient fiber, and cyclotomic anti-concentration
formalization from `Green93.green_93.variants.bskk_large.R1.H1` (`M >= 34`) uniformly to all
`M >= 1`:

1. **Quantitative Kronecker theorem (`quant_kronecker`):** Using Bertrand's postulate (`4d < p <= 8d`),
   Freshman's dream on power sums in `MvPolynomial (Fin d) Z`, `MvPolynomial.esymmAlgEquiv`, and
   Newton's identities (`MvPolynomial.mul_esymm_eq_sum`), every monic `G in Z[X]` of degree `d >= 1`
   with `G(0) != 0` either has all complex roots of unity or has a complex root `|z| > 2^(1/(8d^2))`.
2. **Sparse-coefficient fiber bound (`card_roots_le_of_large_norm`):** For fixed `z` with
   `|z|^q >= M + 1`, freezing coefficients outside multiples of `q` gives unique completion,
   so `#{a | F_a(z) = 0} <= (M + 1)^(n - ceil(n/q))`.
3. **Non-cyclotomic union bound (`card_noncyclotomic_le`):** Cauchy's root bound `|z| <= M + 1`
   bounds every coefficient of a monic factor `G` of degree `<= D = floor(n^(1/10))` by `(M + 2)^D`.
   Taking stride `q = 8 D^2 (clog 2 (M + 1) + 1)` cancels `log(M + 1)` and yields `exp(O(n^(8/15)) - Omega(n^(4/5)))`.
4. **Root-of-unity factors (`card_cyclotomic_le`):** Irreducibility of `cyclotomic m Q` forces
   `totient m <= D`, hence `m <= 2 D^2`. Freezing coordinates not divisible by `m` fixes the sum of
   `L = ceil(n/m)` uniform digits in `{0, ..., M}`, bounded uniformly by `(2 / sqrt L) (M + 1)^L`
   via `(b + eps) mod (M + 1)` double counting and the central binomial bound `C(r, r/2) / 2^r <= 1/sqrt r`.
   Summing over `m <= 2 D^2` gives `O(n^(-1/5))`, yielding `H1` with `c = 1/20`.
-/

namespace OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1

open Polynomial Finset Classical

/-! ### Section 1: Symmetric Polynomials, Newton Identities, and Quantitative Kronecker -/

private lemma monic_int_complex_roots {G : ℤ[X]} (hG : G.Monic) :
    ∃ z : Fin G.natDegree → ℂ,
      G.map (𝒢               ℂ) = ∏ i : Fin G.natDegree, (X - C (z i)) := by
  set Gc : ℂ[X] := G.map (𝒢               ℂ)
  have hGc_monic : Gc.Monic := hG.map _
  have hdeg : Gc.natDegree = G.natDegree := hG.natDegree_map _
  have hsplits : Gc.Splits := IsAlgClosed.splits Gc
  have hcard : Gc.roots.card = G.natDegree := by
    rw [← hdeg]
    exact 𝓺.mp                                hsplits
  have hprod : Gc = (Gc.roots.map fun r => X - C r).prod := by
    have h := 𝕤                                                          hGc_monic
      (𝓺.mp                                hsplits)
    exact h.symm
  let L := Gc.roots.toList
  have hLlen : L.length = G.natDegree := by
    rw [𝕹                     , hcard]
  refine ⟨fun i => L.get (i.cast hLlen.symm), ?_⟩
  rw [hprod]
  have hms : Gc.roots = 𝕵               L := (𝕻                   _).symm
  rw [hms, 𝕸               , 𝕲                ]
  have hofFn : L.map (fun r => X - C r) =
      List.ofFn (fun i : Fin G.natDegree => X - C (L.get (i.cast hLlen.symm))) := by
    apply List.ext_get (by simp [hLlen])
    intro i h1 h2
    simp [List.get_eq_getElem]
  rw [hofFn, List.prod_ofFn]

private lemma multiset_esymm_map_univ {d : ℕ} (z : Fin d → ℂ) (k : ℕ) :
    ((𝒞           : Finset (Fin d)).val.map z).esymm k =
      𝒦                  z (𝒲                  (Fin d) ℤ k) := by
  rw [𝕺             , 𝒲                 , map_sum, 𝖎                         ]
  simp only [map_prod, 𝓗                   , 𝖖                           ]
  rw [𝕳                        , 𝓽               ]
  have hval : ((𝒞           : Finset (Fin d)).powersetCard k).val.map 𝖄          =
      (𝒞           : Finset (Fin d)).val.powersetCard k := by
    simp [𝖘                  , 𝕶                , 𝕴                   ]
  rw [← hval, 𝓽               ]
  congr 1
  refine 𝕷                  rfl fun s _ => ?_
  simp [map_multiset_prod, 𝓽               , Function.comp_def]

private lemma aeval_esymm_roots {d : ℕ} (G : ℤ[X]) (hG : G.Monic) (hd : G.natDegree = d)
    (z : Fin d → ℂ) (hz : G.map (𝒢               ℂ) = ∏ i : Fin d, (X - C (z i)))
    (k : ℕ) (hk : k ≤ d) :
    𝒦                  z (𝒲                  (Fin d) ℤ k) =
      (((-1 : ℤ) ^ k * G.coeff (d - k) : ℤ) : ℂ) := by
  set Gc : ℂ[X] := G.map (𝒢               ℂ)
  have hGc_monic : Gc.Monic := hG.map _
  have hGc_deg : Gc.natDegree = d := (hG.natDegree_map _).trans hd
  have hroots : Gc.roots = (𝒞           : Finset (Fin d)).val.map z := by
    rw [show Gc = ∏ i : Fin d, (X - C (z i)) from hz]
    have hne : (∏ i : Fin d, (X - C (z i)) : ℂ[X]) ≠ 0 :=
      𝓰.mpr                       fun i _ => 𝓠                          _
    rw [𝓯                     (f := fun i : Fin d => (X - C (z i) : ℂ[X])) 𝒞           hne]
    simp [𝓧                       ]
  have hcard : Gc.roots.card = Gc.natDegree := by
    rw [hroots, 𝓻                , 𝔇              , 𝒳               , 𝒯               , hGc_deg]
  have hvieta := 𝓉                                       hcard (k := d - k) (by omega)
  rw [hGc_deg, hGc_monic.leadingCoeff, one_mul, 𝔾                hk] at hvieta
  have hcoeff : Gc.coeff (d - k) = (G.coeff (d - k) : ℂ) := by
    simp [Gc, 𝔐                   ]
  rw [hcoeff] at hvieta
  have hes : Gc.roots.esymm k = 𝒦                  z (𝒲                  (Fin d) ℤ k) := by
    rw [hroots]; exact multiset_esymm_map_univ z k
  rw [← hes]
  have hsign : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul := congrArg (fun x : ℂ => (-1 : ℂ) ^ k * x) hvieta
  rw [← mul_assoc, hsign, one_mul] at hmul
  push_cast
  exact hmul.symm

private lemma eval_symmetric_int {d : ℕ} (G : ℤ[X]) (hG : G.Monic) (hd : G.natDegree = d)
    (z : Fin d → ℂ) (hz : G.map (𝒢               ℂ) = ∏ i : Fin d, (X - C (z i)))
    (P : MvPolynomial (Fin d) ℤ) (hP : P.IsSymmetric) :
    ∃ m : ℤ, 𝒦                  z P = (m : ℂ) := by
  let e := 𝕞                          (Fin d) ℤ (𝒯                d)
  let Q : MvPolynomial (Fin d) ℤ := e.symm ⟨P, hP⟩
  have hPQ : (e Q).val = P := congrArg Subtype.val (e.apply_symm_apply ⟨P, hP⟩)
  let vals : Fin d → ℤ := fun k => (-1 : ℤ) ^ (k.val + 1) * G.coeff (d - (k.val + 1))
  refine ⟨𝔗                 vals Q, ?_⟩
  rw [← hPQ]
  have happly : ∀ R : MvPolynomial (Fin d) ℤ,
      𝒦                  z (e R).val = ((𝔗                 vals R : ℤ) : ℂ) := by
    intro R
    induction R using 𝕘                         with
    | C a =>
      have : (e (𝒷              a)).val = 𝒷              a := by
        change ((e (algebraMap ℤ (MvPolynomial (Fin d) ℤ) a)).val) = _
        rw [AlgEquiv.commutes]
        rfl
      rw [this, 𝔊                   , 𝕚                  ]
      rfl
    | add f g ihf ihg =>
      rw [map_add, Subalgebra.coe_add, map_add, map_add, Int.cast_add, ihf, ihg]
    | mul_X f k ihf =>
      rw [map_mul, Subalgebra.coe_mul, map_mul, map_mul, Int.cast_mul, ihf]
      congr 1
      have hX : (e (𝓁              k)).val = 𝒲                  (Fin d) ℤ (k.val + 1) := by
        rw [𝕝                               ]
        simp [𝕜                       ]
      rw [hX, 𝕙                  ]
      exact aeval_esymm_roots G hG hd z hz (k.val + 1) (by omega)
  exact happly Q

private lemma finset_sum_pow_char {R : Type*} [CommSemiring R] {ι : Type*}
    (p : ℕ) [Fact p.Prime] [CharP R p] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  induction s using Ă                   with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [𝔭                 ha, 𝔭                 ha, add_pow_char, ih]

private lemma psum_prime_mul_sub_pow {d p h : ℕ} (hp : p.Prime) :
    ∃ Q : MvPolynomial (Fin d) ℤ, Q.IsSymmetric ∧
      𝒱                 (Fin d) ℤ (p * h) - (𝒱                 (Fin d) ℤ h) ^ p =
        𝒷              (p : ℤ) * Q := by
  have : Fact p.Prime := ⟨hp⟩
  set F : MvPolynomial (Fin d) ℤ :=
    𝒱                 (Fin d) ℤ (p * h) - (𝒱                 (Fin d) ℤ h) ^ p
  have hF_symm : F.IsSymmetric := by
    intro σ
    have h1 := 𝓂                             (Fin d) ℤ (p * h) σ
    have h2 := 𝓂                             (Fin d) ℤ h σ
    simp only [F, map_sub, map_pow, h1, h2]
  have hmap_zero : 𝓥                (𝒢               (ZMod p)) F = 0 := by
    simp only [F, map_sub, map_pow]
    have hp1 : 𝓥                (𝒢               (ZMod p)) (𝒱                 (Fin d) ℤ (p * h)) =
        ∑ i : Fin d, (𝓁              i : MvPolynomial (Fin d) (ZMod p)) ^ (p * h) := by
      simp [𝒱                , map_sum, map_pow]
    have hp2 : 𝓥                (𝒢               (ZMod p)) (𝒱                 (Fin d) ℤ h) =
        ∑ i : Fin d, (𝓁              i : MvPolynomial (Fin d) (ZMod p)) ^ h := by
      simp [𝒱                , map_sum, map_pow]
    rw [hp1, hp2, finset_sum_pow_char p]
    have heq : ∀ i : Fin d,
        ((𝓁              i : MvPolynomial (Fin d) (ZMod p)) ^ h) ^ p =
          (𝓁              i : MvPolynomial (Fin d) (ZMod p)) ^ (p * h) := fun i => by
      rw [← pow_mul, 𝓴           ]
    simp_rw [heq]
    exact sub_self _
  have hdvd_coeff : ∀ m : Fin d →₀ ℕ, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : 𝔑                  m (𝓥                (𝒢               (ZMod p)) F) = 0 := by
      rw [hmap_zero, 𝔄                      ]
    rw [𝕡                     ] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (F.coeff m) p).mp h0
  let Q : MvPolynomial (Fin d) ℤ :=
    ∑ m ∈ F.support, 𝕗                     m (F.coeff m / (p : ℤ))
  have hFQ : F = 𝒷              (p : ℤ) * Q := by
    ext m
    rw [𝕢                       , 𝕟                     ]
    simp only [𝕠                          ]
    rw [𝖉                 ]
    by_cases hm : m ∈ F.support
    · rw [if_pos hm]
      exact (Int.mul_ediv_cancel' (hdvd_coeff m)).symm
    · rw [if_neg hm, mul_zero]
      exact 𝕕.mp                               hm
  have hQ_symm : Q.IsSymmetric := by
    intro σ
    have h1 : 𝒷              (p : ℤ) * 𝓀                   σ Q = 𝒷              (p : ℤ) * Q := by
      calc 𝒷              (p : ℤ) * 𝓀                   σ Q
          = 𝓀                   σ (𝒷              (p : ℤ)) * 𝓀                   σ Q := by
              rw [𝕔                    ]
        _ = 𝓀                   σ (𝒷              (p : ℤ) * Q) := (map_mul _ _ _).symm
        _ = 𝓀                   σ F := by rw [← hFQ]
        _ = F := hF_symm σ
        _ = 𝒷              (p : ℤ) * Q := hFQ
    have hp0 : (𝒷              (p : ℤ) : MvPolynomial (Fin d) ℤ) ≠ 0 := by
      intro hc
      have h0 := congrArg (𝔑                  0) hc
      rw [𝕣                   , if_pos rfl, 𝔄                      ] at h0
      exact hp.ne_zero (Int.natCast_eq_zero.mp h0)
    exact mul_left_cancel₀ hp0 h1
  exact ⟨Q, hQ_symm, hFQ⟩

private lemma aeval_esymm_eq_of_psum_eq {d : ℕ} (u v : Fin d → ℂ)
    (hsum : ∀ h : ℕ, 1 ≤ h → h ≤ d → ∑ i : Fin d, u i ^ h = ∑ i : Fin d, v i ^ h) :
    ∀ k : ℕ, k ≤ d →
      𝒦                  u (𝒲                  (Fin d) ℤ k) =
      𝒦                  v (𝒲                  (Fin d) ℤ k) := by
  intro k hk
  induction k using 𝔡                       with
  | h k ih =>
    cases k with
    | zero => simp [𝕛                      ]
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := 𝕀.mpr                (Nat.succ_ne_zero m)
      have hnewt := 𝕖                             (Fin d) ℤ (m + 1)
      have hu := congrArg (𝒦                  u) hnewt
      have hv := congrArg (𝒦                  v) hnewt
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hu hv
      apply mul_left_cancel₀ hm1
      rw [hu, hv]
      congr 1
      refine 𝒹                rfl fun a ha => ?_
      have ha1 : a.1 < m + 1 := (𝒜.mp                 ha).2
      have ha_sum : a.1 + a.2 = m + 1 := by
        simpa [𝖟                      ] using (𝒜.mp                 ha).1
      have ha2_pos : 1 ≤ a.2 := by omega
      have ha2_le : a.2 ≤ d := by omega
      have hes : 𝒦                  u (𝒲                  (Fin d) ℤ a.1) =
          𝒦                  v (𝒲                  (Fin d) ℤ a.1) := ih a.1 ha1 (by omega)
      have hps : 𝒦                  u (𝒱                 (Fin d) ℤ a.2) =
          𝒦                  v (𝒱                 (Fin d) ℤ a.2) := by
        simp only [𝒱                , map_sum, map_pow, 𝓗                   ]
        exact hsum a.2 ha2_pos ha2_le
      rw [hes, hps]

private lemma prod_X_sub_C_eq_of_esymm_eq {d : ℕ} (u v : Fin d → ℂ)
    (hes : ∀ k : ℕ, k ≤ d →
      𝒦                  u (𝒲                  (Fin d) ℤ k) =
      𝒦                  v (𝒲                  (Fin d) ℤ k)) :
    (∏ i : Fin d, (X - C (u i)) : ℂ[X]) = ∏ i : Fin d, (X - C (v i)) := by
  set Pu : ℂ[X] := ∏ i : Fin d, (X - C (u i))
  set Pv : ℂ[X] := ∏ i : Fin d, (X - C (v i))
  have hPu_monic : Pu.Monic := 𝓼                              _ _ fun i _ => 𝓐                        _
  have hPv_monic : Pv.Monic := 𝓼                              _ _ fun i _ => 𝓐                        _
  have hPu_deg : Pu.natDegree = d := by
    rw [𝓷                                  _ _ fun i _ => 𝓐                        _]
    simp
  have hPv_deg : Pv.natDegree = d := by
    rw [𝓷                                  _ _ fun i _ => 𝓐                        _]
    simp
  have hPu_roots : Pu.roots = (𝒞           : Finset (Fin d)).val.map u := by
    rw [𝓯                     (f := fun i : Fin d => (X - C (u i) : ℂ[X])) 𝒞          
      (𝓰.mpr                       fun i _ => 𝓠                          _)]
    simp [𝓧                       ]
  have hPv_roots : Pv.roots = (𝒞           : Finset (Fin d)).val.map v := by
    rw [𝓯                     (f := fun i : Fin d => (X - C (v i) : ℂ[X])) 𝒞          
      (𝓰.mpr                       fun i _ => 𝓠                          _)]
    simp [𝓧                       ]
  have hPu_card : Pu.roots.card = Pu.natDegree := by
    rw [hPu_roots, 𝓻                , 𝔇              , 𝒳               , 𝒯               , hPu_deg]
  have hPv_card : Pv.roots.card = Pv.natDegree := by
    rw [hPv_roots, 𝓻                , 𝔇              , 𝒳               , 𝒯               , hPv_deg]
  ext k
  by_cases hk : k ≤ d
  · rw [𝓉                                       hPu_card (hPu_deg ▸ hk),
      𝓉                                       hPv_card (hPv_deg ▸ hk),
      hPu_deg, hPv_deg, hPu_monic.leadingCoeff, hPv_monic.leadingCoeff]
    congr 1
    have h1 : Pu.roots.esymm (d - k) = 𝒦                  u (𝒲                  (Fin d) ℤ (d - k)) := by
      rw [hPu_roots]; exact multiset_esymm_map_univ u (d - k)
    have h2 : Pv.roots.esymm (d - k) = 𝒦                  v (𝒲                  (Fin d) ℤ (d - k)) := by
      rw [hPv_roots]; exact multiset_esymm_map_univ v (d - k)
    rw [h1, h2]
    exact hes (d - k) (by omega)
  · rw [𝓇                                        (by omega),
      𝓇                                        (by omega)]

/-- Quantitative Kronecker theorem: every monic `G ∈ ℤ[X]` of degree `d ≥ 1` with `G.coeff 0 ≠ 0`
either has a complex root `z` with `‖z‖ > 2 ^ (1 / (8 * d ^ 2))`, or every complex root of `G`
is a root of unity. -/
private lemma quant_kronecker {G : ℤ[X]} (hG : G.Monic) (hd : 1 ≤ G.natDegree)
    (h0 : G.coeff 0 ≠ 0) :
    (∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧
      (2 : ℝ) ^ ((1 : ℝ) / (8 * (G.natDegree : ℝ) ^ 2)) < ‖z‖) ∨
    (∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ z ^ m = 1) := by
  set d := G.natDegree
  obtain ⟨z, hz⟩ := monic_int_complex_roots hG
  by_cases hbig : ∃ i : Fin d, (2 : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ) ^ 2)) < ‖z i‖
  · obtain ⟨i, hi⟩ := hbig
    left
    refine ⟨z i, ?_, hi⟩
    rw [hz, 𝒾                   ]
    exact 𝓑                   (𝒥               i) (by simp)
  · push_neg at hbig
    right
    obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * d) (by omega)
    have hsum_eq : ∀ h : ℕ, 1 ≤ h → h ≤ d → ∑ i : Fin d, (z i ^ p) ^ h = ∑ i : Fin d, z i ^ h := by
      intro h hh1 hhd
      have heq_pow : ∑ i : Fin d, (z i ^ p) ^ h = ∑ i : Fin d, z i ^ (p * h) :=
        𝒹                rfl fun i _ => by rw [← pow_mul]
      rw [heq_pow]
      obtain ⟨Sh, hSh⟩ := eval_symmetric_int G hG rfl z hz
        (𝒱                 (Fin d) ℤ h) (𝓂                             _ _ _)
      obtain ⟨Sph, hSph⟩ := eval_symmetric_int G hG rfl z hz
        (𝒱                 (Fin d) ℤ (p * h)) (𝓂                             _ _ _)
      obtain ⟨Q, hQ_symm, hFQ⟩ := psum_prime_mul_sub_pow (d := d) (h := h) hp
      obtain ⟨mQ, hmQ⟩ := eval_symmetric_int G hG rfl z hz Q hQ_symm
      have hSh_eq : ∑ i : Fin d, z i ^ h = (Sh : ℂ) := by
        simpa [𝒱                , map_sum, map_pow, 𝓗                   ] using hSh
      have hSph_eq : ∑ i : Fin d, z i ^ (p * h) = (Sph : ℂ) := by
        simpa [𝒱                , map_sum, map_pow, 𝓗                   ] using hSph
      have hdiff_c : ((Sph - Sh ^ p : ℤ) : ℂ) = ((p * mQ : ℤ) : ℂ) := by
        have h := congrArg (𝒦                  z) hFQ
        simp only [map_sub, map_pow, map_mul, 𝔊                   , map_intCast, map_natCast,
          eq_intCast, Int.cast_natCast] at h
        rw [hSph, hSh, hmQ] at h
        push_cast
        exact h
      have hdiff_int : Sph - Sh ^ p = (p : ℤ) * mQ := Int.cast_injective hdiff_c
      have hfermat : (p : ℤ) ∣ Sh ^ p - Sh := (Int.ModEq.pow_prime_eq_self hp Sh).symm.dvd
      have hdvd : (p : ℤ) ∣ Sph - Sh := by
        have hadd := dvd_add (⟨mQ, hdiff_int⟩ : (p : ℤ) ∣ Sph - Sh ^ p) hfermat
        rwa [show Sph - Sh ^ p + (Sh ^ p - Sh) = Sph - Sh by ring] at hadd
      -- Bound |Sh| < 2d and |Sph| <= 2d
      have hnorm_bound : ∀ k : ℕ, k ≤ 8 * d ^ 2 → ‖∑ i : Fin d, z i ^ k‖ ≤ 2 * (d : ℝ) := by
        intro k hk
        calc ‖∑ i : Fin d, z i ^ k‖
            ≤ ∑ i : Fin d, ‖z i ^ k‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, ‖z i‖ ^ k := 𝒹                rfl fun i _ => norm_pow _ _
          _ ≤ ∑ _i : Fin d, ((2 : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ) ^ 2))) ^ k :=
              𝒵                 fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hbig i) k
          _ = (d : ℝ) * (2 : ℝ) ^ ((k : ℝ) / (8 * (d : ℝ) ^ 2)) := by
              rw [𝒽               , 𝒳               , 𝒯               , nsmul_eq_mul,
                ← 𝒰                , ← 𝒶             (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; ring
          _ ≤ (d : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply 𝒸                                (by norm_num)
              rw [div_le_one (by positivity)]
              exact_mod_cast hk
          _ = 2 * (d : ℝ) := by rw [𝕄            ]; ring
      have hSh_le : |(Sh : ℝ)| ≤ 2 * (d : ℝ) := by
        have hb := hnorm_bound h (by nlinarith)
        rw [hSh_eq, 𝓌                   ] at hb
        exact hb
      have hSph_le : |(Sph : ℝ)| ≤ 2 * (d : ℝ) := by
        have hb := hnorm_bound (p * h) (by nlinarith)
        rw [hSph_eq, 𝓌                   ] at hb
        exact hb
      have habs_lt : |(Sph - Sh : ℤ)| < (p : ℤ) := by
        have hr : (|(Sph - Sh : ℤ)| : ℝ) < (p : ℝ) := by
          have hp_r : (4 * (d : ℝ)) < (p : ℝ) := by exact_mod_cast hp_gt
          have htri : |(Sph : ℝ) - (Sh : ℝ)| ≤ |(Sph : ℝ)| + |(Sh : ℝ)| := abs_sub _ _
          push_cast
          linarith
        exact_mod_cast hr
      have heq_int : Sph - Sh = 0 := by
        obtain ⟨c, hc⟩ := hdvd
        by_contra hne
        have hc0 : c ≠ 0 := fun h0 => hne (by simp [hc, h0])
        have h1 : (p : ℤ) ≤ |(Sph - Sh : ℤ)| := by
          rw [hc, abs_mul, abs_of_pos (by exact_mod_cast hp.pos : (0 : ℤ) < p)]
          have : 1 ≤ |c| := 𝕊              hc0
          nlinarith
        omega
      rw [hSph_eq, hSh_eq]
      have : Sph = Sh := sub_eq_zero.mp heq_int
      rw [this]
    have hpoly_eq : (∏ i : Fin d, (X - C (z i ^ p)) : ℂ[X]) = ∏ i : Fin d, (X - C (z i)) :=
      prod_X_sub_C_eq_of_esymm_eq (fun i => z i ^ p) z
        (aeval_esymm_eq_of_psum_eq (fun i => z i ^ p) z hsum_eq)
    have hpow_mem : ∀ w ∈ 𝒞.image           z, w ^ p ∈ 𝒞.image           z := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := 𝓃.mp                hw
      have hroot : (∏ j : Fin d, (X - C (z j)) : ℂ[X]).eval (z i ^ p) = 0 := by
        rw [← hpoly_eq, 𝒾                   ]
        exact 𝓑                   (𝒥               i) (by simp)
      rw [𝒾                   , 𝖕                      ] at hroot
      obtain ⟨j, _, hj⟩ := hroot
      have heq : z i ^ p = z j := sub_eq_zero.mp (by simpa using hj)
      exact 𝓃.mpr                ⟨j, 𝒥               j, heq.symm⟩
    let i0 : Fin d := ⟨0, hd⟩
    have hz0_ne : z i0 ≠ 0 := by
      intro hz0
      have hev : (G.map (𝒢               ℂ)).eval 0 = 0 := by
        rw [hz, 𝒾                   ]
        exact 𝓑                   (𝒥               i0) (by simp [hz0])
      rw [← 𝕭                                 , 𝔐                   ] at hev
      exact h0 (by simpa using hev)
    have hiter : ∀ k : ℕ, z i0 ^ (p ^ k) ∈ 𝒞.image           z := by
      intro k
      induction k with
      | zero => simp [𝖝                       z (𝒥               i0)]
      | succ k ih =>
        rw [pow_succ, pow_mul]
        exact hpow_mem _ ih
    have hnotinj : ¬ 𝔉         (fun k : ℕ => z i0 ^ (p ^ k)) (𝓏            (d + 1) : Set ℕ) := by
      intro hinj
      have hcard_le : (𝓏            (d + 1)).card ≤ (𝒞.image           z).card :=
        𝓈                            (fun k => z i0 ^ (p ^ k)) (fun k _ => 𝔷.mpr              (hiter k)) hinj
      have him_le : (𝒞.image           z).card ≤ d := by
        exact 𝔣.trans                    (by rw [𝒳               , 𝒯               ])
      rw [𝔮                ] at hcard_le
      omega
    unfold 𝔉         at hnotinj
    push_neg at hnotinj
    obtain ⟨a, _, b, _, hab_eq, hab_ne⟩ := hnotinj
    have hlt_or : a < b ∨ b < a := Nat.lt_or_gt_of_ne hab_ne
    have hex_m : ∃ m : ℕ, 1 ≤ m ∧ z i0 ^ m = 1 := by
      rcases hlt_or with hlt | hlt
      · have hpow_lt : p ^ a < p ^ b := 𝔫                    hp.one_lt hlt
        refine ⟨p ^ b - p ^ a, by omega, ?_⟩
        have hmul : z i0 ^ (p ^ a) * z i0 ^ (p ^ b - p ^ a) = z i0 ^ (p ^ a) * 1 := by
          rw [← pow_add, 𝓬                 hpow_lt.le, mul_one, hab_eq]
        exact mul_left_cancel₀ (pow_ne_zero _ hz0_ne) hmul
      · have hpow_lt : p ^ b < p ^ a := 𝔫                    hp.one_lt hlt
        refine ⟨p ^ a - p ^ b, by omega, ?_⟩
        have hmul : z i0 ^ (p ^ b) * z i0 ^ (p ^ a - p ^ b) = z i0 ^ (p ^ b) * 1 := by
          rw [← pow_add, 𝓬                 hpow_lt.le, mul_one, hab_eq.symm]
        exact mul_left_cancel₀ (pow_ne_zero _ hz0_ne) hmul
    refine ⟨z i0, ?_, hex_m⟩
    rw [hz, 𝒾                   ]
    exact 𝓑                   (𝒥               i0) (by simp)

/-! ### Section 2: Sparse-Coefficient Fiber Bound -/

private lemma card_div_indices (n q : ℕ) (hq : 1 ≤ q) :
    ((𝒞           : Finset (Fin n)).filter fun j : Fin n => q ∣ j.val).card =
      (n + q - 1) / q := by
  have hbij : ((𝒞           : Finset (Fin n)).filter fun j : Fin n => q ∣ j.val).card =
      (𝓏            ((n + q - 1) / q)).card := by
    refine 𝔴               (fun j _ => j.val / q) ?_ ?_ ?_
    · intro j hj
      have hjlt : j.val < n := j.isLt
      have hdvd : q ∣ j.val := (𝒜.mp                 hj).2
      rw [𝓭               ]
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, 𝔢                       _ hq]
      have hkq_lt : k * q < n := by nlinarith [𝓴            k q]
      exact (𝔨                     (by omega : 0 < q)).mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hdiv
      have h1 : q ∣ j₁.val := (𝒜.mp                 hj₁).2
      have h2 : q ∣ j₂.val := (𝒜.mp                 hj₂).2
      apply Fin.ext
      rw [← 𝓆                   h1, ← 𝓆                   h2, hdiv]
    · intro k hk
      rw [𝓭               ] at hk
      have hkq : k * q < n := by
        have h1 := (𝔨                     (by omega : 0 < q)).mp hk
        omega
      refine ⟨⟨k * q, hkq⟩, 𝒜.mpr                 ⟨𝒥               _, dvd_mul_left q k⟩, ?_⟩
      exact Nat.mul_div_cancel k hq
  rw [hbij, 𝔮                ]

private lemma eval_monicPoly_complex {n : ℕ} (a : Fin n → ℕ) (z : ℂ) :
    ((Green93.monicPoly a).map (𝒢               ℂ)).eval z =
      z ^ n + ∑ j : Fin n, (a j : ℂ) * z ^ j.val := by
  simp [Green93.monicPoly, 𝓎                  , Polynomial.eval₂_add, Polynomial.eval₂_finset_sum]

/-- For fixed `z ∈ ℂ` and stride `q ≥ 1` with `‖z‖ ^ q ≥ M + 1`, freezing coefficients outside
multiples of `q` uniquely determines the remaining coefficients, bounding the zero-set size. -/
private lemma card_roots_le_of_large_norm {M n q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (z : ℂ) (hz : (M + 1 : ℝ) ≤ ‖z‖ ^ q) :
    ((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
      ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval z = 0).card ≤
      (M + 1) ^ (n - (n + q - 1) / q) := by
  let S : Finset (Fin n) := 𝒞.filter           fun j => q ∣ j.val
  let T : Finset (Fin n) := Sᶜ
  have hS : S.card = (n + q - 1) / q := card_div_indices n q hq
  have hT : T.card = n - (n + q - 1) / q := by
    rw [𝓪                , 𝒯               , hS]
  let bad := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
    ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval z = 0
  have hinj : 𝔉         (fun (a : Fin n → Fin (M + 1)) (j : T) => a j.val) (bad : Set _) := by
    intro a ha b hb hagree
    by_contra hne
    have hdiff_ne : (𝒞.filter           fun j : Fin n => a j ≠ b j).Nonempty := by
      by_contra hempty
      rw [𝓘                               ] at hempty
      apply hne; funext j
      by_contra hj
      have : j ∈ 𝒞.filter           fun j : Fin n => a j ≠ b j :=
        𝒜.mpr                 ⟨𝒥               j, hj⟩
      rw [hempty] at this; exact 𝖙                   j this
    have hsubS : (𝒞.filter           fun j : Fin n => a j ≠ b j) ⊆ S := by
      intro j hj
      by_contra hjS
      have hjT : j ∈ T := 𝓮.mpr                hjS
      have heq := congr_fun hagree ⟨j, hjT⟩
      exact (𝒜.mp                 hj).2 heq
    let Dset := 𝒞.filter           fun j : Fin n => a j ≠ b j
    let j0 := Dset.max' hdiff_ne
    have hj0_mem : j0 ∈ Dset := Ā               Dset hdiff_ne
    have hj0_S : j0 ∈ S := hsubS hj0_mem
    have hj0_dvd : q ∣ j0.val := (𝒜.mp                 hj0_S).2
    obtain ⟨h, hh⟩ := hj0_dvd
    have ha0 := (𝒜.mp                 ha).2
    have hb0 := (𝒜.mp                 hb).2
    rw [eval_monicPoly_complex] at ha0 hb0
    have hsub_zero : ∑ j ∈ Dset, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val = 0 := by
      have hdiff : ∑ j : Fin n, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val = 0 := by
        have h1 : ∑ j : Fin n, (a j : ℂ) * z ^ j.val = ∑ j : Fin n, (b j : ℂ) * z ^ j.val := by
          linear_combination ha0 - hb0
        calc ∑ j : Fin n, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val
            = ∑ j : Fin n, ((a j : ℂ) * z ^ j.val - (b j : ℂ) * z ^ j.val) :=
                𝒹                rfl fun j _ => sub_mul _ _ _
          _ = ∑ j : Fin n, (a j : ℂ) * z ^ j.val - ∑ j : Fin n, (b j : ℂ) * z ^ j.val :=
                𝖆                      _ _
          _ = 0 := sub_eq_zero.mpr h1
      rw [← hdiff]
      apply 𝖅                 (𝖒                  _)
      intro j _ hjD
      have hab : a j = b j := by
        by_contra hne'; exact hjD (𝒜.mpr                 ⟨𝒥               j, hne'⟩)
      simp [hab]
    have hsplit : ((a j0 : ℂ) - (b j0 : ℂ)) * z ^ j0.val =
        - ∑ j ∈ Dset.erase j0, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val := by
      have h1 := Ċ                    _ (fun j : Fin n => ((a j : ℂ) - (b j : ℂ)) * z ^ j.val) hj0_mem
      exact eq_neg_of_add_eq_zero_left (h1.trans hsub_zero)
    set r : ℝ := ‖z‖ ^ q
    have hr_ge : (M + 1 : ℝ) ≤ r := hz
    have hr_gt1 : (1 : ℝ) < r := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hcoeff_ge1 : (1 : ℝ) ≤ ‖(a j0 : ℂ) - (b j0 : ℂ)‖ := by
      have hab_ne : (a j0 : ℕ) ≠ (b j0 : ℕ) := fun e => (𝒜.mp                 hj0_mem).2 (Fin.ext e)
      have hz_ne : ((a j0 : ℤ) - (b j0 : ℤ)) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |(a j0 : ℤ) - (b j0 : ℤ)| := 𝕊              hz_ne
      have hcast : ((a j0 : ℂ) - (b j0 : ℂ)) = (((a j0 : ℤ) - (b j0 : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [hcast, 𝓌                   ]
      exact_mod_cast h1
    have hLHS : r ^ h ≤ ‖((a j0 : ℂ) - (b j0 : ℂ)) * z ^ j0.val‖ := by
      rw [norm_mul, norm_pow, hh, pow_mul]
      calc r ^ h = 1 * r ^ h := (one_mul _).symm
        _ ≤ ‖(a j0 : ℂ) - (b j0 : ℂ)‖ * r ^ h := mul_le_mul_of_nonneg_right hcoeff_ge1 (by positivity)
    have hRHS : ‖- ∑ j ∈ Dset.erase j0, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val‖ ≤ r ^ h - 1 := by
      rw [norm_neg]
      have h1 : ‖∑ j ∈ Dset.erase j0, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val‖ ≤
          ∑ j ∈ Dset.erase j0, (M : ℝ) * r ^ (j.val / q) := by
        calc ‖∑ j ∈ Dset.erase j0, ((a j : ℂ) - (b j : ℂ)) * z ^ j.val‖
            ≤ ∑ j ∈ Dset.erase j0, ‖((a j : ℂ) - (b j : ℂ)) * z ^ j.val‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Dset.erase j0, (M : ℝ) * r ^ (j.val / q) := by
              refine 𝒵                 fun j hj => ?_
              have hjD : j ∈ Dset := 𝓅                       hj
              have hjdvd : q ∣ j.val := (𝒜.mp                 (hsubS hjD)).2
              rw [norm_mul, norm_pow]
              have hpow : ‖z‖ ^ j.val = r ^ (j.val / q) := by
                rw [show r = ‖z‖ ^ q from rfl, ← pow_mul, 𝓆                   hjdvd]
              rw [hpow]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcast : ((a j : ℂ) - (b j : ℂ)) = (((a j : ℤ) - (b j : ℤ) : ℤ) : ℂ) := by push_cast; ring
              rw [hcast, 𝓌                   ]
              have ha_le : (a j : ℕ) ≤ M := 𝔍.mp               (a j).isLt
              have hb_le : (b j : ℕ) ≤ M := 𝔍.mp               (b j).isLt
              have habs : |(a j : ℤ) - (b j : ℤ)| ≤ M := by rw [abs_le]; omega
              exact_mod_cast habs
      have h2 : ∑ j ∈ Dset.erase j0, (M : ℝ) * r ^ (j.val / q) ≤
          ∑ i ∈ 𝓏            h, (M : ℝ) * r ^ i := by
        have hmap : ∑ j ∈ Dset.erase j0, (M : ℝ) * r ^ (j.val / q) =
            ∑ i ∈ (Dset.erase j0).image (fun j : Fin n => j.val / q), (M : ℝ) * r ^ i := by
          symm
          apply 𝖋               
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have hd₁ : q ∣ j₁.val := (𝒜.mp                 (hsubS (𝓅                       hj₁))).2
          have hd₂ : q ∣ j₂.val := (𝒜.mp                 (hsubS (𝓅                       hj₂))).2
          apply Fin.ext
          rw [← 𝓆                   hd₁, ← 𝓆                   hd₂, heq]
        rw [hmap]
        apply 𝖈                                    
        · intro i hi
          obtain ⟨j, hj, rfl⟩ := 𝓃.mp                hi
          rw [𝓭               ]
          have hj_le : j ≤ j0 := ā              Dset j (𝓅                       hj)
          have hj_ne : j ≠ j0 := 𝔛                      hj
          have hj_lt : j.val < j0.val := lt_of_le_of_ne hj_le (fun e => hj_ne (Fin.ext e))
          have hjdvd : q ∣ j.val := (𝒜.mp                 (hsubS (𝓅                       hj))).2
          rw [hh] at hj_lt
          have := 𝓆                   hjdvd
          nlinarith
        · intro i _ _; positivity
      have hgeom : ∑ i ∈ 𝓏            h, (M : ℝ) * r ^ i = (M : ℝ) * ((r ^ h - 1) / (r - 1)) := by
        rw [← 𝔶             , geom_sum_eq hr_gt1.ne']
      have h3 : (M : ℝ) * ((r ^ h - 1) / (r - 1)) ≤ r ^ h - 1 := by
        have hr1 : 0 < r - 1 := by linarith
        have hrM : (M : ℝ) ≤ r - 1 := by linarith
        have hrpow : 0 ≤ r ^ h - 1 := by
          have : (1 : ℝ) ≤ r ^ h := one_le_pow₀ (by linarith)
          linarith
        calc (M : ℝ) * ((r ^ h - 1) / (r - 1))
            ≤ (r - 1) * ((r ^ h - 1) / (r - 1)) :=
              mul_le_mul_of_nonneg_right hrM (div_nonneg hrpow hr1.le)
          _ = r ^ h - 1 := mul_div_cancel₀ _ hr1.ne'
      linarith
    rw [hsplit] at hLHS
    linarith
  have hcard := 𝓈                            (fun (a : Fin n → Fin (M + 1)) (j : T) => a j.val)
    (fun _ _ => 𝒥               _) hinj
  simpa [𝓛               , 𝒯               , hT] using hcard

/-! ### Section 3: Cauchy Root Bound and Non-Cyclotomic Factor Union Bound -/

private lemma cauchy_root_bound {M n : ℕ} (hM : 1 ≤ M) (a : Fin n → Fin (M + 1))
    (z : ℂ) (hz : ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval z = 0) :
    ‖z‖ ≤ (M + 1 : ℝ) := by
  by_contra hgt
  push_neg at hgt
  rw [eval_monicPoly_complex] at hz
  have hzn : z ^ n = - ∑ j : Fin n, (a j : ℂ) * z ^ j.val := eq_neg_of_add_eq_zero_left hz
  have h1 : ‖z‖ ^ n = ‖- ∑ j : Fin n, (a j : ℂ) * z ^ j.val‖ := by
    rw [← norm_pow, hzn]
  have hr1 : (1 : ℝ) < ‖z‖ := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have h2 : ‖- ∑ j : Fin n, (a j : ℂ) * z ^ j.val‖ ≤ ‖z‖ ^ n - 1 := by
    rw [norm_neg]
    calc ‖∑ j : Fin n, (a j : ℂ) * z ^ j.val‖
        ≤ ∑ j : Fin n, ‖(a j : ℂ) * z ^ j.val‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, (M : ℝ) * ‖z‖ ^ j.val := by
          refine 𝒵                 fun j _ => ?_
          rw [norm_mul, norm_pow, 𝖁                   ]
          have : ((a j : ℕ) : ℝ) ≤ M := by exact_mod_cast 𝔍.mp               (a j).isLt
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (M : ℝ) * ∑ i ∈ 𝓏            n, ‖z‖ ^ i := by
          rw [← 𝔶             , Fin.sum_univ_eq_sum_range (fun i => ‖z‖ ^ i) n]
      _ = (M : ℝ) * ((‖z‖ ^ n - 1) / (‖z‖ - 1)) := by rw [geom_sum_eq hr1.ne']
      _ ≤ ‖z‖ ^ n - 1 := by
          have hz1 : 0 < ‖z‖ - 1 := by linarith
          have hzM : (M : ℝ) ≤ ‖z‖ - 1 := by linarith
          have hzn1 : 0 ≤ ‖z‖ ^ n - 1 := by
            have : (1 : ℝ) ≤ ‖z‖ ^ n := one_le_pow₀ (by linarith)
            linarith
          calc (M : ℝ) * ((‖z‖ ^ n - 1) / (‖z‖ - 1))
              ≤ (‖z‖ - 1) * ((‖z‖ ^ n - 1) / (‖z‖ - 1)) :=
                mul_le_mul_of_nonneg_right hzM (div_nonneg hzn1 hz1.le)
            _ = ‖z‖ ^ n - 1 := mul_div_cancel₀ _ hz1.ne'
  linarith

private lemma monic_coeff_bound_of_roots {G : ℤ[X]} (hG : G.Monic) (B : ℕ)
    (hroots : ∀ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 → ‖z‖ ≤ (B : ℝ)) :
    ∀ k : ℕ, k < G.natDegree → |G.coeff k| ≤ ((B + 1 : ℕ) ^ G.natDegree : ℤ) := by
  set d := G.natDegree
  obtain ⟨z, hz⟩ := monic_int_complex_roots hG
  intro k hk
  have hz_le : ∀ i : Fin d, ‖z i‖ ≤ (B : ℝ) := fun i => by
    apply hroots (z i)
    rw [hz, 𝒾                   ]
    exact 𝓑                   (𝒥               i) (by simp)
  have hes := aeval_esymm_roots G hG rfl z hz (d - k) (by omega)
  rw [𝔾                hk.le] at hes
  have hnorm : |(G.coeff k : ℝ)| ≤ (𝒬          d (d - k) : ℝ) * (B : ℝ) ^ (d - k) := by
    have h1 : ‖(((-1 : ℤ) ^ (d - k) * G.coeff k : ℤ) : ℂ)‖ = |(G.coeff k : ℝ)| := by
      rw [𝓌                   ]
      push_cast
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, ← hes, 𝒲                 , map_sum]
    calc ‖∑ t ∈ (𝒞           : Finset (Fin d)).powersetCard (d - k),
            𝒦                  z (∏ i ∈ t, 𝓁              i)‖
        ≤ ∑ t ∈ (𝒞           : Finset (Fin d)).powersetCard (d - k),
            ‖𝒦                  z (∏ i ∈ t, 𝓁              i)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ (𝒞           : Finset (Fin d)).powersetCard (d - k), (B : ℝ) ^ (d - k) := by
          refine 𝒵                 fun t ht => ?_
          rw [map_prod, norm_prod]
          have hcard_t : t.card = d - k := (𝔘.mp                       ht).2
          calc ∏ i ∈ t, ‖𝒦                  z (𝓁              i)‖
              ≤ ∏ _i ∈ t, (B : ℝ) := 𝖔                   (fun _ _ => norm_nonneg _)
                  fun i _ => by simpa using hz_le i
            _ = (B : ℝ) ^ (d - k) := by rw [𝓾                , hcard_t]
      _ = (𝒬          d (d - k) : ℝ) * (B : ℝ) ^ (d - k) := by
          rw [𝒽               , 𝔒                       , 𝒳               , 𝒯               , nsmul_eq_mul]
  have hbinom : (𝒬          d (d - k) : ℝ) * (B : ℝ) ^ (d - k) ≤ ((B : ℝ) + 1) ^ d := by
    have hsum : ((B : ℝ) + 1) ^ d = ∑ j ∈ 𝓏            (d + 1), (B : ℝ) ^ j * (1 : ℝ) ^ (d - j) * (𝒬          d j : ℝ) := by
      rw [add_pow]
    rw [hsum]
    have hmem : d - k ∈ 𝓏            (d + 1) := 𝓭.mpr                (by omega)
    have hle := 𝖓                    (f := fun j => (B : ℝ) ^ j * (1 : ℝ) ^ (d - j) * (𝒬          d j : ℝ))
      (fun j _ => by positivity) hmem
    simpa [mul_comm] using hle
  have hr : (|G.coeff k| : ℝ) ≤ (((B + 1 : ℕ) ^ d : ℤ) : ℝ) := by
    push_cast
    exact hnorm.trans hbinom
  exact_mod_cast hr

private noncomputable def monicBoundedFamily (D B : ℕ) : Finset ℤ[X] :=
  (𝓜          1 D).biUnion fun d =>
    (𝔁                fun _ : Fin d => 𝓜          (-(B : ℤ)) (B : ℤ)).image fun c =>
      X ^ d + ∑ j : Fin d, C (c j) * X ^ j.val

private lemma mem_monicBoundedFamily {D B : ℕ} {G : ℤ[X]} (hG : G.Monic)
    (hd1 : 1 ≤ G.natDegree) (hdD : G.natDegree ≤ D)
    (hcoeff : ∀ k < G.natDegree, |G.coeff k| ≤ (B : ℤ)) :
    G ∈ monicBoundedFamily D B := by
  rw [monicBoundedFamily, 𝓦                 ]
  refine ⟨G.natDegree, 𝓍.mpr              ⟨hd1, hdD⟩, 𝓃.mpr                ?_⟩
  refine ⟨fun j : Fin G.natDegree => G.coeff j.val, ?_, ?_⟩
  · rw [𝔞                   ]
    intro j
    rw [𝓍             ]
    exact abs_le.mp (hcoeff j.val j.isLt)
  · ext k
    rw [𝕮                   , 𝕯                     , 𝕬                          ]
    by_cases hkd : k < G.natDegree
    · rw [if_neg hkd.ne, zero_add]
      rw [𝖍                    (⟨k, hkd⟩ : Fin G.natDegree)]
      · simp
      · intro j _ hjk
        rw [𝓿                           , if_neg (fun e => hjk (Fin.ext e.symm))]
      · intro h; exact (h (𝒥               _)).elim
    · have hsum0 : ∑ j : Fin G.natDegree, (C (G.coeff j.val) * X ^ j.val).coeff k = 0 :=
        𝖌                  fun j _ => by
          rw [𝓿                           , if_neg (by omega)]
      rw [hsum0, add_zero]
      by_cases hkeq : k = G.natDegree
      · rw [if_pos hkeq, hkeq]; exact hG.leadingCoeff.symm
      · rw [if_neg hkeq]
        exact (𝓇                                        (by omega)).symm

private lemma card_monicBoundedFamily_le (D B : ℕ) :
    (monicBoundedFamily D B).card ≤ D * (2 * B + 1) ^ D := by
  calc (monicBoundedFamily D B).card
      ≤ ∑ d ∈ 𝓜          1 D,
          ((𝔁                fun _ : Fin d => 𝓜          (-(B : ℤ)) (B : ℤ)).image fun c =>
            X ^ d + ∑ j : Fin d, C (c j) * X ^ j.val).card := 𝓱                     
    _ ≤ ∑ d ∈ 𝓜          1 D, (2 * B + 1) ^ d := by
        refine 𝒵                 fun d _ => 𝔣.trans                    ?_
        rw [𝔚                    ]
        simp only [Int.card_Icc, 𝓾                , 𝒳               , 𝒯               ]
        have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
        rw [this]
    _ ≤ ∑ _d ∈ 𝓜          1 D, (2 * B + 1) ^ D :=
        𝒵                 fun d hd => 𝓢                    (by omega) (𝓍.mp              hd).2
    _ = D * (2 * B + 1) ^ D := by simp

/-- If `g ∣ f` with `f` monic in `ℤ[X]`, then there is a monic divisor `G ∣ f` of the same degree
(since `g.leadingCoeff ∣ 1`, so `g.leadingCoeff = ±1`). -/
private lemma exists_monic_dvd_of_dvd_monic {f g : ℤ[X]} (hf : f.Monic) (hdvd : g ∣ f) :
    ∃ G : ℤ[X], G.Monic ∧ G ∣ f ∧ G.natDegree = g.natDegree := by
  obtain ⟨h, hgh⟩ := hdvd
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    have := congrArg 𝕫                       hgh
    rw [hf.leadingCoeff, 𝕪                          ] at this
    exact this.symm
  have hg_unit : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc |>.imp And.left And.left
  rcases hg_unit with h1 | hm1
  · exact ⟨g, h1, ⟨h, hgh⟩, rfl⟩
  · refine ⟨-g, ?_, ⟨-h, by rw [hgh]; ring⟩, 𝕥                        g⟩
    rw [𝕰               , 𝕩                          , hm1]; norm_num

private lemma card_noncyclotomic_le {M n : ℕ} (hM : 1 ≤ M) (hn : 10 ^ 12 ≤ n)
    (hlog : (𝒪        (M : ℝ)) ^ 3 ≤ (n : ℝ)) :
    let D := 𝔸         ((n : ℝ) ^ (1 / 10 : ℝ))
    let noncyc := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
      ∃ G : ℤ[X], G.Monic ∧ G ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
        1 ≤ G.natDegree ∧ G.natDegree ≤ D ∧
        ∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧
          (2 : ℝ) ^ ((1 : ℝ) / (8 * (G.natDegree : ℝ) ^ 2)) < ‖z‖
    (noncyc.card : ℝ) ≤ (1 / (n : ℝ)) * ((M + 1 : ℝ) ^ n) := by
  intro D noncyc
  have hD_pos : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
      𝔅                (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    exact 𝕒            (by simpa using h1)
  have hD_le : (D : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := 𝕓            (by positivity)
  set B := (M + 2) ^ D
  set q := 8 * D ^ 2 * (𝓊        2 (M + 1) + 1)
  have hq_pos : 1 ≤ q := by dsimp [q]; nlinarith
  -- Every a ∈ noncyc has a monic divisor G ∈ monicBoundedFamily D B with a large root
  let Fset := (monicBoundedFamily D B).filter fun G =>
    ∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧
      (2 : ℝ) ^ ((1 : ℝ) / (8 * (D : ℝ) ^ 2)) < ‖z‖
  have hsub : noncyc ⊆ Fset.biUnion fun G =>
      (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
        G ∣ Green93.monicPoly (fun j => (a j : ℕ)) := by
    intro a ha
    obtain ⟨_, G, hG_monic, hG_dvd, hG_d1, hG_dD, z, hz_root, hz_norm⟩ := 𝒜.mp                 ha
    rw [𝓦                 ]
    have hG_mem : G ∈ monicBoundedFamily D B := by
      apply mem_monicBoundedFamily hG_monic hG_d1 hG_dD
      intro k hk
      have hroot_le : ∀ w : ℂ, (G.map (𝒢               ℂ)).eval w = 0 → ‖w‖ ≤ (M + 1 : ℝ) := by
        intro w hw
        obtain ⟨Q, hQ⟩ := hG_dvd
        apply cauchy_root_bound (by omega) a w
        rw [hQ, 𝓶                 , 𝓳                  , hw, zero_mul]
      have hcb := monic_coeff_bound_of_roots hG_monic (M + 1) (by simpa using hroot_le) k hk
      have hpow_le : ((M + 2 : ℕ) ^ G.natDegree : ℤ) ≤ ((M + 2 : ℕ) ^ D : ℤ) := by
        exact_mod_cast 𝓢                    (by omega) hG_dD
      exact hcb.trans hpow_le
    have hz_norm' : (2 : ℝ) ^ ((1 : ℝ) / (8 * (D : ℝ) ^ 2)) < ‖z‖ := by
      refine lt_of_le_of_lt ?_ hz_norm
      apply 𝒸                                (by norm_num)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (G.natDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hG_dD
      nlinarith
    exact ⟨G, 𝒜.mpr                 ⟨hG_mem, z, hz_root, hz_norm'⟩,
      𝒜.mpr                 ⟨𝒥               a, hG_dvd⟩⟩
  have hfiber : ∀ G ∈ Fset,
      ((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
        G ∣ Green93.monicPoly (fun j => (a j : ℕ))).card ≤
        (M + 1) ^ (n - (n + q - 1) / q) := by
    intro G hG
    obtain ⟨_, z, hz_root, hz_norm⟩ := 𝒜.mp                 hG
    have hz_pow : (M + 1 : ℝ) ≤ ‖z‖ ^ q := by
      have h1 : (2 : ℝ) ^ (𝓊        2 (M + 1) + 1) ≤ ‖z‖ ^ q := by
        have hstep : ((2 : ℝ) ^ ((1 : ℝ) / (8 * (D : ℝ) ^ 2))) ^ q ≤ ‖z‖ ^ q :=
          pow_le_pow_left₀ (by positivity) hz_norm.le q
        refine le_trans ?_ hstep
        rw [← 𝒰                 ((2 : ℝ) ^ ((1 : ℝ) / (8 * (D : ℝ) ^ 2))),
          ← 𝒶             (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (1 : ℝ) / (8 * (D : ℝ) ^ 2) * (q : ℝ) = ((𝓊        2 (M + 1) + 1 : ℕ) : ℝ) := by
          dsimp [q]; push_cast; field_simp
        rw [hexp, 𝒰                ]
      have h2 : (M + 1 : ℕ) ≤ 2 ^ (𝓊        2 (M + 1) + 1) :=
        (Nat.le_pow_clog (by decide : 1 < 2) (M + 1)).trans (𝓢                    (by decide) (Nat.le_succ _))
      exact (by exact_mod_cast h2 : (M + 1 : ℝ) ≤ (2 : ℝ) ^ (𝓊        2 (M + 1) + 1)).trans h1
    refine (𝓣                   ?_).trans (card_roots_le_of_large_norm (by omega) hq_pos z hz_pow)
    intro a ha
    obtain ⟨_, Q, hQ⟩ := 𝒜.mp                 ha
    refine 𝒜.mpr                 ⟨𝒥               a, ?_⟩
    rw [hQ, 𝓶                 , 𝓳                  , hz_root, zero_mul]
  have hcard_nat : noncyc.card ≤ (D * (2 * B + 1) ^ D) * (M + 1) ^ (n - (n + q - 1) / q) := by
    calc noncyc.card
        ≤ (Fset.biUnion fun G => (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
            G ∣ Green93.monicPoly (fun j => (a j : ℕ))).card := 𝓣                   hsub
      _ ≤ ∑ G ∈ Fset, ((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
            G ∣ Green93.monicPoly (fun j => (a j : ℕ))).card := 𝓱                     
      _ ≤ ∑ _G ∈ Fset, (M + 1) ^ (n - (n + q - 1) / q) := 𝒵                 hfiber
      _ = Fset.card * (M + 1) ^ (n - (n + q - 1) / q) := by rw [𝒽               , smul_eq_mul]
      _ ≤ (D * (2 * B + 1) ^ D) * (M + 1) ^ (n - (n + q - 1) / q) :=
          Nat.mul_le_mul_right _ ((ĉ                     _ _).trans (card_monicBoundedFamily_le D B))
  -- Analytic comparison via Real.log
  set k := (n + q - 1) / q
  have hk_le : k ≤ n := by
    dsimp [k]
    have h3 : n + q - 1 ≤ q * n := by
      have : 1 ≤ n := by omega
      have : n + q ≤ q * n + 1 := by nlinarith
      omega
    exact 𝔬                    h3
  have hM1_pos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hM1_gt1 : (1 : ℝ) < (M + 1 : ℝ) := by exact_mod_cast (show 1 < M + 1 by omega)
  have hlogM1_ge : (1 / 2 : ℝ) ≤ 𝒪        (M + 1 : ℝ) := by
    have h2_le : 𝓸        (1 / 2 : ℝ) ≤ (M + 1 : ℝ) := by
      have he : 𝓸        (1 / 2 : ℝ) ≤ 2 := by
        have h := 𝔱                 
        have hsq : (𝓸        (1 / 2 : ℝ)) ^ 2 = 𝓸        1 := by
          rw [← 𝔵               ]; norm_num
        nlinarith [𝕎            (1 / 2 : ℝ)]
      have : (2 : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast (show 2 ≤ M + 1 by omega)
      linarith
    exact (𝔟                      hM1_pos).mpr h2_le
  have hlogM2_le : 𝒪        (M + 2 : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hM2_le : (M + 2 : ℝ) ≤ (M + 1 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    have hM1_le : (M + 1 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have h1 : 𝒪        (M + 2 : ℝ) ≤ 2 * (𝒪        2 + 𝒪        (M : ℝ)) := by
      have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      calc 𝒪        (M + 2 : ℝ) ≤ 𝒪        ((M + 1 : ℝ) ^ 2) := 𝓵               (by positivity) hM2_le
        _ = 2 * 𝒪        (M + 1 : ℝ) := by rw [𝓲           ]; ring
        _ ≤ 2 * 𝒪        (2 * (M : ℝ)) := by linarith [𝓵               hM1_pos hM1_le]
        _ = 2 * (𝒪        2 + 𝒪        (M : ℝ)) := by rw [𝕍            (by norm_num) hM0.ne']
    have hlog2_le : 𝒪        2 ≤ 1 := by
      have := 𝓩                          (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogM_le : 𝒪        (M : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hnn : 0 ≤ 𝒪        (M : ℝ) := 𝔹               (by exact_mod_cast hM)
      calc 𝒪        (M : ℝ) = ((𝒪        (M : ℝ)) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← 𝒰                , ← 𝒶             hnn]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := 𝓋                 (by positivity) hlog (by norm_num)
    have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      𝔅                (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    linarith
  have hq_le : (q : ℝ) ≤ 48 * (D : ℝ) ^ 2 * 𝒪        (M + 1 : ℝ) := by
    have hclog : (𝓊        2 (M + 1) : ℝ) ≤ 𝒪        (M + 1 : ℝ) / 𝒪        2 + 1 := by
      by_cases h1 : M + 1 ≤ 1
      · omega
      · have hprev : 2 ^ (𝓊        2 (M + 1) - 1) < M + 1 :=
          Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
        have hprevR : (2 : ℝ) ^ (𝓊        2 (M + 1) - 1) ≤ (M + 1 : ℝ) := by exact_mod_cast hprev.le
        have hlog2 : 0 < 𝒪        2 := 𝕌            (by norm_num)
        have h2 : ((𝓊        2 (M + 1) - 1 : ℕ) : ℝ) * 𝒪        2 ≤ 𝒪        (M + 1 : ℝ) := by
          rw [← 𝓲           ]; exact 𝓵               (by positivity) hprevR
        have hcpos : 1 ≤ 𝓊        2 (M + 1) := by
          have : 0 < 𝓊        2 (M + 1) := Nat.clog_pos (by decide) (by omega)
          omega
        have hsub : ((𝓊        2 (M + 1) - 1 : ℕ) : ℝ) = (𝓊        2 (M + 1) : ℝ) - 1 := by
          rw [Nat.cast_sub hcpos, Nat.cast_one]
        rw [hsub] at h2
        have h3 := (le_div_iff₀ hlog2).mpr h2
        linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ 𝒪        2 := by
      have : 𝓸        (1 / 2 : ℝ) ≤ 2 := by
        have h := 𝔱                 
        have hsq : (𝓸        (1 / 2 : ℝ)) ^ 2 = 𝓸        1 := by
          rw [← 𝔵               ]; norm_num
        nlinarith [𝕎            (1 / 2 : ℝ)]
      exact (𝔟                      (by norm_num)).mpr this
    have hdiv : 𝒪        (M + 1 : ℝ) / 𝒪        2 ≤ 2 * 𝒪        (M + 1 : ℝ) := by
      rw [div_le_iff₀ (𝕌            (by norm_num))]
      nlinarith
    have hclog_le : (𝓊        2 (M + 1) : ℝ) + 1 ≤ 6 * 𝒪        (M + 1 : ℝ) := by
      linarith
    dsimp [q]
    push_cast
    nlinarith [sq_nonneg (D : ℝ)]
  have hk_ge : (n : ℝ) / (48 * (D : ℝ) ^ 2 * 𝒪        (M + 1 : ℝ)) ≤ (k : ℝ) := by
    have h1 : (n : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
      have : n ≤ k * q := by
        have hdiv := 𝔎               (n + q - 1) q
        have hmod := 𝔀          (n + q - 1) hq_pos
        have hmul : q * ((n + q - 1) / q) = k * q := 𝓴            _ _
        omega
      exact_mod_cast this
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    calc (n : ℝ) / (48 * (D : ℝ) ^ 2 * 𝒪        (M + 1 : ℝ))
        ≤ (n : ℝ) / (q : ℝ) := div_le_div_of_nonneg_left (by positivity) hq_posR hq_le
      _ ≤ (k : ℝ) := (div_le_iff₀ hq_posR).mpr h1
  -- Show (D * (2 * B + 1)^D) * n <= (M + 1)^k by taking logs
  have hlog_ineq : 𝒪        ((D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ)) ≤
      (k : ℝ) * 𝒪        (M + 1 : ℝ) := by
    have h2B1 : 2 * (B : ℝ) + 1 ≤ (M + 2 : ℝ) ^ (D + 1) := by
      dsimp [B]; push_cast
      rw [pow_succ]
      have hM2 : (3 : ℝ) ≤ (M + 2 : ℝ) := by exact_mod_cast (show 3 ≤ M + 2 by omega)
      have hpow1 : (1 : ℝ) ≤ (M + 2 : ℝ) ^ D := one_le_pow₀ (by linarith)
      nlinarith
    have hprod_le : (D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ) ≤
        (n : ℝ) ^ 2 * (M + 2 : ℝ) ^ ((D + 1) * D) := by
      have hDn : (D : ℝ) ≤ (n : ℝ) := by
        have : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          𝒸                                (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        rw [𝕄            ] at this
        exact hD_le.trans this
      calc (D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ)
          ≤ (n : ℝ) * ((M + 2 : ℝ) ^ (D + 1)) ^ D * (n : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hDn (pow_le_pow_left₀ (by positivity) h2B1 D) (by positivity) (by positivity)
        _ = (n : ℝ) ^ 2 * (M + 2 : ℝ) ^ ((D + 1) * D) := by rw [← pow_mul]; ring
    have hLHS_log : 𝒪        ((D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ)) ≤
        2 * 𝒪        (n : ℝ) + ((D : ℝ) + 1) * (D : ℝ) * 𝒪        (M + 2 : ℝ) := by
      calc 𝒪        ((D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ))
          ≤ 𝒪        ((n : ℝ) ^ 2 * (M + 2 : ℝ) ^ ((D + 1) * D)) :=
            𝓵               (by positivity) hprod_le
        _ = 𝒪        ((n : ℝ) ^ 2) + 𝒪        ((M + 2 : ℝ) ^ ((D + 1) * D)) :=
            𝕍            (by positivity) (by positivity)
        _ = 2 * 𝒪        (n : ℝ) + ((D : ℝ) + 1) * (D : ℝ) * 𝒪        (M + 2 : ℝ) := by
            rw [𝓲           , 𝓲           ]; push_cast; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hD2_le : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      calc (D : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hD_le 2
        _ = (n : ℝ) ^ (1 / 5 : ℝ) := by rw [← 𝒰                , ← 𝒶             hn_pos.le]; norm_num
    have hD1D_le : ((D : ℝ) + 1) * (D : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    have hRHS_log : (n : ℝ) ^ (4 / 5 : ℝ) / 48 ≤ (k : ℝ) * 𝒪        (M + 1 : ℝ) := by
      have h1 : (n : ℝ) / (48 * (D : ℝ) ^ 2) ≤ (k : ℝ) * 𝒪        (M + 1 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hk_ge (by linarith : (0 : ℝ) ≤ 𝒪        (M + 1 : ℝ))
        have hsimp : (n : ℝ) / (48 * (D : ℝ) ^ 2 * 𝒪        (M + 1 : ℝ)) * 𝒪        (M + 1 : ℝ) =
            (n : ℝ) / (48 * (D : ℝ) ^ 2) := by
          have hl : 𝒪        (M + 1 : ℝ) ≠ 0 := by linarith
          field_simp
        rwa [hsimp] at this
      refine le_trans ?_ h1
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc (n : ℝ) ^ (4 / 5 : ℝ) * (48 * (D : ℝ) ^ 2)
          ≤ (n : ℝ) ^ (4 / 5 : ℝ) * (48 * (n : ℝ) ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (n : ℝ) * 48 := by
            rw [mul_comm (48 : ℝ), ← mul_assoc, ← 𝓔             hn_pos]; norm_num
    have hlogn_le : 𝒪        (n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : 𝒪        ((n : ℝ) ^ (1 / 5 : ℝ)) ≤ (n : ℝ) ^ (1 / 5 : ℝ) - 1 :=
        𝓩                          (by positivity)
      rw [𝕆             hn_pos] at h1
      have : (n : ℝ) ^ (1 / 5 : ℝ) ≥ 1 := 𝔅                (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      -- actually log n <= 5 * n^(1/5) is enough!
      have h2 : 𝒪        (n : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 5 : ℝ) := by linarith
      -- tighten using 1/10: log n <= 10 * n^(1/10) <= n^(1/5) since n^(1/10) >= 10^(12/10) > 10!
      have h10 : 𝒪        ((n : ℝ) ^ (1 / 10 : ℝ)) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
        (𝓩                          (by positivity)).trans (by linarith)
      rw [𝕆             hn_pos] at h10
      have hn10 : (10 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
        have h10_10 : (10 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (show 10 ^ 10 ≤ n by omega)
        calc (10 : ℝ) = ((10 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
              rw [← 𝒰                , ← 𝒶             (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ (1 / 10 : ℝ) := 𝓋                 (by positivity) h10_10 (by norm_num)
      have hprod10 : (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← 𝓔             hn_pos]; norm_num
      nlinarith
    have hprod_exp : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (8 / 15 : ℝ) := by
      rw [← 𝓔             hn_pos]; norm_num
    have hgap : (100 : ℝ) ≤ (n : ℝ) ^ (4 / 15 : ℝ) := by
      have h100 : (100 : ℝ) ^ (15 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        have h1 : (10 : ℕ) ^ 30 ≤ (10 ^ 12 : ℕ) ^ 4 := by norm_num
        have h2 : (10 ^ 12 : ℕ) ^ 4 ≤ n ^ 4 := 𝓓                   hn 4
        have h3 : (100 : ℕ) ^ 15 = 10 ^ 30 := by norm_num
        exact_mod_cast h3.le.trans (h1.trans h2)
      calc (100 : ℝ) = ((100 : ℝ) ^ (15 : ℕ)) ^ (1 / 15 : ℝ) := by
            rw [← 𝒰                , ← 𝒶             (by norm_num)]; norm_num
        _ ≤ ((n : ℝ) ^ (4 : ℕ)) ^ (1 / 15 : ℝ) := 𝓋                 (by positivity) h100 (by norm_num)
        _ = (n : ℝ) ^ (4 / 15 : ℝ) := by
            rw [← 𝒰                , ← 𝒶             hn_pos.le]; norm_num
    have h815_45 : (n : ℝ) ^ (8 / 15 : ℝ) * (n : ℝ) ^ (4 / 15 : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← 𝓔             hn_pos]; norm_num
    have h15_815 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (8 / 15 : ℝ) :=
      𝒸                                (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    have hterm2 : ((D : ℝ) + 1) * (D : ℝ) * 𝒪        (M + 2 : ℝ) ≤ 8 * (n : ℝ) ^ (8 / 15 : ℝ) := by
      calc ((D : ℝ) + 1) * (D : ℝ) * 𝒪        (M + 2 : ℝ)
          ≤ (2 * (n : ℝ) ^ (1 / 5 : ℝ)) * (4 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul hD1D_le hlogM2_le (𝔹               (by exact_mod_cast (show 1 ≤ M + 2 by omega))) (by positivity)
        _ = 8 * (n : ℝ) ^ (8 / 15 : ℝ) := by linarith [hprod_exp]
    have h10 : 10 * (n : ℝ) ^ (8 / 15 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) / 48 := by
      have h480 : (480 : ℝ) ≤ (n : ℝ) ^ (4 / 15 : ℝ) := by
        have h480_pow : (480 : ℝ) ^ (15 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) := by
          have h1 : (480 : ℕ) ^ 15 ≤ (10 ^ 12 : ℕ) ^ 4 := by norm_num
          have h2 : (10 ^ 12 : ℕ) ^ 4 ≤ n ^ 4 := 𝓓                   hn 4
          exact_mod_cast h1.trans h2
        calc (480 : ℝ) = ((480 : ℝ) ^ (15 : ℕ)) ^ (1 / 15 : ℝ) := by
              rw [← 𝒰                , ← 𝒶             (by norm_num)]; norm_num
          _ ≤ ((n : ℝ) ^ (4 : ℕ)) ^ (1 / 15 : ℝ) := 𝓋                 (by positivity) h480_pow (by norm_num)
          _ = (n : ℝ) ^ (4 / 15 : ℝ) := by
              rw [← 𝒰                , ← 𝒶             hn_pos.le]; norm_num
      have h480' : (n : ℝ) ^ (8 / 15 : ℝ) * 480 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← h815_45]
        exact mul_le_mul_of_nonneg_left h480 (by positivity)
      linarith
    linarith
  have hexp_ineq : (D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ) ≤ (M + 1 : ℝ) ^ k := by
    rw [← 𝕏            (by positivity : (0 : ℝ) < (D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ)),
      ← 𝕏            (by positivity : (0 : ℝ) < (M + 1 : ℝ) ^ k), 𝓲           ]
    exact Ē.mpr               hlog_ineq
  have hcard_R : (noncyc.card : ℝ) ≤ ((D : ℝ) * (2 * (B : ℝ) + 1) ^ D) * (M + 1 : ℝ) ^ (n - k) := by
    exact_mod_cast hcard_nat
  have hpow_split : (M + 1 : ℝ) ^ n = (M + 1 : ℝ) ^ k * (M + 1 : ℝ) ^ (n - k) := by
    rw [← pow_add, 𝓬                 hk_le]
  rw [hpow_split]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc (noncyc.card : ℝ)
      ≤ ((D : ℝ) * (2 * (B : ℝ) + 1) ^ D) * (M + 1 : ℝ) ^ (n - k) := hcard_R
    _ = (1 / (n : ℝ)) * (((D : ℝ) * (2 * (B : ℝ) + 1) ^ D * (n : ℝ)) * (M + 1 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ (1 / (n : ℝ)) * ((M + 1 : ℝ) ^ k * (M + 1 : ℝ) ^ (n - k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hexp_ineq (by positivity)

/-! ### Section 4: Root-of-Unity Factors and Uniform Binomial Anti-Concentration -/

private lemma order_le_two_mul_totient_sq (m : ℕ) (hm : 1 ≤ m) :
    m ≤ 2 * (m.totient) ^ 2 := by
  -- Prove odd part `u` satisfies `u ≤ u.totient ^ 2`, and 2-part `2^a` satisfies `2^a ≤ 2 * (2^a).totient ^ 2`
  have hodd_sq : ∀ u : ℕ, 1 ≤ u → Odd u → u ≤ (u.totient) ^ 2 := by
    intro u
    induction u using 𝔡                       with
    | h u ih =>
      intro hu1 hodd
      by_cases hu : u = 1
      · subst hu; simp
      · obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu
        have hp_odd : p ≠ 2 := by
          intro h2; subst h2
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨t, ht⟩ := hpu
          omega
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        -- Factor out p^e || u
        let e := padicValNat p u
        have he_pos : 1 ≤ e := by
          have : Fact p.Prime := ⟨hp⟩
          exact one_le_padicValNat_of_dvd (by omega) hpu
        have hpe_dvd : p ^ e ∣ u := pow_padicValNat_dvd
        obtain ⟨v, hv⟩ := hpe_dvd
        have hv_pos : 1 ≤ v := by
          by_contra hv0; simp [show v = 0 by omega] at hv; omega
        have hcop : (p ^ e).Coprime v := by
          refine 𝔏                    e ?_
          rw [hp.coprime_iff_not_dvd]
          intro hpv
          have : Fact p.Prime := ⟨hp⟩
          have h1 : p ^ (e + 1) ∣ u := by
            rw [hv, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hpv
          have h2 : e + 1 ≤ padicValNat p u := (padicValNat_dvd_iff_le (by omega)).mp h1
          omega
        have hv_lt : v < u := by
          have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        have hv_odd : Odd v := by
          obtain ⟨k, hk⟩ := hodd
          by_contra heven
          rw [Nat.not_odd_iff_even] at heven
          obtain ⟨t, ht⟩ := heven
          have : 2 ∣ u := ⟨p ^ e * t, by rw [hv, ht]; ring⟩
          omega
        have ihv : v ≤ v.totient ^ 2 := ih v hv_lt hv_pos hv_odd
        have hpe_le : p ^ e ≤ (p ^ e).totient ^ 2 := by
          rw [𝔧                     hp (by omega)]
          have h1 : p ^ (e - 1) * (p - 1) ≥ p ^ (e - 1) * 2 := 𝔲                   _ (by omega)
          have h2 : (p ^ (e - 1) * (p - 1)) ^ 2 = p ^ (2 * (e - 1)) * (p - 1) ^ 2 := by ring
          rw [h2]
          have h3 : p ≤ (p - 1) ^ 2 := by
            have hp_sub : (p - 1) + 1 = p := 𝒿                  (by omega)
            nlinarith
          have h4 : p ^ (e - 1) ≤ p ^ (2 * (e - 1)) := 𝓢                    hp.pos (by omega)
          calc p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, 𝒿                  he_pos]
            _ ≤ p ^ (2 * (e - 1)) * (p - 1) ^ 2 := 𝔔              h4 h3
        rw [hv, 𝕁               hcop, mul_pow]
        exact 𝔔              hpe_le ihv
  let a := padicValNat 2 m
  have h2a_dvd : 2 ^ a ∣ m := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := h2a_dvd
  have hu_pos : 1 ≤ u := by
    by_contra hu0; simp [show u = 0 by omega] at hu; omega
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have h1 : 2 ^ (a + 1) ∣ m := by rw [hu, pow_succ]; exact mul_dvd_mul_left (2 ^ a) h2u
    have h2 : a + 1 ≤ padicValNat 2 m := (padicValNat_dvd_iff_le (by omega)).mp h1
    omega
  have hcop : (2 ^ a).Coprime u := by
    refine 𝔏                    a ?_
    rw [𝕐.coprime_iff_not_dvd            ]
    intro h2u
    obtain ⟨k, hk⟩ := hu_odd
    obtain ⟨t, ht⟩ := h2u
    omega
  have h2a_le : 2 ^ a ≤ 2 * (2 ^ a).totient ^ 2 := by
    cases a with
    | zero => simp
    | succ k =>
      rw [𝔧                     𝕐             (by omega)]
      simp only [𝔳                 , Nat.sub_self, mul_one]
      have : 2 ^ k ≤ (2 ^ k) ^ 2 := by nlinarith [Nat.one_le_two_pow (n := k)]
      rw [pow_succ]; linarith
  have hu_le : u ≤ u.totient ^ 2 := hodd_sq u hu_pos hu_odd
  rw [hu, 𝕁               hcop, mul_pow]
  have hmul := 𝔔              h2a_le hu_le
  linarith

private lemma central_binom_bound (r : ℕ) (hr : 1 ≤ r) :
    (𝒬          r (r / 2) : ℝ) / (2 : ℝ) ^ r ≤ 1 / 𝒩         (r : ℝ) := by
  have heven : ∀ h : ℕ, ((𝒬          (2 * h) h : ℝ) / (4 : ℝ) ^ h) ^ 2 ≤ 1 / (2 * (h : ℝ) + 1) := by
    intro h
    induction h with
    | zero => norm_num
    | succ h ih =>
      have hrec : (𝒬          (2 * (h + 1)) (h + 1) : ℝ) * (h + 1 : ℝ) =
          (𝒬          (2 * h) h : ℝ) * (2 * (2 * h + 1) : ℝ) := by
        have hnat : 𝒬          (2 * (h + 1)) (h + 1) * (h + 1) =
            𝒬          (2 * h) h * (2 * (2 * h + 1)) := by
          have h3 : 2 * (h + 1) = 2 * h + 2 := by omega
          rw [h3]
          have hf1 := 𝒻                                      (show h + 1 ≤ 2 * h + 2 by omega)
          have hf2 := 𝒻                                      (show h ≤ 2 * h by omega)
          rw [show 2 * h + 2 - (h + 1) = h + 1 by omega] at hf1
          rw [show 2 * h - h = h by omega] at hf2
          have hfac : (2 * h + 2).factorial = (2 * h + 2) * ((2 * h + 1) * (2 * h).factorial) := by
            rw [𝓖                 , 𝓖                 ]
          have hfac2 : (h + 1).factorial = (h + 1) * h.factorial := 𝓖                  h
          have hpos : 0 < h.factorial * h.factorial * (h + 1) := by positivity
          apply 𝔖                          hpos
          calc 𝒬          (2 * h + 2) (h + 1) * (h + 1) * (h.factorial * h.factorial * (h + 1))
              = 𝒬          (2 * h + 2) (h + 1) * ((h + 1) * h.factorial) * ((h + 1) * h.factorial) := by ring
            _ = (2 * h + 2).factorial := by rw [← hfac2, hf1]
            _ = (2 * h + 2) * ((2 * h + 1) * (2 * h).factorial) := hfac
            _ = (2 * h + 2) * ((2 * h + 1) * (𝒬          (2 * h) h * h.factorial * h.factorial)) := by rw [← hf2]
            _ = 𝒬          (2 * h) h * (2 * (2 * h + 1)) * (h.factorial * h.factorial * (h + 1)) := by ring
        exact_mod_cast hnat
      have hstep : (𝒬          (2 * (h + 1)) (h + 1) : ℝ) / (4 : ℝ) ^ (h + 1) =
          ((2 * (h : ℝ) + 1) / (2 * (h : ℝ) + 2)) * ((𝒬          (2 * h) h : ℝ) / (4 : ℝ) ^ h) := by
        rw [pow_succ]
        have hh1 : (h : ℝ) + 1 ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ h ≠ 0 := by positivity
        field_simp
        nlinarith [hrec]
      rw [hstep, mul_pow]
      calc ((2 * (h : ℝ) + 1) / (2 * (h : ℝ) + 2)) ^ 2 * ((𝒬          (2 * h) h : ℝ) / (4 : ℝ) ^ h) ^ 2
          ≤ ((2 * (h : ℝ) + 1) / (2 * (h : ℝ) + 2)) ^ 2 * (1 / (2 * (h : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ 1 / (2 * ((h + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  have hsq : ((𝒬          r (r / 2) : ℝ) / (2 : ℝ) ^ r) ^ 2 ≤ 1 / (r : ℝ) := by
    rcases Nat.even_or_odd r with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · have h2 : h + h = 2 * h := by omega
      rw [h2, 𝔢                       h (by decide : 0 < 2)]
      have h4 : (2 : ℝ) ^ (2 * h) = (4 : ℝ) ^ h := by rw [pow_mul]; norm_num
      rw [h4]
      refine (heven h).trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < 2 * h by omega))
      push_cast; linarith
    · have hdiv : (2 * h + 1) / 2 = h := by omega
      rw [hdiv]
      have hrec : (𝒬          (2 * h + 1) h : ℝ) / (2 : ℝ) ^ (2 * h + 1) ≤
          (𝒬          (2 * h) h : ℝ) / (4 : ℝ) ^ h := by
        have hnat : 𝒬          (2 * h + 1) h * (h + 1) = 𝒬          (2 * h) h * (2 * h + 1) := by
          have hf1 := 𝒻                                      (show h ≤ 2 * h + 1 by omega)
          have hf2 := 𝒻                                      (show h ≤ 2 * h by omega)
          rw [show 2 * h + 1 - h = h + 1 by omega] at hf1
          rw [show 2 * h - h = h by omega] at hf2
          have hpos : 0 < h.factorial * h.factorial := by positivity
          apply 𝔖                          hpos
          calc 𝒬          (2 * h + 1) h * (h + 1) * (h.factorial * h.factorial)
              = 𝒬          (2 * h + 1) h * h.factorial * ((h + 1) * h.factorial) := by ring
            _ = (2 * h + 1).factorial := by rw [← 𝓖                 , hf1]
            _ = (2 * h + 1) * (2 * h).factorial := 𝓖                  _
            _ = (2 * h + 1) * (𝒬          (2 * h) h * h.factorial * h.factorial) := by rw [← hf2]
            _ = 𝒬          (2 * h) h * (2 * h + 1) * (h.factorial * h.factorial) := by ring
        have hR : (𝒬          (2 * h + 1) h : ℝ) * ((h : ℝ) + 1) =
            (𝒬          (2 * h) h : ℝ) * (2 * (h : ℝ) + 1) := by exact_mod_cast hnat
        have h2pow : (2 : ℝ) ^ (2 * h + 1) = 2 * (4 : ℝ) ^ h := by
          rw [pow_succ, pow_mul]; norm_num; ring
        rw [h2pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : (2 * (h : ℝ) + 1) ≤ 2 * ((h : ℝ) + 1) := by linarith
        nlinarith [hR, show (0 : ℝ) ≤ (𝒬          (2 * h) h : ℝ) by positivity,
          show (0 : ℝ) < (4 : ℝ) ^ h by positivity]
      have hsq1 : ((𝒬          (2 * h + 1) h : ℝ) / (2 : ℝ) ^ (2 * h + 1)) ^ 2 ≤
          ((𝒬          (2 * h) h : ℝ) / (4 : ℝ) ^ h) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrec 2
      exact hsq1.trans (by push_cast; exact heven h)
  have hsqrt := 𝓙                 hsq
  rw [Č            (by positivity), 𝕃             (by norm_num), č            ] at hsqrt
  exact hsqrt

/-- Uniform anti-concentration for the sum of `L` independent uniform digits in `Fin N` (`N ≥ 2`),
proved via `(b + ε) mod N` double-counting and the central binomial bound. -/
private lemma card_sum_eq_le {L N : ℕ} (hL : 1 ≤ L) (hN : 2 ≤ N) (t : ℕ) :
    (((𝒞           : Finset (Fin L → Fin N)).filter fun x => ∑ k : Fin L, (x k).val = t).card : ℝ) ≤
      (2 / 𝒩         (L : ℝ)) * (N : ℝ) ^ L := by
  let Xset := (𝒞           : Finset (Fin L → Fin N)).filter fun x => ∑ k : Fin L, (x k).val = t
  let stepFn (b : Fin L → Fin N) (ε : Fin L → Bool) : Fin L → Fin N :=
    fun k => ⟨((b k).val + if ε k then 1 else 0) % N, 𝔀          _ (by omega)⟩
  let Pset := (𝒞           : Finset ((Fin L → Fin N) × (Fin L → Bool))).filter fun p =>
    ∑ k : Fin L, (stepFn p.1 p.2 k).val = t
  -- Lower bound: Pset.card = 2^L * Xset.card
  have hlower : 2 ^ L * Xset.card = Pset.card := by
    have hbij : Pset.card = (Xset ×ˢ (𝒞           : Finset (Fin L → Bool))).card := by
      refine 𝔴               (fun p _ => (stepFn p.1 p.2, p.2)) ?_ ?_ ?_
      · intro p hp
        exact 𝔪.mpr                  ⟨𝒜.mpr                 ⟨𝒥               _, (𝒜.mp                 hp).2⟩,
          𝒥               _⟩
      · intro p₁ _ p₂ _ heq
        have ⟨hx, hε⟩ := Prod.mk.inj heq
        ext : 1
        · funext k
          have hk := congrArg Fin.val (congr_fun hx k)
          dsimp [stepFn] at hk
          rw [hε] at hk
          have h1 : (p₁.1 k).val < N := (p₁.1 k).isLt
          have h2 : (p₂.1 k).val < N := (p₂.1 k).isLt
          apply Fin.ext
          cases hbool : p₂.2 k
          · simp only [hbool, Bool.false_eq_true, ↓reduceIte, add_zero] at hk
            rw [𝒴                h1, 𝒴                h2] at hk; exact hk
          · simp only [hbool, ↓reduceIte] at hk
            by_cases h1' : (p₁.1 k).val + 1 = N <;> by_cases h2' : (p₂.1 k).val + 1 = N
            · omega
            · rw [h1', 𝔤           , 𝒴                (by omega)] at hk; omega
            · rw [h2', 𝔤           , 𝒴                (by omega)] at hk; omega
            · rw [𝒴                (by omega), 𝒴                (by omega)] at hk; omega
        · exact hε
      · intro q hq
        obtain ⟨hx, _⟩ := 𝔪.mp                  hq
        let b : Fin L → Fin N := fun k =>
          ⟨((q.1 k).val + N - if q.2 k then 1 else 0) % N, 𝔀          _ (by omega)⟩
        have hstep : stepFn b q.2 = q.1 := by
          funext k
          apply Fin.ext
          dsimp [stepFn, b]
          have hq1 : (q.1 k).val < N := (q.1 k).isLt
          cases q.2 k
          · simp [Nat.add_mod, 𝒴                hq1]
          · simp only [↓reduceIte]
            by_cases h0 : (q.1 k).val = 0
            · rw [h0]; simp [𝒴                (show N - 1 < N by omega), 𝒿                  (by omega : 1 ≤ N)]
            · have : ((q.1 k).val + N - 1) % N = (q.1 k).val - 1 := by
                rw [show (q.1 k).val + N - 1 = ((q.1 k).val - 1) + N by omega,
                  Nat.add_mod_right, 𝒴                (by omega)]
              rw [this, 𝒿                  (by omega : 1 ≤ (q.1 k).val), 𝒴                hq1]
        refine ⟨(b, q.2), 𝒜.mpr                 ⟨𝒥               _, ?_⟩, Prod.ext hstep rfl⟩
        simpa [hstep] using (𝒜.mp                 hx).2
    rw [hbij, ć                  , 𝒳               , 𝓛               , 𝔩                , 𝒯               ,
      𝓴           ]
  -- Upper bound: for each fixed b, at least (L + 1) / 2 coordinates have the same nonzero step
  have hfiber : ∀ b : Fin L → Fin N,
      (((𝒞           : Finset (Fin L → Bool)).filter fun ε =>
          ∑ k : Fin L, (stepFn b ε k).val = t).card : ℝ) ≤
        (2 / 𝒩         (L : ℝ)) * (2 : ℝ) ^ L := by
    intro b
    let A : Finset (Fin L) := 𝒞.filter           fun k => (b k).val + 1 < N
    let B : Finset (Fin L) := Aᶜ
    have hAB : A.card + B.card = L := by
      have h1 : A.card + Aᶜ.card = 𝖀            (Fin L) := by
        rw [𝓪                ]; exact 𝓬                 (𝔦                   A)
      simpa [B] using h1
    -- Choose I ∈ {A, B} with I.card ≥ (L + 1) / 2 and constant nonzero integer step
    have hex_I : ∃ (I : Finset (Fin L)) (δ : ℤ), δ ≠ 0 ∧ (L + 1) / 2 ≤ I.card ∧
        ∀ k ∈ I, ∀ e : Bool,
          (((stepFn b (fun j => if j = k then e else false) k).val : ℤ)) =
            (b k).val + if e then δ else 0 := by
      by_cases hA : (L + 1) / 2 ≤ A.card
      · refine ⟨A, 1, by omega, hA, fun k hk e => ?_⟩
        have hlt : (b k).val + 1 < N := (𝒜.mp                 hk).2
        cases e <;> simp [stepFn, 𝒴                (b k).isLt, 𝒴                hlt]
      · refine ⟨B, -((N : ℤ) - 1), by omega, by omega, fun k hk e => ?_⟩
        have hge : ¬ ((b k).val + 1 < N) := by
          intro h; exact (𝓮.mp                hk) (𝒜.mpr                 ⟨𝒥               k, h⟩)
        have heqN : (b k).val + 1 = N := by have := (b k).isLt; omega
        cases e
        · simp [stepFn, 𝒴                (b k).isLt]
        · simp only [stepFn, ↓reduceIte, heqN, 𝔤           , Nat.cast_zero]
          omega
    obtain ⟨I, δ, hδ_ne, hI_ge, hI_step⟩ := hex_I
    set r := I.card
    have hr_pos : 1 ≤ r := by omega
    let Eset := (𝒞           : Finset (Fin L → Bool)).filter fun ε =>
      ∑ k : Fin L, (stepFn b ε k).val = t
    -- Split Eset by restriction of ε to Iᶜ
    have hE_le : Eset.card ≤ 2 ^ (L - r) * 𝒬          r (r / 2) := by
      let rest (ε : Fin L → Bool) : (↥(Iᶜ : Finset (Fin L)) → Bool) := fun k => ε k.val
      have hcard_Ic : (Iᶜ : Finset (Fin L)).card = L - r := by
        rw [𝓪                , 𝒯               ]
      calc Eset.card
          = ∑ g : (↥(Iᶜ : Finset (Fin L)) → Bool), (Eset.filter fun ε => rest ε = g).card := by
              rw [← 𝓹                  ]
              · congr 1; ext ε; simp [rest]
              · intro g₁ _ g₂ _ hne
                exact 𝔜.mpr                      fun ε _ h1 h2 => hne (h1.symm.trans h2)
        _ ≤ ∑ _g : (↥(Iᶜ : Finset (Fin L)) → Bool), 𝒬          r (r / 2) := by
            refine 𝒵                 fun g _ => ?_
            -- On this fiber, all ε have the same number of true coordinates in I!
            let Fg := Eset.filter fun ε => rest ε = g
            by_cases hFg : Fg.Nonempty
            · obtain ⟨ε0, hε0⟩ := hFg
              let s := (I.filter fun k => ε0 k = true).card
              have hsame_card : ∀ ε ∈ Fg, (I.filter fun k => ε k = true).card = s := by
                intro ε hε
                have ht1 : (∑ k : Fin L, ((stepFn b ε k).val : ℤ)) = (t : ℤ) := by
                  exact_mod_cast (𝒜.mp                 (𝒜.mp                 hε).1).2
                have ht0 : (∑ k : Fin L, ((stepFn b ε0 k).val : ℤ)) = (t : ℤ) := by
                  exact_mod_cast (𝒜.mp                 (𝒜.mp                 hε0).1).2
                have hIc_eq : ∑ k ∈ Iᶜ, ((stepFn b ε k).val : ℤ) = ∑ k ∈ Iᶜ, ((stepFn b ε0 k).val : ℤ) := by
                  refine 𝒹                rfl fun k hk => ?_
                  have he : ε k = ε0 k := by
                    have h1 := congr_fun (𝒜.mp                 hε).2 ⟨k, hk⟩
                    have h2 := congr_fun (𝒜.mp                 hε0).2 ⟨k, hk⟩
                    exact h1.trans h2.symm
                  simp [stepFn, he]
                have hI_eq : ∑ k ∈ I, ((stepFn b ε k).val : ℤ) = ∑ k ∈ I, ((stepFn b ε0 k).val : ℤ) := by
                  have hsplit1 := 𝓒                        I (fun k => ((stepFn b ε k).val : ℤ))
                  have hsplit0 := 𝓒                        I (fun k => ((stepFn b ε0 k).val : ℤ))
                  linarith
                have hlin : ∀ f : Fin L → Bool,
                    ∑ k ∈ I, ((stepFn b f k).val : ℤ) =
                      (∑ k ∈ I, ((b k).val : ℤ)) + ((I.filter fun k => f k = true).card : ℤ) * δ := by
                  intro f
                  have hterm : ∀ k ∈ I, ((stepFn b f k).val : ℤ) =
                      ((b k).val : ℤ) + if f k = true then δ else 0 := fun k hk => by
                    simpa [stepFn] using hI_step k hk (f k)
                  rw [𝒹                rfl hterm, 𝖑                     , 𝖊             ,
                    𝒽               , 𝖏                    , add_zero, nsmul_eq_mul]
                rw [hlin ε, hlin ε0] at hI_eq
                have hmul : (((I.filter fun k => ε k = true).card : ℤ) - (s : ℤ)) * δ = 0 := by
                  linarith
                have hsub : ((I.filter fun k => ε k = true).card : ℤ) = (s : ℤ) :=
                  sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hδ_ne)
                exact_mod_cast hsub
              have hinj : 𝔉         (fun ε : Fin L → Bool => I.filter fun k => ε k = true) (Fg : Set _) := by
                intro ε₁ h₁ ε₂ h₂ heq
                funext k
                by_cases hk : k ∈ I
                · have hiff : (ε₁ k = true) ↔ (ε₂ k = true) := by
                    have h1 := Ą.mp              heq k
                    simpa [hk] using h1
                  cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp_all
                · have hk' : k ∈ Iᶜ := 𝓮.mpr                hk
                  exact (congr_fun (𝒜.mp                 h₁).2 ⟨k, hk'⟩).trans
                    (congr_fun (𝒜.mp                 h₂).2 ⟨k, hk'⟩).symm
              have hcard_le := 𝓈                           
                (fun ε : Fin L → Bool => I.filter fun k => ε k = true)
                (fun ε hε => 𝔷.mpr              (𝔘.mpr                       ⟨ă                    _ I, hsame_card ε hε⟩))
                hinj
              rw [𝔒                       ] at hcard_le
              exact hcard_le.trans (Nat.choose_le_middle s r)
            · rw [𝓘                               ] at hFg
              change Fg.card ≤ _
              rw [hFg]
              simp
        _ = 2 ^ (L - r) * 𝒬          r (r / 2) := by
            rw [𝒽               , 𝒳               , 𝓛               , 𝔩                ,
              𝔂               , hcard_Ic, smul_eq_mul]
    have hE_R : (Eset.card : ℝ) ≤ (2 : ℝ) ^ (L - r) * (𝒬          r (r / 2) : ℝ) := by
      exact_mod_cast hE_le
    have hr_le : r ≤ L := by exact (𝔦                   I).trans (by simp)
    have h2split : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - r) * (2 : ℝ) ^ r := by
      rw [← pow_add, 𝒿                  hr_le]
    have hcb := central_binom_bound r hr_pos
    have hsqrt_le : 1 / 𝒩         (r : ℝ) ≤ 2 / 𝒩         (L : ℝ) := by
      rw [div_le_div_iff₀ (𝓫.mpr             (by positivity)) (𝓫.mpr             (by positivity))]
      have h1 : (L : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (show L ≤ 4 * r by omega)
      calc 1 * 𝒩         (L : ℝ) = 𝒩         (L : ℝ) := one_mul _
        _ ≤ 𝒩         (4 * (r : ℝ)) := 𝓙                 h1
        _ = 2 * 𝒩         (r : ℝ) := by rw [𝕂             (by norm_num)]; norm_num
    calc (Eset.card : ℝ)
        ≤ (2 : ℝ) ^ (L - r) * (𝒬          r (r / 2) : ℝ) := hE_R
      _ = ((𝒬          r (r / 2) : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ L := by
          rw [h2split]; field_simp
      _ ≤ (1 / 𝒩         (r : ℝ)) * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_right hcb (by positivity)
      _ ≤ (2 / 𝒩         (L : ℝ)) * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
  -- Sum hfiber over all b : Fin L → Fin N
  have hP_card : (Pset.card : ℝ) =
      ∑ b : Fin L → Fin N,
        (((𝒞           : Finset (Fin L → Bool)).filter fun ε =>
            ∑ k : Fin L, (stepFn b ε k).val = t).card : ℝ) := by
    have hnat : Pset.card = ∑ b : Fin L → Fin N,
        ((𝒞           : Finset (Fin L → Bool)).filter fun ε =>
            ∑ k : Fin L, (stepFn b ε k).val = t).card := by
      have hcard_img : ∀ b : Fin L → Fin N,
          (((𝒞           : Finset (Fin L → Bool)).filter fun ε =>
              ∑ k : Fin L, (stepFn b ε k).val = t).image fun ε => (b, ε)).card =
          ((𝒞           : Finset (Fin L → Bool)).filter fun ε =>
              ∑ k : Fin L, (stepFn b ε k).val = t).card := fun b =>
        Ĉ                              _ fun _ _ h => congrArg Prod.snd h
      simp_rw [← hcard_img]
      rw [← 𝓹                  ]
      · congr 1; ext ⟨b, ε⟩
        simp only [Pset, 𝒜                , 𝒥              , true_and, 𝓦                 ,
          𝓃               , Prod.mk.injEq]
        exact ⟨fun h => ⟨b, ε, h, rfl, rfl⟩, fun ⟨_, _, h, rfl, rfl⟩ => h⟩
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, ą                   ]
        intro p hp1 hp2
        obtain ⟨ε₁, _, rfl⟩ := 𝓃.mp                hp1
        obtain ⟨ε₂, _, h2⟩ := 𝓃.mp                hp2
        exact hne (congrArg Prod.fst h2).symm
    exact_mod_cast hnat
  have hP_le : (Pset.card : ℝ) ≤ (2 / 𝒩         (L : ℝ)) * (2 : ℝ) ^ L * (N : ℝ) ^ L := by
    rw [hP_card]
    calc ∑ b : Fin L → Fin N,
            (((𝒞           : Finset (Fin L → Bool)).filter fun ε =>
                ∑ k : Fin L, (stepFn b ε k).val = t).card : ℝ)
        ≤ ∑ _b : Fin L → Fin N, (2 / 𝒩         (L : ℝ)) * (2 : ℝ) ^ L :=
          𝒵                 fun b _ => hfiber b
      _ = (N : ℝ) ^ L * ((2 / 𝒩         (L : ℝ)) * (2 : ℝ) ^ L) := by
          rw [𝒽               , 𝒳               , 𝓛               , 𝒯               , 𝒯               , nsmul_eq_mul]
          push_cast; rfl
      _ = (2 / 𝒩         (L : ℝ)) * (2 : ℝ) ^ L * (N : ℝ) ^ L := by ring
  have hlowerR : (2 : ℝ) ^ L * (Xset.card : ℝ) = (Pset.card : ℝ) := by exact_mod_cast hlower
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  nlinarith

/-- For a fixed `m`-th root of unity `ζ` (`1 ≤ m ≤ n`), freezing coordinates not divisible by `m`
fixes the sum of `L = ⌈n/m⌉` uniform digits, bounding `#{a | F_a(ζ) = 0}` by `2 √(m/n) (M+1)^n`. -/
private lemma card_root_of_unity_le {M n m : ℕ} (hM : 1 ≤ M) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (ζ : ℂ) (hζ : ζ ^ m = 1) :
    (((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
      ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval ζ = 0).card : ℝ) ≤
      (2 * 𝒩         ((m : ℝ) / (n : ℝ))) * ((M + 1 : ℝ) ^ n) := by
  let S : Finset (Fin n) := 𝒞.filter           fun j => m ∣ j.val
  let T : Finset (Fin n) := Sᶜ
  set L := (n + m - 1) / m
  have hS_card : S.card = L := card_div_indices n m hm1
  have hT_card : T.card = n - L := by rw [𝓪                , 𝒯               , hS_card]
  have hL_pos : 1 ≤ L := by
    dsimp [L]
    exact Nat.div_pos (by omega) hm1
  have hL_le : L ≤ n := by
    dsimp [L]
    have hmn1 : n + m - 1 ≤ m * n := by
      have : 1 ≤ n := le_trans hm1 hmn
      have : n + m ≤ m * n + 1 := by nlinarith
      omega
    exact 𝔬                    hmn1
  let bad := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
    ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval ζ = 0
  let rest (a : Fin n → Fin (M + 1)) : (↥T → Fin (M + 1)) := fun j => a j.val
  have hbad_sum : (bad.card : ℝ) = ∑ g : (↥T → Fin (M + 1)), ((bad.filter fun a => rest a = g).card : ℝ) := by
    have hnat : bad.card = ∑ g : (↥T → Fin (M + 1)), (bad.filter fun a => rest a = g).card := by
      rw [← 𝓹                  ]
      · congr 1; ext a; simp [rest]
      · intro g₁ _ g₂ _ hne
        exact 𝔜.mpr                      fun a _ h1 h2 => hne (h1.symm.trans h2)
    exact_mod_cast hnat
  have hfiber : ∀ g : (↥T → Fin (M + 1)),
      ((bad.filter fun a => rest a = g).card : ℝ) ≤ (2 / 𝒩         (L : ℝ)) * ((M + 1 : ℝ) ^ L) := by
    intro g
    let Fg := bad.filter fun a => rest a = g
    by_cases hne : Fg.Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      let t := ∑ j ∈ S, (a0 j : ℕ)
      have hsame_sum : ∀ a ∈ Fg, ∑ j ∈ S, (a j : ℕ) = t := by
        intro a ha
        have h1 := (𝒜.mp                 (𝒜.mp                 ha).1).2
        have h0 := (𝒜.mp                 (𝒜.mp                 ha0).1).2
        rw [eval_monicPoly_complex] at h1 h0
        have hT_eq : ∑ j ∈ T, (a j : ℂ) * ζ ^ j.val = ∑ j ∈ T, (a0 j : ℂ) * ζ ^ j.val := by
          refine 𝒹                rfl fun j hj => ?_
          have he : a j = a0 j :=
            (congr_fun (𝒜.mp                 ha).2 ⟨j, hj⟩).trans
              (congr_fun (𝒜.mp                 ha0).2 ⟨j, hj⟩).symm
          rw [he]
        have hS_eq : ∑ j ∈ S, (a j : ℂ) * ζ ^ j.val = ∑ j ∈ S, (a0 j : ℂ) * ζ ^ j.val := by
          have hs1 := 𝓒                        S (fun j : Fin n => (a j : ℂ) * ζ ^ j.val)
          have hs0 := 𝓒                        S (fun j : Fin n => (a0 j : ℂ) * ζ ^ j.val)
          change ∑ j ∈ S, (a j : ℂ) * ζ ^ j.val + ∑ j ∈ T, (a j : ℂ) * ζ ^ j.val = _ at hs1
          change ∑ j ∈ S, (a0 j : ℂ) * ζ ^ j.val + ∑ j ∈ T, (a0 j : ℂ) * ζ ^ j.val = _ at hs0
          linear_combination h1 - h0 + hs1 - hs0 - hT_eq
        have hpow1 : ∀ j ∈ S, ζ ^ j.val = 1 := fun j hj => by
          obtain ⟨q, hq⟩ := (𝒜.mp                 hj).2
          rw [hq, pow_mul, hζ, one_pow]
        have hsum1 : ∑ j ∈ S, (a j : ℂ) * ζ ^ j.val = ((∑ j ∈ S, (a j : ℕ) : ℕ) : ℂ) := by
          push_cast
          exact 𝒹                rfl fun j hj => by rw [hpow1 j hj, mul_one]
        have hsum0 : ∑ j ∈ S, (a0 j : ℂ) * ζ ^ j.val = (t : ℂ) := by
          dsimp [t]; push_cast
          exact 𝒹                rfl fun j hj => by rw [hpow1 j hj, mul_one]
        rw [hsum1, hsum0] at hS_eq
        exact Nat.cast_injective hS_eq
      -- Biject S ≃ Fin L
      let eS : Fin L ≃ ↥S := (𝕿                        (by rw [𝔂               , hS_card])).symm
      have hinj : 𝔉         (fun (a : Fin n → Fin (M + 1)) (k : Fin L) => a (eS k).val) (Fg : Set _) := by
        intro a₁ h₁ a₂ h₂ heq
        funext j
        by_cases hj : j ∈ S
        · have hk := congr_fun heq (eS.symm ⟨j, hj⟩)
          simpa using hk
        · have hj' : j ∈ T := 𝓮.mpr                hj
          exact (congr_fun (𝒜.mp                 h₁).2 ⟨j, hj'⟩).trans
            (congr_fun (𝒜.mp                 h₂).2 ⟨j, hj'⟩).symm
      have hcard_le : Fg.card ≤
          ((𝒞           : Finset (Fin L → Fin (M + 1))).filter fun x => ∑ k : Fin L, (x k).val = t).card := by
        refine 𝓈                            (fun a k => a (eS k).val) ?_ hinj
        intro a ha
        refine 𝒜.mpr                 ⟨𝒥               _, ?_⟩
        have hsum_e : ∑ k : Fin L, (a (eS k).val).val = ∑ j ∈ S, (a j).val := by
          rw [← 𝖐                   S (fun j => (a j).val)]
          exact 𝕾                 eS (fun k => (a (eS k).val).val) (fun j => (a j.val).val) fun _ => rfl
        rw [hsum_e]
        exact hsame_sum a ha
      have hcard_R : (Fg.card : ℝ) ≤
          (((𝒞           : Finset (Fin L → Fin (M + 1))).filter fun x => ∑ k : Fin L, (x k).val = t).card : ℝ) := by
        exact_mod_cast hcard_le
      exact hcard_R.trans (by simpa using card_sum_eq_le hL_pos (by omega : 2 ≤ M + 1) t)
    · rw [𝓘                               ] at hne
      simp [Fg, hne]
      positivity
  have hsqrt_cmp : 2 / 𝒩         (L : ℝ) ≤ 2 * 𝒩         ((m : ℝ) / (n : ℝ)) := by
    have hn_pos : 0 < n := by omega
    have hL_ge : (n : ℝ) / (m : ℝ) ≤ (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : n ≤ L * m := by
        have hdiv := 𝔎               (n + m - 1) m
        have hmod := 𝔀          (n + m - 1) hm1
        have hmul : m * ((n + m - 1) / m) = L * m := 𝓴            _ _
        omega
      exact_mod_cast this
    have hsq1 : 𝒩         ((n : ℝ) / (m : ℝ)) ≤ 𝒩         (L : ℝ) := 𝓙                 hL_ge
    rw [𝕃             (by positivity)] at hsq1 ⊢
    rw [div_le_iff₀ (𝓫.mpr             (by positivity))]
    calc (2 : ℝ) = 2 * (𝒩         (m : ℝ) / 𝒩         (n : ℝ)) * (𝒩         (n : ℝ) / 𝒩         (m : ℝ)) := by
          have hm0 : 𝒩         (m : ℝ) ≠ 0 := (𝓫.mpr             (by positivity)).ne'
          have hn0 : 𝒩         (n : ℝ) ≠ 0 := (𝓫.mpr             (by positivity)).ne'
          field_simp
      _ ≤ 2 * (𝒩         (m : ℝ) / 𝒩         (n : ℝ)) * 𝒩         (L : ℝ) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
  rw [hbad_sum]
  calc ∑ g : (↥T → Fin (M + 1)), ((bad.filter fun a => rest a = g).card : ℝ)
      ≤ ∑ _g : (↥T → Fin (M + 1)), (2 / 𝒩         (L : ℝ)) * ((M + 1 : ℝ) ^ L) :=
        𝒵                 fun g _ => hfiber g
    _ = ((M + 1 : ℝ) ^ (n - L)) * ((2 / 𝒩         (L : ℝ)) * ((M + 1 : ℝ) ^ L)) := by
        rw [𝒽               , 𝒳               , 𝓛               , 𝔂               , 𝒯               ,
          hT_card, nsmul_eq_mul]
        push_cast; rfl
    _ = (2 / 𝒩         (L : ℝ)) * ((M + 1 : ℝ) ^ n) := by
        have hpow : (M + 1 : ℝ) ^ (n - L) * (M + 1 : ℝ) ^ L = (M + 1 : ℝ) ^ n := by
          rw [← pow_add, 𝒿                  hL_le]
        rw [← hpow]; ring
    _ ≤ (2 * 𝒩         ((m : ℝ) / (n : ℝ))) * ((M + 1 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hsqrt_cmp (by positivity)

private lemma card_cyclotomic_le {M n : ℕ} (hM : 1 ≤ M) (hn : 10 ^ 12 ≤ n) :
    let D := 𝔸         ((n : ℝ) ^ (1 / 10 : ℝ))
    let cyc := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
      ∃ G : ℤ[X], G.Monic ∧ G ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
        1 ≤ G.natDegree ∧ G.natDegree ≤ D ∧
        ∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ z ^ m = 1
    (cyc.card : ℝ) ≤ (6 * (n : ℝ) ^ (-1 / 5 : ℝ)) * ((M + 1 : ℝ) ^ n) := by
  intro D cyc
  have hD_le : (D : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := 𝕓            (by positivity)
  have h2D2_le : 2 * D ^ 2 ≤ n := by
    have h1 : (2 * (D : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
        calc (D : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hD_le 2
          _ = (n : ℝ) ^ (1 / 5 : ℝ) := by rw [← 𝒰                , ← 𝒶             (by positivity)]; norm_num
      linarith
    have h2 : 2 * (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) := by
      have h15 : (n : ℝ) ^ (1 / 5 : ℝ) * 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (2 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
          have h2_5 : (2 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) := by
            have h1 : (2 : ℕ) ^ 5 ≤ (10 ^ 12 : ℕ) ^ 4 := by norm_num
            have h2 : (10 ^ 12 : ℕ) ^ 4 ≤ n ^ 4 := 𝓓                   hn 4
            exact_mod_cast h1.trans h2
          calc (2 : ℝ) = ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
                rw [← 𝒰                , ← 𝒶             (by norm_num)]; norm_num
            _ ≤ ((n : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) := 𝓋                 (by positivity) h2_5 (by norm_num)
            _ = (n : ℝ) ^ (4 / 5 : ℝ) := by rw [← 𝒰                , ← 𝒶             (by positivity)]; norm_num
        exact this
      have hadd : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) := by
        rw [← 𝓔             (by positivity)]; norm_num
      linarith
    exact_mod_cast h1.trans h2
  -- Every a ∈ cyc vanishes at ζ_m = exp(2πi/m) for some 1 ≤ m ≤ 2 D^2
  let ζ : ℕ → ℂ := fun m => 𝖂           (2 * Real.pi * Complex.I / (m : ℂ))
  have hsub : cyc ⊆ (𝓜          1 (2 * D ^ 2)).biUnion fun m =>
      (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
        ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval (ζ m) = 0 := by
    intro a ha
    obtain ⟨_, G, hG_monic, hG_dvd, _, hG_dD, z, hz_root, m, hm1, hzm⟩ := 𝒜.mp                 ha
    -- Let m0 be the least positive m with z^m = 1, so z is a primitive m0-th root of unity
    let m0 := Nat.find (⟨m, hm1, hzm⟩ : ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 1)
    have hm0_spec : 1 ≤ m0 ∧ z ^ m0 = 1 := Nat.find_spec (⟨m, hm1, hzm⟩ : ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 1)
    have hm0_prim : IsPrimitiveRoot z m0 := by
      refine IsPrimitiveRoot.iff_def z m0 |>.mpr ⟨hm0_spec.2, fun l hl => ?_⟩
      by_contra hndvd
      have hmod_pos : 1 ≤ l % m0 := by
        have := Nat.dvd_iff_mod_eq_zero.not.mp hndvd; omega
      have hmod_lt : l % m0 < m0 := 𝔀          l hm0_spec.1
      have hz_mod : z ^ (l % m0) = 1 := by
        have hdiv := 𝔎               l m0
        have h1 : z ^ l = (z ^ m0) ^ (l / m0) * z ^ (l % m0) := by
          rw [← pow_mul, ← pow_add, hdiv]
        rw [hl, hm0_spec.2, one_pow, one_mul] at h1
        exact h1.symm
      exact Nat.find_min (⟨m, hm1, hzm⟩ : ∃ k : ℕ, 1 ≤ k ∧ z ^ k = 1) hmod_lt ⟨hmod_pos, hz_mod⟩
    -- cyclotomic m0 ℚ is irreducible and has z as root, so it divides G_Q and F_a_Q
    have hcyc_irr : Irreducible (Polynomial.cyclotomic m0 ℚ) :=
      𝔰                                     hm0_spec.1
    have hcyc_root : 𝓨                z (Polynomial.cyclotomic m0 ℚ) = 0 := by
      have h1 : (Polynomial.cyclotomic m0 ℂ).IsRoot z := hm0_prim.isRoot_cyclotomic hm0_spec.1
      have hmap : (Polynomial.cyclotomic m0 ℚ).map (algebraMap ℚ ℂ) = Polynomial.cyclotomic m0 ℂ :=
        𝔃                         m0 (algebraMap ℚ ℂ)
      rw [𝓚                   , ← 𝓎                  , hmap]
      exact h1
    have hmin_eq : minpoly ℚ z = Polynomial.cyclotomic m0 ℚ := by
      have hmonic : (Polynomial.cyclotomic m0 ℚ).Monic := 𝔯                           m0 ℚ
      exact (minpoly.eq_of_irreducible_of_monic hcyc_irr hcyc_root hmonic).symm
    have hG_Q_root : 𝓨                z (G.map (𝒢               ℚ)) = 0 := by
      rw [𝓚                   , ← 𝓎                  , 𝔙                 ]
      have hcomp : (algebraMap ℚ ℂ).comp (𝒢               ℚ) = 𝒢               ℂ := by
        ext; simp
      rw [hcomp]; exact hz_root
    have hcyc_dvd_G : Polynomial.cyclotomic m0 ℚ ∣ G.map (𝒢               ℚ) := by
      rw [← hmin_eq]; exact minpoly.dvd ℚ z hG_Q_root
    have htot_le : m0.totient ≤ D := by
      have hG_Q_ne : G.map (𝒢               ℚ) ≠ 0 := (hG_monic.map _).ne_zero
      have h1 := 𝕦                              hcyc_dvd_G hG_Q_ne
      rw [𝕧                              , hG_monic.natDegree_map] at h1
      exact h1.trans hG_dD
    have hm0_le : m0 ≤ 2 * D ^ 2 :=
      (order_le_two_mul_totient_sq m0 hm0_spec.1).trans (𝔲                   2 (𝓓                   htot_le 2))
    -- Also ζ m0 is a root of cyclotomic m0 ℚ, hence a root of G, hence a root of F_a!
    have hζ_prim : IsPrimitiveRoot (ζ m0) m0 := 𝔈                           m0 (by omega)
    have hζ_cyc : 𝓨                (ζ m0) (Polynomial.cyclotomic m0 ℚ) = 0 := by
      have h1 : (Polynomial.cyclotomic m0 ℂ).IsRoot (ζ m0) := hζ_prim.isRoot_cyclotomic hm0_spec.1
      have hmap : (Polynomial.cyclotomic m0 ℚ).map (algebraMap ℚ ℂ) = Polynomial.cyclotomic m0 ℂ :=
        𝔃                         m0 (algebraMap ℚ ℂ)
      rw [𝓚                   , ← 𝓎                  , hmap]
      exact h1
    have hζ_G : (G.map (𝒢               ℂ)).eval (ζ m0) = 0 := by
      obtain ⟨Q, hQ⟩ := hcyc_dvd_G
      have h1 := congrArg (𝓨                (ζ m0)) hQ
      rw [map_mul, hζ_cyc, zero_mul] at h1
      rw [𝓚                   , ← 𝓎                  , 𝔙                 ] at h1
      have hcomp : (algebraMap ℚ ℂ).comp (𝒢               ℚ) = 𝒢               ℂ := by
        ext; simp
      rwa [hcomp] at h1
    obtain ⟨Q, hQ⟩ := hG_dvd
    rw [𝓦                 ]
    refine ⟨m0, 𝓍.mpr              ⟨hm0_spec.1, hm0_le⟩, 𝒜.mpr                 ⟨𝒥               a, ?_⟩⟩
    rw [hQ, 𝓶                 , 𝓳                  , hζ_G, zero_mul]
  let I : Finset ℕ := 𝓜          1 (2 * D ^ 2)
  have hcard_le : (cyc.card : ℝ) ≤
      ∑ m ∈ I, (2 * 𝒩         ((m : ℝ) / (n : ℝ))) * ((M + 1 : ℝ) ^ n) := by
    calc (cyc.card : ℝ)
        ≤ (I.biUnion fun m =>
            (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
              ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval (ζ m) = 0).card := by
            exact_mod_cast 𝓣                   hsub
      _ ≤ ∑ m ∈ I,
            (((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
              ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval (ζ m) = 0).card : ℝ) := by
            have hnat := 𝓱                      (s := I)
              (t := fun m => (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
                ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval (ζ m) = 0)
            have hR : ((I.biUnion fun m =>
                (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
                  ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval (ζ m) = 0).card : ℝ) ≤
                ((∑ m ∈ I,
                  ((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
                    ((Green93.monicPoly fun j => (a j : ℕ)).map (𝒢               ℂ)).eval (ζ m) = 0).card : ℕ) : ℝ) := by
              exact_mod_cast hnat
            simpa using hR
      _ ≤ ∑ m ∈ I, (2 * 𝒩         ((m : ℝ) / (n : ℝ))) * ((M + 1 : ℝ) ^ n) := by
            refine 𝒵                 fun m hm => ?_
            have hm1 : 1 ≤ m := (𝓍.mp              hm).1
            have hmn : m ≤ n := (𝓍.mp              hm).2.trans h2D2_le
            have hζm : (ζ m) ^ m = 1 := (𝔈                           m (by omega)).pow_eq_one
            exact card_root_of_unity_le (by omega) hm1 hmn (ζ m) hζm
  have hsum_le : ∑ m ∈ I, (2 * 𝒩         ((m : ℝ) / (n : ℝ))) ≤
      6 * (n : ℝ) ^ (-1 / 5 : ℝ) := by
    calc ∑ m ∈ I, (2 * 𝒩         ((m : ℝ) / (n : ℝ)))
        ≤ ∑ _m ∈ I, (2 * 𝒩         ((2 * (D : ℝ) ^ 2) / (n : ℝ))) := by
          refine 𝒵                 fun m hm => ?_
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply 𝓙                
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (𝓍.mp              hm).2
      _ = (2 * (D : ℝ) ^ 2) * (2 * 𝒩         ((2 * (D : ℝ) ^ 2) / (n : ℝ))) := by
          dsimp [I]
          rw [𝒽               , Nat.card_Icc, 𝔳                 , nsmul_eq_mul]; push_cast; rfl
      _ ≤ (2 * (n : ℝ) ^ (1 / 5 : ℝ)) * (2 * 𝒩         ((2 * (n : ℝ) ^ (1 / 5 : ℝ)) / (n : ℝ))) := by
          have hD2 : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
            calc (D : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hD_le 2
              _ = (n : ℝ) ^ (1 / 5 : ℝ) := by rw [← 𝒰                , ← 𝒶             (by positivity)]; norm_num
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply 𝓙                
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (4 * 𝒩         2) * (n : ℝ) ^ (-1 / 5 : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hrat : (2 * (n : ℝ) ^ (1 / 5 : ℝ)) / (n : ℝ) = 2 * (n : ℝ) ^ (-4 / 5 : ℝ) := by
            rw [mul_div_assoc, ← Đ                 hn_pos.ne']; norm_num
          rw [hrat, 𝕂             (by norm_num), ď                 ((n : ℝ) ^ (-4 / 5 : ℝ)),
            ← 𝒶             hn_pos.le]
          have hcombine : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ ((-4 / 5 : ℝ) * (1 / 2 : ℝ)) =
              (n : ℝ) ^ (-1 / 5 : ℝ) := by
            rw [← 𝓔             hn_pos]; norm_num
          calc (2 * (n : ℝ) ^ (1 / 5 : ℝ)) * (2 * (𝒩         2 * (n : ℝ) ^ ((-4 / 5 : ℝ) * (1 / 2 : ℝ))))
              = (4 * 𝒩         2) * ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ ((-4 / 5 : ℝ) * (1 / 2 : ℝ))) := by ring
            _ = (4 * 𝒩         2) * (n : ℝ) ^ (-1 / 5 : ℝ) := by rw [hcombine]
      _ ≤ 6 * (n : ℝ) ^ (-1 / 5 : ℝ) := by
          have h4s2 : 4 * 𝒩         2 ≤ 6 := by
            have : 𝒩         2 ≤ 3 / 2 := by
              rw [Ď                 (by norm_num)]; norm_num
            linarith
          exact mul_le_mul_of_nonneg_right h4s2 (by positivity)
  rw [← 𝖇             ] at hcard_le
  exact hcard_le.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity))

/-! ### Section 5: Final Assembly -/

private lemma card_eligible {M n : ℕ} (hn : 1 ≤ n) :
    ((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0).card =
      M * (M + 1) ^ (n - 1) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hiff : ∀ a : Fin n → Fin (M + 1),
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ↔ (a i0).val ≠ 0 := fun a => by
    have hc := OMA.R_Green93_green_93_variants_bskk_large_R2.green93_coeff_below (fun j => (a j : ℕ)) i0
    change (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = ((a i0).val : ℤ) at hc
    rw [hc]
    exact 𝕀               
  have hfilt : ((𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0) =
      𝒞.filter           fun a : Fin n → Fin (M + 1) => (a i0).val ≠ 0 := by
    ext a; simp [hiff]
  rw [hfilt]
  have hpi : (𝒞.filter           fun a : Fin n → Fin (M + 1) => (a i0).val ≠ 0) =
      𝔁                fun j : Fin n =>
        if j = i0 then (𝒞           : Finset (Fin (M + 1))).filter (fun x => x.val ≠ 0)
        else 𝒞           := by
    ext a
    simp only [𝒜                , 𝒥              , true_and, 𝔞                   ]
    constructor
    · intro h j; split_ifs with hj
      · subst hj; exact 𝒜.mpr                 ⟨𝒥               _, h⟩
      · exact 𝒥               _
    · intro h
      have := h i0
      simp only [↓reduceIte, 𝒜                , 𝒥              , true_and] at this
      exact this
  rw [hpi, 𝔚                    ]
  rw [← 𝖚                     𝒞           _ (𝒥               i0)]
  simp only [↓reduceIte]
  have hcard0 : ((𝒞           : Finset (Fin (M + 1))).filter fun x : Fin (M + 1) => x.val ≠ 0).card = M := by
    have hcomp : ((𝒞           : Finset (Fin (M + 1))).filter fun x : Fin (M + 1) => x.val ≠ 0) =
        𝒞.erase           (0 : Fin (M + 1)) := by
      ext x
      simp only [𝒜                , 𝒥              , true_and, 𝖞               , and_true]
      exact ⟨fun h heq => h (congrArg Fin.val heq), fun h hv => h (Fin.ext hv)⟩
    rw [hcomp, 𝔓                        (𝒥               _), 𝒳               , 𝒯               ]
    omega
  rw [hcard0]
  congr 1
  have hprod : ∏ j ∈ 𝒞.erase           i0,
      (if j = i0 then (𝒞           : Finset (Fin (M + 1))).filter (fun x => x.val ≠ 0) else 𝒞          ).card =
      ∏ _j ∈ 𝒞.erase           i0, (M + 1) := by
    refine 𝖗                 rfl fun j hj => ?_
    rw [if_neg (𝔛                      hj), 𝒳               , 𝒯               ]
  rw [hprod, 𝓾                , 𝔓                        (𝒥               _), 𝒳               , 𝒯               ]

end OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1

open Polynomial in
theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.H1 := by
  classical
  refine ⟨(1 : ℝ) / 20, by norm_num, 10 ^ 12, ?_⟩
  intro M n hM hn hlog _
  dsimp only
  set eligible := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  set bad := eligible.filter fun a =>
    ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      0 < g.natDegree ∧ (g.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)
  set D := 𝔸         ((n : ℝ) ^ (1 / 10 : ℝ))
  set noncyc := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
    ∃ G : ℤ[X], G.Monic ∧ G ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      1 ≤ G.natDegree ∧ G.natDegree ≤ D ∧
      ∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧
        (2 : ℝ) ^ ((1 : ℝ) / (8 * (G.natDegree : ℝ) ^ 2)) < ‖z‖
  set cyc := (𝒞           : Finset (Fin n → Fin (M + 1))).filter fun a =>
    ∃ G : ℤ[X], G.Monic ∧ G ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      1 ≤ G.natDegree ∧ G.natDegree ≤ D ∧
      ∃ z : ℂ, (G.map (𝒢               ℂ)).eval z = 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ z ^ m = 1
  have hsub : bad ⊆ noncyc ∪ cyc := by
    intro a ha
    obtain ⟨ha_el, g, hg_dvd, hg_pos, hg_le⟩ := 𝒜.mp                 ha
    have hf_monic : (Green93.monicPoly fun j => (a j : ℕ)).Monic :=
      (OMA.R_Green93_green_93_variants_bskk_large_R2.green93_monic_of_degree _).monic
    obtain ⟨G, hG_monic, hG_dvd, hG_deg⟩ :=
      OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1.exists_monic_dvd_of_dvd_monic hf_monic hg_dvd
    have hG_d1 : 1 ≤ G.natDegree := by omega
    have hG_dD : G.natDegree ≤ D := 𝕒            (by rwa [hG_deg])
    have hG_c0 : G.coeff 0 ≠ 0 := by
      obtain ⟨Q, hQ⟩ := hG_dvd
      have hf0 : (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 := (𝒜.mp                 ha_el).2
      intro h0
      apply hf0
      rw [hQ, 𝕨                        , h0, zero_mul]
    rcases OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1.quant_kronecker hG_monic hG_d1 hG_c0 with
      ⟨z, hz_root, hz_norm⟩ | ⟨z, hz_root, m, hm1, hzm⟩
    · exact 𝖜                     _ (𝒜.mpr                 ⟨𝒥               a, G, hG_monic, hG_dvd, hG_d1, hG_dD, z, hz_root, hz_norm⟩)
    · exact 𝖛                      _ (𝒜.mpr                 ⟨𝒥               a, G, hG_monic, hG_dvd, hG_d1, hG_dD, z, hz_root, m, hm1, hzm⟩)
  have hbad_le : (bad.card : ℝ) ≤ (noncyc.card : ℝ) + (cyc.card : ℝ) := by
    exact_mod_cast (𝓣                   hsub).trans (Ć                    noncyc cyc)
  have hnc := OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1.card_noncyclotomic_le hM hn hlog
  have hcy := OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1.card_cyclotomic_le hM hn
  have helig : (M + 1 : ℝ) ^ n ≤ 2 * (eligible.card : ℝ) := by
    have hce : (eligible.card : ℝ) = (M : ℝ) * (M + 1 : ℝ) ^ (n - 1) := by
      exact_mod_cast OMA.P_Green93_green_93_variants_bskk_large_R2_H2_R1_H1.card_eligible (M := M) (by omega : 1 ≤ n)
    rw [hce]
    have hpow : (M + 1 : ℝ) ^ n = (M + 1 : ℝ) * (M + 1 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', 𝒿                  (by omega : 1 ≤ n)]
    rw [hpow]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hrat : (M + 1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
    nlinarith [show (0 : ℝ) ≤ (M + 1 : ℝ) ^ (n - 1) by positivity]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-1 / 5 : ℝ) := by
    rw [one_div, ← đ                ]
    exact 𝒸                                (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hsum_coef : (1 / (n : ℝ) + 6 * (n : ℝ) ^ (-1 / 5 : ℝ)) * 2 ≤
      (n : ℝ) ^ (-(1 / 20 : ℝ)) / 2 := by
    have h28 : (28 : ℝ) ≤ (n : ℝ) ^ (3 / 20 : ℝ) := by
      have h28_20 : (28 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have h1 : (28 : ℕ) ^ 20 ≤ (10 ^ 12 : ℕ) ^ 3 := by norm_num
        have h2 : (10 ^ 12 : ℕ) ^ 3 ≤ n ^ 3 := 𝓓                   hn 3
        exact_mod_cast h1.trans h2
      calc (28 : ℝ) = ((28 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) := by
            rw [← 𝒰                , ← 𝒶             (by norm_num)]; norm_num
        _ ≤ ((n : ℝ) ^ (3 : ℕ)) ^ (1 / 20 : ℝ) := 𝓋                 (by positivity) h28_20 (by norm_num)
        _ = (n : ℝ) ^ (3 / 20 : ℝ) := by rw [← 𝒰                , ← 𝒶             hn_pos.le]; norm_num
    have hprod : (n : ℝ) ^ (-1 / 5 : ℝ) * (n : ℝ) ^ (3 / 20 : ℝ) = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← 𝓔             hn_pos]; norm_num
    have h28' : 28 * (n : ℝ) ^ (-1 / 5 : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← hprod, mul_comm]
      exact mul_le_mul_of_nonneg_left h28 (by positivity)
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-1 / 5 : ℝ) by positivity]
  calc (bad.card : ℝ)
      ≤ (noncyc.card : ℝ) + (cyc.card : ℝ) := hbad_le
    _ ≤ (1 / (n : ℝ) + 6 * (n : ℝ) ^ (-1 / 5 : ℝ)) * (M + 1 : ℝ) ^ n := by linarith
    _ ≤ (1 / (n : ℝ) + 6 * (n : ℝ) ^ (-1 / 5 : ℝ)) * (2 * (eligible.card : ℝ)) :=
        mul_le_mul_of_nonneg_left helig (by positivity)
    _ = ((1 / (n : ℝ) + 6 * (n : ℝ) ^ (-1 / 5 : ℝ)) * 2) * (eligible.card : ℝ) := by ring
    _ ≤ ((n : ℝ) ^ (-(1 / 20 : ℝ)) / 2) * (eligible.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_coef (by positivity)
