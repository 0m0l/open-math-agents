import OMAStatements.S_oeis_a271670
open Bool renaming false_eq_true → 𝒰,eq_false_iff → 𝒻,if_false_right → Ă,and_true → Ĥ
open Finset renaming sum_congr → 𝒞,mul_sum → 𝒢,range → 𝒣,mem_univ → 𝒦,sum_add_distrib → 𝒧,mem_filter → 𝒨,mem_range → 𝒩,univ → 𝒪,sum_eq_single_of_mem → 𝒲,sum_const_zero → 𝒴,sum_mul → 𝒹,sum_comm → 𝒼,sum_sub_distrib → 𝓀,sum_range_succ → 𝓔,sum_eq_zero → 𝓗,univ_eq_empty → 𝓢,sum_empty → 𝓩,mem_sigma → 𝓪,sum_singleton → 𝓱,sum_le_sum_of_subset → 𝓲,sum_range_succ' → 𝓷,range_one → 𝓽,subset_univ → 𝓾,sum_const → 𝔆,prod_congr → 𝔈,mem_singleton → 𝔉,cons_induction_on → 𝔊,sum_bij → 𝔍,prod_ne_zero_iff → 𝔏,mem_powersetCard → 𝔐,filter_mem_eq_of_subset → 𝔑,mem_product → 𝔕,prod_range_succ → 𝔖,prod_empty → 𝔜,card_univ → 𝔞,notMem_empty → 𝔢,sum_range_reflect → 𝔨,prod_mul_distrib → 𝔪,sum_le_sum → 𝔮,sum_ite_eq → 𝔯,single_le_sum → 𝔵,sum_cons → 𝔹,prod_pow_eq_pow_sum → 𝕄,sum_sigma' → 𝕈,mem_insert → 𝕉,mem_union → 𝕍,prod_range_zero → 𝕓,mem_cons_of_mem → 𝕔,card_singleton → 𝕜,mem_cons_self → 𝕠,univ_unique → 𝕧,card_empty → 𝕬,sum_union → 𝕯,prod_cons → 𝕰,mem_erase → 𝕱,card_bij → 𝕶,card_powersetCard → 𝕾,sum_neg_distrib → 𝖊,disjoint_filter → 𝖋,disjoint_left → 𝖏,sum_product' → 𝖔,filter_empty → 𝖕,prod_insert → 𝖘,prod_filter → 𝖙,filter_true → 𝖚,sum_subset → 𝖞,sum_insert → 𝖟,range_zero → Ā,prod_const → ā
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → 𝓍
open Fintype renaming card → 𝔇,card_fin → 𝔌,card_congr → 𝕃,card_coe → 𝖝,sum_pow → Ć
open Function renaming iterate_zero_apply → 𝕴
open Int renaming ofNat_eq_natCast → 𝒡,cast_mul → 𝒳,cast_natCast → 𝒵,cast_zero → 𝒶,cast_add → 𝒿,cast_neg → 𝓹,cast_ofNat → 𝔔,cast_one → 𝔘,natAbs_natCast → 𝔚,ofNat → 𝔣,reduceNeg → 𝔩,natAbs_mul → 𝕆,natAbs_zero → 𝕻,natAbs_neg → 𝖀,cast_sub → 𝖑,natAbs_of_isUnit → 𝖜,natCast_eq_zero → ą,cast_injective → Č,natAbs_add_le → Ĕ,nsmul_eq_mul → Ĝ,negSucc → Ī
open List renaming length_cons → 𝒤,getD_eq_getElem?_getD → 𝒥,length_nil → 𝒱,getD_cons_succ → 𝓁,getD_cons_zero → 𝓈,getElem_cons_zero → 𝓉,getElem?_eq_getElem → 𝓊,foldr_cons → 𝓑,foldr_nil → 𝓓,length_map → 𝓙,length_flatMap → 𝓛,length_range → 𝓠,replicate → 𝓣,sum_replicate → 𝓥,sum_map_add → 𝓳,reduceReplicate → 𝓵,map_const' → 𝓻,getD → 𝔃,getElem?_map → 𝔝,mem_cons_of_mem → 𝔟,mem_cons_self → 𝔫,length_eq_zero_iff → 𝔬,range → 𝔳,all_eq_true → 𝔴,getElem_mem → 𝕏,getElem?_cons_succ → 𝕒,mem_map → 𝕘,getElem_replicate → 𝕛,getElem?_eq_none → 𝕟,bind_eq_flatMap → 𝕣,map_cons → 𝕨,pure_def → 𝖄,take_append_drop → 𝖓,mem_iff_getElem → 𝖗,nodup_range → Ď,mem_flatMap → ď,length_take → Đ,length_tail → đ,length_drop → Ē,cons_append → ē,nodup_cons → Ě,nil_append → ě,mem_range → ġ,tail_nil → ģ,map_nil → Ħ
open Nat renaming factorial → 𝒝,cast_one → 𝒬,choose → 𝒭,cast_ne_zero → 𝒯,factorial_ne_zero → 𝒸,eq_of_beq_eq_true → 𝒺,cast_mul → 𝓂,factorial_zero → 𝓃,factorial_succ → 𝓄,lt_succ_iff → 𝓌,blt_eq → 𝓏,ble_eq → 𝓐,beq_eq → 𝓖,add_eq_zero_iff → 𝓜,cast_ofNat → 𝓦,reduceAdd → 𝓧,cast_add → 𝓫,beq_refl → 𝓬,succ_ne_zero → 𝓭,sub_zero → 𝓸,succ_eq_add_one → 𝓺,zero_le → 𝓼,mul_le_mul_right → 𝔂,succ_pos → 𝔋,add_one_sub_one → 𝔒,succ → 𝔓,mul_eq → 𝔗,add_sub_cancel → 𝔙,lt_of_succ_lt_succ → 𝔛,choose_mul_factorial_mul_factorial → 𝔡,sub_self → 𝔤,cast_sub → 𝔥,cast_zero → 𝔸,pow_le_pow_right → 𝔿,zero_add → 𝕅,sub_add_cancel → 𝕇,add_sub_of_le → 𝕌,lt_succ_self → 𝕖,le_of_not_lt → 𝕗,add_zero → 𝕝,cast_nonneg → 𝕞,mul_pos → 𝕤,mul_le_mul → 𝕥,reduceDiv → 𝕫,reduceSubDiff → 𝕳,sub_eq → 𝕿,eq_of_mul_eq_mul_left → 𝖇,add_one_mul_choose_eq → 𝖈,add_mul_mod_self_left → 𝖉,zero_mod → 𝖐,le_mul_of_pos_left → 𝖒,sub_eq_zero_of_le → 𝖖,pow_lt_pow_right → 𝖛,mul_le_mul_left → ă,add_one_ne_zero → Ą,pow_eq → ć,add_eq → Ĉ,lt_of_lt_of_eq → Ċ,div_mul_cancel → ċ,lt_succ_of_le → č,sub_sub_self → ĕ,right_eq_add → Ė,one_le_ofNat → ė,mod_eq_of_lt → Ę,le_add_right → ę,zero_lt_two → ĝ,zero_lt_one → Ğ,not_lt_zero → ğ,choose_self → Ġ,one_lt_two → Ģ,reducePow → ĥ,zero_div → ħ,div_self → Ĩ,pow_pos → ĩ,sub_le → ī
open Option renaming getD_some → 𝒾,getD_none → 𝓨,map_some → 𝕕,map_none → 𝕵
open Order renaming lt_add_one_iff → 𝒷,lt_one_iff → 𝓋,add_one_le_iff → 𝓒,lt_two_iff → ĉ
open Polynomial renaming C → 𝒜,X → 𝒠,eval_mul → 𝒽,coe_mul → 𝓅,eval_add → 𝓆,coeff_C_mul → 𝓇,eval_C → 𝓎,derivative → 𝓘,natDegree_mul_le → 𝓚,coeff_add → 𝓡,coe_C → 𝓮,C_mul → 𝓯,eval_zero → 𝓰,eval_X → 𝓴,coe_zero → 𝓶,coeff_coe → 𝓿,natDegree_C_mul_le → 𝔀,coeff_C_succ → 𝔁,le_natDegree_of_mem_supp → 𝔄,finsetSum_coeff → 𝔅,coeff_X_one → 𝔎,coeff_X_zero → 𝔦,coeff_C_zero → 𝔧,coe_X → 𝔭,coeff_one → 𝔰,one_comp → 𝔱,mul_comp → 𝔲,natDegree_add_le → 𝔶,coeff_derivative → 𝔷,coe_add → 𝔺,mem_support_iff → 𝔾,natDegree_zero → 𝕀,coeff_one_zero → 𝕁,X_comp → 𝕂,natDegree_X → 𝕊,coeff_zero → 𝕎,coeff_sub → 𝕐,coeff_mul → 𝕑,eval_sub → 𝕙,eval_one → 𝕚,coeff_zero_eq_eval_zero → 𝕡,C_comp → 𝕢,C_sub → 𝕦,notMem_support_iff → 𝕩,intCast_coeff_zero → 𝕪,natDegree_sub_le → 𝕭,coeff_mul_X_pow' → 𝕮,X_sub_C_ne_zero → 𝕲,natDegree_one → 𝕷,algebraMap_eq → 𝕸,eval_intCast → 𝕹,derivative_C → 𝕺,eval_comp → 𝕼,C_ne_zero → 𝕽,map_zero → 𝖁,eval_pow → 𝖂,coeff_X → 𝖅,coe_sub → 𝖆,comp_X → 𝖌,C_neg → 𝖍,C_add → 𝖎,support_zero → Ĭ,support_neg → ĭ,support_add → Į,support_X → į,sum_comp → İ,sub_comp → ı,natDegree_map_eq_of_injective → Ĳ,natDegree_intCast → ĳ,natDegree_derivative_lt → Ĵ,natDegree_derivative_le → ĵ,mul_coeff_zero → Ķ,map_one → ķ,map_neg → ĸ,map_mul → Ĺ,map_intCast → ĺ,map_add → Ļ,map_X → ļ,le_natDegree_of_ne_zero → Ľ,ext → ľ,eval_prod → Ŀ,eval_natCast_map → ŀ,eval_finsetSum → Ł,eval → ł,eq_C_of_natDegree_eq_zero → Ń,dvd_iff_isRoot → ń,derivative_map → Ņ,derivative_comp → ņ,derivative_add → Ň,derivative_X → ň


/-!
# Proof of OEIS A271670 (seven-dimensional f.c.c. lattice excursions)

We prove both operator identities conjectured by Christoph Koutschan for the seven-dimensional
face-centered cubic lattice excursion sequence `a(n)` (OEIS A271670) and its probability
generating function `P(X) = sum_{n >= 0} a(n) (X / 84)^n`: the order-15, degree-56 polynomial
recurrence and the order-11, degree-37 Fuchsian differential equation.

Via a Hubbard-Stratonovich Gaussian moment representation and the three-factor backward-heat
closure `(u, v, w)`, we establish a rank-17 Birkhoff-Okubo system for all `d = 7` moments, isolate
its codimension-1 invariant pencil (`-16` spurious eigenvalue elimination), reduce the four zero
rows of `A_0 + I` to a rank-13 regular-singular Schlesinger system over the 12 nonzero critical
values of the lattice structure function, and certify both Koutschan operators over `Q[n]` and
`Q[X]` via explicit `l^1` degree-height bounds and binary-integer Kronecker evaluation.
-/

namespace OeisA271670

private abbrev recurrenceCoefficients : ℕ → List ℤ := OMA.S_oeis_a271670.recurrenceCoefficients
private abbrev recurrenceCoefficient : ℕ → ℤ → ℤ := OMA.S_oeis_a271670.recurrenceCoefficient
private abbrev differentialCoefficients : ℕ → List ℤ := OMA.S_oeis_a271670.differentialCoefficients

private noncomputable def landauPoleNum7 (k : Fin 12) : ℤ :=
  ([1, 7, 21, -7, -3, -7, -7, -21, -63, -14, -21, -35] : List ℤ).getD k.1 0

/-- Positive denominators `q_k` of the `12` nonzero finite Landau singularities for `d = 7`. -/
private noncomputable def landauPoleDen7 (k : Fin 12) : ℤ :=
  ([1, 3, 1, 5, 1, 2, 1, 2, 5, 1, 1, 1] : List ℤ).getD k.1 1

/-- The `12` nonzero finite rational Landau singular points of `P(X)` on the `7`-d f.c.c.. -/
private noncomputable def landauPoles7 (k : Fin 12) : ℚ :=
    (landauPoleNum7 k : ℚ) / (landauPoleDen7 k : ℚ)

/-- Active row indices `(0, 5, 6, Ellipsis, 16)` of the `13`-component Schlesinger vector `Y(X)`. -/
private noncomputable def schlesingerIdx (b : Fin 13) : Fin 17 :=
  match b with
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ 16⟩
  | ⟨b' + 1, hb⟩ => ⟨b' + 5, Nat.add_lt_add_right (𝔛                      hb) 5⟩

/-- Active `13`-component formal power series vector `Y_b(X) = ((A_0^(7) + I) W_7(X))_{idx b}`. -/

private noncomputable def schlesingerM0Z : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -180, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -360, -180, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -720, -90, 0, -180, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1080, 0, 0, -240, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -480, -120, 0, -180, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -800, -40, 0, -240, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -600, -75, -240, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -900, 0, -300, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -720, -36, -300, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -840, -360]]

/-- Low-rank integer factorizations `(num, den, u, v)` of the `12` finite residues `M_k`. -/
private noncomputable def schlesingerMkData : List (List (ℤ × ℤ × List ℤ × List ℤ)) :=
  [[(1, 4096,
      [-1, -4, -16, -64, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [64, -336, -420, -35, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
   [(1, 4096,
      [-7, -12, 16, 320, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [64, -144, 60, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
   [(1, 4096,
      [-21, -4, 48, -576, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [64, -16, 60, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
   [(1, 21233664,
      [0, -1, -8, -48, 18, 72, 288, 0, 0, 0, 0, 0, 0],
      [0, 1327104, 3317760, 414720, 552960, 829440, 34560, 69120, 51840, 3840, 960, 100, 1])],
   [(1, 4194304,
      [0, -5, -8, 144, 42, -24, -864, 0, 0, 0, 0, 0, 0],
      [0, 262144, 131072, -49152, 65536, -98304, -12288, -6144, -23040, -2048, -1024, -140, -3])],
   [(1, 663552,
      [0, -5, 8, 336, 30, -120, -1440, 192, 768, 0, 0, 0, 0],
      [0, 0, 0, 0, 6912, 10368, 432, 3456, 2592, 576, 144, 40, 1])],
   [(1, 2097152,
      [-35, 20, -48, 320, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [32768, 0, -6144, 1024, 0, 9216, -2304, 0, -3456, -960, -528, -180, -9]),
     (1, 2097152,
      [-105, -100, 112, -576, 576, -768, 9216, 0, 0, 0, 0, 0, 0],
      [0, 8192, -4096, 512, 0, -3072, 768, 0, 1152, 320, 176, 60, 3]),
     (1, 98304,
      [0, -15, 48, -432, 42, -72, 1440, 192, -256, 0, 0, 0, 0],
      [0, 0, 0, 0, 2048, 0, -128, 0, -1152, -320, -176, -60, -3]),
     (1, 131072,
      [0, -45, 184, -2544, 106, -88, 6816, 896, -2048, 1920, 7680, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 256, 192, 128, 32, 20, 1])],
   [(1, 24576,
      [0, 45, -72, 432, -126, 120, -864, 192, -256, 0, 0, 0, 0],
      [0, 0, 0, 0, 256, -128, 16, 384, -96, 192, -16, 40, 3])],
   [(1, 2097152,
      [0, -1215, 1512, -6480, 3294, -2760, 11232, -7680, 8192, 12800, -30720, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1024, -256, 1024, 0, 300, 27])],
   [(1, 6480,
      [0, 50, -50, 240, -135, 90, -360, 360, -360, -945, 2160, 1944, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 6, 10, 1])],
   [(1, 30720,
      [0, 75, -60, 0, -180, 120, 0, 480, -160, -1560, -480, 4608, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 32, -8, 20, 3])],
   [(1, 339738624,
      [0, -1953125, 875000, 570000, 4406250, -1695000, -1116000, -9600000, 1228800, 29721600,
       17141760, -169869312, 1189085184],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1])]]

/-- Residue matrix `M_0` at `X = 0` of the `13 x 13` Schlesinger Fuchsian system for `d = 7`. -/

private noncomputable def a0Z60 : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -7680, 0, 1440, -300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -240, -300, 0, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -720, -180, 0, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1200, -60, 0, 0, -180, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -360, -180, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -720, -90, 0, -180, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1080, 0, 0, -240, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -480, -120, 0, -180, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -800, -40, 0, -240, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -600, -75, -240, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -900, 0, -300, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -720, -36, -300, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -840, -360]]

private noncomputable def a1Z60 : List (List ℤ) := [
  [0, -5040, -6300, 0, 0, -1260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-240, 0, 900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1920, 3120, 360, 0, 720, 480, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 8640, 2640, 60, 0, 3600, 480, 0, 360, 0, 0, 0, 0, 0, 0, 0],
  [-15360, -46080, -23040, 23040, 0, -34560, 20160, 5760, -5760, 8640, -900, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1200, -600, 0, -300, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -960, -2640, -180, -240, -360, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -5760, -2160, 0, -1440, -180, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -720, -180, 0, -180, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -480, -1200, -30, -120, -150, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -2880, -720, 0, -720, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -480, -60, -120, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -320, -640, -80, -60, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -300, -15, -75, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -240, -300, -60, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -144, -36],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private noncomputable def hinfFac : List (ℤ × ℤ × List ℤ × List ℤ) := [
  (1, 4096, [0,1,0,0,0,-4,0,0,16,0,0,-64,0,256,0,-1024,4096], [0,0,0,0,0,0,0,0,0,0,0,0,1])]

private noncomputable def c62Fac : List (ℤ × ℤ × List ℤ × List ℤ) := [
  (49, 1572864, [0,5,-4,16,-320,0,0,0,0,0,0,0,0,0,0,0,0],
    [32768,73728,-43008,5632,24576,-18432,3072,6912,-1728,1536,-192,180,9])]

private noncomputable def ckFacData : List (List (ℤ × ℤ × List ℤ × List ℤ)) :=
  [[(1, 24576,
      [-6, 1, 4, 16, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [64, -336, -420, -35, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
   [(7, 36864,
      [-21, 4, 4, -32, -320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [64, -144, 60, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
   [(21, 4096,
      [-21, 6, -4, 0, 576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [64, -16, 60, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
   [(7, 1698693120,
      [0, 1, -4, -48, -320, 16, 64, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1327104, 3317760, 414720, 552960, 829440, 34560, 69120, 51840, 3840, 960, 100, 1])],
   [(3, 67108864,
      [0, 15, -28, 48, 2880, 80, 64, -768, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 262144, 131072, -49152, 65536, -98304, -12288, -6144, -23040, -2048, -1024, -140, -3])],
   [(7, 5308416,
      [0, 5, -8, 48, 1280, 20, -16, -448, 48, 192, 768, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 6912, 10368, 432, 3456, 2592, 576, 144, 40, 1])],
   [(7, 50331648,
      [210, 5, 20, -176, 5440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [131072, 0, -24576, 4096, 0, 0, 0, 0, -20736, -2432, -3488, -380, -7]),
     (7, 50331648,
      [210, -195, 116, -304, 2880, 320, -256, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 98304, -49152, 6144, 0, 0, 0, 0, 20736, 2432, 3488, 380, 7]),
     (7, 1048576,
      [0, -235, 156, -368, -320, 160, -256, 1536, 256, 0, -4096, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 2048, 0, -128, 0, -1152, -320, -176, -60, -3]),
     (7, 786432,
      [0, 5, -3, 8, -80, -5, 4, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 36864, -9216, 0, 6912, -1408, 1376, -340, -29]),
     (7, 1048576,
      [0, -905, 652, -1872, 3520, 360, -736, 6784, 896, -1024, -22528, 1024, 4096, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 256, 192, 128, 32, 20, 1])],
   [(21, 65536,
      [0, 45, -24, 48, 0, -60, 48, -192, 48, -64, 768, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 256, -128, 16, 384, -96, 192, -16, 40, 3])],
   [(63, 167772160,
      [0, -10935, 4860, -7344, -25920, 19440, -12096, 34560, -27648, 24576, -147456, 24576, -32768,
       0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1024, -256, 1024, 0, 300, 27])],
   [(7, 648,
      [0, 5, -2, 3, 20, -10, 5, -16, 18, -9, 72, -27, 0, 27, 108, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 6, 10, 1])],
   [(21, 16384,
      [0, 15, -4, 0, 0, -40, 16, 0, 96, -64, 0, -192, 256, 256, -1024, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 32, -8, 20, 3])],
   [(35, 5435817984,
      [0, -9765625, 1562500, 750000, 200000, 31250000, -7000000, -3040000, -96000000, 30720000,
       12288000, 276480000, -132710400, -707788800, 566231040, 1358954496, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1])]]

private inductive PN where
  | pos : ℕ → PN
  | neg : ℕ → PN

private noncomputable def pnVal : PN → ℤ
  | PN.pos a => 𝔣         a
  | PN.neg a => -𝔣         a

private noncomputable def pnZ : PN := PN.pos 0
private noncomputable def pnNeg : PN → PN | PN.pos a => PN.neg a | PN.neg a => PN.pos a
private noncomputable def pnOfZ
    : ℤ → PN | 𝔣         a => PN.pos a | Ī           a => PN.neg (𝔓        a)
private noncomputable def pnSubN (a b : ℕ) : PN :=
  match Nat.ble b a with | true => PN.pos (Nat.sub a b) | false => PN.neg (Nat.sub b a)
private noncomputable def pnAdd : PN → PN → PN
  | PN.pos a, PN.pos b => PN.pos (Nat.add a b) | PN.neg a, PN.neg b => PN.neg (Nat.add a b)
  | PN.pos a, PN.neg b => pnSubN a b | PN.neg a, PN.pos b => pnSubN b a
private noncomputable def pnMul : PN → PN → PN
  | PN.pos a, PN.pos b => PN.pos (Nat.mul a b) | PN.neg a, PN.neg b => PN.pos (Nat.mul a b)
  | PN.pos a, PN.neg b => PN.neg (Nat.mul a b) | PN.neg a, PN.pos b => PN.neg (Nat.mul a b)
private noncomputable def pnMulN (k : ℕ) : PN → PN
  | PN.pos a => PN.pos (Nat.mul k a) | PN.neg a => PN.neg (Nat.mul k a)
private noncomputable def pnForce (x : PN) : PN :=
  match x with | PN.pos a => PN.pos a | PN.neg a => PN.neg a
private noncomputable def pnCons (x : PN) (xs : List PN) : List PN :=
  match x, xs with
  | PN.pos a, [] => [PN.pos a] | PN.pos a, h :: t => PN.pos a :: h :: t
  | PN.neg a, [] => [PN.neg a] | PN.neg a, h :: t => PN.neg a :: h :: t
private noncomputable def pnIsZ : PN → Bool | PN.pos a => Nat.beq a 0 | PN.neg a => Nat.beq a 0
private noncomputable def pnIsPos : PN → Bool | PN.pos (_ + 1) => true | _ => false
private noncomputable def pnEq (x y : PN) : Bool := pnIsZ (pnAdd x (pnNeg y))
private lemma pnOfZ_v (z : ℤ) : pnVal (pnOfZ z) = z := by
  cases z <;> simp only [pnVal, pnOfZ, 𝒡                   , 𝓺                  , 𝓫           , 𝒬           , neg_add_rev, 𝔩            ]; omega
private lemma pnNeg_v (x : PN) : pnVal (pnNeg x) = -pnVal x := by cases x <;> simp only [pnVal,
  pnNeg, 𝒡                   , neg_neg]
private lemma pnForce_v (x : PN) : pnVal (pnForce x) = pnVal x := by cases x <;> rfl
private lemma pnCons_eq (x : PN) (xs : List PN) : pnCons x xs = x :: xs := by
  cases x <;> cases xs <;> rfl
private lemma pnSubN_v (a b : ℕ) : pnVal (pnSubN a b) = (a : ℤ) - (b : ℤ) := by
  unfold pnSubN; cases hb : Nat.ble b a
  · have : ¬b ≤ a := fun h => by rw [Eq.mpr 𝓐          h] at hb; cases hb
    simp only [pnVal, 𝕿         , 𝒡                   ]; omega
  · have := Eq.mp 𝓐          hb; simp only [pnVal, 𝕿         , 𝒡                   ]; omega
private lemma pnAdd_v (x y : PN) : pnVal (pnAdd x y) = pnVal x + pnVal y := by
  have ha : ∀ a b : ℕ, a.add b = a + b := fun _ _ => rfl
  rcases x with a | a <;> rcases y with b | b <;> dsimp only [pnAdd]
  · dsimp only [pnVal]; rw [ha]; simp only [𝒡                   , 𝓫           ]
  · rw [pnSubN_v]; dsimp only [pnVal]; simp only [𝒡                   ]; omega
  · rw [pnSubN_v]; dsimp only [pnVal]; simp only [𝒡                   ]; omega
  · dsimp only [pnVal]; rw [ha]; simp only [𝒡                   , 𝓫           , neg_add_rev]; omega
private lemma pnMul_v (x y : PN) : pnVal (pnMul x y) = pnVal x * pnVal y := by
  cases x <;> cases y <;> simp only [pnVal, pnMul, 𝔗         , 𝒡                   , 𝓂           ,
    mul_neg, neg_mul, neg_neg]
private lemma pnMulN_v (k : ℕ) (x : PN) : pnVal (pnMulN k x) = (k : ℤ) * pnVal x := by
  cases x <;> simp only [pnVal, pnMulN, 𝔗         , 𝒡                   , 𝓂           , mul_neg]
private lemma pnIsZ_v {x : PN} (h : pnIsZ x = true) : pnVal x = 0 := by
  cases x <;> simp only [pnVal, Eq.mp 𝓖          h, 𝒡                   , CharP.cast_eq_zero,
    neg_zero]
private lemma pnIsPos_v {x : PN} (h : pnIsPos x = true) : 0 < pnVal x := by
  cases x with
  | pos n => cases n with | zero => cases h | succ k => exact Int.ofNat_lt.2 (𝔋            k)
  | neg _ => cases h
private lemma pnEq_v {x y : PN} (h : pnEq x y = true) : pnVal x = pnVal y := by
  have := pnIsZ_v h; rw [pnAdd_v, pnNeg_v] at this; omega
private lemma pnEq_q {x y : PN} (h : pnEq x y = true) :
    ((pnVal x : ℤ) : ℚ) = ((pnVal y : ℤ) : ℚ) := by rw [pnEq_v h]

private noncomputable def bAnd (a b : Bool) : Bool := match a with | true => b | false => false
private lemma bAnd_l {a b : Bool} (h : bAnd a b = true) : a = true := by cases a <;> [cases h; rfl]
private lemma bAnd_r {a b : Bool} (h : bAnd a b = true) : b = true := by
  cases a <;> [cases h; exact h]

private noncomputable def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | k + 1, f => bAnd (f ⟨k, 𝕖                k⟩) (allFin k (fun i => f i.castSucc))
private lemma allFin_eq {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true) (i : Fin n) :
    f i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact ih (bAnd_r h) j
    · exact bAnd_l h

private noncomputable def pnSum : (n : ℕ) → (Fin n → PN) → PN
  | 0, _ => pnZ
  | k + 1, f => pnForce (pnAdd (pnSum k (fun i => f i.castSucc)) (f ⟨k, 𝕖                k⟩))
private lemma pnSum_q (n : ℕ) (f : Fin n → PN) :
    ((pnVal (pnSum n f) : ℤ) : ℚ) = ∑ i : Fin n, ((pnVal (f i) : ℤ) : ℚ) := by
  induction n with
  | zero => simp only [pnVal, pnSum, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝓢                   , 𝓩               ]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← ih]; simp only [pnSum, pnForce_v, pnAdd_v, 𝒿           ]; rfl

private noncomputable def pnGetM (m : List (List ℤ)) (i j : ℕ) : PN :=
  pnOfZ ((m.getD i []).getD j 0)

private noncomputable def f0Z : List ℤ := [0, 64, 0, -12, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def f1Z : List ℤ :=
  [128, 384, 192, -32, 2, 288, -168, 22, 48, -72, 15, 0, 0, 0, 0, 0, 0]
private noncomputable def inv0Z : List ℤ :=
  [0, 768, -384, 48, 0, 576, -1056, 228, 96, -216, 60, 0, 0, 0, 0, 0, 0]
private noncomputable def gamZ : List ℤ := [256, 576, -336, 44, 96, -144, 30, 0, 0, 0, 0, 0, 0]

private noncomputable def rZ60 (i j : ℕ) : PN :=
  pnAdd (pnGetM a0Z60 i j) (if Nat.beq i j then PN.pos 60 else pnZ)

private noncomputable def fcc7PencilChk : Bool :=
  bAnd (allFin 17 fun j => pnEq
    (pnSum 17 fun i => pnMul (pnOfZ (f0Z.getD i.1 0)) (pnGetM a0Z60 i.1 j.1))
    (pnOfZ (-300 * f0Z.getD j.1 0)))
  (bAnd (allFin 17 fun j => pnEq
    (pnSum 17 fun i => pnMul (pnOfZ (f1Z.getD i.1 0)) (pnGetM a1Z60 i.1 j.1))
    (pnOfZ (-960 * f1Z.getD j.1 0)))
  (bAnd (allFin 17 fun j => pnEq
    (pnSum 17 fun i => pnAdd (pnMul (pnOfZ (f0Z.getD i.1 0)) (pnGetM a1Z60 i.1 j.1))
      (pnMul (pnOfZ (f1Z.getD i.1 0)) (rZ60 i.1 j.1)))
    (pnOfZ (-300 * f1Z.getD j.1 0 - 960 * f0Z.getD j.1 0)))
  (bAnd (allFin 17 fun j => pnEq (pnOfZ (60 * inv0Z.getD j.1 0))
    (pnAdd (pnSum 17 fun i => pnMul (pnOfZ (f0Z.getD i.1 0)) (pnGetM a1Z60 i.1 j.1))
      (pnOfZ (360 * f1Z.getD j.1 0))))
  (bAnd (allFin 17 fun j => pnEq (rZ60 4 j.1) (pnOfZ (-120 * f0Z.getD j.1 0)))
  (allFin 17 fun j => pnEq
    (pnMul (pnOfZ (-2))
      (pnAdd (pnSum 17 fun i => pnMul (pnOfZ (f0Z.getD i.1 0)) (pnGetM a1Z60 i.1 j.1))
        (pnOfZ (300 * f1Z.getD j.1 0))))
    (pnAdd (pnMul (pnOfZ (-12)) (rZ60 4 j.1))
      (pnSum 13 fun b => pnMul (pnOfZ (gamZ.getD b.1 0)) (rZ60 (schlesingerIdx b).1 j.1))))))))

private lemma fcc7PencilChk_true : fcc7PencilChk = true := Eq.refl true

private noncomputable def facPosOk : List (ℤ × ℤ × List ℤ × List ℤ) → Bool
  | [] => true | t :: ts => bAnd (pnIsPos (pnOfZ t.2.1)) (facPosOk ts)

private noncomputable def facZOk (D : ℕ) : List (ℤ × ℤ × List ℤ × List ℤ) → Bool
  | [] => true
  | t :: ts =>
    let d := t.2.1.toNat
    bAnd (pnIsPos (pnOfZ t.2.1)) (bAnd (Nat.beq (Nat.mul (Nat.div D d) d) D) (facZOk D ts))

private noncomputable def facPN (D : ℕ) (fs : List (ℤ × ℤ × List ℤ × List ℤ)) (i j : ℕ) : PN :=
  fs.foldr (fun t ac =>
    pnForce (pnAdd (pnMul (pnMulN (Nat.div D t.2.1.toNat) (pnOfZ t.1))
      (pnMul (pnOfZ (t.2.2.1.getD i 0)) (pnOfZ (t.2.2.2.getD j 0)))) ac)) pnZ

private noncomputable def facDot (D : ℕ) (m : Fin 17 → PN) :
    List (ℤ × ℤ × List ℤ × List ℤ) → List (PN × List ℤ)
  | [] => []
  | t :: ts =>
    match pnMul (pnMulN (Nat.div D t.2.1.toNat) (pnOfZ t.1))
        (pnSum 17 fun j => pnMul (m j) (pnOfZ (t.2.2.1.getD j.1 0))) with
    | PN.pos a => (PN.pos a, t.2.2.2) :: facDot D m ts
    | PN.neg a => (PN.neg a, t.2.2.2) :: facDot D m ts

private noncomputable def evalDot (ds : List (PN × List ℤ)) (b : ℕ) : PN :=
  ds.foldr (fun p ac => pnForce (pnAdd (pnMul p.1 (pnOfZ (p.2.getD b 0))) ac)) pnZ

private noncomputable def matFacPN (m : Fin 17 → PN) : List (ℤ × ℤ × List ℤ × List ℤ) → Bool
  | [] => true
  | t :: ts =>
    bAnd (pnIsZ (pnSum 17 fun j => pnMul (m j) (pnOfZ (t.2.2.1.getD j.1 0)))) (matFacPN m ts)

private noncomputable def rZPN (i j : ℕ) : PN :=
  let v := pnGetM a0Z60 i j
  if Nat.beq i j then pnAdd v (PN.pos 60) else v

private noncomputable def imrPN (pn qd : PN) (i j : ℕ) : PN :=
  let v := pnNeg (pnMul pn (pnGetM a1Z60 i j))
  if Nat.beq i j then pnAdd (pnMulN 5040 qd) v else v

private noncomputable def facZipPN (pn qd : PN) :
    List (ℤ × ℤ × List ℤ × List ℤ) → List (ℤ × ℤ × List ℤ × List ℤ) → Bool
  | [], [] => true
  | c :: cs, m :: ms =>
    bAnd (allFin 13 fun b => pnEq (pnOfZ (c.2.2.2.getD b.1 0)) (pnOfZ (m.2.2.2.getD b.1 0)))
      (bAnd (allFin 13 fun a =>
        let si := (schlesingerIdx a).1
        let dot := pnSum 17 fun j => pnMul (rZPN si j.1) (pnOfZ (c.2.2.1.getD j.1 0))
        pnEq (pnMul (pnMul qd (pnMul (pnOfZ c.1) (pnOfZ m.2.1))) dot)
          (pnMul (pnMulN 60 pn)
            (pnMul (pnMul (pnOfZ m.1) (pnOfZ c.2.1)) (pnOfZ (m.2.2.1.getD a.1 0)))))
        (facZipPN pn qd cs ms))
  | _, _ => false

private noncomputable def pnBuild : (n : ℕ) → (Fin n → PN) → List PN
  | 0, _ => []
  | k + 1, f => pnCons (f 0) (pnBuild k fun i => f i.succ)

private noncomputable def schD6 : ℕ := 150994944
private noncomputable def schD1 : ℕ := 1698693120
private noncomputable def schD0 : ℕ := 27179089920

private lemma fcc7FacOk :
    bAnd (facZOk schD6 (ckFacData.getD 6 [])) (bAnd (facZOk schD6 c62Fac)
    (bAnd (facZOk schD6 (schlesingerMkData.getD 6 []))
    (bAnd (facZOk schD0 hinfFac) (bAnd (allFin 12 fun k => facZOk schD0 (ckFacData.getD k.1 []))
    (bAnd (facZOk schD1 hinfFac)
    (bAnd (allFin 12 fun k => facZOk schD1 (schlesingerMkData.getD k.1 []))
    (bAnd (allFin 12 fun k => facPosOk (ckFacData.getD k.1 []))
    (bAnd (allFin 12 fun k => facPosOk (schlesingerMkData.getD k.1 []))
      (allFin 12 fun k => pnIsPos (pnOfZ (landauPoleDen7 k))))))))))) = true := Eq.refl true

private noncomputable def fcc7SchChk1 : Bool :=
  bAnd (allFin 17 fun i => matFacPN (fun j => pnGetM a1Z60 i.1 j.1) hinfFac)
  (bAnd (allFin 12 fun k => if Nat.beq k.1 6 then true else
      let pn := pnOfZ (landauPoleNum7 k); let qd := pnOfZ (landauPoleDen7 k)
      allFin 17 fun i => matFacPN (fun j => imrPN pn qd i.1 j.1) (ckFacData.getD k.1 []))
  (bAnd (allFin 17 fun i => matFacPN (fun j => imrPN (PN.neg 7) (PN.pos 1) i.1 j.1) c62Fac)
  (bAnd (allFin 17 fun i =>
      let d1 := facDot schD6 (fun j => imrPN (PN.neg 7) (PN.pos 1) i.1 j.1) (ckFacData.getD 6 [])
      let d2 := facDot schD6 (fun j => pnGetM a1Z60 i.1 j.1) c62Fac
      allFin 13 fun b =>
        pnEq (pnAdd (evalDot d1 b.1) (pnNeg (evalDot d2 b.1)))
          (if Nat.beq i.1 4 then pnMul (PN.neg (Nat.mul 2940 schD6)) (pnOfZ (gamZ.getD b.1 0))
            else pnZ))
    (allFin 13 fun b =>
      let sk := pnBuild 17 fun j => pnSum 12 fun k => facPN schD0 (ckFacData.getD k.1 []) j.1 b.1
      allFin 17 fun i =>
        let lhs := pnAdd (pnMulN 5040 (facPN schD0 hinfFac i.1 b.1))
          (pnNeg (pnSum 17 fun j => pnMul (pnGetM a1Z60 i.1 j.1) (sk.getD j.1 pnZ)))
        let r1 := if Nat.beq i.1 (schlesingerIdx b).1 then PN.pos (Nat.mul 5040 schD0) else pnZ
        let r2 := if Nat.beq i.1 4 then
          pnMulN (Nat.mul 420 schD0) (pnOfZ (gamZ.getD b.1 0)) else pnZ
        pnEq lhs (pnAdd r1 r2)))))

private noncomputable def fcc7SchChk2 : Bool :=
  bAnd (allFin 13 fun a => matFacPN (fun j => rZPN (schlesingerIdx a).1 j.1) c62Fac)
  (bAnd (bAnd (allFin 12 fun k => if Nat.beq k.1 6 then true else
      facZipPN (pnOfZ (landauPoleNum7 k)) (pnOfZ (landauPoleDen7 k))
        (ckFacData.getD k.1 []) (schlesingerMkData.getD k.1 []))
    (allFin 13 fun a =>
      let d1 := facDot schD6 (fun j => rZPN (schlesingerIdx a).1 j.1) (ckFacData.getD 6 [])
      allFin 13 fun b =>
        pnEq (evalDot d1 b.1)
          (pnMul (PN.neg 420) (facPN schD6 (schlesingerMkData.getD 6 []) a.1 b.1))))
  (bAnd (allFin 13 fun a =>
      let d1 := facDot schD1 (fun j => rZPN (schlesingerIdx a).1 j.1) hinfFac
      allFin 13 fun b =>
        let lhs := pnAdd (evalDot d1 b.1)
          (if Nat.beq a.1 b.1 then PN.neg (Nat.mul 60 schD1) else pnZ)
        let rhs := pnAdd (pnMulN schD1 (pnGetM schlesingerM0Z a.1 b.1))
          (pnMulN 60 (pnSum 12 fun k => facPN schD1 (schlesingerMkData.getD k.1 []) a.1 b.1))
        pnEq lhs rhs)
  (bAnd (allFin 3 fun t => allFin 17 fun j => pnIsZ (rZPN (t.1 + 1) j.1))
    (allFin 17 fun j => pnEq (rZPN 0 j.1) (if Nat.beq j.1 0 then PN.pos 60 else pnZ)))))

private lemma fcc7SchChk1_true : fcc7SchChk1 = true := Eq.refl true
private lemma fcc7SchChk2_true : fcc7SchChk2 = true := Eq.refl true

private noncomputable def pnGetL : List PN → ℕ → PN
  | [], _ => pnZ | h :: _, 0 => h | _ :: t, i + 1 => pnGetL t i

private noncomputable def pnMulZ (z : ℤ) (x : PN) : PN := pnMul (pnOfZ z) x
private lemma pnMulZ_v (z : ℤ) (x : PN) : pnVal (pnMulZ z x) = z * pnVal x := by
  rw [pnMulZ, pnMul_v, pnOfZ_v]

private lemma pnGetL_cons (p : PN) (ps : List PN) (k : ℕ) :
    pnGetL (pnCons p ps) k = pnGetL (p :: ps) k := by cases p <;> cases ps <;> cases k <;> rfl

private noncomputable def pnDot (v : List PN) : List (ℕ × ℤ) → PN
  | [] => pnZ
  | (a, k) :: r =>
    match pnGetL v a with
    | PN.pos 0 => pnDot v r
    | x => pnAdd (pnMulZ k x) (pnDot v r)

private lemma pnDot_step (v : List PN) (a : ℕ) (k : ℤ) (r : List (ℕ × ℤ)) :
    pnVal (pnDot v ((a, k) :: r)) = k * pnVal (pnGetL v a) + pnVal (pnDot v r) := by
  cases h : pnGetL v a with
  | pos n => cases n <;> [simp only [pnVal, pnDot, h, 𝒡                   , CharP.cast_eq_zero,
    mul_zero, zero_add]; simp only [pnDot, h, pnAdd_v, pnMulZ_v]]
  | neg n => simp only [pnDot, h, pnAdd_v, pnMulZ_v]

private noncomputable def spLookup (idx : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (a, k) :: r => (if Nat.beq a idx then k else 0) + spLookup idx r

private lemma pnDot_sum (n : ℕ) (v : List PN) (col : List (ℕ × ℤ))
    (hlt : col.all (fun p => Nat.blt p.1 n) = true) :
    ((pnVal (pnDot v col) : ℤ) : ℚ) =
    ∑ i : Fin n, ((spLookup i.1 col : ℤ) : ℚ) * ((pnVal (pnGetL v i.1) : ℤ) : ℚ) := by
  induction col with
  | nil => simp only [pnVal, pnDot, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            ,
    spLookup, zero_mul, 𝒴                    ]
  | cons e r ih =>
    rcases e with ⟨a, k⟩; simp only [List.all_cons, Bool.and_eq_true] at hlt
    have ha : a < n := Eq.mp 𝓏          hlt.1
    simp only [pnDot_step, 𝒿           , 𝒳           , ih hlt.2, spLookup,
      add_mul, 𝒧                     ]
    congr 1; symm
    rw [𝒲                           ⟨a, ha⟩ (𝒦               _)]
    · simp only [𝓬           , ↓reduceIte]
    · intro i _ hi
      have hf : Nat.beq a i.1 = false :=
        𝒻.2                 fun hb => hi (Fin.ext (Eq.mp 𝓖          hb).symm)
      simp only [hf, 𝒰                 , ↓reduceIte, 𝒶            , zero_mul]

private noncomputable def mapCols (ys : List PN) : List (List (ℕ × ℤ)) → List PN
  | [] => [] | col :: cs => pnCons (pnDot ys col) (mapCols ys cs)

private lemma mapCols_get (ys : List PN) (cols : List (List (ℕ × ℤ))) (c : ℕ) :
    pnVal (pnGetL (mapCols ys cols) c) = pnVal (pnDot ys (cols.getD c [])) := by
  induction cols generalizing c with
  | nil => simp only [pnVal, mapCols, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒥                         , 𝒱              , not_lt_zero, not_false_eq_true, getElem?_neg, 𝓨               , pnDot]
  | cons col cs ih =>
    rw [mapCols, pnGetL_cons]; cases c with | zero => rfl | succ c' => exact ih c'

private noncomputable def pnEstZ (x : PN) : List ℤ → List PN
  | [] => [] | [c] => pnCons (pnOfZ c) []
  | c :: d :: r => pnCons (pnAdd (pnOfZ c) (pnMul x (pnOfZ d))) (pnEstZ x r)
private noncomputable def pnEst1 (x : PN) : List PN → List PN
  | [] => [] | [c] => [c]
  | c :: d :: r => pnCons (pnAdd c (pnMul x d)) (pnEst1 x r)
private noncomputable def pnEst (x : PN) : ℕ → List PN → PN
  | _, [] => pnZ | _, [c] => c | 0, c :: _ => c
  | k + 1, cs => pnEst (pnForce (pnMul x x)) k (pnEst1 x cs)
private noncomputable def pnEvalZ (cs : List ℤ) (x : PN) : PN :=
  pnEst (pnForce (pnMul x x)) 6 (pnEstZ x cs)

private lemma foldr_poly_ev (cs : List ℤ) (x : ℤ) :
    ((cs.foldr (fun c r => c + x * r) 0 : ℤ) : ℚ) =
    (cs.foldr (fun c r => 𝒜            (c : ℚ) + 𝒠            * r)
      (0 : Polynomial ℚ)).eval (x : ℚ) := by
  induction cs with
  | nil => simp only [𝓓             , 𝒶            , 𝖄            , 𝕣                   ,
    List.flatMap_nil, 𝓰                   ]
  | cons c t ih =>
    simp only [𝓑              , 𝒿           , 𝒳           , ih, 𝖄            , 𝕣                   ,
      List.flatMap_cons, ē               , ě              , map_intCast, 𝓆                  , 𝕹                      , 𝒽                  , 𝓴                ]

private lemma pnEvalZ_v (cs : List ℤ) (x : PN) (hlen : cs.length ≤ 128) :
    pnVal (pnEvalZ cs x) = cs.foldr (fun c r => c + pnVal x * r) 0 := by
  have h1 : ∀ (y : PN) (ps : List PN),
      (pnEst1 y ps).foldr (fun a r => pnVal a + (pnVal y * pnVal y) * r) 0 =
        ps.foldr (fun a r => pnVal a + pnVal y * r) 0 ∧
      (pnEst1 y ps).length = (ps.length + 1) / 2 := fun y ps => by
    suffices ∀ m, ps.length ≤ m →
        (pnEst1 y ps).foldr (fun a r => pnVal a + (pnVal y * pnVal y) * r) 0 =
          ps.foldr (fun a r => pnVal a + pnVal y * r) 0 ∧
        (pnEst1 y ps).length = (ps.length + 1) / 2 from this ps.length (le_refl _)
    intro m; induction m generalizing ps with
    | zero => intro hm; cases ps <;> [simp only [pnEst1, 𝓓             , 𝒱              , zero_add, 𝕫            , and_self]; simp only [𝒤               , nonpos_iff_eq_zero, 𝓜                  , 𝔬                      , one_ne_zero, and_false] at hm]
    | succ m ih =>
      intro hm; rcases ps with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp only [pnEst1, 𝓓             , 𝒱              , zero_add, 𝕫            , and_self]
      · simp only [pnEst1, 𝓑              , 𝓓             , mul_zero, add_zero, 𝒤               , 𝒱              , zero_add, 𝓧            , ĉ               , zero_le, Ĩ           , and_self]
      · rcases ih r (by
        simp only [𝒤               , add_le_add_iff_right, 𝓒                   ] at hm; omega) with ⟨e, l⟩
        refine ⟨?_, by simp only [pnEst1, pnCons_eq, 𝒤               , l]; omega⟩
        simp only [pnEst1, pnCons_eq, 𝓑              , e, pnAdd_v, pnMul_v]; ring1
  have hest : ∀ (k : ℕ) (y : PN) (ps : List PN), ps.length ≤ 2 ^ k →
      pnVal (pnEst y k ps) = ps.foldr (fun a r => pnVal a + pnVal y * r) 0 := by
    intro k; induction k with
    | zero =>
      intro y ps hle; rcases ps with _ | ⟨a, _ | _⟩
      · simp only [pnVal, pnEst, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝓓             ]
      · simp only [pnEst, 𝓑              , 𝓓             , mul_zero, add_zero]
      · simp only [𝒤               , pow_zero, add_le_iff_nonpos_left, nonpos_iff_eq_zero, 𝓜                  , 𝔬                      , one_ne_zero, and_false] at hle
    | succ k ih =>
      intro y ps hle; rcases ps with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp only [pnVal, pnEst, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝓓             ]
      · simp only [pnEst, 𝓑              , 𝓓             , mul_zero, add_zero]
      · rcases h1 y (a :: b :: r) with ⟨e, l⟩
        have hlk : (pnEst1 y (a :: b :: r)).length ≤ 2 ^ k := by
          rw [l]; rw [pow_succ] at hle; simp only [𝒤               , 𝓒                   ] at hle ⊢; omega
        simp only [pnEst]; rw [ih _ _ hlk, pnForce_v, pnMul_v, e]
  have hz : ∀ (y : PN) (zs : List ℤ),
      (pnEstZ y zs).foldr (fun a r => pnVal a + (pnVal y * pnVal y) * r) 0 =
        zs.foldr (fun c r => c + pnVal y * r) 0 ∧
      (pnEstZ y zs).length = (zs.length + 1) / 2 := fun y zs => by
    suffices ∀ m, zs.length ≤ m →
        (pnEstZ y zs).foldr (fun a r => pnVal a + (pnVal y * pnVal y) * r) 0 =
          zs.foldr (fun c r => c + pnVal y * r) 0 ∧
        (pnEstZ y zs).length = (zs.length + 1) / 2 from this zs.length (le_refl _)
    intro m; induction m generalizing zs with
    | zero => intro hm; cases zs <;> [simp only [pnEstZ, 𝓓             , 𝒱              , zero_add, 𝕫            , and_self]; simp only [𝒤               , nonpos_iff_eq_zero, 𝓜                  , 𝔬                      , one_ne_zero, and_false] at hm]
    | succ m ih =>
      intro hm; rcases zs with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp only [pnEstZ, 𝓓             , 𝒱              , zero_add, 𝕫            , and_self]
      · simp only [pnEstZ, pnCons_eq, 𝓑              , pnOfZ_v, 𝓓             , mul_zero, add_zero, 𝒤               , 𝒱              , zero_add, 𝓧            , ĉ               , zero_le, Ĩ           , and_self]
      · rcases ih r (by
        simp only [𝒤               , add_le_add_iff_right, 𝓒                   ] at hm; omega) with ⟨e, l⟩
        refine ⟨?_, by simp only [pnEstZ, pnCons_eq, 𝒤               , l]; omega⟩
        simp only [pnEstZ, pnCons_eq, 𝓑              , e, pnAdd_v, pnMul_v, pnOfZ_v]; ring1
  rcases hz x cs with ⟨e, l⟩
  unfold pnEvalZ; rw [hest 6 _ _ (by rw [l]; omega), pnForce_v, pnMul_v, e]

private noncomputable def llCons {α : Type} (x : List α) (xs : List (List α)) : List (List α) :=
  match x, xs with
  | [], [] => [[]] | [], u :: us => [] :: u :: us
  | h :: t, [] => [h :: t] | h :: t, u :: us => (h :: t) :: u :: us

private lemma llCons_eq {α : Type} (x : List α) (xs : List (List α)) : llCons x xs = x :: xs := by
  cases x <;> cases xs <;> rfl

private noncomputable def evalDN (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | 0 :: es => evalDN (𝔓        m) es
  | 1 :: es => Nat.mul (𝔓        m) (evalDN (𝔓        m) es)
  | e :: es => Nat.mul (Nat.pow (𝔓        m) e) (evalDN (𝔓        m) es)

private lemma evalDN_cons (m e : ℕ) (es : List ℕ) :
    evalDN m (e :: es) = (m + 1) ^ e * evalDN (m + 1) es := by
  rcases e with _ | _ | e <;>
    simp only [evalDN, 𝓺                  , pow_zero, one_mul, zero_add, 𝔗         , pow_one, ć         ]

private lemma evalDN_pos (m : ℕ) (es : List ℕ) : 0 < evalDN m es := by
  induction es generalizing m with
  | nil => simp only [evalDN, 𝓋               ]
  | cons e t ih => rw [evalDN_cons]; exact 𝕤           (ĩ           (𝔋            m)) (ih (m + 1))

private noncomputable def recBackTbl : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ)) := [
  (16,1,[0,0,0,0,0,0],[]),(15,1,[0,0,0,0,0,1],[(0,-14,[0,0,0,0,0,0])]),(14,5,[0,0,0,0,1,1],[(0,-3,
  [0,0,0,0,0,0])]),(13,1,[0,0,0,0,1,1],[(1,-12,[0,0,0,0,0,0])]),(12,20,[0,0,0,1,2,1],[(0,-25,[0,0,0,
  0,1,0]),(1,-60,[0,0,0,1,0,0])]),(11,1,[0,0,0,1,1,1],[(1,-10,[0,0,0,0,0,0])]),(10,60,[0,0,0,2,2,1],
  [(1,-2,[0,0,0,0,0,0])]),(9,60,[0,0,1,2,2,1],[(1,-120,[0,0,0,1,1,0]),(2,-40,[0,0,1,0,0,0])]),(8,1,
  [0,0,1,1,1,1],[(2,-8,[0,0,0,0,0,0])]),(7,120,[0,0,2,3,2,1],[(1,-3,[0,0,0,1,0,0]),(2,-36,[0,0,2,0,
  0,0])]),(6,60,[0,1,2,2,2,1],[(1,-180,[0,0,1,1,1,0]),(2,-12,[0,1,0,0,0,0])]),(5,1,[0,1,1,1,1,1],
  [(2,-6,[0,0,0,0,0,0])]),(4,120,[0,0,3,3,2,1],[(2,-1,[0,0,0,0,0,0])]),(3,120,[0,2,3,3,3,1],[(0,24,
  [0,2,0,0,0,0]),(2,-6,[0,0,1,1,1,0]),(3,-20,[0,2,0,0,1,0])]),(2,60,[1,2,2,2,2,1],[(2,-300,[0,1,1,1,
  1,0]),(3,-12,[1,0,0,0,0,0])]),(1,120,[1,1,3,3,3,1],[(2,-128,[1,1,0,0,0,0]),(3,-480,[0,0,2,2,2,
  0])])]
private noncomputable def recRowC : List ℕ := [1,120,60,120,120,1,60,120,1,60,60,1,20,1,5,1,1]
private noncomputable def recRowE : List (List ℕ) :=
  [[0,0,0,0,0,0],[2,1,3,3,3,1],[2,2,2,2,2,1],[1,2,3,3,3,1],
  [0,0,3,3,3,1],[1,1,1,1,1,1],[0,2,2,2,2,1],[0,0,3,3,2,1],[0,1,1,1,1,1],[0,0,2,2,2,1],[0,0,0,3,
    2,1],[0,0,1,1,1,1],[0,0,0,2,2,1],[0,0,0,1,1,1],[0,0,0,0,2,1],[0,0,0,0,1,1],[0,0,0,0,0,1]]
private noncomputable def recOutEds : List (List ℕ) :=
  [[0,1,0,0,0,0],[0,0,1,1,1,0],[1,0,0,0,0,0],[2,2,0,0,0,0],
  [1,1,2,2,2,0],[2,0,1,1,1,0],[2,2,0,0,1,0],[2,1,2,2,2,0],[2,2,1,1,1,0],[2,2,3,0,1,0],[2,2,2,2,2,0],
  [2,2,3,1,1,0],[2,2,3,2,2,0],[2,2,3,3,1,0],[2,2,3,3,2,0],[2,2,3,3,3,0]]
private noncomputable def recOutCols : List (List (ℕ × ℤ)) :=
  [[(1,-4),(4,-256)],[(0,-10080),(2,64),(4,-768)],[(0,
  -12600),(1,15),(2,104),(3,144),(4,-384)],[(2,12),(3,44),(4,384)],[(3,1)],[(0,-2520),(2,24),(4,
  -576),(5,-2400),(6,-32)],[(2,16),(3,60),(4,336),(5,-1200),(6,-88),(7,-96)],[(3,8),(4,96),(6,-6),
  (7,-36)],[(2,2),(4,-96),(5,-600),(6,-8),(8,-1440),(9,-16)],[(3,6),(4,144),(6,-12),(7,-24),(8,
  -360),(9,-40),(10,-96)],[(4,-15),(7,-3),(9,-1),(10,-24)],[(8,-360),(9,-4),(11,-960),(12,-32)],[(9,
  -5),(10,-24),(11,-120),(12,-64)],[(11,-240),(12,-8),(13,-600),(14,-96)],[(12,-6),(13,-30),(14,
  -120)],[(13,-150),(14,-24),(15,-288)],[(15,-72)]]
private noncomputable def recE : List ℕ := [2, 2, 3, 3, 3, 1]

private noncomputable def recSumT (m : ℕ) (zs : List PN) (b0 : PN) : List (ℕ × ℤ × List ℕ) → PN
  | [] => b0
  | (iz, q, ed) :: tr =>
    pnAdd (pnMulZ q (pnMulN (evalDN m ed) (pnGetL zs iz))) (recSumT m zs b0 tr)

private noncomputable def recBackGo (u : List PN) (m : ℕ) (zs : List PN) :
    List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ)) → List PN
  | [] => zs
  | (i, ci, eb, ts) :: rest =>
    recBackGo u m (pnCons (recSumT m zs (pnMulN (Nat.mul ci (evalDN m eb)) (pnGetL u i)) ts) zs)
      rest

private noncomputable def mapScaleY (m : ℕ) : List (List ℕ) → List PN → List PN
  | ed :: eds, z :: zs => pnCons (pnMulN (Nat.mul m (evalDN m ed)) z) (mapScaleY m eds zs)
  | _, _ => []

private noncomputable def recStep (u : List PN) (m : ℕ) : List PN :=
  let zs := recBackGo u m [] recBackTbl
  let ys := pnCons (pnMulN (evalDN m recE) (pnGetL u 0)) (mapScaleY m recOutEds zs)
  mapCols ys recOutCols

private noncomputable def recGo (n : ℕ) (np : PN) : ℕ → List PN → PN → List PN
  | 0, u, _ => u
  | j + 1, u, sc =>
    let m := Nat.add n (𝔓        j)
    let sc' := pnForce (pnMulN (Nat.mul 120 (evalDN m recE)) sc)
    match recStep u m with
    | h :: t =>
      recGo n np j (pnCons (pnAdd h (pnMul sc' (pnEvalZ (recurrenceCoefficients j) np))) t) sc'
    | [] => recGo n np j [] sc'

private noncomputable def recChk (n k10 : ℕ) (u10 : PN) : List PN → List ℤ → List ℤ → Bool
  | [], [], [] => true
  | uc :: us, i0 :: is, f1 :: fs =>
    let iz := pnAdd (pnOfZ i0) (pnMulN n (pnOfZ f1))
    bAnd (pnIsZ (pnAdd (pnMulN k10 uc) (pnNeg (pnMul iz u10)))) (recChk n k10 u10 us is fs)
  | _, _, _ => false

private noncomputable def recPt (n : ℕ) : Bool :=
  let np := PN.pos n
  let u := recGo n np 15
    (pnCons (pnEvalZ (recurrenceCoefficients 15) np) (𝓣              16 pnZ)) (PN.pos 1)
  recChk n (Nat.add 60 (Nat.mul 15 n)) (pnGetL u 10) u inv0Z f1Z

private noncomputable def zAbs : ℤ → ℕ | 𝔣         a => a | Ī           a => 𝔓        a
private lemma zAbs_eq (z : ℤ) : zAbs z = z.natAbs := by cases z <;> rfl

private noncomputable def l1SumZ : List ℤ → ℕ | [] => 0 | c :: cs => Nat.add (zAbs c) (l1SumZ cs)
private noncomputable def recL1Chk : Bool :=
  let bnd := Nat.pow (Nat.pow 2 125) 3
  allFin 16 fun j => Nat.ble (l1SumZ (recurrenceCoefficients j.1)) bnd
private lemma recL1Chk_true : recL1Chk = true := Eq.refl true

private noncomputable def m0Cols : List (List (ℕ × ℤ)) :=
  [[],[(1,-60),(4,-360)],[(2,-120),(4,-180),(5,-720)],[(3,
  -180),(5,-90),(6,-1080)],[(4,-120),(7,-480)],[(5,-180),(7,-120),(8,-800)],[(6,-240),(8,-40)],[(7,
  -180),(9,-600)],[(8,-240),(9,-75),(10,-900)],[(9,-240),(11,-720)],[(10,-300),(11,-36)],[(11,-300),
  (12,-840)],[(12,-360)]]
private noncomputable def mkUGrp : List (List (ℤ × List (ℕ × ℤ))) :=
  [[(414720,[(0,-1),(1,-4),(2,-16),(3,-64)])],
  [(1244160,[(0,-7),(1,-12),(2,16),(3,320)])],[(414720,[(0,-21),(1,-4),(2,48),(3,-576)])],[(400,[(1,
  -1),(2,-8),(3,-48),(4,18),(5,72),(6,288)])],[(405,[(1,-5),(2,-8),(3,144),(4,42),(5,-24),(6,
  -864)])],[(5120,[(1,-5),(2,8),(3,336),(4,30),(5,-120),(6,-1440),(7,192),(8,768)])],[(810,[(0,-35),
  (1,20),(2,-48),(3,320)]),(810,[(0,-105),(1,-100),(2,112),(3,-576),(4,576),(5,-768),(6,9216)]),
  (17280,[(1,-15),(2,48),(3,-432),(4,42),(5,-72),(6,1440),(7,192),(8,-256)]),(12960,[(1,-45),(2,
  184),(3,-2544),(4,106),(5,-88),(6,6816),(7,896),(8,-2048),(9,1920),(10,7680)])],[(138240,[(1,45),
  (2,-72),(3,432),(4,-126),(5,120),(6,-864),(7,192),(8,-256)])],[(4050,[(1,-1215),(2,1512),(3,
  -6480),(4,3294),(5,-2760),(6,11232),(7,-7680),(8,8192),(9,12800),(10,-30720)])],[(262144,[(1,50),
  (2,-50),(3,240),(4,-135),(5,90),(6,-360),(7,360),(8,-360),(9,-945),(10,2160),(11,1944)])],[(55296,
  [(1,75),(2,-60),(4,-180),(5,120),(7,480),(8,-160),(9,-1560),(10,-480),(11,4608)])],[(5,[(1,
  -1953125),(2,875000),(3,570000),(4,4406250),(5,-1695000),(6,-1116000),(7,-9600000),(8,1228800),(9,
  29721600),(10,17141760),(11,-169869312),(12,1189085184)])]]
private noncomputable def mkVCols : List (List (ℕ × ℤ)) :=
  [[(0,64),(1,64),(2,64),(6,32768)],[(0,-336),(1,-144),
  (2,-16),(3,1327104),(4,262144),(7,8192)],[(0,-420),(1,60),(2,60),(3,3317760),(4,131072),(6,-6144),
  (7,-4096)],[(0,-35),(1,25),(2,-15),(3,414720),(4,-49152),(6,1024),(7,512)],[(3,552960),(4,65536),
  (5,6912),(8,2048),(10,256)],[(3,829440),(4,-98304),(5,10368),(6,9216),(7,-3072),(10,-128)],[(3,
  34560),(4,-12288),(5,432),(6,-2304),(7,768),(8,-128),(10,16)],[(3,69120),(4,-6144),(5,3456),(9,
  256),(10,384),(11,1024)],[(3,51840),(4,-23040),(5,2592),(6,-3456),(7,1152),(8,-1152),(9,192),(10,
  -96),(11,-256)],[(3,3840),(4,-2048),(5,576),(6,-960),(7,320),(8,-320),(9,128),(10,192),(11,1024),
  (12,24),(13,32)],[(3,960),(4,-1024),(5,144),(6,-528),(7,176),(8,-176),(9,32),(10,-16),(12,6),(13,
  -8)],[(3,100),(4,-140),(5,40),(6,-180),(7,60),(8,-60),(9,20),(10,40),(11,300),(12,10),(13,20),(14,
  4)],[(3,1),(4,-3),(5,1),(6,-9),(7,3),(8,-3),(9,1),(10,3),(11,27),(12,1),(13,3),(14,1)]]
private noncomputable def mopPairPole : List ℕ := [0,1,2,3,4,5,6,6,6,6,7,8,9,10,11]
private noncomputable def mopPoles : List (ℤ × ℤ) :=
  [(1,1),(7,3),(21,1),(-7,5),(-3,1),(-7,2),(-7,1),(-21,2),
  (-63,5),(-14,1),(-21,1),(-35,1)]
private noncomputable def mopBinom : List (List ℕ) :=
  [[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1],[1,5,10,10,5,
  1],[1,6,15,20,15,6,1],[1,7,21,35,35,21,7,1],[1,8,28,56,70,56,28,8,1],[1,9,36,84,126,126,84,36,
    9,1],[1,10,45,120,210,252,210,120,45,10,1]]
private noncomputable def mopFac12 : List ℕ :=
  [1,1,2,6,24,120,720,5040,40320,362880,3628800,39916800]
private noncomputable def jAdd : List PN → List PN → List PN
  | [], ys => ys | xs, [] => xs
  | x :: xs, y :: ys => pnCons (pnAdd x y) (jAdd xs ys)

private noncomputable def jScale : PN → ℕ → List PN → List PN
  | PN.pos 0, _, _ => [] | _, 0, _ => [] | _, _, [] => []
  | c, k + 1, x :: xs => pnCons (pnMul c x) (jScale c k xs)

private noncomputable def jMul : ℕ → List PN → List PN → List PN
  | 0, _, _ => [] | _, [], _ => []
  | k + 1, x :: xs, ys => jAdd (jScale x (k + 1) ys) (pnCons pnZ (jMul k xs ys))

private noncomputable def pnMapN (c : ℕ) : List PN → List PN
  | [] => [] | x :: xs => pnCons (pnMulN c x) (pnMapN c xs)

private noncomputable def jPre (acc : List PN) : List (List PN) → List (List PN)
  | [] => [acc]
  | l :: ls => llCons acc (jPre (jMul 12 acc l) ls)

private noncomputable def jSuf : List (List PN) → List (List PN)
  | [] => [[PN.pos 1]]
  | l :: ls =>
    let r := jSuf ls
    llCons (jMul 12 l (r.headD [])) r

private noncomputable def jToDer : List ℕ → List PN → List PN
  | f :: fs, x :: xs => pnCons (pnMulN f x) (jToDer fs xs)
  | _, _ => []

private noncomputable def jBuildQk (xj : List PN) : List (List PN) → List (List PN) → List (List PN)
  | p :: ps, s :: ss => llCons (jToDer mopFac12 (jMul 12 xj (jMul 12 p s))) (jBuildQk xj ps ss)
  | _, _ => []

private noncomputable def mopPows (d0 acc : PN) : ℕ → List PN
  | 0 => [acc]
  | k + 1 => pnCons acc (mopPows d0 (pnForce (pnMul acc d0)) k)

private noncomputable def mopInitG (xp : PN) (dp : List PN) : ℕ → List (List PN)
  | 0 => []
  | k + 1 =>
    let j := Nat.sub 12 (𝔓        k)
    llCons (pnCons (pnMul (pnEvalZ (differentialCoefficients j) xp) (pnGetL dp (Nat.sub 11 j)))
      (𝓣              12 pnZ)) (mopInitG xp dp k)

private noncomputable def mopUDots (w : List PN) : List (List (ℤ × List (ℕ × ℤ))) → List (List PN)
  | [] => []
  | grp :: gs => llCons (grp.foldr (fun p ac => pnCons (pnMulZ p.1 (pnDot w p.2)) ac) [])
    (mopUDots w gs)

private noncomputable def mopFlat (s : ℕ) : List (List PN) → List (List PN) → List PN
  | qk :: qks, ug :: ugs =>
    let qs := pnGetL qk s
    ug.foldr (fun ud ac => pnCons (pnMul qs ud) ac) (mopFlat s qks ugs)
  | _, _ => []

private noncomputable def mopUpdRow (cd qs : PN) (fl m0w row : List PN)
    : List (List (ℕ × ℤ)) → List PN
  | [] => []
  | vc :: vcs =>
    let nv := pnAdd (pnMul qs (pnGetL m0w 0)) (pnDot fl vc)
    pnCons (pnAdd (pnGetL row 0) (pnMul cd nv)) (mopUpdRow cd qs fl m0w.tail row.tail vcs)

private noncomputable def mopSubRow (sc : PN) : ℕ → List PN → List PN → List PN
  | 0, _, _ => []
  | k + 1, r, w =>
    pnCons (pnAdd (pnGetL r 0) (pnNeg (pnMul sc (pnGetL w 0)))) (mopSubRow sc k r.tail w.tail)

private noncomputable def mopUpdAll (k r : ℕ) (bk : List ℕ) (dp dz q0 : List PN)
    (qks uds : List (List PN)) (m0w w : List PN) : List (List PN) → List (List PN)
  | [] => []
  | row :: rest =>
    if Nat.ble r k then
      let s := Nat.sub k r
      let cd := pnForce (pnMulN (bk.getD r 0) (pnGetL dp s))
      let r1 := mopUpdRow cd (pnGetL q0 s) (mopFlat s qks uds) m0w row mkVCols
      let r2 := match r with
        | 0 => r1
        | r' + 1 =>
          let sc := pnForce (pnMul (pnMulN (bk.getD r' 0) (pnGetL dp s))
            (pnGetL dz (𝔓        s)))
          mopSubRow sc 13 r1 w
      llCons r2 (mopUpdAll k (𝔓        r) bk dp dz q0 qks uds m0w w rest)
    else []

private noncomputable def mopBack (dp dz q0 : List PN) (qks : List (List PN)) :
    ℕ → List (List PN) → List (List PN)
  | 0, gs => gs
  | k1 + 1, gs =>
    let w := gs.getD (𝔓        k1) []
    let m0w := pnMapN 28311552 (mapCols w m0Cols)
    let uds := mopUDots w mkUGrp
    mopBack dp dz q0 qks k1 (mopUpdAll k1 0 (mopBinom.getD k1 []) dp dz q0 qks uds m0w w gs)

private noncomputable def mopAllZ : ℕ → List PN → Bool
  | 0, _ => true
  | k + 1, xs => bAnd (pnIsZ (pnGetL xs 0)) (mopAllZ k xs.tail)

private noncomputable def mopPt (x0 : ℤ) : Bool :=
  let xp := pnOfZ x0
  let xj := pnCons xp [PN.pos 1]
  let ljs := mopPoles.map fun pq => pnCons (pnOfZ (pq.2 * x0 - pq.1)) [pnOfZ pq.2]
  let pre := jPre [PN.pos 1] ljs
  let suf := jSuf ljs
  let q0r := pre.getD 12 []
  let dz := pnMapN 1698693120 (jToDer mopFac12 (jMul 12 xj q0r))
  let d0 := pnGetL dz 0
  if pnIsZ d0 then false
  else
    let q0 := jToDer mopFac12 q0r
    let qks := jBuildQk xj (pre.take 12) suf.tail
    let dp := mopPows d0 (PN.pos 1) 11
    let gf := mopBack dp dz q0 qks 11 (mopInitG xp dp 12)
    mopAllZ 13 (gf.getD 0 [])

private noncomputable def mopFlatU : List (List (ℤ × List (ℕ × ℤ))) → List (ℤ × List (ℕ × ℤ))
  | [] => [] | g :: gs => g ++ mopFlatU gs

private noncomputable def mopTm0 : Bool :=
  bAnd (Nat.beq m0Cols.length 13) (allFin 13 fun b =>
    let col := m0Cols.getD b.1 []
    bAnd (col.all fun p => Nat.blt p.1 13) (allFin 13 fun a =>
      pnEq (pnOfZ (spLookup a.1 col)) (pnGetM schlesingerM0Z a.1 b.1)))
private noncomputable def mopFu : List (ℤ × List (ℕ × ℤ)) := mopFlatU mkUGrp
private noncomputable def pnAbs : PN → ℕ | PN.pos a => a | PN.neg a => a
private lemma pnAbs_eq (x : PN) : pnAbs x = (pnVal x).natAbs := by cases x <;> simp only [pnAbs,
  pnVal, 𝒡                   , 𝔚                 , 𝖀             ]

private noncomputable def mopSumPN (fu : List (ℤ × List (ℕ × ℤ))) (m a b : ℕ) : ℕ → PN
  | 0 => pnZ
  | pi + 1 =>
    let rest := mopSumPN fu m a b pi
    if Nat.beq (mopPairPole.getD pi 99) m then
      let u := fu.getD pi (0, [])
      pnForce (pnAdd (pnMul (pnMul (pnOfZ u.1) (pnOfZ (spLookup a u.2)))
        (pnOfZ (spLookup pi (mkVCols.getD b [])))) rest)
    else rest

private lemma mopSumPN_q (fu : List (ℤ × List (ℕ × ℤ))) (m a b : ℕ) :
    ∀ n : ℕ, ((pnVal (mopSumPN fu m a b n) : ℤ) : ℚ) =
      ∑ pi ∈ 𝒣            n, if Nat.beq (mopPairPole.getD pi 99) m then
        (((fu.getD pi (0, [])).1 * spLookup a (fu.getD pi (0, [])).2 *
          spLookup pi (mkVCols.getD b []) : ℤ) : ℚ) else 0
  | 0 => by simp only [pnVal, mopSumPN, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , Ā                , 𝒥                         , 𝓖         , 𝒳           , 𝓩               ]
  | pi + 1 => by
    rw [𝓔                    , ← mopSumPN_q fu m a b pi]
    change ((pnVal (if Nat.beq (mopPairPole.getD pi 99) m then _ else _) : ℤ) : ℚ) = _
    cases Nat.beq (mopPairPole.getD pi 99) m <;>
      simp only [↓reduceIte, 𝒰                 , pnForce_v, pnAdd_v, pnMul_v, pnOfZ_v, 𝒿           , 𝒳           ] <;> ring1

private noncomputable def mopTv : Bool :=
  bAnd (Nat.beq mkVCols.length 13) (bAnd (Nat.beq mopFu.length 15)
    (bAnd (allFin 15 fun pi => (mopFu.getD pi.1 (0, [])).2.all fun e => Nat.blt e.1 13)
    (bAnd (allFin 13 fun b => (mkVCols.getD b.1 []).all fun p => Nat.blt p.1 15)
    (bAnd (Nat.beq mkUGrp.length 12)
    (allFin 12 fun m =>
      let pd := pnOfZ (landauPoleDen7 m)
      let fs := schlesingerMkData.getD m.1 []
      allFin 13 fun a => allFin 13 fun b =>
        pnEq (mopSumPN mopFu m.1 a.1 b.1 15) (pnMul pd (facPN schD1 fs a.1 b.1)))))))
private noncomputable def mopTp : Bool :=
  bAnd (Nat.beq mopPoles.length 12) (allFin 12 fun m =>
    bAnd (pnEq (pnOfZ (mopPoles.getD m.1 (0, 0)).1) (pnOfZ (landauPoleNum7 m)))
      (pnEq (pnOfZ (mopPoles.getD m.1 (0, 0)).2) (pnOfZ (landauPoleDen7 m))))
private noncomputable def mopTd : Bool :=
  bAnd (allFin 12 fun j => Nat.ble (differentialCoefficients j.1).length (58 + j.1))
    (bAnd (allFin 12 fun s => Nat.beq (mopFac12.getD s.1 0) s.1.factorial)
    (allFin 11 fun k => allFin (k.1 + 1) fun r =>
      Nat.beq ((mopBinom.getD k.1 []).getD r.1 0) (𝒭          k.1 r.1)))
private noncomputable def mopTblChk : Bool := bAnd mopTm0 (bAnd mopTv (bAnd mopTp mopTd))

private lemma mopTblChk_true : mopTblChk = true := Eq.refl true

private noncomputable def difL1Chk : Bool :=
  bAnd (allFin 12 fun j =>
    Nat.ble (l1SumZ (differentialCoefficients j.1)) (Nat.pow (Nat.pow 2 140) 2))
    (bAnd (allFin 13 fun a => allFin 13 fun b =>
        Nat.ble (Nat.mul 28311552 (zAbs (spLookup a.1 (m0Cols.getD b.1 [])))) (Nat.pow 2 38))
      (allFin 12 fun m =>
        let pd := pnOfZ (landauPoleDen7 m)
        let fs := schlesingerMkData.getD m.1 []
        allFin 13 fun a => allFin 13 fun b =>
          Nat.ble (pnAbs (pnMul pd (facPN schD1 fs a.1 b.1))) (Nat.pow 2 46)))
private lemma difL1Chk_true : difL1Chk = true := Eq.refl true

private noncomputable def a0TriChk : Bool :=
  allFin 17 fun b => allFin b.1 fun a => pnIsZ (pnGetM a0Z60 a.1 b.1)
private lemma a0TriChk_true : a0TriChk = true := Eq.refl true

/-!
## Part I. All-dimension face-centered cubic excursions and formal Hubbard-Stratonovich reduction
-/

/-- Unordered pairs of distinct coordinates in `Fin d`, represented by `p.1 < p.2`. -/
private abbrev CoordinatePairD (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- Allowed nearest-neighbor steps on the `d`-dimensional face-centered cubic lattice. -/
private abbrev StepD (d : ℕ) := CoordinatePairD d × Bool × Bool

/-- Displacement of a `d`-dimensional face-centered cubic step along coordinate `i`. -/
private noncomputable def stepVectorD (d : ℕ) (s : StepD d) (i : Fin d) : ℤ :=
  if i = s.1.val.1 then (if s.2.1 then 1 else -1)
  else if i = s.1.val.2 then (if s.2.2 then 1 else -1)
  else 0

/-- Number of `n`-step excursions returning to the origin on the `d`-dimensional f.c.c. lattice. -/
private noncomputable def excursions (d n : ℕ) : ℕ := 𝔇            {w : Fin n → StepD d //
    ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (w t) i = 0}

/-- Coordination number `2 d (d - 1)` of the `d`-dimensional face-centered cubic lattice. -/
private noncomputable def stepCount (d : ℕ) : ℕ := 2 * d * (d - 1)

/-- Formal return-probability (lattice Green) generating series `P_d(X)` over `ℚ`. -/
private noncomputable def greenSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (stepCount d : ℚ) ^ n

/-- Formal exponential generating series `F_d(t) = sum_n a_d(n) t^n / n!` over `ℚ`. -/
private noncomputable def egfSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (𝒝             n : ℚ)

/-- Number of times coordinate `i` occurs in a sequence `p` of `n` coordinate pairs. -/
private noncomputable def pairIncidence (d n : ℕ) (p : Fin n → CoordinatePairD d) (i : Fin d) : ℕ :=
  (𝒪.filter           fun t : Fin n => i = (p t).val.1 ∨ i = (p t).val.2).card

/-- One-dimensional Laurent constant-term moment `[x^0] (x + x^{-1})^m`. -/
private noncomputable def centralMoment (m : ℕ) : ℚ :=
  if m % 2 = 0 then (𝒭          m (m / 2) : ℚ) else 0

/-- Formal bivariate power series `sum_{a, b >= 0} f a b y^a t^b` over `ℚ`. -/
private abbrev BivSeries := ℕ → ℕ → ℚ

/-- Cauchy product of two formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivMul (f g : BivSeries) : BivSeries :=
  fun a b => ∑ i ∈ 𝒣            (a + 1), ∑ j ∈ 𝒣            (b + 1),
    f i j * g (a - i) (b - j)

/-- Multiplicative `d`-th power of a formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivPow (f : BivSeries) : ℕ → BivSeries
  | 0 => fun a b => if a = 0 ∧ b = 0 then 1 else 0
  | d + 1 => bivMul (bivPow f d) f

/-- Formal partial derivative with respect to `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivY (f : BivSeries) : BivSeries :=
  fun a b => ((a + 1 : ℕ) : ℚ) * f (a + 1) b

/-- Formal partial derivative with respect to `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivT (f : BivSeries) : BivSeries :=
  fun a b => ((b + 1 : ℕ) : ℚ) * f a (b + 1)

/-- Multiplication by `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulY (f : BivSeries) : BivSeries
  | 0, _ => 0
  | a' + 1, b => f a' b

/-- Multiplication by `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulT (f : BivSeries) : BivSeries
  | _, 0 => 0
  | a, b' + 1 => f a b'

/-- Backward-heat operator `(d/dt + (1/2) d^2/dy^2)` on `ℚ[[y, t]]`. -/
private noncomputable def bivHeat (f : BivSeries) : BivSeries :=
  fun a b => bivDerivT f a b + (1 / 2 : ℚ) * bivDerivY (bivDerivY f) a b

/-- One-dimensional Hubbard-Stratonovich factor `u(y, t) = [x^0] exp(y s - t s^2 / 2)`. -/
private noncomputable def uFactor : BivSeries :=
  fun a b => (-1 : ℚ) ^ b * centralMoment (a + 2 * b) /
    ((𝒝             a : ℚ) * (𝒝             b : ℚ) * (2 : ℚ) ^ b)

/-- First `y`-derivative factor `v(y, t) = u_y(y, t)`. -/
private noncomputable def vFactor : BivSeries := bivDerivY uFactor

/-- Shifted second `y`-derivative factor `w(y, t) = u_{yy}(y, t) - 4 u(y, t)`. -/
private noncomputable def wFactor : BivSeries :=
  fun a b => bivDerivY vFactor a b - 4 * uFactor a b

/-- Standard Gaussian even moment `(2 k - 1)!! = (2 k)! / (2^k k!)`. -/
private noncomputable def gaussMoment : ℕ → ℚ
  | 0 => 1
  | k + 1 => (2 * (k : ℚ) + 1) * gaussMoment k

/-- Coefficient of `t^n` in the formal centered-variance-`t` Gaussian expectation `E_t[f]`. -/
private noncomputable def gaussExpect (f : BivSeries) (n : ℕ) : ℚ :=
  ∑ k ∈ 𝒣            (n + 1), gaussMoment k * f (2 * k) (n - k)

private lemma bool_sign_zero_card {α : Type*} [Fintype α] [DecidableEq α] :
    ((𝔇            {σ : α → Bool //
      ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} : ℕ) : ℚ) =
      centralMoment (𝔇            α) := by
  let m := 𝔇            α
  have hsum : ∀ σ : α → Bool,
      (∑ x : α, (if σ x then (1 : ℤ) else -1)) =
        2 * ((𝒪.filter           fun x : α => σ x = true).card : ℤ) - (m : ℤ) := by
    intro σ
    let T := 𝒪.filter           fun x : α => σ x = true
    let F := 𝒪.filter           fun x : α => σ x = false
    have hsplit : (𝒪           : Finset α) = T ∪ F := by
      ext x
      simp only [𝒦              , 𝕍               , 𝒨                , true_and, T, F]
      cases σ x <;> simp only [𝒰                 , or_true, Bool.true_eq_false, or_false]
    have hdisj : Disjoint T F :=
      𝖋.2                      fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hcard : (T.card : ℤ) + (F.card : ℤ) = (m : ℤ) := by
      have hm : m = T.card + F.card := by
        change (𝒪           : Finset α).card = T.card + F.card
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hm.symm
    have hT : ∑ x ∈ T, (if σ x then (1 : ℤ) else -1) = (T.card : ℤ) := by
      have : ∀ x ∈ T, (if σ x then (1 : ℤ) else -1) = 1 := fun x hx => by
        rw [(𝒨.1                 hx).2]; rfl
      rw [𝒞                rfl this]; simp only [𝔆               , Ĝ               , mul_one]
    have hF : ∑ x ∈ F, (if σ x then (1 : ℤ) else -1) = -(F.card : ℤ) := by
      have : ∀ x ∈ F, (if σ x then (1 : ℤ) else -1) = -1 := fun x hx => by
        rw [(𝒨.1                 hx).2]; rfl
      rw [𝒞                rfl this]; simp only [𝔩            , 𝖊                     , 𝔆               , Ĝ               , mul_one]
    have htot : (∑ x : α, (if σ x then (1 : ℤ) else -1)) = (T.card : ℤ) - (F.card : ℤ) := by
      conv_lhs => rw [hsplit]
      rw [𝕯                hdisj, hT, hF]; ring1
    rw [htot]; change (T.card : ℤ) - (F.card : ℤ) = 2 * (T.card : ℤ) - (m : ℤ); omega
  change _ = centralMoment m
  by_cases he : m % 2 = 0
  · rw [centralMoment, if_pos he]
    refine congrArg Nat.cast ?_
    have hiff : ∀ σ : α → Bool,
        (∑ x : α, (if σ x then (1 : ℤ) else -1) = 0) ↔
          (𝒪.filter           fun x : α => σ x = true).card = m / 2 := by
      intro σ; rw [hsum σ]; omega
    let e : {σ : α → Bool // ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} ≃
        {S : Finset α // S.card = m / 2} :=
      { toFun := fun σ => ⟨𝒪.filter           fun x => σ.1 x = true, (hiff σ.1).1 σ.2⟩
        invFun := fun S => ⟨fun x => if x ∈ S.1 then true else false, (hiff _).2 (by
          have : (𝒪.filter           fun x : α => (if x ∈ S.1 then true else false) = true) =
              S.1 := by ext x; simp only [Ă                  , Ĥ            , decide_eq_true_eq, 𝓾                 , 𝔑                             ]
          rw [this]; exact S.2)⟩
        left_inv := fun σ => Subtype.ext (funext fun x => by
          simp only [𝒨                , 𝒦              , true_and]
          cases σ.1 x <;> rfl)
        right_inv := fun S => Subtype.ext (by ext x; simp only [Ă                  , Ĥ            ,
          decide_eq_true_eq, 𝓾                 , 𝔑                             ]) }
    rw [𝕃                  e]
    have hps : 𝔇            {S : Finset α // S.card = m / 2} =
        ((𝒪           : Finset α).powersetCard (m / 2)).card := by
      rw [← 𝖝               ]
      exact 𝕃                 
        { toFun := fun S => ⟨S.1, 𝔐.2                       ⟨𝓾                  _, S.2⟩⟩
          invFun := fun S => ⟨S.1, (𝔐.1                       S.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hps, 𝕾                       ]; rfl
  · rw [centralMoment, if_neg he]
    suffices h0 : 𝔇            {σ : α → Bool //
        ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} = 0 by simp only [𝔩            , h0,
          CharP.cast_eq_zero]
    refine Fintype.card_eq_zero_iff.2 ⟨fun σ => ?_⟩
    have h1 := σ.2; rw [hsum σ.1] at h1; omega

/-- Combinatorial constant-term expansion of `excursions d n` into one-dimensional moments. -/
private theorem excursions_eq_pair_moment_sum (d n : ℕ) :
    (excursions d n : ℚ) =
      ∑ p : Fin n → CoordinatePairD d,
        ∏ i : Fin d, centralMoment (pairIncidence d n p i) := by
  classical
  have hfib : excursions d n =
      ∑ p : Fin n → CoordinatePairD d, 𝔇            {s : Fin n → Bool × Bool //
          ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} := by
    unfold excursions
    rw [← Fintype.card_sigma]
    refine 𝕃                 
      { toFun := fun w => ⟨fun t => (w.1 t).1, ⟨fun t => (w.1 t).2, w.2⟩⟩
        invFun := fun ps => ⟨fun t => (ps.1 t, ps.2.1 t), ps.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hfib, Nat.cast_sum]
  refine 𝒞                rfl fun p _ => ?_
  let Inc (i : Fin d) := {t : Fin n // i = (p t).val.1 ∨ i = (p t).val.2}
  let bij : (Fin n → Bool × Bool) ≃ (∀ i : Fin d, Inc i → Bool) :=
    { toFun := fun s i x => if i = (p x.1).val.1 then (s x.1).1 else (s x.1).2
      invFun := fun f t =>
        (f (p t).val.1 ⟨t, Or.inl rfl⟩, f (p t).val.2 ⟨t, Or.inr rfl⟩)
      left_inv := fun s => funext fun t => by
        have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        simp only [↓reduceIte, hne, Prod.mk.eta]
      right_inv := fun f => funext fun i => funext fun x => by
        rcases x with ⟨t, h1 | h2⟩
        · cases h1; simp only [↓reduceIte]
        · cases h2
          have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
          simp only [hne, ↓reduceIte] }
  have hcond : ∀ s : Fin n → Bool × Bool,
      (∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0) ↔
        ∀ i : Fin d, ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) = 0 := by
    intro s
    refine forall_congr' fun i => ?_
    let S : Finset (Fin n) := 𝒪.filter           fun t => i = (p t).val.1 ∨ i = (p t).val.2
    have hs1 : ∑ t : Fin n, stepVectorD d (p t, s t) i =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      symm
      refine 𝖞                 (𝓾                  _) fun t _ ht => ?_
      simp only [𝒨                , 𝒦              , true_and, not_or, S] at ht
      simp only [stepVectorD, ht.1, ↓reduceIte, ht.2]
    have hs2 : ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      refine 𝔍              (fun (x : Inc i) _ => x.1)
        (fun x _ => 𝒨.2                 ⟨𝒦               _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, (𝒨.1                 ht).2⟩, 𝒦               _, rfl⟩) ?_
      intro x _
      rcases x with ⟨t, h1 | h2⟩
      · simp only [Equiv.coe_fn_mk, h1, ↓reduceIte, 𝔩            , stepVectorD, bij]
      · have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        subst h2; simp only [Equiv.coe_fn_mk, hne, ↓reduceIte, 𝔩            , stepVectorD, bij]
    rw [hs1, hs2]
  have hcard : 𝔇            {s : Fin n → Bool × Bool //
      ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} =
      ∏ i : Fin d, 𝔇            {σ : Inc i → Bool //
        ∑ x : Inc i, (if σ x then (1 : ℤ) else -1) = 0} := by
    rw [← Fintype.card_pi]
    refine 𝕃                 
      { toFun := fun s i => ⟨bij s.1 i, (hcond s.1).1 s.2 i⟩
        invFun := fun g => ⟨bij.symm (fun i => (g i).1),
          (hcond _).2 fun i => by
            have he : bij (bij.symm (fun j => (g j).1)) i = (g i).1 :=
              congrFun (bij.apply_symm_apply (fun j => (g j).1)) i
            rw [he]; exact (g i).2⟩
        left_inv := fun s => Subtype.ext (bij.symm_apply_apply s.1)
        right_inv := fun g => funext fun i => Subtype.ext
          (congrFun (bij.apply_symm_apply (fun j => (g j).1)) i) }
  rw [hcard, Nat.cast_prod]
  refine 𝔈                 rfl fun i _ => ?_
  rw [bool_sign_zero_card]
  exact congrArg centralMoment (Fintype.card_subtype _)

private lemma gaussMoment_formula (k : ℕ) :
    gaussMoment k * (𝒝             k : ℚ) * (2 : ℚ) ^ k =
      (𝒝             (2 * k) : ℚ) := by
  induction k with
  | zero => simp only [gaussMoment, 𝓃                 , 𝒬           , mul_one, pow_zero, mul_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring1
    rw [h2, 𝓄                 , 𝓄                 , 𝓄                 , pow_succ, gaussMoment]
    push_cast
    calc (2 * (k : ℚ) + 1) * gaussMoment k * (((k : ℚ) + 1) * (𝒝             k : ℚ)) *
            ((2 : ℚ) ^ k * 2)
        = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
            (gaussMoment k * (𝒝             k : ℚ) * (2 : ℚ) ^ k) := by ring1
      _ = ((2 * (k : ℚ) + 1) + 1) * ((2 * (k : ℚ) + 1) * (𝒝             (2 * k) : ℚ)) := by
            rw [ih]; ring1

private lemma centralMoment_rec (m : ℕ) :
    ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) =
      4 * ((m + 1 : ℕ) : ℚ) * centralMoment m := by
  by_cases he : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have he1 : (2 * k) % 2 = 0 := by omega
    have he2 : (2 * k + 2) % 2 = 0 := by omega
    have hd1 : 2 * k / 2 = k := by omega
    have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
    rw [centralMoment, if_pos he2, centralMoment, if_pos he1, hd1, hd2]
    have h1 : (k + 1) * 𝒭          (2 * k + 2) (k + 1) =
        (2 * k + 2) * 𝒭          (2 * k + 1) k := by
      have h0 := 𝖈                         (2 * k + 1) k
      calc (k + 1) * 𝒭          (2 * k + 2) (k + 1)
          = 𝒭          (2 * k + 1 + 1) (k + 1) * (k + 1) := mul_comm _ _
        _ = (2 * k + 2) * 𝒭          (2 * k + 1) k := h0.symm
    have h2 : (k + 1) * 𝒭          (2 * k + 1) k =
        (2 * k + 1) * 𝒭          (2 * k) k := by
      have hA := 𝖈                         (2 * k) k
      have hsym : 𝒭          (2 * k + 1) (k + 1) = 𝒭          (2 * k + 1) k :=
        (Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by omega)).symm
      calc (k + 1) * 𝒭          (2 * k + 1) k
          = 𝒭          (2 * k + 1) (k + 1) * (k + 1) := by rw [hsym, mul_comm]
        _ = (2 * k + 1) * 𝒭          (2 * k) k := hA.symm
    have hch : (k + 1) * 𝒭          (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * 𝒭          (2 * k) k := by
      have h3 : (k + 1) * ((k + 1) * 𝒭          (2 * k + 2) (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * 𝒭          (2 * k) k) := by
        calc (k + 1) * ((k + 1) * 𝒭          (2 * k + 2) (k + 1))
            = (2 * k + 2) * ((k + 1) * 𝒭          (2 * k + 1) k) := by rw [h1]; ring1
          _ = (k + 1) * (2 * (2 * k + 1) * 𝒭          (2 * k) k) := by rw [h2]; ring1
      exact 𝖇                         (𝔋            k) h3
    have hchQ : ((k + 1 : ℕ) : ℚ) * (𝒭          (2 * k + 2) (k + 1) : ℚ) =
        2 * ((2 * k + 1 : ℕ) : ℚ) * (𝒭          (2 * k) k : ℚ) := by exact_mod_cast hch
    calc ((2 * k + 2 : ℕ) : ℚ) * (𝒭          (2 * k + 2) (k + 1) : ℚ)
        = 2 * (((k + 1 : ℕ) : ℚ) * (𝒭          (2 * k + 2) (k + 1) : ℚ)) := by push_cast; ring1
      _ = 2 * (2 * ((2 * k + 1 : ℕ) : ℚ) * (𝒭          (2 * k) k : ℚ)) := by rw [hchQ]
      _ = 4 * ((2 * k + 1 : ℕ) : ℚ) * (𝒭          (2 * k) k : ℚ) := by ring1
  · have h2 : (m + 2) % 2 ≠ 0 := by omega
    rw [centralMoment, if_neg h2, centralMoment, if_neg he]; ring1

private noncomputable def compFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => 𝒣            (N + 1)).filter fun α => ∑ i, α i = N

private lemma mem_compFinset {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ compFinset d N ↔ ∑ i, α i = N := by
  simp only [compFinset, 𝒨                , Fintype.mem_piFinset, 𝒩               ,
    and_iff_right_iff_imp]
  intro hs i
  have : α i ≤ N := by
    rw [← hs]; exact 𝔵                    (fun _ _ => 𝓼           _) (𝒦               i)
  omega

private lemma compFinset_split (d N : ℕ) (F : (Fin (d + 1) → ℕ) → ℚ) :
    (∑ i ∈ 𝒣            (N + 1), ∑ γ0 ∈ compFinset d i, F (Fin.snoc γ0 (N - i))) =
      ∑ γ ∈ compFinset (d + 1) N, F γ := by
  rw [𝕈                ]
  refine 𝔍              (fun x _ => Fin.snoc x.2 (N - x.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rcases 𝓪.1                hx with ⟨hi, hγ⟩
    have hiN : x.1 ≤ N := 𝓌.1               (𝒩.1                hi)
    have hs : ∑ r, x.2 r = x.1 := mem_compFinset.1 hγ
    refine mem_compFinset.2 ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]; omega
  · intro x1 hx1 x2 hx2 heq
    have hγ : x1.2 = x2.2 := funext fun r => by
      simpa only [Fin.snoc_castSucc] using congrFun heq r.castSucc
    have hs1 : ∑ r, x1.2 r = x1.1 := mem_compFinset.1 (𝓪.1                hx1).2
    have hs2 : ∑ r, x2.2 r = x2.1 := mem_compFinset.1 (𝓪.1                hx2).2
    exact Sigma.ext (hs1.symm.trans ((congrArg _ hγ).trans hs2)) (heq_of_eq hγ)
  · intro γ hγ
    have hs : ∑ r, γ r = N := mem_compFinset.1 hγ
    let γ0 : Fin d → ℕ := fun r => γ r.castSucc
    let i : ℕ := ∑ r, γ0 r
    rw [Fin.sum_univ_castSucc] at hs
    change i + γ (Fin.last d) = N at hs
    have hlast : γ (Fin.last d) = N - i := by omega
    have hi1 : i < N + 1 := by omega
    refine ⟨⟨i, γ0⟩, 𝓪.2               
      ⟨𝒩.2                hi1, mem_compFinset.2 rfl⟩, ?_⟩
    ext r
    refine Fin.lastCases ?_ (fun r0 => by simp only [Fin.snoc_castSucc, γ0]) r
    simp only [Fin.snoc_last, hlast]

private lemma bivPow_uFactor (d a b : ℕ) :
    bivPow uFactor d a b =
      ((-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (𝒝             a : ℚ) * (𝒝             b : ℚ))) *
        ∑ α ∈ compFinset d a, ∑ β ∈ compFinset d b,
          (((𝒝             a : ℚ) / ∏ i, (𝒝             (α i) : ℚ)) *
            ((𝒝             b : ℚ) / ∏ i, (𝒝             (β i) : ℚ))) *
            ∏ i, centralMoment (α i + 2 * β i) := by
  induction d generalizing a b with
  | zero =>
    simp only [bivPow]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hc0 : compFinset 0 0 = {fun i => Fin.elim0 i} := by
        ext α; simp only [Subsingleton.elim α (fun i => Fin.elim0 i), mem_compFinset, 𝓢                   , 𝓩               , 𝔉                   ]
      simp only [and_self, ↓reduceIte, pow_zero, 𝓃                 , 𝒬           , mul_one, ne_eq,
        one_ne_zero, not_false_eq_true, div_self, hc0, 𝓢                   , 𝔜                , 𝔆               , 𝕜                    , one_smul]
    · rw [if_neg hab]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
        have hcb : compFinset 0 b = ∅ := by
          ext β; simp only [mem_compFinset, 𝓢                   , 𝓩               , Ne.symm hb, 𝔢                  ]
        simp only [hcb, 𝓩               , 𝒴                    , mul_zero]
      · have hca : compFinset 0 a = ∅ := by
          ext α; simp only [mem_compFinset, 𝓢                   , 𝓩               , Ne.symm ha, 𝔢                  ]
        simp only [hca, 𝓩               , mul_zero]
  | succ d ih =>
    simp only [bivPow, bivMul]
    let K : ℚ := (-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (𝒝             a : ℚ) * (𝒝             b : ℚ))
    let term (i j : ℕ) (α0 β0 : Fin d → ℕ) : ℚ :=
      (((𝒝             a : ℚ) /
          ((∏ r, (𝒝             (α0 r) : ℚ)) * (𝒝             (a - i) : ℚ))) *
        ((𝒝             b : ℚ) /
          ((∏ r, (𝒝             (β0 r) : ℚ)) * (𝒝             (b - j) : ℚ)))) *
        ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
          centralMoment (a - i + 2 * (b - j)))
    have hterm : ∀ i ∈ 𝒣            (a + 1), ∀ j ∈ 𝒣            (b + 1),
        bivPow uFactor d i j * uFactor (a - i) (b - j) =
          K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
      intro i hi j hj
      have hjb : j ≤ b := 𝓌.1               (𝒩.1                hj)
      rw [ih i j, uFactor]
      set Sij : ℚ := ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j,
        (((𝒝             i : ℚ) / ∏ r, (𝒝             (α0 r) : ℚ)) *
          ((𝒝             j : ℚ) / ∏ r, (𝒝             (β0 r) : ℚ))) *
          ∏ r, centralMoment (α0 r + 2 * β0 r)
      have hpow1 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) = (-1 : ℚ) ^ b := by
        rw [← pow_add, 𝕌                 hjb]
      have hpow2 : (2 : ℚ) ^ j * (2 : ℚ) ^ (b - j) = (2 : ℚ) ^ b := by
        rw [← pow_add, 𝕌                 hjb]
      have hfi : (𝒝             i : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hfj : (𝒝             j : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hfa : (𝒝             a : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hfb : (𝒝             b : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hfai : (𝒝             (a - i) : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hfbj : (𝒝             (b - j) : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num1)
      have h2bj : (2 : ℚ) ^ (b - j) ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hsc : ((-1 : ℚ) ^ j / ((2 : ℚ) ^ j * (𝒝             i : ℚ) * (𝒝             j : ℚ)) *
            Sij) *
          ((-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) /
            ((𝒝             (a - i) : ℚ) * (𝒝             (b - j) : ℚ) * (2 : ℚ) ^ (b - j))) =
          K * ((((𝒝             a : ℚ) /
                ((𝒝             i : ℚ) * (𝒝             (a - i) : ℚ))) *
              ((𝒝             b : ℚ) /
                ((𝒝             j : ℚ) * (𝒝             (b - j) : ℚ))) *
              centralMoment (a - i + 2 * (b - j))) * Sij) := by
        simp only [K]
        simp only [div_eq_mul_inv, mul_inv]
        trans (((𝒝             a : ℚ))⁻¹ * (𝒝             a : ℚ)) *
            (((𝒝             b : ℚ))⁻¹ * (𝒝             b : ℚ)) *
            ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) * Sij *
              ((2 : ℚ) ^ j)⁻¹ * ((2 : ℚ) ^ (b - j))⁻¹ *
              ((𝒝             i : ℚ))⁻¹ * ((𝒝             j : ℚ))⁻¹ *
              ((𝒝             (a - i) : ℚ))⁻¹ * ((𝒝             (b - j) : ℚ))⁻¹)
        · rw [inv_mul_cancel₀ hfa, inv_mul_cancel₀ hfb]; ring1
        · have hi2 : (2 : ℚ)⁻¹ ^ b = (2 : ℚ)⁻¹ ^ j * (2 : ℚ)⁻¹ ^ (b - j) := by
            rw [← pow_add, 𝕌                 hjb]
          simp only [inv_pow] at hi2 ⊢; rw [← hpow1, hi2]; ring1
      rw [hsc]
      congr 1
      simp only [Sij, 𝒢             ]
      refine 𝒞                rfl fun α0 _ => 𝒞                rfl fun β0 _ => ?_
      simp only [term, div_eq_mul_inv, mul_inv]
      have ei := inv_mul_cancel₀ hfi
      have ej := inv_mul_cancel₀ hfj
      calc ((𝒝             a : ℚ) * (((𝒝             i : ℚ))⁻¹ * ((𝒝             (a - i) : ℚ))⁻¹) *
            ((𝒝             b : ℚ) * (((𝒝             j : ℚ))⁻¹ *
              ((𝒝             (b - j) : ℚ))⁻¹)) *
            centralMoment (a - i + 2 * (b - j))) *
            (((𝒝             i : ℚ) * (∏ r, (𝒝             (α0 r) : ℚ))⁻¹ *
              ((𝒝             j : ℚ) * (∏ r, (𝒝             (β0 r) : ℚ))⁻¹)) *
              ∏ r, centralMoment (α0 r + 2 * β0 r))
          = (((𝒝             i : ℚ))⁻¹ * (𝒝             i : ℚ)) *
            (((𝒝             j : ℚ))⁻¹ * (𝒝             j : ℚ)) *
            (((𝒝             a : ℚ) * (((∏ r, (𝒝             (α0 r) : ℚ))⁻¹ *
              ((𝒝             (a - i) : ℚ))⁻¹)) *
              ((𝒝             b : ℚ) * (((∏ r, (𝒝             (β0 r) : ℚ))⁻¹ *
                ((𝒝             (b - j) : ℚ))⁻¹)))) *
              ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
                centralMoment (a - i + 2 * (b - j)))) := by ring1
        _ = _ := by rw [ei, ej]; ring1
    calc ∑ i ∈ 𝒣            (a + 1), ∑ j ∈ 𝒣            (b + 1),
            bivPow uFactor d i j * uFactor (a - i) (b - j)
        = ∑ i ∈ 𝒣            (a + 1), ∑ j ∈ 𝒣            (b + 1),
            K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 := 𝒞                rfl fun i hi => 𝒞                rfl fun j hj => hterm i hi j hj
      _ = K * ∑ i ∈ 𝒣            (a + 1), ∑ α0 ∈ compFinset d i,
            ∑ j ∈ 𝒣            (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
          simp_rw [← 𝒢             ]
          exact congrArg (K * ·) (𝒞                rfl fun _ _ => 𝒼              )
      _ = _ := by
          refine congrArg (K * ·) ?_
          have hin : ∀ (i : ℕ) (α0 : Fin d → ℕ),
              (∑ j ∈ 𝒣            (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0) =
                ∑ β ∈ compFinset (d + 1) b,
                  (((𝒝             a : ℚ) /
                      ∏ r : Fin (d + 1),
                        (𝒝             (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r) : ℚ)) *
                    ((𝒝             b : ℚ) / ∏ r, (𝒝             (β r) : ℚ))) *
                    ∏ r : Fin (d + 1),
                      centralMoment (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r + 2 * β r) := by
            intro i α0
            rw [← compFinset_split d b]
            refine 𝒞                rfl fun j _ => 𝒞                rfl fun β0 _ => ?_
            simp only [term, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          simp_rw [hin]
          exact compFinset_split d a fun (α : Fin (d + 1) → ℕ) =>
            ∑ β ∈ compFinset (d + 1) b,
              (((𝒝             a : ℚ) / ∏ r, (𝒝             (α r) : ℚ)) *
                ((𝒝             b : ℚ) / ∏ r, (𝒝             (β r) : ℚ))) *
                ∏ r, centralMoment (α r + 2 * β r)

private lemma multinomial_card_aux (d m : ℕ) (α : Fin d → ℕ) (hαm : ∑ i : Fin d, α i = m) :
    ((𝒪.filter           fun f : Fin m → Fin d =>
      (fun i => (𝒪.filter           fun t => f t = i).card) = α).card *
      ∏ i : Fin d, 𝒝             (α i)) = 𝒝             m := by
  induction d generalizing m with
  | zero =>
    simp only [𝓢                   , 𝓩               ] at hαm
    cases hαm
    have hcard1 : (𝒪.filter           fun f : Fin 0 → Fin 0 =>
        (fun i => (𝒪.filter           fun t => f t = i).card) = α).card = 1 := by
      have : (𝒪.filter           fun f : Fin 0 → Fin 0 =>
          (fun i => (𝒪.filter           fun t => f t = i).card) = α) = 𝒪           := by
        ext f; simp only [𝓢                   , 𝖕                  , 𝕬                ,
          Subsingleton.elim _ α, 𝖚                 , 𝕧                 , 𝔉                   ]
      rw [this]; simp only [𝕧                 , 𝕜                    ]
    rw [hcard1]; simp only [𝓢                   , 𝔜                , mul_one, 𝓃                 ]
  | succ d ih =>
    let α0 : Fin d → ℕ := fun i => α i.castSucc
    let k : ℕ := α (Fin.last d)
    let m0 : ℕ := ∑ i : Fin d, α0 i
    have hmk : m0 + k = m := by rw [Fin.sum_univ_castSucc] at hαm; exact hαm
    have hchoose := 𝔡                                      (by omega : k ≤ m)
    have hsub : m - k = m0 := by omega
    rw [hsub] at hchoose
    let G0 := 𝒪.filter           fun g : Fin m0 → Fin d =>
      (fun i => (𝒪.filter           fun t => g t = i).card) = α0
    let F1 := 𝒪.filter           fun f : Fin m → Fin (d + 1) =>
      (fun i => (𝒪.filter           fun t => f t = i).card) = α
    have hbij : F1.card = ((𝒪           : Finset (Fin m)).powersetCard k).card * G0.card := by
      rw [← Finset.card_product]
      have hcomp : ∀ T ∈ (𝒪           : Finset (Fin m)).powersetCard k, 𝔇            {t : Fin m // t ∉ T} = m0 := by
        intro T hT
        have hc : T.card = k := (𝔐.1                       hT).2
        rw [Fintype.card_subtype_compl, 𝖝               , 𝔌               , hc]; omega
      let eT : ∀ T : Finset (Fin m), T ∈ (𝒪           : Finset (Fin m)).powersetCard k →
          ({t : Fin m // t ∉ T} ≃ Fin m0) :=
        fun T hT => Fintype.equivFinOfCardEq (hcomp T hT)
      symm
      refine 𝕶              
        (fun (p : Finset (Fin m) × (Fin m0 → Fin d)) hp =>
          fun t => if ht : t ∈ p.1 then Fin.last d
            else (p.2 (eT p.1 (𝔕.1                  hp).1 ⟨t, ht⟩)).castSucc)
        ?_ ?_ ?_
      · intro p hp
        rcases 𝔕.1                  hp with ⟨hT, hg⟩
        have hTc : p.1.card = k := (𝔐.1                       hT).2
        have hgα := (𝒨.1                 hg).2
        refine 𝒨.2                 ⟨𝒦               _, funext fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · have heqT : (𝒪.filter           fun t : Fin m =>
              (if ht : t ∈ p.1 then Fin.last d
                else (p.2 (eT p.1 hT ⟨t, ht⟩)).castSucc) = Fin.last d) = p.1 := by
            ext t
            by_cases ht : t ∈ p.1
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not, 𝓾                 , 𝔑                             , ht]
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not, 𝓾                 , 𝔑                             , ht]
          rw [heqT, hTc]
        · change _ = α0 i0; rw [← congrFun hgα i0]
          refine 𝕶              
            (fun (t : Fin m) ht =>
              eT p.1 hT ⟨t, fun hmem => by
                have h := (𝒨.1                 ht).2
                simp only [dif_pos hmem] at h
                exact Fin.castSucc_ne_last i0 h.symm⟩)
            ?_ (fun t1 _ t2 _ he => congrArg Subtype.val ((eT p.1 hT).injective he)) ?_
          · intro t ht
            have h := (𝒨.1                 ht).2
            have hnot : t ∉ p.1 := fun hmem => by
              simp only [dif_pos hmem] at h
              exact Fin.castSucc_ne_last i0 h.symm
            simp only [dif_neg hnot, Fin.castSucc_inj] at h
            exact 𝒨.2                 ⟨𝒦               _, h⟩
          · intro u hu
            let tv := (eT p.1 hT).symm u
            refine ⟨tv.1, 𝒨.2                 ⟨𝒦               _, ?_⟩,
              (eT p.1 hT).apply_symm_apply u⟩
            simp only [dif_neg tv.2, Fin.castSucc_inj, Subtype.coe_eta, tv,
              Equiv.apply_symm_apply]
            exact (𝒨.1                 hu).2
      · intro p1 hp1 p2 _ heq
        rcases p1 with ⟨T1, g1⟩
        rcases p2 with ⟨T2, g2⟩
        have hT1 := (𝔕.1                  hp1).1
        have hTeq : T1 = T2 := by
          ext t
          have ht := congrFun heq t
          by_cases h1 : t ∈ T1 <;> by_cases h2 : t ∈ T2
          · simp only [h1, h2]
          · simp only [dif_pos h1, dif_neg h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht.symm)
          · simp only [dif_neg h1, dif_pos h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht)
          · simp only [h1, h2]
        cases hTeq
        refine Prod.ext rfl (funext fun u => ?_)
        let tv := (eT T1 hT1).symm u
        have ht := congrFun heq tv.1
        simp only [dif_neg tv.2, Fin.castSucc_inj] at ht
        have hev : eT T1 hT1 tv = u := (eT T1 hT1).apply_symm_apply u
        rwa [hev] at ht
      · intro f hf
        have hfα := (𝒨.1                 hf).2
        let T : Finset (Fin m) := 𝒪.filter           fun t => f t = Fin.last d
        have hT : T ∈ (𝒪           : Finset (Fin m)).powersetCard k :=
          𝔐.2                       ⟨𝓾                  _, congrFun hfα (Fin.last d)⟩
        let g : Fin m0 → Fin d := fun u =>
          let tv := (eT T hT).symm u
          (f tv.1).castPred (by
            simpa only [𝒨                , 𝒦              , true_and, T] using tv.2)
        have hg : g ∈ G0 := by
          refine 𝒨.2                 ⟨𝒦               _, funext fun i0 => ?_⟩
          have hfi0 : (𝒪.filter           fun t : Fin m => f t = i0.castSucc).card =
              α0 i0 := congrFun hfα i0.castSucc
          rw [← hfi0]
          refine 𝕶               (fun u _ => ((eT T hT).symm u).1) ?_
            (fun u1 _ u2 _ h => (eT T hT).symm.injective (Subtype.ext h)) ?_
          · intro u hu
            have hgu : g u = i0 := (𝒨.1                 hu).2
            refine 𝒨.2                 ⟨𝒦               _, ?_⟩
            rw [← hgu]; exact Fin.castSucc_castPred (f ((eT T hT).symm u).1)
              (fun h => ((eT T hT).symm u).2 (𝒨.2                 ⟨𝒦               _, h⟩))
          · intro t ht
            have hft : f t = i0.castSucc := (𝒨.1                 ht).2
            have hnot : t ∉ T := by simp only [𝒨                , 𝒦              , hft,
              Fin.castSucc_ne_last, and_false, not_false_eq_true, T]
            refine ⟨eT T hT ⟨t, hnot⟩, 𝒨.2                 ⟨𝒦               _, ?_⟩,
              by simp only [Equiv.symm_apply_apply]⟩
            apply Fin.castSucc_injective d
            simp only [g, Equiv.symm_apply_apply, Fin.castSucc_castPred, hft]
        refine ⟨(T, g), 𝔕.2                  ⟨hT, hg⟩, funext fun t => ?_⟩
        by_cases ht : t ∈ T
        · simp only [dif_pos ht]; exact ((𝒨.1                 ht).2).symm
        · simp only [dif_neg ht, g, Equiv.symm_apply_apply, Fin.castSucc_castPred]
    change F1.card * ∏ i : Fin (d + 1), 𝒝             (α i) = 𝒝             m
    rw [hbij, 𝕾                       , Finset.card_fin, Fin.prod_univ_castSucc]
    have hih : G0.card * ∏ i : Fin d, 𝒝             (α0 i) = 𝒝             m0 := ih m0 α0 rfl
    calc 𝒭          m k * G0.card *
          ((∏ i : Fin d, 𝒝             (α0 i)) * 𝒝             k)
        = 𝒭          m k * 𝒝             k *
            (G0.card * ∏ i : Fin d, 𝒝             (α0 i)) := by ring1
      _ = 𝒭          m k * 𝒝             k * 𝒝             m0 := by rw [hih]
      _ = 𝒭          m k * 𝒝             m0 * 𝒝             k := by ring1
      _ = 𝒝             m := by rw [← hchoose]; ring1

private lemma multinomial_sum_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : Fin d → R) :
    (∑ i : Fin d, x i) ^ m =
      ∑ α ∈ compFinset d m,
        algebraMap ℚ R ((𝒝             m : ℚ) / ∏ i, (𝒝             (α i) : ℚ)) *
          ∏ i, x i ^ α i := by
  rw [Ć              ]
  let deg (f : Fin m → Fin d) (i : Fin d) : ℕ := (𝒪.filter           fun t => f t = i).card
  have hprod : ∀ f : Fin m → Fin d, ∏ t : Fin m, x (f t) = ∏ i : Fin d, x i ^ deg f i := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := 𝒪          )
      (fun _ _ => 𝒦               _)]
    refine 𝔈                 rfl fun i _ => ?_
    have hc : ∀ t ∈ 𝒪.filter           (fun t : Fin m => f t = i), x (f t) = x i :=
      fun t ht => congrArg x (𝒨.1                 ht).2
    rw [𝔈                 rfl hc, ā                ]
  have hdeg_sum : ∀ f : Fin m → Fin d, deg f ∈ compFinset d m := fun f =>
    mem_compFinset.2 <| by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := 𝒪          ) (t := 𝒪          )
        (fun _ _ => 𝒦               _)
      simpa only [𝔞               , 𝔌               , deg] using this.symm
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := compFinset d m) (fun f _ => hdeg_sum f)]
  refine 𝒞                rfl fun α hα => ?_
  have hconst : ∀ f ∈ 𝒪.filter           (fun f : Fin m → Fin d => deg f = α),
      (∏ i : Fin d, x i ^ deg f i) = ∏ i : Fin d, x i ^ α i :=
    fun f hf => by rw [(𝒨.1                 hf).2]
  rw [𝒞                rfl hconst, 𝔆               , nsmul_eq_mul]
  congr 1
  have hq : (((𝒪.filter           fun f : Fin m → Fin d => deg f = α).card : ℕ) : ℚ) =
      (𝒝             m : ℚ) / ∏ i, (𝒝             (α i) : ℚ) := by
    have hne : (∏ i : Fin d, (𝒝             (α i) : ℚ)) ≠ 0 :=
      𝔏.2                       fun i _ => 𝒯.2                (𝒸                     _)
    rw [eq_div_iff hne]
    exact_mod_cast multinomial_card_aux d m α (mem_compFinset.1 hα)
  rw [← hq, map_natCast]

private lemma pair_quad_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : Fin d → R) :
    (∑ p : CoordinatePairD d, x p.1.1 * x p.1.2) =
      algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
  have hsq : (∑ i : Fin d, x i) ^ 2 =
      (∑ i : Fin d, x i ^ 2) + 2 * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
    rw [sq, 𝒹             ]
    simp_rw [𝒢             , ← 𝖔                  ]
    let sDiag : Finset (Fin d × Fin d) := 𝒪.filter           fun p => p.1 = p.2
    let sLt : Finset (Fin d × Fin d) := 𝒪.filter           fun p => p.1 < p.2
    let sGt : Finset (Fin d × Fin d) := 𝒪.filter           fun p => p.2 < p.1
    have hdisj1 : Disjoint sDiag sLt :=
      𝖋.2                      fun _ _ h1 h2 => (ne_of_lt h2) h1
    have hdisj2 : Disjoint (sDiag ∪ sLt) sGt := by
      rw [𝖏                   ]
      intro p hp1 hp2
      have hgt : p.2 < p.1 := (𝒨.1                 hp2).2
      rcases 𝕍.1                hp1 with hd | hl
      · exact (ne_of_lt hgt) (𝒨.1                 hd).2.symm
      · exact lt_asymm (𝒨.1                 hl).2 hgt
    have hcov : (𝒪           : Finset (Fin d × Fin d)) = (sDiag ∪ sLt) ∪ sGt := by
      ext p
      simp only [𝒦              , 𝕍               , 𝒨                , true_and, true_iff,
        sDiag, sLt, sGt]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    change ∑ p ∈ (𝒪           : Finset (Fin d × Fin d)), x p.1 * x p.2 = _
    rw [hcov, 𝕯                hdisj2, 𝕯                hdisj1]
    have hD : ∑ p ∈ sDiag, x p.1 * x p.2 = ∑ i : Fin d, x i ^ 2 := by
      symm
      exact 𝔍              (fun (i : Fin d) _ => (i, i))
        (fun _ _ => 𝒨.2                 ⟨𝒦               _, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.fst h)
        (fun p hp => ⟨p.1, 𝒦               _, Prod.ext rfl (𝒨.1                 hp).2⟩)
        (fun i _ => sq (x i))
    have hL : ∑ p ∈ sLt, x p.1 * x p.2 = ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
      symm
      exact 𝔍              (fun (p : CoordinatePairD d) _ => p.1)
        (fun p _ => 𝒨.2                 ⟨𝒦               _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (𝒨.1                 hp).2⟩, 𝒦               _, rfl⟩)
        (fun _ _ => rfl)
    have hG : ∑ p ∈ sGt, x p.1 * x p.2 = ∑ p ∈ sLt, x p.1 * x p.2 := 𝔍              (fun (p : Fin d × Fin d) _ => (p.2, p.1))
        (fun p hp => 𝒨.2                 ⟨𝒦               _, (𝒨.1                 hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1),
          𝒨.2                 ⟨𝒦               _, (𝒨.1                 hp).2⟩, rfl⟩)
        (fun p _ => mul_comm (x p.1) (x p.2))
    rw [hD, hG, hL, add_assoc, ← 𝒧                     ]; congr 1
    exact 𝒞                rfl fun p _ => by ring1
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    have ht : (2 : R) = algebraMap ℚ R 2 := by rw [map_ofNat]
    rw [ht, ← map_mul]; norm_num1; exact map_one _
  calc ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2
      = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
          rw [h2, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
          rw [hsq, mul_assoc]; congr 1; ring1

/-- Formal Hubbard-Stratonovich representation of the `d`-dimensional f.c.c. excursion EGF:
for every `d` and `n`, `a_d(n) / n! = E_t[u(y, t)^d]_n`. -/
private theorem hubbard_stratonovich_egf (d n : ℕ) :
    (excursions d n : ℚ) / (𝒝             n : ℚ) =
      gaussExpect (bivPow uFactor d) n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hq : (excursions d 0 : ℚ) = 1 := by
      rw [excursions_eq_pair_moment_sum]
      have hpi : ∀ (p : Fin 0 → CoordinatePairD d) (i : Fin d), pairIncidence d 0 p i = 0 :=
        fun _ _ => by simp only [pairIncidence, 𝓢                   , 𝖕                  , 𝕬                ]
      simp only [𝕧                 , centralMoment, hpi, 𝖐           , ↓reduceIte, ħ           , Ġ              , 𝒬           , Finset.prod_const_one, 𝔆               , 𝕜                    , one_smul]
    have hbp : ∀ d0 : ℕ, bivPow uFactor d0 0 0 = 1 := by
      intro d0; induction d0 with
      | zero => simp only [bivPow, and_self, ↓reduceIte]
      | succ d0 ih =>
        rw [bivPow, bivMul]; simp only [zero_add, 𝓽               , uFactor, zero_tsub, pow_zero,
          centralMoment, mul_zero, add_zero, 𝖐           , ↓reduceIte, ħ           , Ġ              , 𝒬           , mul_one, 𝓃                 , ne_eq, one_ne_zero,
          not_false_eq_true, div_self, 𝓱                   , ih]
    rw [hq]; simp only [𝓃                 , 𝒬           , ne_eq, one_ne_zero, not_false_eq_true,
      div_self, gaussExpect, zero_add, 𝓽               , zero_tsub, 𝓱                   ,
      gaussMoment, mul_zero, hbp d, mul_one]
  let B : ℕ := 4 * n + 1
  let wt (i : Fin d) : ℕ := B ^ i.val
  let sP (i : Fin d) : Polynomial ℚ := 𝒠            ^ (2 * wt i) + 1
  have hwt_sum : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 4 * n) →
      ∑ i : Fin d, γ i * wt i = ∑ i : Fin d, 2 * n * wt i → ∀ i, γ i = 2 * n := by
    intro γ hγ hsum
    have hgen : ∀ (r : ℕ) (α β : Fin r → ℕ),
        (∀ i, α i < B) → (∀ i, β i < B) →
        ∑ i : Fin r, α i * B ^ i.val = ∑ i : Fin r, β i * B ^ i.val → α = β := by
      intro r
      induction r with
      | zero => intro α β _ _ _; ext i; exact Fin.elim0 i
      | succ r ih =>
        intro α β hα hβ hs
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hs
        simp_rw [← mul_assoc, mul_comm _ B, mul_assoc, ← 𝒢             ] at hs
        have h0 : α 0 = β 0 := by
          have ha := hα 0; have hb := hβ 0
          have hm := congrArg (· % B) hs
          rw [𝖉                        , 𝖉                        , Ę                ha, Ę                hb] at hm
          exact hm
        have hrest : ∑ x : Fin r, α x.succ * B ^ x.val =
            ∑ x : Fin r, β x.succ * B ^ x.val := 𝖇                         (by omega : 0 < B) (by omega)
        have htl := ih (fun x => α x.succ) (fun x => β x.succ)
          (fun x => hα x.succ) (fun x => hβ x.succ) hrest
        exact funext fun i => Fin.cases h0 (fun x => congrFun htl x) i
    exact fun i => congrFun (hgen d γ (fun _ => 2 * n)
      (fun j => by have := hγ j; omega) (fun _ => by omega) hsum) i
  have h1d_poly : ∀ (w m : ℕ),
      (𝒠            ^ (2 * w) + (1 : Polynomial ℚ)) ^ m =
        ∑ r ∈ 𝒣            (m + 1), 𝒜            (𝒭          m r : ℚ) * 𝒠            ^ (2 * r * w) := by
    intro w m
    rw [add_pow]
    refine 𝒞                rfl fun r _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (𝒠            ^ _) _, map_natCast]
    congr 2; ring1
  let W : ℕ := ∑ i : Fin d, 2 * n * wt i
  have hprod_coeff : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 2 * n) →
      (∏ i : Fin d, (sP i ^ γ i * 𝒠            ^ ((2 * n - γ i) * wt i))).coeff W =
        ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγ
    have hfac : ∀ i : Fin d,
        sP i ^ γ i * 𝒠            ^ ((2 * n - γ i) * wt i) =
          ∑ r ∈ 𝒣            (γ i + 1), 𝒜            (𝒭          (γ i) r : ℚ) * 𝒠            ^ ((2 * r + (2 * n - γ i)) * wt i) := by
      intro i
      rw [h1d_poly (wt i) (γ i), 𝒹             ]
      refine 𝒞                rfl fun r _ => ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring1
    have hfac' : ∀ i : Fin d,
        sP i ^ γ i * 𝒠            ^ ((2 * n - γ i) * wt i) =
          ∑ r : 𝒣            (γ i + 1), 𝒜            (𝒭          (γ i) r.1 : ℚ) * 𝒠            ^ ((2 * r.1 + (2 * n - γ i)) * wt i) :=
      fun i => (hfac i).trans (Finset.sum_attach _ _).symm
    simp_rw [hfac']; rw [Fintype.prod_sum, 𝔅                         ]
    have hterm : ∀ r : ∀ i : Fin d, 𝒣            (γ i + 1),
        (∏ i : Fin d, 𝒜            (𝒭          (γ i) (r i).1 : ℚ) * 𝒠            ^ ((2 * (r i).1 + (2 * n - γ i)) * wt i)).coeff W =
        if ∀ i : Fin d, 2 * (r i).1 = γ i then
          ∏ i : Fin d, (𝒭          (γ i) (r i).1 : ℚ)
        else 0 := by
      intro r
      rw [𝔪                      , ← map_prod, 𝕄                         , 𝓇                     , Polynomial.coeff_X_pow]
      by_cases hall : ∀ i : Fin d, 2 * (r i).1 = γ i
      · have hse : W = ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i := 𝒞                rfl fun i _ => by
            have := hall i; have := hγ i; congr 1; omega
        rw [if_pos hall, if_pos hse, mul_one]
      · rw [if_neg hall]
        have hne : W ≠ ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i := by
          intro heq; apply hall
          have h2eq := hwt_sum (fun i => 2 * (r i).1 + (2 * n - γ i)) (fun i => by
            have := 𝓌.1               (𝒩.1                (r i).2)
            have := hγ i; omega) heq.symm
          intro i; have := h2eq i; have := hγ i; omega
        rw [if_neg hne, mul_zero]
    by_cases heven : ∀ i : Fin d, γ i % 2 = 0
    · let r0 : ∀ i : Fin d, 𝒣            (γ i + 1) := fun i =>
        ⟨γ i / 2, 𝒩.2                (by omega)⟩
      rw [𝒲                           r0 (𝒦               _)]
      · rw [hterm r0, if_pos (fun i => show 2 * (γ i / 2) = γ i by have := heven i; omega)]
        exact 𝔈                 rfl fun i _ => by simp only [centralMoment, heven i, ↓reduceIte, r0]
      · intro r _ hr
        rw [hterm r, if_neg]
        intro hall; apply hr; ext i
        change (r i).1 = γ i / 2; have := hall i; omega
    · push Not at heven
      rcases heven with ⟨i0, hi0⟩
      rw [𝓗                 , Finset.prod_eq_zero (𝒦               i0)]
      · simp only [centralMoment, hi0, ↓reduceIte]
      · intro r _; rw [hterm r, if_neg]; intro hall; have := hall i0; omega
  have hwtW : ∀ i : Fin d, wt i ≤ W := fun i =>
    le_trans (𝖒                      _ (by omega : 0 < 2 * n))
      (𝔵                    (f := fun j : Fin d => 2 * n * wt j)
        (fun _ _ => 𝓼           _) (𝒦               i))
  let xP (i : Fin d) : Polynomial ℚ := sP i * 𝒠            ^ (W - wt i)
  have hx_mom : ∀ γ : Fin d → ℕ, ∑ i, γ i = 2 * n →
      (∏ i : Fin d, xP i ^ γ i).coeff (2 * n * W) = ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγs
    have hγ : ∀ i, γ i ≤ 2 * n := fun i => by
      rw [← hγs]; exact 𝔵                    (fun _ _ => 𝓼           _) (𝒦               i)
    have hEW : ∑ i, γ i * wt i ≤ W := 𝔮                 fun i _ => 𝔂                    _ (hγ i)
    have hL : (∏ i : Fin d, sP i ^ γ i * 𝒠            ^ ((2 * n - γ i) * wt i)) =
        (∏ i : Fin d, sP i ^ γ i) * 𝒠            ^ (W - ∑ i : Fin d, γ i * wt i) := by
      rw [𝔪                      , 𝕄                         ]
      congr 2
      have hss : ∑ i : Fin d, (2 * n - γ i) * wt i + ∑ i : Fin d, γ i * wt i = W := by
        rw [← 𝒧                     ]
        exact 𝒞                rfl fun i _ => by rw [← add_mul, 𝕇                  (hγ i)]
      omega
    have hm2 : (∏ i : Fin d, sP i ^ γ i).coeff (∑ i, γ i * wt i) =
        ∏ i : Fin d, centralMoment (γ i) := by
      have hc := hprod_coeff γ hγ
      rw [hL, 𝕮                          , if_pos (ī          _ _), ĕ                hEW] at hc
      exact hc
    have hrew : ∏ i : Fin d, xP i ^ γ i =
        (∏ i : Fin d, sP i ^ γ i) * 𝒠            ^ (2 * n * W - ∑ i, γ i * wt i) := by
      simp_rw [xP, mul_pow]
      rw [𝔪                      ]
      congr 1
      simp_rw [← pow_mul]
      rw [𝕄                         ]
      congr 1
      have hadd : ∑ i : Fin d, (W - wt i) * γ i + ∑ i : Fin d, γ i * wt i = 2 * n * W := by
        rw [← 𝒧                     ]
        calc ∑ i : Fin d, ((W - wt i) * γ i + γ i * wt i)
            = ∑ i : Fin d, γ i * W := 𝒞                rfl fun i _ => by
                rw [mul_comm (W - wt i), ← mul_add, 𝕇                  (hwtW i)]
          _ = (∑ i : Fin d, γ i) * W := (𝒹              _ _ _).symm
          _ = 2 * n * W := by rw [hγs]
      omega
    have hEW2 : ∑ i, γ i * wt i ≤ 2 * n * W :=
      le_trans hEW (𝖒                      W (by omega : 0 < 2 * n))
    rw [hrew, 𝕮                          , if_pos (ī          _ _), ĕ                hEW2, hm2]
  have hL_eq : ((∑ p : CoordinatePairD d, xP p.1.1 * xP p.1.2) ^ n).coeff (2 * n * W) =
      (excursions d n : ℚ) := by
    rw [Ć              , 𝔅                         , excursions_eq_pair_moment_sum]
    refine 𝒞                rfl fun p _ => ?_
    have hprod_p : (∏ t : Fin n, xP (p t).1.1 * xP (p t).1.2) =
        ∏ i : Fin d, xP i ^ pairIncidence d n p i := by
      have hstep : ∀ t : Fin n, xP (p t).1.1 * xP (p t).1.2 =
          ∏ i : Fin d, (if i = (p t).1.1 ∨ i = (p t).1.2 then xP i else 1) := by
        intro t
        have hne : (p t).1.1 ≠ (p t).1.2 := ne_of_lt (p t).2
        have hpair : (𝒪.filter           fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [𝒨                , 𝒦              ,
              true_and, 𝕉                , 𝔉                   ]
        rw [← 𝖙                 , hpair, Finset.prod_pair hne]
      simp_rw [hstep]; rw [Finset.prod_comm]
      refine 𝔈                 rfl fun i _ => ?_
      rw [← 𝖙                 , ā                ]; rfl
    have hinc_sum : ∑ i : Fin d, pairIncidence d n p i = 2 * n := by
      simp only [pairIncidence]
      have hswap : (∑ i : Fin d,
          (𝒪.filter           fun t : Fin n => i = (p t).1.1 ∨ i = (p t).1.2).card) =
          ∑ t : Fin n,
            (𝒪.filter           fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card := by
        simp_rw [Finset.card_filter]; exact 𝒼              
      rw [hswap]
      have h2 : ∀ t : Fin n,
          (𝒪.filter           fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card = 2 := by
        intro t
        have hpair : (𝒪.filter           fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [𝒨                , 𝒦              ,
              true_and, 𝕉                , 𝔉                   ]
        rw [hpair, Finset.card_pair (ne_of_lt (p t).2)]
      simp only [h2, 𝔆               , 𝔞               , 𝔌               , smul_eq_mul, mul_comm]
    rw [hprod_p, hx_mom _ hinc_sum]
  have hR_eq : ((algebraMap ℚ (Polynomial ℚ) (1 / 2 : ℚ) *
      ((∑ i : Fin d, xP i) ^ 2 - ∑ i : Fin d, xP i ^ 2)) ^ n).coeff (2 * n * W) =
      (𝒝             n : ℚ) * gaussExpect (bivPow uFactor d) n := by
    rw [mul_pow, ← map_pow, 𝕸                       , 𝓇                     ,
      sub_eq_add_neg, add_pow, 𝔅                         , gaussExpect]
    simp_rw [𝒢             ]
    refine 𝒞                rfl fun k hk => ?_
    have hkn : k ≤ n := 𝓌.1               (𝒩.1                hk)
    have hterm_c : (((∑ i : Fin d, xP i) ^ 2) ^ k *
        (-(∑ i : Fin d, xP i ^ 2)) ^ (n - k) * (𝒭          n k : Polynomial ℚ)) = 𝒜            ((-1 : ℚ) ^ (n - k) * (𝒭          n k : ℚ)) *
          ((∑ i : Fin d, xP i) ^ (2 * k) * (∑ i : Fin d, xP i ^ 2) ^ (n - k)) := by
      rw [← pow_mul, neg_pow, map_mul, map_natCast,
        show 𝒜            ((-1 : ℚ) ^ (n - k)) =
          (-1 : Polynomial ℚ) ^ (n - k) by simp only [map_pow, map_neg, map_one]]
      ring1
    rw [hterm_c, 𝓇                     , multinomial_sum_ring d (2 * k) xP,
      multinomial_sum_ring d (n - k) (fun i => xP i ^ 2), 𝒹             ]
    simp_rw [𝒢             , 𝔅                         , 𝕸                       ,
      mul_mul_mul_comm (𝒜            _) _ (𝒜            _) _, ← map_mul, 𝓇                     , ← 𝔪                      , ← pow_mul, ← pow_add]
    have hsum_ab :
        (∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((𝒝             (2 * k) : ℚ) / ∏ i, (𝒝             (α i) : ℚ)) *
            ((𝒝             (n - k) : ℚ) / ∏ i, (𝒝             (β i) : ℚ))) *
            (∏ i : Fin d, xP i ^ (α i + 2 * β i)).coeff (2 * n * W)) =
        ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((𝒝             (2 * k) : ℚ) / ∏ i, (𝒝             (α i) : ℚ)) *
            ((𝒝             (n - k) : ℚ) / ∏ i, (𝒝             (β i) : ℚ))) *
            ∏ i : Fin d, centralMoment (α i + 2 * β i) := 𝒞                rfl fun α hα => 𝒞                rfl fun β hβ => by
        rw [hx_mom]
        rw [𝒧                     , ← 𝒢             ,
          mem_compFinset.1 hα, mem_compFinset.1 hβ]; omega
    rw [hsum_ab, bivPow_uFactor d (2 * k) (n - k)]
    set S : ℚ := ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
      (((𝒝             (2 * k) : ℚ) / ∏ i, (𝒝             (α i) : ℚ)) *
        ((𝒝             (n - k) : ℚ) / ∏ i, (𝒝             (β i) : ℚ))) *
        ∏ i : Fin d, centralMoment (α i + 2 * β i)
    have hch : (𝒭          n k : ℚ) * (𝒝             k : ℚ) * (𝒝             (n - k) : ℚ) =
        (𝒝             n : ℚ) := by
      exact_mod_cast 𝔡                                      hkn
    have hgm := gaussMoment_formula k
    have hfk : (𝒝             k : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have hfnk : (𝒝             (n - k) : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have hf2k : (𝒝             (2 * k) : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2nk : (2 : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2n : (1 / 2 : ℚ) ^ n = ((2 : ℚ) ^ k * (2 : ℚ) ^ (n - k))⁻¹ := by
      rw [one_div, inv_pow, ← pow_add, 𝕌                 hkn]
    have h1 : (1 / 2 : ℚ) ^ n * (((-1 : ℚ) ^ (n - k) * (𝒭          n k : ℚ)) * S) =
        (𝒝             n : ℚ) * (gaussMoment k *
          ((-1 : ℚ) ^ (n - k) /
            ((2 : ℚ) ^ (n - k) * (𝒝             (2 * k) : ℚ) *
              (𝒝             (n - k) : ℚ)) * S)) := by
      have hgm0 : gaussMoment k ≠ 0 := fun h =>
        hf2k (by rw [h, zero_mul, zero_mul] at hgm; exact hgm.symm)
      rw [h2n, ← hch, ← hgm]; simp only [div_eq_mul_inv, mul_inv]
      have e1 := inv_mul_cancel₀ h2k; have e2 := inv_mul_cancel₀ hfk
      have e3 := inv_mul_cancel₀ hfnk; have e4 := inv_mul_cancel₀ hgm0
      calc (((2 : ℚ) ^ k)⁻¹ * ((2 : ℚ) ^ (n - k))⁻¹) *
            ((-1 : ℚ) ^ (n - k) * (𝒭          n k : ℚ) * S)
          = (𝒭          n k : ℚ) * (𝒝             k : ℚ) * (𝒝             (n - k) : ℚ) *
            (gaussMoment k * ((-1 : ℚ) ^ (n - k) *
              (((𝒝             (n - k) : ℚ))⁻¹ *
                (((gaussMoment k)⁻¹ * (((𝒝             k : ℚ))⁻¹ * ((2 : ℚ) ^ k)⁻¹)) *
                  ((2 : ℚ) ^ (n - k))⁻¹)) * S)) +
            (((2 : ℚ) ^ (n - k))⁻¹ * (-1 : ℚ) ^ (n - k) * (𝒭          n k : ℚ) * S) *
              (((2 : ℚ) ^ k)⁻¹ * (1 - (((𝒝             k : ℚ))⁻¹ * (𝒝             k : ℚ)) *
                (((𝒝             (n - k) : ℚ))⁻¹ * (𝒝             (n - k) : ℚ)) *
                ((gaussMoment k)⁻¹ * gaussMoment k))) := by ring1
        _ = _ := by rw [e2, e3, e4]; ring1
    exact h1
  have hfn : (𝒝             n : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
  rw [div_eq_iff hfn, mul_comm, ← hL_eq, ← hR_eq, pair_quad_ring d xP]

/-- Closed `y`-differential system and backward-heat annihilation of `(u, v, w)` in `ℚ[[y, t]]`. -/
private theorem factor_differential_closure :
    bivDerivY uFactor = vFactor ∧
    (∀ a b, bivDerivY vFactor a b = wFactor a b + 4 * uFactor a b) ∧
    (∀ a b, bivMulT (bivDerivY wFactor) a b = bivMulY wFactor a b + vFactor a b) ∧
    (∀ a b, bivHeat uFactor a b = 0) ∧
    (∀ a b, bivHeat vFactor a b = 0) ∧
    (∀ a b, bivHeat wFactor a b = 0) := by
  have hheat_u : ∀ a b, bivHeat uFactor a b = 0 := by
    intro a b
    simp only [bivHeat, bivDerivT, bivDerivY, uFactor]
    have hfa : (𝒝             (a + 2) : ℚ) =
        ((a + 2 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (𝒝             a : ℚ) := by
      rw [𝓄                 , 𝓄                 ]; push_cast; ring1
    have hfb : (𝒝             (b + 1) : ℚ) = ((b + 1 : ℕ) : ℚ) * (𝒝             b : ℚ) := by
      rw [𝓄                 ]; push_cast; ring1
    have hidx : a + 2 * (b + 1) = a + 2 + 2 * b := by omega
    have hfa0 : (𝒝             a : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have hfb0 : (𝒝             b : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
    have ha2 : ((a + 2 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
    have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
    rw [hidx, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]
    simp only [div_eq_mul_inv, mul_inv]
    have ea1 := inv_mul_cancel₀ ha1; have ea2 := inv_mul_cancel₀ ha2
    have eb1 := inv_mul_cancel₀ hb1; norm_num1
    trans ((((b + 1 : ℕ) : ℚ)⁻¹ * ((b + 1 : ℕ) : ℚ) -
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) * (((a + 2 : ℕ) : ℚ)⁻¹ * ((a + 2 : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ b * (-1) * centralMoment (a + 2 + 2 * b) *
          ((2 : ℚ) ^ b)⁻¹ * ((𝒝             b : ℚ))⁻¹ * ((𝒝             a : ℚ))⁻¹ * (1 / 2)))
    · ring1
    · rw [ea1, ea2, eb1]; ring1
  have hheat_dy : ∀ f : BivSeries, (∀ a b, bivHeat f a b = 0) →
      ∀ a b, bivHeat (bivDerivY f) a b = 0 := by
    intro f hf a b
    have h := hf (a + 1) b
    simp only [bivHeat, bivDerivT, bivDerivY] at h ⊢
    calc ((b + 1 : ℕ) : ℚ) * (((a + 1 : ℕ) : ℚ) * f (a + 1) (b + 1)) +
          1 / 2 * (((a + 1 : ℕ) : ℚ) * (((a + 1 + 1 : ℕ) : ℚ) *
            (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b)))
        = ((a + 1 : ℕ) : ℚ) * (((b + 1 : ℕ) : ℚ) * f (a + 1) (b + 1) +
            1 / 2 * (((a + 1 + 1 : ℕ) : ℚ) *
              (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b))) := by ring1
      _ = 0 := by rw [h, mul_zero]
  have hheat_v : ∀ a b, bivHeat vFactor a b = 0 := hheat_dy uFactor hheat_u
  have hheat_w : ∀ a b, bivHeat wFactor a b = 0 := by
    intro a b
    have h1 := hheat_dy vFactor hheat_v a b
    have h2 := hheat_u a b
    simp only [bivHeat, bivDerivT, bivDerivY, wFactor] at h1 h2 ⊢
    have hlin : ∀ p q r s : ℚ, p + q = 0 → r + s = 0 →
        (p - 4 * r) + (q - 4 * s) = 0 := fun p q r s hp hr => by
      calc (p - 4 * r) + (q - 4 * s) = (p + q) - 4 * (r + s) := by ring1
        _ = 0 := by rw [hp, hr]; ring1
    convert hlin _ _ _ _ h1 h2 using 1; ring1
  have hvf : ∀ a b, vFactor a b =
      (-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) /
        ((𝒝             a : ℚ) * (𝒝             b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [vFactor, bivDerivY, uFactor]
    have hfa : (𝒝             (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (𝒝             a : ℚ) := by
      rw [𝓄                 ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
    rw [hfa, mul_div_assoc', div_eq_mul_inv, mul_inv, mul_inv]
    trans ((((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
        ((-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) *
          (((2 : ℚ) ^ b)⁻¹ * (((𝒝             b : ℚ))⁻¹ * ((𝒝             a : ℚ))⁻¹))))
    · ring1
    · rw [inv_mul_cancel₀ ha1, one_mul]; simp only [div_eq_mul_inv, mul_inv]; ring1
  have hwf : ∀ a b, wFactor a b =
      (-1 : ℚ) ^ b * (centralMoment (a + 2 + 2 * b) - 4 * centralMoment (a + 2 * b)) /
        ((𝒝             a : ℚ) * (𝒝             b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [wFactor, bivDerivY]
    rw [hvf (a + 1) b, uFactor]
    have hfa : (𝒝             (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (𝒝             a : ℚ) := by
      rw [𝓄                 ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
    have hfa0 : (𝒝             a : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have hfb0 : (𝒝             b : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have hidx : a + 1 + 1 + 2 * b = a + 2 + 2 * b := by omega
    rw [hidx, hfa]; simp only [div_eq_mul_inv, mul_inv]
    rw [show ((a + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((𝒝             a : ℚ))⁻¹ *
          ((𝒝             b : ℚ))⁻¹ * ((2 : ℚ) ^ b)⁻¹)) =
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
            (((2 : ℚ) ^ b)⁻¹ * (((𝒝             b : ℚ))⁻¹ * ((𝒝             a : ℚ))⁻¹))) by ring1,
      inv_mul_cancel₀ ha1, one_mul]; ring1
  refine ⟨rfl, fun a b => by simp only [wFactor, sub_add_cancel], ?_, hheat_u, hheat_v, hheat_w⟩
  intro a b
  have hcr_gen : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
        4 * ((m + 1 : ℕ) : ℚ) * centralMoment m = 0 :=
    fun m => sub_eq_zero.2 (centralMoment_rec m)
  cases b with
  | zero =>
    cases a with
    | zero => simp only [bivMulT, bivMulY, hvf, pow_zero, centralMoment, zero_add, mul_zero,
      add_zero, Nat.mod_succ, one_ne_zero, ↓reduceIte, 𝓃                 , 𝒬           , mul_one,
      div_one]
    | succ a' =>
      simp only [bivMulT, bivMulY, hwf, hvf, pow_zero, one_mul, mul_zero, add_zero, 𝓃                 , 𝒬           , mul_one]
      have hfa : (𝒝             (a' + 1) : ℚ) =
          ((a' + 1 : ℕ) : ℚ) * (𝒝             a' : ℚ) := by
        rw [𝓄                 ]; push_cast; ring1
      have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
      have hfa0 : (𝒝             a' : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hcr := hcr_gen a'
      have hidx : a' + 1 + 1 = a' + 2 := by omega
      rw [hidx, hfa]; symm
      apply mul_right_cancel₀ (mul_ne_zero ha1 hfa0)
      rw [zero_mul, add_mul, div_mul_cancel₀ _ (mul_ne_zero ha1 hfa0),
        div_mul_eq_mul_div, mul_div_assoc, mul_comm ((a' + 1 : ℕ) : ℚ),
        mul_div_cancel_left₀ _ hfa0]
      push_cast at hcr ⊢
      calc (centralMoment (a' + 2) - 4 * centralMoment a') * ((a' : ℚ) + 1) +
            centralMoment (a' + 2)
          = ((a' : ℚ) + 2) * centralMoment (a' + 2) -
              4 * ((a' : ℚ) + 1) * centralMoment a' := by ring1
        _ = 0 := hcr
  | succ b' =>
    let D : ℚ := (𝒝             a : ℚ) * (𝒝             (b' + 1) : ℚ) * (2 : ℚ) ^ (b' + 1)
    let m : ℕ := a + 1 + 2 * b'
    have hm2 : m + 2 = a + 1 + 2 * (b' + 1) := by omega
    have hL : bivMulT (bivDerivY wFactor) a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      simp only [bivMulT, bivDerivY, D]
      rw [hwf (a + 1) b']
      have hfa : (𝒝             (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (𝒝             a : ℚ) := by
        rw [𝓄                 ]; push_cast; ring1
      have hfb : (𝒝             (b' + 1) : ℚ) = ((b' + 1 : ℕ) : ℚ) * (𝒝             b' : ℚ) := by
        rw [𝓄                 ]; push_cast; ring1
      have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
      have hb1 : ((b' + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
      have hfa0 : (𝒝             a : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have hfb0 : (𝒝             b' : ℚ) ≠ 0 := 𝒯.2                (𝒸                     _)
      have h2b : (2 : ℚ) ^ b' ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hi1 : a + 1 + 2 + 2 * b' = m + 2 := by omega
      have hi2 : a + 1 + 2 * b' = m := rfl
      rw [hi1, hi2, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ), mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hfa0) hfb0) h2b)
          (mul_ne_zero (mul_ne_zero hfa0 (mul_ne_zero hb1 hfb0)) (mul_ne_zero h2b two_ne_zero))]
      ring1
    have hR1 : bivMulY wFactor a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (a : ℚ) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      cases a with
      | zero => simp only [bivMulY, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div]
      | succ a' =>
        simp only [bivMulY, D]
        rw [hwf a' (b' + 1)]
        have hfa : (𝒝             (a' + 1) : ℚ) =
            ((a' + 1 : ℕ) : ℚ) * (𝒝             a' : ℚ) := by
          rw [𝓄                 ]; push_cast; ring1
        have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (𝓭                _)
        have hi1 : a' + 2 + 2 * (b' + 1) = m + 2 := by omega
        have hi2 : a' + 2 * (b' + 1) = m := by omega
        rw [hi1, hi2, hfa]; simp only [div_eq_mul_inv, mul_inv]
        trans ((((a' + 1 : ℕ) : ℚ)⁻¹ * ((a' + 1 : ℕ) : ℚ)) *
            ((-1 : ℚ) ^ (b' + 1) * (centralMoment (m + 2) - 4 * centralMoment m) *
              (((𝒝             a' : ℚ))⁻¹ * ((𝒝             (b' + 1) : ℚ))⁻¹ *
                ((2 : ℚ) ^ (b' + 1))⁻¹)))
        · rw [inv_mul_cancel₀ ha1, one_mul]
        · ring1
    have hR2 : vFactor a (b' + 1) = (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) / D := by
      rw [hvf a (b' + 1), ← hm2]
    rw [hL, hR1, hR2, ← add_div]
    refine congrArg (· / D) ?_
    have hcr := centralMoment_rec m
    have hm_cast : (m : ℚ) = (a : ℚ) + 1 + 2 * (b' : ℚ) := by push_cast [m]; ring1
    have hkey : (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) =
        (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2) := by
      apply eq_of_sub_eq_zero
      calc (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) -
            ((a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2))
          = -(((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
              4 * ((m + 1 : ℕ) : ℚ) * centralMoment m) := by push_cast; rw [hm_cast]; ring1
        _ = 0 := by rw [hcr]; ring1
    calc (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m)
        = (-1 : ℚ) ^ (b' + 1) * ((-2 * ((b' + 1 : ℕ) : ℚ)) *
            (centralMoment (m + 2) - 4 * centralMoment m)) := by ring1
      _ = (-1 : ℚ) ^ (b' + 1) * (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) +
            (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) := by rw [hkey]; ring1

/-- Formal Gaussian integration by parts `E_t[y f] = t E_t[f_y]` and formal Ito rule
`d/dt E_t[f] = E_t[f_t + (1/2) f_{yy}]` on `ℚ[[y, t]]`. -/
private theorem gaussExpect_ibp_and_ito (f : BivSeries) :
    gaussExpect (bivMulY f) 0 = 0 ∧
    (∀ n : ℕ, gaussExpect (bivMulY f) (n + 1) = gaussExpect (bivDerivY f) n) ∧
    (∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * gaussExpect f (n + 1) = gaussExpect (bivHeat f) n) := by
  refine ⟨by simp only [gaussExpect, zero_add, 𝓽               , bivMulY, zero_tsub, 𝓱                   , mul_zero], ?_, ?_⟩
  · intro n
    rw [gaussExpect, 𝓷                     ]
    simp only [bivMulY, mul_zero, add_zero, gaussExpect]
    refine 𝒞                rfl fun k hk => ?_
    have hkn : k ≤ n := 𝓌.1               (𝒩.1                hk)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsub, hmul, gaussMoment]
    change (2 * (k : ℚ) + 1) * gaussMoment k * f (2 * k + 1) (n - k) = _
    rw [bivDerivY]; push_cast; ring1
  · intro n
    have hsplit : gaussExpect (bivHeat f) n =
        (∑ k ∈ 𝒣            (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) +
        (∑ k ∈ 𝒣            (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) := by
      simp only [gaussExpect, bivHeat, bivDerivT, bivDerivY]
      rw [← 𝒧                     ]
      refine 𝒞                rfl fun k hk => ?_
      have hkn : k ≤ n := 𝓌.1               (𝒩.1                hk)
      have hs : n - k + 1 = n + 1 - k := by omega
      have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [gaussMoment, h2k]
      have hf1 : f (2 * k) (n - k + 1) = f (2 * k) (n + 1 - k) := congrArg (f (2 * k)) hs
      rw [hf1]; push_cast; ring1
    rw [hsplit]
    have hshift : (∑ k ∈ 𝒣            (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) =
        ∑ k ∈ 𝒣            (n + 2),
          (k : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [𝓷                     ]
      simp only [𝔸            , zero_mul, add_zero]
      refine 𝒞                rfl fun k _ => ?_
      have hs : n + 1 - (k + 1) = n - k := by omega
      rw [hs]
    have hext : (∑ k ∈ 𝒣            (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) =
        ∑ k ∈ 𝒣            (n + 2),
          (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [𝓔                    ]
      simp only [sub_self, zero_mul, add_zero]
      refine 𝒞                rfl fun k hk => ?_
      have hkn : k ≤ n := 𝓌.1               (𝒩.1                hk)
      have hq : ((n - k + 1 : ℕ) : ℚ) + (k : ℚ) = ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show n - k + 1 + k = n + 1 by omega)
      rw [eq_sub_of_add_eq hq]
    rw [hshift, hext, ← 𝒧                     , gaussExpect, 𝒢             ]
    exact 𝒞                rfl fun _ _ => by ring1

/-!
## Part II. All-dimension Birkhoff-Okubo differential system, matrix recurrence, and Fuchsian bound
-/
/-- Product-rule basis monomial `M_{d; a, b} = u^{d - a - b} v^a w^b` in `Q[[y, t]]`. -/
private noncomputable def boMonomial (d a b : ℕ) : BivSeries :=
  bivMul (bivMul (bivPow uFactor (d - a - b)) (bivPow vFactor a)) (bivPow wFactor b)
/-- Ordered list of Birkhoff-Okubo state pairs `(a, b)` for dimension `d`:
`(0, 0)` followed by all `(2 r, b)` with `b >= 1` and `2 r + b <= d`, ordered by `(b, 2 r)`. -/
private noncomputable def boStates (d : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: ((𝔳          d).flatMap fun b0 =>
    let b := b0 + 1
    (𝔳          ((d - b) / 2 + 1)).map fun r => (2 * r, b))
/-- Rank `m(d) = |B_d|` of the `d`-dimensional Birkhoff-Okubo differential system. -/
private noncomputable def boRank (d : ℕ) : ℕ := (boStates d).length
/-- Lookup of a pair `(a, b)` inside a state list, returning `none` if absent. -/
private noncomputable def boFindAux : List (ℕ × ℕ) → ℕ × ℕ → Option ℕ
  | [], _ => none
  | p :: ps, q =>
    if p.1 = q.1 ∧ p.2 = q.2 then some 0
    else Option.map 𝔓        (boFindAux ps q)
/-- Basis vector in `Fin (boRank d) -> Q` attached to state `(a, b)`, or `0` if absent. -/
private noncomputable def boBasisVec (d a b : ℕ) : Fin (boRank d) → ℚ :=
  match boFindAux (boStates d) (a, b) with
  | some k => fun j => if j.val = k then 1 else 0
  | none => fun _ => 0
/-- Linear pencil `c_0 + t c_1` of Birkhoff-Okubo state coordinates for dimension `d`. -/
private abbrev BoPencil (d : ℕ) := (Fin (boRank d) → ℚ) × (Fin (boRank d) → ℚ)
/-- Zero Birkhoff-Okubo pencil. -/
private noncomputable def boPZero (d : ℕ) : BoPencil d := (fun _ => 0, fun _ => 0)
/-- Sum of two Birkhoff-Okubo pencils. -/
private noncomputable def boPAdd (d : ℕ) (u v : BoPencil d) : BoPencil d :=
  (fun j => u.1 j + v.1 j, fun j => u.2 j + v.2 j)
/-- Rational scalar multiple of a Birkhoff-Okubo pencil. -/
private noncomputable def boPScale (d : ℕ) (s : ℚ) (u : BoPencil d) : BoPencil d :=
  (fun j => s * u.1 j, fun j => s * u.2 j)
/-- Degree-zero pencil attached to a single state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle0 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun j => s * boBasisVec d a b j, fun _ => 0)
/-- Degree-one pencil `t * (s * e_{a, b})` attached to state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle1 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun _ => 0, fun j => s * boBasisVec d a b j)
/-- Closed-form elimination of `E_t[M_{d; a, 0}]` (even `a <= d`) into the `Z_d` basis. -/
private noncomputable def boElimB0 (d a : ℕ) : Fin (boRank d) → ℚ :=
  if a = 0 then boBasisVec d 0 0
  else fun j =>
    -(((d - a : ℕ) : ℚ) * boBasisVec d a 1 j) -
      (((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 2 j) -
      (4 * ((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 1 j)
/-- Closed-form pencil representing `t E_t[M_{d; a, b}]` for even `a` and `a + b <= d`. -/
private noncomputable def boElimTM (d a b : ℕ) : BoPencil d :=
  if b = 0 then (fun _ => 0, boElimB0 d a) else boPSingle0 d a b 1
/-- Pole-free part `E_t[y M_{d; a, b}] - (b / (1 - b)) E_t[M_{d; a + 1, b - 1}]` for `b >= 2`. -/
private noncomputable def boElimYNoPole (d a b : ℕ) : Fin (boRank d) → ℚ :=
  let inv : ℚ := (1 - (b : ℚ))⁻¹
  fun j =>
    inv * (((d - a - b : ℕ) : ℚ) * boBasisVec d (a + 1) b j +
      (a : ℚ) * boBasisVec d (a - 1) (b + 1) j +
      4 * (a : ℚ) * boBasisVec d (a - 1) b j)
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for `b >= 2` and odd `a`. -/
private noncomputable def boElimTYGe2 (d a b : ℕ) : BoPencil d :=
  boPAdd d (boPScale d ((b : ℚ) / (1 - (b : ℚ))) (boElimTM d (a + 1) (b - 1)))
    (fun _ => 0, boElimYNoPole d a b)
/-- Ascending recursion representing `t E_t[y M_{d; 2 r + 1, 1}]` for `2 r + 1 < d`. -/
private noncomputable def boElimTY1 (d : ℕ) : ℕ → BoPencil d
  | 0 =>
    boPScale d (-(((d - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d (boPAdd d (boPSingle0 d 0 1 2)
        (boPScale d ((d - 1 : ℕ) : ℚ) (boElimTM d 2 0)))
        (boPScale d 4 (boElimTM d 0 0)))
  | r + 1 =>
    let c : ℕ := 2 * (r + 1)
    boPScale d (-(((d - c - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d
        (boPAdd d
          (boPAdd d (boPSingle0 d c 1 ((c + 2 : ℕ) : ℚ))
            (boPScale d ((d - c - 1 : ℕ) : ℚ) (boElimTM d (c + 2) 0)))
          (boPScale d (4 * ((c + 1 : ℕ) : ℚ)) (boElimTM d c 0)))
        (boPAdd d
          (boPScale d (c : ℚ) (boElimTYGe2 d (2 * r + 1) 2))
          (boPScale d (4 * (c : ℚ)) (boElimTY1 d r))))
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for odd `a` and `b >= 1`. -/
private noncomputable def boElimTY (d a b : ℕ) : BoPencil d :=
  if b = 1 then boElimTY1 d (a / 2) else boElimTYGe2 d a b
/-- Closed-form Birkhoff-Okubo row pencil `(A_0^{(d)} + t A_1^{(d)})_{(a, b), *}` for `(a, b)`. -/
private noncomputable def boRowPencil (d a b : ℕ) : BoPencil d :=
  if a = 0 ∧ b = 0 then
    boPScale d ((d : ℚ) * ((d - 1 : ℕ) : ℚ) / 2) (boElimTM d 2 0)
  else
    let c : ℕ := d - a - b
    let base : BoPencil d := boPSingle0 d a b 1
    let part1 : BoPencil d :=
      if 2 ≤ b then
        let cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
        let inv : ℚ := (1 - (b : ℚ))⁻¹
        let head : Fin (boRank d) → ℚ :=
          if b = 2 then boElimB0 d (a + 2)
          else fun j => ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j
        boPAdd d
          (boPAdd d (fun j => cb2 * head j, fun _ => 0) (boPSingle0 d a b (cb2 * inv)))
          (boPAdd d
            (if 0 < c then boPScale d (cb2 * inv * (c : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d)
            (if 0 < a then
              boPAdd d (boPScale d (cb2 * inv * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
                (boPScale d (cb2 * inv * 4 * (a : ℚ)) (boElimTY d (a - 1) b))
              else boPZero d))
      else boPZero d
    let part2 : BoPencil d :=
      if 0 < c then
        boPAdd d (boPScale d ((c * b : ℕ) : ℚ) (boElimTY d (a + 1) b))
          (boPScale d ((c * b : ℕ) : ℚ) (boElimTM d (a + 2) (b - 1)))
      else boPZero d
    let part3 : BoPencil d :=
      if 0 < a then
        boPAdd d
          (boPAdd d (boPScale d ((a * b : ℕ) : ℚ) (boElimTY d (a - 1) (b + 1)))
            (boPSingle0 d a b ((a * b : ℕ) : ℚ)))
          (boPAdd d (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTY d (a - 1) b))
            (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTM d a (b - 1))))
      else boPZero d
    let part4 : BoPencil d :=
      boPAdd d
        (boPAdd d
          (if 2 ≤ c then boPSingle1 d (a + 2) b ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2)
            else boPZero d)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            boPAdd d (boPAdd d (boPSingle1 d (a - 2) (b + 2) ca2)
              (boPSingle1 d (a - 2) (b + 1) (8 * ca2)))
              (boPSingle1 d (a - 2) b (16 * ca2))
            else boPZero d))
        (if 0 < c ∧ 0 < a then
          boPAdd d (boPSingle1 d a (b + 1) ((c * a : ℕ) : ℚ))
            (boPSingle1 d a b (4 * ((c * a : ℕ) : ℚ)))
          else boPZero d)
    boPAdd d (boPAdd d (boPAdd d (boPAdd d base part1) part2) part3) part4
/-- State pair `(a, b)` indexed by `i : Fin (boRank d)`. -/
private noncomputable def boStateAt (d : ℕ) (i : Fin (boRank d)) : ℕ × ℕ :=
  ((boStates d).drop i.val).headD (0, 0)
/-- Residue matrix `A_0^{(d)}` at `t = 0` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boA0 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).1 j
/-- Exponential-type matrix `A_1^{(d)}` at `t = infinity` of the `d`-dimensional system. -/
private noncomputable def boA1 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).2 j
/-- Coefficient of `t^n` in the `i`-th Birkhoff-Okubo state series `Z_{d, i}(t)`. -/
private noncomputable def boZCoeff (d : ℕ) (i : Fin (boRank d)) (n : ℕ) : ℚ :=
  let p := boStateAt d i
  if p.1 = 0 ∧ p.2 = 0 then gaussExpect (boMonomial d 0 0) n
  else match n with
    | 0 => 0
    | n' + 1 => gaussExpect (boMonomial d p.1 p.2) n'
/-- Formal power-series state vector `Z_d(t)` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boZ (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk (boZCoeff d i)
/-- Factorial-rescaled state vector `w_d(n) = n! [t^n] Z_d(t)` with `w_{d, 0}(n) = a_d(n)`. -/
private noncomputable def boVec (d n : ℕ) (i : Fin (boRank d)) : ℚ :=
  (𝒝             n : ℚ) * boZCoeff d i n
/-- Formal Laplace-transformed state vector `W_d(X) = sum_n w_d(n) (X / S_d)^n`. -/
private noncomputable def boW (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => boVec d n i / (stepCount d : ℚ) ^ n
private lemma mem_boStates_iff (d a b : ℕ) :
    (a, b) ∈ boStates d ↔ (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) := by
  simp only [boStates, List.mem_cons, Prod.mk.injEq, ď               , ġ             , 𝕘           ]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨b0, hb0, r, hr, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (h | ⟨he, hb1, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b - 1, by omega, a / 2, by omega, by omega, by omega⟩
private lemma boStates_nodup (d : ℕ) : (boStates d).Nodup := by
  rw [boStates, Ě              ]
  refine ⟨?_, List.nodup_flatMap.2 ⟨?_, ?_⟩⟩
  · simp only [ď               , ġ             , 𝕘           , Prod.mk.injEq, not_exists, not_and]
    intro b0 _ r _ _; omega
  · intro b0 _
    exact List.Nodup.map (fun r1 r2 h => by have := congrArg Prod.fst h; omega) Ď               
  · refine Ď.pairwise_of_forall_ne                fun b1 _ b2 _ hne => ?_
    intro p hp1 hp2
    rcases 𝕘.1            hp1 with ⟨_, _, e1⟩
    rcases 𝕘.1            hp2 with ⟨_, _, e2⟩
    have := congrArg Prod.snd (e1.trans e2.symm); omega
private lemma headD_drop_eq_getElem :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length), (L.drop k).headD (0, 0) = L[k]
  | [], _, hk => absurd hk (ğ               _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => headD_drop_eq_getElem xs k (𝔛                      hk)
private lemma boStateAt_zero (d : ℕ) :
    boStateAt d ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 ,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩ = (0, 0) := rfl
private lemma boStateAt_mem (d : ℕ) (i : Fin (boRank d)) : boStateAt d i ∈ boStates d := by
  rw [boStateAt, headD_drop_eq_getElem (boStates d) i.val i.isLt]; exact 𝕏                _
private lemma boStateAt_inj (d : ℕ) : Function.Injective (boStateAt d) := by
  intro i j hij
  simp only [boStateAt, headD_drop_eq_getElem (boStates d) _ i.isLt,
    headD_drop_eq_getElem (boStates d) _ j.isLt] at hij
  exact Fin.ext ((boStates_nodup d).getElem_inj_iff.1 hij)
private lemma boFindAux_spec :
    ∀ (L : List (ℕ × ℕ)), L.Nodup → ∀ (q : ℕ × ℕ),
      (∀ k (hk : k < L.length), L[k] = q → boFindAux L q = some k) ∧
      (q ∉ L → boFindAux L q = none)
  | [], _, _ => ⟨fun _ hk => absurd hk (ğ               _), fun _ => rfl⟩
  | p :: ps, hnd, q => by
    rcases Ě.1               hnd with ⟨hp, hps⟩
    rcases boFindAux_spec ps hps q with ⟨hs, hn⟩
    refine ⟨fun k hk he => ?_, fun hnm => ?_⟩
    · cases k with
      | zero =>
        simp only [𝓉                     ] at he
        simp only [boFindAux, he.symm, and_self, ↓reduceIte]
      | succ k' =>
        simp only [List.getElem_cons_succ] at he
        have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
          hp (by rw [Prod.ext e1 e2, ← he]; exact 𝕏                _)
        simp only [boFindAux, hne, ↓reduceIte, hs k' (𝔛                      hk) he, 𝕕              , 𝓺                  ]
    · have hne' : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
        hnm (by rw [← Prod.ext e1 e2]; exact 𝔫                 )
      simp only [boFindAux, hne', ↓reduceIte, hn (fun hm => hnm (𝔟                    _ hm)), 𝕵              ]
private lemma boBasisVec_eval (d a b : ℕ) (j : Fin (boRank d)) :
    boBasisVec d a b j = if boStateAt d j = (a, b) then 1 else 0 := by
  rcases boFindAux_spec (boStates d) (boStates_nodup d) (a, b) with ⟨hs, hn⟩
  by_cases h : (a, b) ∈ boStates d
  · rcases 𝖗.1                    h with ⟨k, hk, he⟩
    have hst : boStateAt d ⟨k, hk⟩ = (a, b) := by
      rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
    simp only [boBasisVec, hs k hk he]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [if_pos hjk, hj, if_pos hst]
    · rw [if_neg hjk, if_neg (fun heq => hjk (congrArg Fin.val
        (boStateAt_inj d (heq.trans hst.symm))))]
  · simp only [boBasisVec, hn h]
    rw [if_neg (fun heq => h (by rw [← heq]; exact boStateAt_mem d j))]
private noncomputable def bivAdd (f g : BivSeries) : BivSeries := fun a b => f a b + g a b
private noncomputable def bivScale (s : ℚ) (f : BivSeries) : BivSeries := fun a b => s * f a b
private noncomputable def bivZero : BivSeries := fun _ _ => 0
private lemma bivMul_comm (f g : BivSeries) : bivMul f g = bivMul g f := by
  ext a b; simp only [bivMul]
  rw [← 𝔨                        (fun i => ∑ j ∈ 𝒣            (b + 1),
    f i j * g (a - i) (b - j))]
  refine 𝒞                rfl fun i hi => ?_
  have hia : i ≤ a := 𝓌.1               (𝒩.1                hi)
  rw [← 𝔨                        (fun j => f _ j * g _ (b - j))]
  refine 𝒞                rfl fun j hj => ?_
  have hjb : j ≤ b := 𝓌.1               (𝒩.1                hj)
  simp only [𝔙                 , show a - (a - i) = i by omega,
    show b - (b - j) = j by omega, mul_comm]
private lemma sum_range_assoc {R : Type*} [CommSemiring R] (n : ℕ) (F : ℕ → ℕ → ℕ → R) :
    (∑ i ∈ 𝒣            (n + 1), ∑ u ∈ 𝒣            (i + 1), F u (i - u) (n - i)) =
    (∑ u ∈ 𝒣            (n + 1), ∑ v ∈ 𝒣            (n - u + 1), F u v (n - u - v)) := by
  symm
  rw [𝕈                , 𝕈                ]
  refine 𝔍              (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ (fun x _ => ?_)
  · intro x hx; simp only [𝓪               , 𝒩               ] at hx ⊢; omega
  · intro x1 _ x2 _ h
    have e1 : x1.1 + x1.2 = x2.1 + x2.2 := congrArg Sigma.fst h
    have e2 : x1.1 = x2.1 := congrArg Sigma.snd h
    rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    change a1 + b1 = a2 + b2 at e1; change a1 = a2 at e2
    subst e2; exact Sigma.ext rfl (heq_of_eq (show b1 = b2 by omega))
  · intro y hy; rcases y with ⟨y1, y2⟩
    rcases 𝓪.1                hy with ⟨hy1, hy2⟩
    have h1 : y1 < n + 1 := 𝒩.1                hy1
    have h2 : y2 < y1 + 1 := 𝒩.1                hy2
    exact ⟨⟨y2, y1 - y2⟩, 𝓪.2                ⟨𝒩.2                (show y2 < n + 1 by omega),
      𝒩.2                (show y1 - y2 < n - y2 + 1 by omega)⟩,
      Sigma.ext (show y2 + (y1 - y2) = y1 by omega) (heq_of_eq rfl)⟩
  · rcases x with ⟨x1, x2⟩
    change F x1 x2 (n - x1 - x2) = F x1 (x1 + x2 - x1) (n - (x1 + x2))
    rw [show x1 + x2 - x1 = x2 by omega, show n - (x1 + x2) = n - x1 - x2 by omega]
private lemma bivMul_assoc (f g h : BivSeries) :
    bivMul (bivMul f g) h = bivMul f (bivMul g h) := by
  ext a b; simp only [bivMul, 𝒹             , 𝒢             ]
  simp_rw [mul_assoc]
  have hsw : ∀ i : ℕ, (∑ j ∈ 𝒣            (b + 1), ∑ u ∈ 𝒣            (i + 1),
      ∑ k ∈ 𝒣            (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j))) =
      ∑ u ∈ 𝒣            (i + 1), ∑ j ∈ 𝒣            (b + 1),
      ∑ k ∈ 𝒣            (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j)) :=
    fun _ => 𝒼              
  simp_rw [hsw]
  rw [sum_range_assoc a (fun u v w => ∑ j ∈ 𝒣            (b + 1),
    ∑ k ∈ 𝒣            (j + 1), f u k * (g v (j - k) * h w (b - j)))]
  refine 𝒞                rfl fun u _ => ?_
  calc ∑ i ∈ 𝒣            (a - u + 1), ∑ x ∈ 𝒣            (b + 1),
        ∑ x_1 ∈ 𝒣            (x + 1), f u x_1 * (g i (x - x_1) * h (a - u - i) (b - x))
      = ∑ i ∈ 𝒣            (a - u + 1), ∑ p ∈ 𝒣            (b + 1),
          ∑ q ∈ 𝒣            (b - p + 1), f u p * (g i q * h (a - u - i) (b - p - q)) := 𝒞                rfl fun i _ =>
          sum_range_assoc b (fun p q r => f u p * (g i q * h (a - u - i) r))
    _ = _ := 𝒼              
private lemma bivMul_add_left (f g h : BivSeries) :
    bivMul (bivAdd f g) h = bivAdd (bivMul f h) (bivMul g h) := by
  ext a b; simp only [bivMul, bivAdd, add_mul, 𝒧                     ]
private lemma bivMul_add_right (f g h : BivSeries) :
    bivMul f (bivAdd g h) = bivAdd (bivMul f g) (bivMul f h) := by
  rw [bivMul_comm, bivMul_add_left, bivMul_comm g, bivMul_comm h]
private lemma bivMul_scale_left (s : ℚ) (f g : BivSeries) :
    bivMul (bivScale s f) g = bivScale s (bivMul f g) := by
  ext a b; simp only [bivMul, bivScale, mul_assoc, 𝒢             ]
private lemma bivMul_scale_right (s : ℚ) (f g : BivSeries) :
    bivMul f (bivScale s g) = bivScale s (bivMul f g) := by
  rw [bivMul_comm, bivMul_scale_left, bivMul_comm]
private lemma bivMul_zero_left (f : BivSeries) : bivMul bivZero f = bivZero := by
  ext a b; simp only [bivMul, bivZero, zero_mul, 𝒴                    ]
private lemma bivMul_zero_right (f : BivSeries) : bivMul f bivZero = bivZero := by
  rw [bivMul_comm, bivMul_zero_left]
private lemma bivMul_one_right (f g : BivSeries) : bivMul f (bivPow g 0) = f := by
  ext a b; simp only [bivMul, bivPow]
  rw [𝒲                           a (𝒩.2                (𝕖                a))]
  · rw [𝒲                           b (𝒩.2                (𝕖                b))]
    · simp only [tsub_self, and_self, ↓reduceIte, mul_one]
    · intro j hj hjb; have := 𝒩.1                hj; simp only [tsub_self, show b - j ≠ 0 by omega,
      and_false, ↓reduceIte, mul_zero]
  · intro i hi hia; have := 𝒩.1                hi
    exact 𝓗                  fun j _ => by simp only [show a - i ≠ 0 by omega, false_and,
      ↓reduceIte, mul_zero]
private lemma bivMul_one_left (f g : BivSeries) : bivMul (bivPow g 0) f = f := by
  rw [bivMul_comm, bivMul_one_right]
private lemma bivPow_succ_r (f : BivSeries) (k : ℕ) :
    bivMul (bivPow f k) f = bivPow f (k + 1) := rfl

private lemma bivPow_succ_l (f : BivSeries) (k : ℕ) :
    bivMul f (bivPow f k) = bivPow f (k + 1) := bivMul_comm f (bivPow f k)

private lemma bivPow_split (f : BivSeries) {k : ℕ} (hk : 1 ≤ k) :
    bivPow f k = bivMul (bivPow f (k - 1)) f := by
  cases k with | zero => omega | succ _ => rfl
private lemma bivMulY_add (f g : BivSeries) :
    bivMulY (bivAdd f g) = bivAdd (bivMulY f) (bivMulY g) := by
  ext a b; cases a <;> simp only [bivMulY, bivAdd, add_zero]
private lemma bivMulY_scale (s : ℚ) (f : BivSeries) :
    bivMulY (bivScale s f) = bivScale s (bivMulY f) := by
  ext a b; cases a <;> simp only [bivMulY, bivScale, mul_zero]
private lemma bivMulT_add (f g : BivSeries) :
    bivMulT (bivAdd f g) = bivAdd (bivMulT f) (bivMulT g) := by
  ext a b; cases b <;> simp only [bivMulT, bivAdd, add_zero]
private lemma bivMulT_scale (s : ℚ) (f : BivSeries) :
    bivMulT (bivScale s f) = bivScale s (bivMulT f) := by
  ext a b; cases b <;> simp only [bivMulT, bivScale, mul_zero]
private lemma bivMulT_zero : bivMulT bivZero = bivZero := by ext a b; cases b <;> rfl
private lemma bivMul_mulY_right (f g : BivSeries) :
    bivMul f (bivMulY g) = bivMulY (bivMul f g) := by
  ext a b; cases a with
  | zero => simp only [bivMul, zero_add, 𝓽               , bivMulY, zero_tsub, mul_zero, 𝒴                    ]
  | succ a' =>
    simp only [bivMul, bivMulY]
    rw [𝓔                    , show a' + 1 - (a' + 1) = 0 from 𝔤            _, add_comm]
    have hz : ∑ j ∈ 𝒣            (b + 1), f (a' + 1) j *
        (match (0 : ℕ), b - j with | 0, _ => 0 | k + 1, l => g k l) = 0 := by simp only [mul_zero, 𝒴                    ]
    rw [hz, zero_add]
    refine 𝒞                rfl fun i hi => 𝒞                rfl fun j _ => ?_
    have hlt : i ≤ a' := 𝓌.1               (𝒩.1                hi)
    rw [show a' + 1 - i = (a' - i) + 1 by omega]
private lemma bivMul_mulY_left (f g : BivSeries) :
    bivMul (bivMulY f) g = bivMulY (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulY_right, bivMul_comm]
private lemma bivMul_mulT_right (f g : BivSeries) :
    bivMul f (bivMulT g) = bivMulT (bivMul f g) := by
  ext a b; cases b with
  | zero => simp only [bivMul, zero_add, 𝓽               , bivMulT, zero_tsub, mul_zero, 𝒴                    ]
  | succ b' =>
    simp only [bivMul, bivMulT]
    refine 𝒞                rfl fun i _ => ?_
    rw [𝓔                    , 𝔤           ]
    have hz : f i (b' + 1) * (match a - i, (0 : ℕ) with | _, 0 => 0 | k, l + 1 => g k l) = 0 :=
      mul_zero _
    rw [hz, add_zero]
    refine 𝒞                rfl fun j hj => ?_
    have hlt : j ≤ b' := 𝓌.1               (𝒩.1                hj)
    rw [show b' + 1 - j = (b' - j) + 1 by omega]
private lemma bivMul_mulT_left (f g : BivSeries) :
    bivMul (bivMulT f) g = bivMulT (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulT_right, bivMul_comm]
private lemma bivMulT_mulY (f : BivSeries) : bivMulT (bivMulY f) = bivMulY (bivMulT f) := by
  ext a b; cases a <;> cases b <;> rfl
private lemma leibniz_range (n : ℕ) (A B : ℕ → ℚ) :
    ((n + 1 : ℕ) : ℚ) * ∑ i ∈ 𝒣            (n + 2), A i * B (n + 1 - i) =
      ∑ i ∈ 𝒣            (n + 1),
        (((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i) +
          A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) := by
  rw [𝒧                     ]
  have h1 : (∑ i ∈ 𝒣            (n + 1), ((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i)) =
      ∑ i ∈ 𝒣            (n + 2), (i : ℚ) * A i * B (n + 1 - i) := by
    rw [𝓷                      (fun i => (i : ℚ) * A i * B (n + 1 - i))]
    simp only [𝔸            , zero_mul, add_zero, 𝓫           , 𝒬           ]
    exact 𝒞                rfl fun i _ => by rw [show n + 1 - (i + 1) = n - i by omega]
  have h2 : (∑ i ∈ 𝒣            (n + 1), A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) =
      ∑ i ∈ 𝒣            (n + 2), (((n + 1 : ℕ) : ℚ) - (i : ℚ)) * A i * B (n + 1 - i) := by
    symm; rw [𝓔                    , 𝓫           , 𝒬           , sub_self, zero_mul, zero_mul,
      add_zero]
    symm
    refine 𝒞                rfl fun i hi => ?_
    have hle : i ≤ n := 𝓌.1               (𝒩.1                hi)
    rw [show n + 1 - i = n - i + 1 by omega, show ((n - i + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) - (i : ℚ) by rw [show n - i + 1 = n + 1 - i by omega, 𝔥            (by omega)]]; push_cast; ring1
  rw [h1, h2, ← 𝒧                     , 𝒢             ]
  exact 𝒞                rfl fun i _ => by ring1
private lemma bivDerivY_mul (f g : BivSeries) :
    bivDerivY (bivMul f g) = bivAdd (bivMul (bivDerivY f) g) (bivMul f (bivDerivY g)) := by
  ext a b; simp only [bivDerivY, bivMul, bivAdd]
  rw [𝒼              , 𝒢             ]
  have hl : ∀ j, ((a + 1 : ℕ) : ℚ) * ∑ i ∈ 𝒣            (a + 2), f i j * g (a + 1 - i) (b - j) =
      ∑ i ∈ 𝒣            (a + 1), (((i + 1 : ℕ) : ℚ) * f (i + 1) j * g (a - i) (b - j) +
        f i j * (((a - i + 1 : ℕ) : ℚ) * g (a - i + 1) (b - j))) :=
    fun j => leibniz_range a (fun i => f i j) (fun k => g k (b - j))
  simp_rw [hl, 𝒧                     ]
  rw [𝒼              , 𝒼               (s := 𝒣            (b + 1))]
private lemma bivDerivT_mul (f g : BivSeries) :
    bivDerivT (bivMul f g) = bivAdd (bivMul (bivDerivT f) g) (bivMul f (bivDerivT g)) := by
  ext a b; simp only [bivDerivT, bivMul, bivAdd, ← 𝒧                     , 𝒢             ]
  refine 𝒞                rfl fun i _ => ?_
  rw [← 𝒢             ]; exact leibniz_range b (f i) (g (a - i))
private lemma bivDerivY_add (f g : BivSeries) :
    bivDerivY (bivAdd f g) = bivAdd (bivDerivY f) (bivDerivY g) := by
  ext a b; simp only [bivDerivY, 𝓫           , 𝒬           , bivAdd, mul_add]
private lemma bivDerivY_pow (f : BivSeries) (k : ℕ) :
    bivDerivY (bivPow f k) = bivScale (k : ℚ) (bivMul (bivPow f (k - 1)) (bivDerivY f)) := by
  induction k with
  | zero => ext a b; simp only [bivDerivY, 𝓫           , 𝒬           , bivPow, 𝓜                  ,
    one_ne_zero, and_false, false_and, ↓reduceIte, mul_zero, bivScale, CharP.cast_eq_zero,
    zero_tsub, zero_mul]
  | succ k ih =>
    simp only [bivPow, bivDerivY_mul, ih, 𝔙                 ]
    cases k with
    | zero =>
      rw [bivMul_scale_left, bivMul_one_left]
      ext a b; simp only [bivAdd, bivScale, CharP.cast_eq_zero, zero_mul, zero_add, 𝒬           ,
        one_mul]
    | succ k' =>
      rw [bivMul_scale_left, bivMul_assoc (bivPow f (k' + 1 - 1)) (bivDerivY f) f,
        bivMul_comm (bivDerivY f) f, ← bivMul_assoc _ f (bivDerivY f), bivPow_succ_r]
      ext a b; simp only [bivAdd, bivScale]; push_cast; ring1
private lemma bivHeat_prod (f g : BivSeries) :
    bivHeat (bivMul f g) = bivAdd (bivAdd (bivMul (bivHeat f) g) (bivMul f (bivHeat g)))
      (bivMul (bivDerivY f) (bivDerivY g)) := by
  have hd2 : bivDerivY (bivDerivY (bivMul f g)) =
      bivAdd (bivAdd (bivMul (bivDerivY (bivDerivY f)) g) (bivMul f (bivDerivY (bivDerivY g))))
        (bivScale 2 (bivMul (bivDerivY f) (bivDerivY g))) := by
    rw [bivDerivY_mul, bivDerivY_add, bivDerivY_mul, bivDerivY_mul]
    ext a b; simp only [bivAdd, bivScale]; ring1
  ext a b
  have h1 := congrFun (congrFun (bivDerivT_mul f g) a) b
  have h2 := congrFun (congrFun hd2 a) b
  simp only [bivHeat] at *; rw [h1, h2]
  simp only [bivAdd, bivScale, bivMul, bivHeat, 𝒢             , ← 𝒧                     ]
  exact 𝒞                rfl fun i _ => 𝒞                rfl fun j _ => by ring1

private lemma bivHeat_pow_zero {f : BivSeries} (hf : bivHeat f = bivZero) (k : ℕ) :
    bivHeat (bivPow f k) = bivScale ((k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2)
      (bivMul (bivPow f (k - 2)) (bivMul (bivDerivY f) (bivDerivY f))) := by
  induction k with
  | zero => ext a b; simp only [bivHeat, bivDerivT, 𝓫           , 𝒬           , bivPow, 𝓜                  , one_ne_zero, and_false, ↓reduceIte, mul_zero, one_div, bivDerivY, and_self,
    false_and, add_zero, bivScale, CharP.cast_eq_zero, zero_tsub, zero_div, zero_mul]
  | succ k ih =>
    cases k with
    | zero =>
      rw [show bivPow f 1 = f from bivMul_one_left f f, hf]; ext a b; simp only [bivZero, bivScale,
        zero_add, 𝒬           , tsub_self, CharP.cast_eq_zero, mul_zero, zero_div, ė               , 𝖖                    , zero_mul]
    | succ k' =>
      change bivHeat (bivMul (bivPow f (k' + 1)) f) = _
      rw [bivHeat_prod, hf, bivMul_zero_right, ih, bivDerivY_pow, bivMul_scale_left,
        bivMul_scale_left, 𝔙                 , bivMul_assoc (bivPow f k') (bivDerivY f)]
      cases k' with
      | zero => ext a b; simp only [bivAdd, bivScale, zero_add, 𝒬           , CharP.cast_eq_zero,
        mul_zero, zero_div, ė               , 𝖖                    , zero_mul, bivZero, add_zero,
        one_mul, 𝓧            , 𝓦             , 𝔒                  , mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, div_self, tsub_self]
      | succ k'' =>
        rw [show k'' + 1 + 1 - 2 = k'' from rfl, show k'' + 1 + 1 + 1 - 2 = k'' + 1 from rfl,
          bivMul_assoc (bivPow f k''), bivMul_comm _ f, ← bivMul_assoc (bivPow f k''),
          bivPow_succ_r]
        ext a b; simp only [bivAdd, bivScale, bivZero]; push_cast; ring1

private lemma gaussExpect_add (f g : BivSeries) (n : ℕ) :
    gaussExpect (bivAdd f g) n = gaussExpect f n + gaussExpect g n := by
  simp only [gaussExpect, bivAdd, mul_add, 𝒧                     ]
private lemma gaussExpect_scale (s : ℚ) (f : BivSeries) (n : ℕ) :
    gaussExpect (bivScale s f) n = s * gaussExpect f n := by
  simp only [gaussExpect, bivScale, 𝒢             ]
  exact 𝒞                rfl fun _ _ => by ring1
private lemma gaussExpect_zero (n : ℕ) : gaussExpect bivZero n = 0 := by
  simp only [gaussExpect, bivZero, mul_zero, 𝒴                    ]
private lemma gaussExpect_mulT_succ (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulT f) (n + 1) = gaussExpect f n := by
  rw [gaussExpect, 𝓔                    , 𝔤           ]
  have hz : gaussMoment (n + 1) * bivMulT f (2 * (n + 1)) 0 = 0 := mul_zero _
  rw [hz, add_zero, gaussExpect]
  refine 𝒞                rfl fun k hk => ?_
  have hle : k ≤ n := 𝓌.1               (𝒩.1                hk)
  rw [show n + 1 - k = (n - k) + 1 by omega]; rfl
private lemma gaussExpect_mulT_zero (f : BivSeries) : gaussExpect (bivMulT f) 0 = 0 := by
  simp only [gaussExpect, zero_add, 𝓽               , bivMulT, zero_tsub, mul_zero, 𝒴                    ]
private lemma gaussExpect_mulY_sq (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulY (bivMulY f)) (n + 1) =
      gaussExpect f n + gaussExpect (bivMulY (bivMulT (bivDerivY f))) (n + 1) := by
  rw [(gaussExpect_ibp_and_ito (bivMulY f)).2.1]
  have hdy : bivDerivY (bivMulY f) = bivAdd f (bivMulY (bivDerivY f)) := by
    ext a b; cases a <;> (simp only [bivDerivY, zero_add, 𝒬           , bivMulY, one_mul, bivAdd,
      add_zero, 𝓫           ]; try ring1)
  rw [hdy, gaussExpect_add]; congr 1
  rw [← bivMulT_mulY, gaussExpect_mulT_succ]
private lemma boMonomial_derivY_mulT (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivDerivY (boMonomial d a b)) =
      bivAdd (bivAdd
        (if 0 < d - a - b then
          bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)
        (if 0 < a then bivAdd
          (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
          (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero))
        (if 0 < b then bivAdd
          (bivScale (b : ℚ) (bivMulY (boMonomial d a b)))
          (bivScale (b : ℚ) (boMonomial d (a + 1) (b - 1))) else bivZero) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, _, _, _⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  unfold boMonomial
  rw [bivDerivY_mul, bivDerivY_mul, bivMul_add_left, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_
  · rw [bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left, bivMulT_scale]
    by_cases hc : 0 < c
    · rw [if_pos hc]; congr 2
      rw [bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_l,
        show d - (a + 1) - b = c - 1 by omega]
    · rw [if_neg hc, show d - a - b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
    by_cases ha : 0 < a
    · rw [if_pos ha, bivMul_add_right, bivMul_add_right, bivMul_add_left,
        bivMulT_add, bivMul_scale_right, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
      have e1 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - (b + 1)))
            (bivPow vFactor (a - 1))) (bivPow wFactor (b + 1)) := by
        rw [show d - (a - 1) - (b + 1) = c by omega,
          bivMul_assoc (bivPow uFactor c), bivMul_assoc (bivPow vFactor (a - 1)),
          bivPow_succ_l, ← bivMul_assoc (bivPow uFactor c)]
      have e2 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - b))
            (bivPow vFactor (a - 1))) (bivPow wFactor b) := by
        rw [show d - (a - 1) - b = c + 1 by omega, ← bivMul_assoc (bivPow uFactor c),
          bivMul_assoc (bivPow uFactor c), bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc (bivPow uFactor c) uFactor, bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd, bivMulT]; ring1
    · rw [if_neg ha, show a = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivMul_scale_right, bivMulT_scale]
    by_cases hb : 0 < b
    · rw [if_pos hb, ← bivMul_mulT_right, ← bivMul_mulT_right, hdw, bivMul_add_right,
        bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) wFactor) =
          bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a)) (bivPow wFactor b) := by
        rw [← bivPow_split wFactor hb]
      have e2 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) vFactor) =
          bivMul (bivMul (bivPow uFactor (d - (a + 1) - (b - 1))) (bivPow vFactor (a + 1)))
            (bivPow wFactor (b - 1)) := by
        rw [show d - (a + 1) - (b - 1) = c by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc, bivMul_assoc (bivPow uFactor c) (bivPow vFactor a) vFactor,
          bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd]; ring1
    · rw [if_neg hb, show b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
private lemma gaussExpect_ibp_monomial (d a b : ℕ) (hab : a + b ≤ d) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (boMonomial d a b)) n =
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) +
      (if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0) +
      (if 0 < b then (b : ℚ) * gaussExpect (boMonomial d (a + 1) (b - 1)) n else 0) := by
  have hlhs : gaussExpect (bivMulY (boMonomial d a b)) n =
      gaussExpect (bivMulT (bivDerivY (boMonomial d a b))) n := by
    cases n with
    | zero => rw [(gaussExpect_ibp_and_ito _).1, gaussExpect_mulT_zero]
    | succ n' => rw [(gaussExpect_ibp_and_ito _).2.1, gaussExpect_mulT_succ]
  have h := congrArg (fun f => gaussExpect f n) (boMonomial_derivY_mulT d a b hab)
  rw [← hlhs, gaussExpect_add, gaussExpect_add] at h
  have h1 : gaussExpect (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero) n =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_scale, gaussExpect_zero]
  have h2 : gaussExpect (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero) n =
      if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_add, gaussExpect_scale, gaussExpect_zero]
  rw [h1, h2] at h
  by_cases hb : 0 < b
  · simp only [if_pos hb, gaussExpect_add, gaussExpect_scale] at h ⊢; linarith
  · rw [if_neg hb, gaussExpect_zero, add_zero] at h
    rw [if_neg hb, add_zero,
      show (1 - (b : ℚ)) = 1 from by rw [show b = 0 by omega]; simp only [CharP.cast_eq_zero,
      sub_zero],
      one_mul, h]
private lemma gaussExpect_mulY2_monomial (d a b : ℕ) (hab : a + b ≤ d) (hb1 : 1 ≤ b) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n + 1) =
      gaussExpect (boMonomial d a b) n +
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0) +
      (if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0) +
      (b : ℚ) * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n + 1) := by
  have hsq := gaussExpect_mulY_sq (boMonomial d a b) n
  have hd := congrArg (fun f => gaussExpect (bivMulY f) (n + 1)) (boMonomial_derivY_mulT d a b hab)
  have h0 : gaussExpect (bivMulY bivZero) (n + 1) = 0 := by
    refine 𝓗                  fun k _ => ?_
    cases h : 2 * k <;> simp only [bivMulY, mul_zero, bivZero]
  rw [bivMulY_add, bivMulY_add, gaussExpect_add, gaussExpect_add, if_pos (by omega : 0 < b),
    bivMulY_add, gaussExpect_add, bivMulY_scale, bivMulY_scale, gaussExpect_scale,
    gaussExpect_scale] at hd
  have h1 : gaussExpect (bivMulY (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)) (n + 1) =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_scale, ← bivMulT_mulY, gaussExpect_scale, h0]
  have h2 : gaussExpect (bivMulY (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero)) (n + 1) =
      if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_add, bivMulY_scale, ← bivMulT_mulY, gaussExpect_add,
      gaussExpect_scale, h0]
  rw [h1, h2] at hd; linarith
private noncomputable def boEvalVec (d n : ℕ) (v : Fin (boRank d) → ℚ) : ℚ :=
  ∑ j : Fin (boRank d), v j * boZCoeff d j n
private noncomputable def boEvalPencil (d n : ℕ) (u : BoPencil d) : ℚ :=
  boEvalVec d n u.1 + match n with | 0 => 0 | n' + 1 => boEvalVec d n' u.2
private lemma boEvalPencil_zero (d n : ℕ) : boEvalPencil d n (boPZero d) = 0 := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPZero, zero_mul, 𝒴                    ,
    add_zero]
private lemma boEvalPencil_add (d n : ℕ) (u v : BoPencil d) :
    boEvalPencil d n (boPAdd d u v) = boEvalPencil d n u + boEvalPencil d n v := by
  cases n <;> (simp only [boEvalPencil, boEvalVec, boPAdd, add_mul, 𝒧                     ]; ring1)
private lemma boEvalPencil_scale (d n : ℕ) (s : ℚ) (u : BoPencil d) :
    boEvalPencil d n (boPScale d s u) = s * boEvalPencil d n u := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPScale, mul_assoc, ← 𝒢             , add_zero,
    mul_add]
private lemma boEvalVec_bv_zero (d n : ℕ) :
    boEvalVec d n (boBasisVec d 0 0) = gaussExpect (boMonomial d 0 0) n := by
  let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 , smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩
  simp only [boEvalVec, boBasisVec_eval]
  rw [𝒲                           i0 (𝒦               _)]
  · simp only [boStateAt_zero, ↓reduceIte, boZCoeff, and_self, one_mul, i0]
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      zero_mul]
private lemma boEvalVec_bv_pos {d a b : ℕ} (ha : a % 2 = 0) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : boEvalVec d n (boBasisVec d a b) = gaussExpect (bivMulT (boMonomial d a b)) n := by
  rcases 𝖗.1                    ((mem_boStates_iff d a b).2 (Or.inr ⟨ha, hb, hab⟩)) with
    ⟨k, hk, he⟩
  let ik : Fin (boRank d) := ⟨k, hk⟩
  have hst : boStateAt d ik = (a, b) := by rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
  simp only [boEvalVec, boBasisVec_eval]
  rw [𝒲                           ik (𝒦               _)]
  · rw [if_pos hst, one_mul]; unfold boZCoeff; rw [hst, if_neg (by omega)]
    cases n with
    | zero => exact (gaussExpect_mulT_zero _).symm
    | succ n' => exact (gaussExpect_mulT_succ _ n').symm
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans hst.symm))), zero_mul]
private lemma boEvalPencil_s0_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d n (boPSingle0 d a b s) = s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  have hs : ∀ k, boEvalVec d k (boPSingle0 d a b s).1 =
      s * boEvalVec d k (boBasisVec d a b) := fun k => by
    simp only [boPSingle0, boEvalVec, mul_assoc, ← 𝒢             ]
  cases n with
  | zero => rw [boEvalPencil, add_zero, hs, h]
  | succ n' => rw [boEvalPencil, hs, h]; simp only [boEvalVec, boPSingle0, zero_mul, 𝒴                    , add_zero]
private lemma boEvalPencil_s1_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d (n + 1) (boPSingle1 d a b s) =
      s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  simp only [boEvalPencil, boPSingle1, boEvalVec, zero_mul, 𝒴                    , zero_add,
    mul_assoc, ← 𝒢             ]
  exact congrArg (s * ·) h
private lemma boElimB0_sound {d a : ℕ} (ha : a % 2 = 0) (had : a ≤ d) (n : ℕ) :
    gaussExpect (boMonomial d a 0) n = boEvalVec d n (boElimB0 d a) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [boElimB0, ↓reduceIte, boEvalVec_bv_zero]
  · have hkey := gaussExpect_ibp_monomial d (a - 1) 1 (by omega) n
    simp only [𝒬           , sub_self, zero_mul, show d - (a - 1) - 1 = d - a by omega,
      show a - 1 + 1 = a by omega, show 0 < a - 1 by omega, Nat.one_pos, 𝔤           , ↓reduceIte, one_mul, show a - 1 - 1 = a - 2 by omega] at hkey
    have ht1 : (if 0 < d - a then ((d - a : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d a 1)) n else 0) =
        ((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1) := by
      by_cases hc : 0 < d - a
      · rw [if_pos hc, boEvalVec_bv_pos ha (by omega) (by omega)]
      · rw [if_neg hc, show d - a = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
    rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 2) (by omega) (by omega) (by omega),
      ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 1) (by omega) (by omega) (by omega)] at hkey
    have hrhs : boEvalVec d n (boElimB0 d a) =
        -(((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1)) -
        ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 2) -
        4 * ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 1) := by
      simp only [boElimB0, if_neg ha0, boEvalVec, sub_mul, 𝓀                     , neg_mul, 𝖊                     , mul_assoc, ← 𝒢             ]
    rw [hrhs]; linarith
private lemma boElimTM_sound {d a b : ℕ} (ha : a % 2 = 0) (hab : a + b ≤ d) (n : ℕ) :
    gaussExpect (bivMulT (boMonomial d a b)) n = boEvalPencil d n (boElimTM d a b) := by
  unfold boElimTM; by_cases hb : b = 0
  · subst hb; rw [if_pos rfl]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, boEvalPencil, boEvalVec, zero_mul, 𝒴                    , add_zero]
    | succ n' =>
      simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, 𝒴                    ,
        zero_add]
      exact boElimB0_sound ha (by omega) n'
  · rw [if_neg hb, boEvalPencil_s0_pos 1 ha (by omega) hab, one_mul]
private lemma boElimYNoPole_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulY (boMonomial d a b)) n -
      ((b : ℚ) / (1 - (b : ℚ))) * gaussExpect (boMonomial d (a + 1) (b - 1)) n =
      boEvalVec d n (boElimYNoPole d a b) := by
  have hne : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  have hkey := gaussExpect_ibp_monomial d a b hab n
  rw [if_pos (by omega : 0 < a), if_pos (by omega : 0 < b)] at hkey
  have ht1 : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
      gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) =
      ((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) := by
    by_cases hc : 0 < d - a - b
    · rw [if_pos hc, boEvalVec_bv_pos (by omega) (by omega) (by omega)]
    · rw [if_neg hc, show d - a - b = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
  rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega),
    ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b) (by omega) (by omega) (by omega)] at hkey
  have hrhs : boEvalVec d n (boElimYNoPole d a b) = (1 - (b : ℚ))⁻¹ *
      (((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) +
        (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) (b + 1)) +
        4 * (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) b)) := by
    simp only [boElimYNoPole, boEvalVec, add_mul, mul_assoc, 𝒧                     ,
      ← 𝒢             ]
  have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  apply mul_left_cancel₀ hbm1
  rw [hrhs, ← mul_assoc, mul_inv_cancel₀ hbm1, one_mul, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hbm1]
  linarith
private lemma boElimTYGe2_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n =
      boEvalPencil d n (boElimTYGe2 d a b) := by
  rw [boElimTYGe2, boEvalPencil_add, boEvalPencil_scale, ← boElimTM_sound (by omega) (by omega) n]
  cases n with
  | zero => simp only [gaussExpect_mulT_zero, mul_zero, boEvalPencil, boEvalVec, zero_mul, 𝒴                    , add_zero]
  | succ n' =>
    simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, 𝒴                    ,
      zero_add]
    have h := boElimYNoPole_sound (d := d) ha hb hab n'
    change _ = _ + boEvalVec d n' (boElimYNoPole d a b); linarith
private lemma boElimTY1_sound (d r : ℕ) (hr : 2 * r + 1 < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d (2 * r + 1) 1))) n =
      boEvalPencil d n (boElimTY1 d r) := by
  induction r with
  | zero =>
    have hne : ((d - 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (by omega)
    rw [boElimTY1, boEvalPencil_scale, boEvalPencil_add, boEvalPencil_add,
      boEvalPencil_scale, boEvalPencil_scale,
      boEvalPencil_s0_pos 2 (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n]
    cases n with
    | zero => simp only [mul_zero, zero_add, gaussExpect_mulT_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d 0 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d 1 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_neg (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      simp only [𝒬           , sub_self, zero_mul, 𝓸           , 𝕅           , one_mul,
        add_zero, 𝔸            , sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]; linarith
  | succ r' ih =>
    set c := 2 * (r' + 1)
    have hne : ((d - c - 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (by omega)
    rw [boElimTY1]
    simp only [boEvalPencil_scale, boEvalPencil_add]
    rw [boEvalPencil_s0_pos _ (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n,
      ← boElimTYGe2_sound (by omega) (by omega) (by omega) n, ← ih (by omega)]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, 𝓫           , 𝓂           , 𝓦             , 𝒬           , mul_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d c 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d (c + 1) 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_pos (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      rw [show d - (c + 1) - 0 = d - c - 1 by omega, show c + 1 - 1 = c from rfl,
        show c + 1 + 1 = c + 2 from rfl] at h2
      rw [show c - 1 = 2 * r' + 1 by omega] at h1
      simp only [𝒬           , sub_self, zero_mul, 𝕅           , 𝔤           , one_mul,
        add_zero, 𝔸            , sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) * _ + _ + _) + _)
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) *
        gaussExpect (boMonomial d c 1) n' +
        ((d - c - 1 : ℕ) : ℚ) * gaussExpect (boMonomial d (c + 2) 0) n' +
        4 * ((c + 1 : ℕ) : ℚ) * gaussExpect (boMonomial d c 0) n') +
        ((c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 2)) n' +
        4 * (c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 1)) n'))
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]
      push_cast at h2 ⊢; linarith

private lemma boElimTY_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (h1d : b = 1 → a < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n = boEvalPencil d n (boElimTY d a b) := by
  unfold boElimTY; split_ifs with h1
  · subst h1
    have h := boElimTY1_sound d (a / 2) (by have := h1d rfl; omega) n
    rwa [show 2 * (a / 2) + 1 = a by omega] at h
  · exact boElimTYGe2_sound ha (by omega) hab n
private lemma bivHeat_monomial_mulT2 (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivMulT (bivHeat (boMonomial d a b))) =
      bivAdd (bivAdd (bivAdd
        (if 2 ≤ b then bivScale ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2)
          (bivAdd (bivAdd (bivMulY (bivMulY (boMonomial d a b)))
            (bivScale 2 (bivMulY (boMonomial d (a + 1) (b - 1)))))
            (boMonomial d (a + 2) (b - 2))) else bivZero)
        (if 0 < d - a - b ∧ 0 < b then bivScale (((d - a - b) * b : ℕ) : ℚ)
          (bivAdd (bivMulT (bivMulY (boMonomial d (a + 1) b)))
            (bivMulT (boMonomial d (a + 2) (b - 1)))) else bivZero))
        (if 0 < a ∧ 0 < b then bivAdd
          (bivScale ((a * b : ℕ) : ℚ) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1))))
            (bivMulT (boMonomial d a b))))
          (bivScale (4 * ((a * b : ℕ) : ℚ)) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) b)))
            (bivMulT (boMonomial d a (b - 1))))) else bivZero))
        (bivMulT (bivMulT (bivAdd (bivAdd
          (if 2 ≤ d - a - b then
            bivScale (((d - a - b : ℕ) : ℚ) * ((d - a - b - 1 : ℕ) : ℚ) / 2)
              (boMonomial d (a + 2) b) else bivZero)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            bivAdd (bivAdd (bivScale ca2 (boMonomial d (a - 2) (b + 2)))
              (bivScale (8 * ca2) (boMonomial d (a - 2) (b + 1))))
              (bivScale (16 * ca2) (boMonomial d (a - 2) b)) else bivZero))
          (if 0 < d - a - b ∧ 0 < a then bivAdd
            (bivScale (((d - a - b) * a : ℕ) : ℚ) (boMonomial d a (b + 1)))
            (bivScale (4 * (((d - a - b) * a : ℕ) : ℚ)) (boMonomial d a b))
            else bivZero)))) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, hhu, hhv, hhw⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  let U := bivPow uFactor c; let V := bivPow vFactor a; let W := bivPow wFactor b
  have hU0 : bivHeat uFactor = bivZero := funext₂ hhu
  have hV0 : bivHeat vFactor = bivZero := funext₂ hhv
  have hW0 : bivHeat wFactor = bivZero := funext₂ hhw
  have hm : ∀ (c' a' b' : ℕ), c' = d - a' - b' →
      bivMul (bivMul (bivPow uFactor c') (bivPow vFactor a')) (bivPow wFactor b') =
      boMonomial d a' b' := fun _ _ _ h => by rw [h]; rfl
  have h6 : bivHeat (boMonomial d a b) = bivAdd (bivAdd (bivAdd
      (bivMul (bivMul U V) (bivHeat W))
      (bivMul (bivMul (bivDerivY U) V) (bivDerivY W)))
      (bivMul (bivMul U (bivDerivY V)) (bivDerivY W)))
      (bivAdd (bivAdd (bivMul (bivMul (bivHeat U) V) W) (bivMul (bivMul U (bivHeat V)) W))
        (bivMul (bivMul (bivDerivY U) (bivDerivY V)) W)) := by
    change bivHeat (bivMul (bivMul U V) W) = _
    rw [bivHeat_prod, bivHeat_prod, bivDerivY_mul, bivMul_add_left, bivMul_add_left,
      bivMul_add_left]
    ext x y; simp only [bivAdd]; ring1
  rw [h6, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_)
    (congrArg (fun f => bivMulT (bivMulT f)) (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_))
  · rw [bivHeat_pow_zero hW0, bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hb2 : 2 ≤ b
    · rw [if_pos hb2]; congr 1
      have hww : bivMulT (bivMulT (bivMul (bivDerivY wFactor) (bivDerivY wFactor))) =
          bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) := by
        rw [← bivMul_mulT_left, hdw, ← bivMul_mulT_right, hdw]
      have hww2 : bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) =
          bivAdd (bivAdd (bivMulY (bivMulY (bivMul wFactor wFactor)))
            (bivScale 2 (bivMulY (bivMul wFactor vFactor)))) (bivMul vFactor vFactor) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_mulY_left,
          bivMul_mulY_left, bivMul_mulY_right, bivMul_mulY_right, bivMul_comm vFactor wFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      rw [← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right,
        hww, hww2]
      simp only [bivMul_add_right, bivMul_scale_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor wFactor)) =
          boMonomial d a b := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivPow_succ_r, show b - 1 + 1 = b by omega]; rfl
      have e2 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor vFactor)) =
          boMonomial d (a + 1) (b - 1) := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc (bivMul U V), bivMul_assoc U V vFactor, bivPow_succ_r]
        exact hm c (a + 1) (b - 1) (by omega)
      have e4 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul vFactor vFactor)) =
          boMonomial d (a + 2) (b - 2) := by
        rw [bivMul_comm (bivPow wFactor (b - 2)), ← bivMul_assoc (bivMul U V),
          bivMul_assoc U V, ← bivMul_assoc V vFactor vFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm c (a + 2) (b - 2) (by omega)
      rw [e1, e2, e4]
    · rw [if_neg hb2, show ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp only [CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, 𝒬           , tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left,
      bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hcb : 0 < c ∧ 0 < b
    · rw [if_pos hcb]
      have hUV : bivMul (bivMul (bivPow uFactor (c - 1)) vFactor) V =
          bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)) := by
        rw [bivMul_assoc, bivPow_succ_l]
      rw [bivMulT_scale, bivMulT_scale, show ∀ s1 s2 f, bivScale s1 (bivScale s2 f) =
        bivScale (s1 * s2) f from fun _ _ _ => by ext x y; simp only [bivScale, mul_assoc],
        ← 𝓂           ]; congr 1
      rw [hUV, ← bivMul_mulT_right (bivMul _ _), ← bivMul_mulT_right (bivPow wFactor (b - 1)),
        hdw, bivMul_add_right, bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right,
        bivMulT_add]
      have e1 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a + 1) b := by
        rw [← bivPow_split wFactor hcb.2]; exact hm (c - 1) (a + 1) b (by omega)
      have e2 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d (a + 2) (b - 1) := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_r]
        exact hm (c - 1) (a + 2) (b - 1) (by omega)
      rw [e1, e2, bivMulT_mulY]
    · rw [if_neg hcb]
      by_cases hc0 : c = 0
      · have h0 : (c : ℚ) = 0 := by simp only [hc0, CharP.cast_eq_zero]
        rw [h0]; ext x y
        simp only [bivScale, zero_mul, bivZero]
      · have h0 : (b : ℚ) = 0 := by simp only [show b = 0 by omega, CharP.cast_eq_zero]
        have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
          bivZero]
        have hmz : bivMulT bivZero = bivZero := by ext _ y; cases y <;> rfl
        rw [h0, htz, hmz, hmz]; ext; simp only [bivScale, bivZero, mul_zero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_right,
      bivMul_scale_left, bivMulT_scale, bivMulT_scale, bivMulT_scale, bivMulT_scale]
    by_cases hab0 : 0 < a ∧ 0 < b
    · rw [if_pos hab0]
      rw [← bivMul_mulT_right (bivMul U _), ← bivMul_mulT_right (bivPow wFactor (b - 1)), hdw,
        bivMul_add_right (bivPow vFactor (a - 1)), bivMul_add_right U, bivMul_add_left,
        bivMul_add_right (bivPow wFactor (b - 1)), bivMul_add_right, bivMul_add_right,
        bivMul_scale_right (4 : ℚ), bivMul_scale_right (4 : ℚ), bivMul_scale_left (4 : ℚ),
        bivMul_scale_left (4 : ℚ), bivMul_mulY_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) (b + 1) := by
        rw [← bivPow_split wFactor hab0.2, bivMul_assoc U, bivMul_assoc, bivPow_succ_l,
          ← bivMul_assoc U]
        exact hm c (a - 1) (b + 1) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a b := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, bivMul_assoc U, bivMul_assoc,
          ← bivMul_assoc wFactor vFactor, bivMul_comm wFactor vFactor, bivMul_assoc vFactor,
          bivMul_comm wFactor, ← bivPow_split wFactor hab0.2,
          ← bivMul_assoc (bivPow vFactor (a - 1)) vFactor,
          ← bivPow_split vFactor hab0.1, ← bivMul_assoc U]
        exact hm c a b rfl
      have e3 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) b := by
        rw [← bivPow_split wFactor hab0.2, bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc U uFactor, bivPow_succ_r]
        exact hm (c + 1) (a - 1) b (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a (b - 1) := by
        rw [bivMul_comm (bivPow vFactor (a - 1)) uFactor, ← bivMul_assoc U uFactor,
          bivPow_succ_r, bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c + 1)), ← bivPow_split vFactor hab0.1]
        exact hm (c + 1) a (b - 1) (by omega)
      rw [e1, e2, e3, e4]; simp only [bivMulT_add, bivMulT_scale, bivMulT_mulY]
      ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hab0]
      by_cases ha0 : a = 0
      · have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
        bivZero]
        rw [show (a : ℚ) = 0 by simp only [ha0, CharP.cast_eq_zero],
          htz]; ext _ y; cases y <;> simp only [bivScale, bivZero, mul_zero]
      · rw [show (b : ℚ) = 0 by
        simp only [show b = 0 by omega,
        CharP.cast_eq_zero]]; ext; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hU0, hdu, bivMul_scale_left, bivMul_scale_left]
    by_cases hc2 : 2 ≤ c
    · rw [if_pos hc2]; congr 1
      rw [bivMul_assoc (bivPow uFactor (c - 2)), bivMul_assoc vFactor vFactor V,
        bivPow_succ_l, bivPow_succ_l]
      exact hm (c - 2) (a + 2) b (by omega)
    · rw [if_neg hc2, show ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show c = 0 ∨ c = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, 𝒬           , tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hV0, hdv, bivMul_scale_right, bivMul_scale_left]
    by_cases ha2 : 2 ≤ a
    · rw [if_pos ha2]
      have hsq : bivMul (bivAdd wFactor (bivScale 4 uFactor))
          (bivAdd wFactor (bivScale 4 uFactor)) =
          bivAdd (bivAdd (bivMul wFactor wFactor)
            (bivScale 8 (bivMul uFactor wFactor)))
            (bivScale 16 (bivMul uFactor uFactor)) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_scale_left,
          bivMul_scale_right, bivMul_scale_left, bivMul_scale_right,
          bivMul_comm wFactor uFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      have hlin : ∀ X Y Z : BivSeries,
          bivMul (bivMul U (bivMul (bivPow vFactor (a - 2))
            (bivAdd (bivAdd X (bivScale 8 Y)) (bivScale 16 Z)))) W =
          bivAdd (bivAdd (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) X)) W)
            (bivScale 8 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Y)) W)))
            (bivScale 16 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Z)) W)) := by
        intros; simp only [bivMul_add_right, bivMul_add_left, bivMul_scale_right,
          bivMul_scale_left]
      rw [hsq, hlin]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul wFactor wFactor))) W =
          boMonomial d (a - 2) (b + 2) := by
        rw [bivMul_assoc U, bivMul_assoc, ← bivMul_assoc U, bivMul_assoc wFactor wFactor W,
          bivPow_succ_l, bivPow_succ_l]
        exact hm c (a - 2) (b + 2) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor wFactor))) W =
          boMonomial d (a - 2) (b + 1) := by
        rw [← bivMul_assoc (bivPow vFactor (a - 2)) uFactor,
          bivMul_comm (bivPow vFactor (a - 2)) uFactor, ← bivMul_assoc U,
          ← bivMul_assoc U uFactor, bivPow_succ_r,
          bivMul_assoc (bivMul (bivPow uFactor (c + 1)) (bivPow vFactor (a - 2))),
          bivPow_succ_l]
        exact hm (c + 1) (a - 2) (b + 1) (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor uFactor))) W =
          boMonomial d (a - 2) b := by
        rw [bivMul_comm (bivPow vFactor (a - 2)), ← bivMul_assoc U,
          ← bivMul_assoc U uFactor uFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm (c + 2) (a - 2) b (by omega)
      rw [e1, e2, e4]; ext x y; simp only [bivAdd, bivScale]; ring1
    · rw [if_neg ha2, show ((a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show a = 0 ∨ a = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, 𝒬           , tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, hdv, bivMul_scale_left, bivMul_scale_right,
      bivMul_scale_left, bivMul_scale_left]
    by_cases hca : 0 < c ∧ 0 < a
    · rw [if_pos hca, bivMul_add_right (bivPow vFactor (a - 1)),
        bivMul_add_right (bivMul (bivPow uFactor (c - 1)) vFactor), bivMul_add_left,
        bivMul_scale_right, bivMul_scale_right, bivMul_scale_left]
      have e1 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) W = boMonomial d a (b + 1) := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          ← bivMul_assoc (bivPow uFactor (c - 1)),
          bivMul_assoc (bivMul (bivPow uFactor (c - 1)) _), bivPow_succ_l]
        exact hm (c - 1) a (b + 1) (by omega)
      have e2 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) W = boMonomial d a b := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          bivMul_comm (bivPow vFactor a) uFactor, ← bivMul_assoc (bivPow uFactor (c - 1)) uFactor,
          ← bivPow_split uFactor hca.1]
        exact hm c a b rfl
      rw [e1, e2]; ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hca]
      by_cases hc0 : c = 0
      · ext x y; simp only [bivScale, hc0, CharP.cast_eq_zero, zero_tsub, zero_mul, bivZero]
      · have ha0 : a = 0 := by omega
        ext x y; simp only [bivScale, ha0, CharP.cast_eq_zero, zero_tsub, zero_mul, mul_zero,
          bivZero]
private lemma boZCoeff_zero_pos {d : ℕ} {j : Fin (boRank d)} (h : boStateAt d j ≠ (0, 0)) :
    boZCoeff d j 0 = 0 := by
  simp only [boZCoeff]
  rw [if_neg (fun ⟨e1, e2⟩ => h (Prod.ext e1 e2))]
private lemma boEvalVec_zero_of_bv0 {d : ℕ} {v : Fin (boRank d) → ℚ}
    (hv : v ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 ,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   ,
      zero_le]⟩ = 0) : boEvalVec d 0 v = 0 := by
  refine 𝓗                  fun j _ => ?_
  by_cases hj : j = ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 ,
    smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩
  · subst hj; rw [hv, zero_mul]
  · rw [boZCoeff_zero_pos (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      mul_zero]
private lemma boZCoeff_recurrence (d : ℕ) (hd : 2 ≤ d) (i : Fin (boRank d)) (n : ℕ) :
    (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boA0 d i, boA1 d i) := by
  set a := (boStateAt d i).1; set b := (boStateAt d i).2
  have hmem : (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) :=
    (mem_boStates_iff d a b).1 (boStateAt_mem d i)
  have hhi : boStateAt d i = (a, b) := Prod.mk.eta.symm
  change (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boRowPencil d a b)
  rcases hmem with ⟨ha0, hb0⟩ | ⟨hev, hb1, hab⟩
  · rw [boRowPencil, if_pos ⟨ha0, hb0⟩, boEvalPencil_scale, ← boElimTM_sound (by omega) hd n]
    cases n with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, gaussExpect_mulT_zero, mul_zero]
    | succ n' =>
      rw [gaussExpect_mulT_succ]; unfold boZCoeff; rw [hhi, if_pos ⟨ha0, hb0⟩,
        (gaussExpect_ibp_and_ito _).2.2]
      rcases factor_differential_closure with ⟨hdu, _, _, hhu, _, _⟩
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [𝓸           , 𝓸           , bivMul_one_right, bivMul_one_right]
      have hm2 : bivMul (bivPow uFactor (d - 2)) (bivMul vFactor vFactor) = boMonomial d 2 0 := by
        unfold boMonomial; rw [𝓸           , bivMul_one_right]; congr 1
        rw [← bivPow_succ_l, ← bivPow_succ_l, bivMul_one_right]
      rw [hm0, bivHeat_pow_zero (funext₂ hhu), hdu, hm2, gaussExpect_scale]
  · have hn0 : ¬(a = 0 ∧ b = 0) := fun ⟨_, h⟩ => by omega
    have hb0 : 0 < b := by omega
    cases n with
    | zero =>
      rw [𝔸            , zero_mul]
      rw [boEvalPencil, add_zero]; symm; refine boEvalVec_zero_of_bv0 ?_
      let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 , smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   ,
        zero_le]⟩
      have hlt0 : ∀ a' b', 1 ≤ b' → boBasisVec d a' b' i0 = 0 := fun a' b' h1 => by
        rw [boBasisVec_eval, boStateAt_zero,
          if_neg (by intro e; have := congrArg Prod.snd e; omega)]
      have hty0 : ∀ a' b', a' % 2 = 1 → 1 ≤ b' → a' + b' ≤ d → (b' = 1 → a' < d) →
          (boElimTY d a' b').1 i0 = 0 := by
        intro a' b' ho h1 hle h1d
        have hs := boElimTY_sound (d := d) ho h1 hle h1d 0
        simp only [gaussExpect_mulT_zero, boEvalPencil, add_zero] at hs
        have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
          unfold boElimTM; split_ifs with hy; · rfl
          · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
        unfold boElimTY; split_ifs with he1
        · generalize a' / 2 = r; clear * - hlt0 htm0
          induction r with
          | zero => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, zero_add, neg_mul,
            Std.le_refl, hlt0, mul_zero, htm0, add_zero, neg_zero]
          | succ r ih => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, 𝓫           , 𝓂           , 𝓦             , 𝒬           , zero_add, boElimTYGe2, 𝔒                  ,
            add_zero, neg_mul, Std.le_refl, hlt0, mul_zero, htm0, ih, neg_zero]
        · simp only [boElimTYGe2, boPAdd, boPScale, add_zero, htm0, mul_zero]
      have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
        unfold boElimTM; split_ifs with hy; · rfl
        · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
      unfold boRowPencil; rw [if_neg hn0]
      have hhd0 : 2 ≤ b → (if b = 2 then boElimB0 d (a + 2) else fun j =>
          ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j) i0 = 0 := by
        intro hb2; split_ifs with he2
        · dsimp only [boElimB0]; rw [if_neg (by omega), hlt0 _ _ (by omega),
            hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
        · dsimp only [boElimYNoPole]
          rw [hlt0 _ _ (by omega), hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
      repeat first
        | rw [show ∀ u v, (boPAdd d u v).1 i0 = u.1 i0 + v.1 i0 from fun _ _ => rfl]
        | rw [show ∀ s u, (boPScale d s u).1 i0 = s * u.1 i0 from fun _ _ => rfl]
      dsimp only
      have hz : ∀ x y : ℚ, x = 0 → y = 0 → x + y = 0 := fun _ _ hx hy => by rw [hx, hy, add_zero]
      refine hz _ _ (hz _ _ (hz _ _ (hz _ _ (by simp only [boPSingle0, one_mul,
        hlt0 a b hb1]) ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2]; dsimp only [boPAdd]; rw [hhd0 hb2, mul_zero]
          have q1 : (if 0 < d - a - b then boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d).1 i0 = 0 := by
            by_cases hc : 0 < d - a - b
            · rw [if_pos hc]; simp only [boPScale,
              hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero]
            · rw [if_neg hc]; rfl
          have q2 : (if 0 < a then boPAdd d (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
              (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 * (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ))
              (boElimTY d (a - 1) b)) else boPZero d).1 i0 = 0 := by
            by_cases ha : 0 < a
            · rw [if_pos ha]; simp only [boPAdd, boPScale,
              hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero,
              hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), add_zero]
            · rw [if_neg ha]; rfl
          dsimp only [boPAdd] at q2; rw [q1, q2]; simp only [boPSingle0, hlt0 a b hb1, mul_zero,
            add_zero]
        · rw [if_neg hb2]; rfl
      · by_cases hc : 0 < d - a - b
        · rw [if_pos hc]
          simp only [boPAdd, boPScale, 𝓂           ,
            hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero, htm0, add_zero]
        · rw [if_neg hc]; rfl
      · by_cases ha : 0 < a
        · rw [if_pos ha]; simp only [boPAdd, boPScale, 𝓂           , boPSingle0, add_zero,
          hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero, hlt0 a b hb1,
          hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), htm0]
        · rw [if_neg ha]; rfl
      · have hz1 : ∀ x y z : ℚ, x = 0 → y = 0 → z = 0 → x + y + z = 0 :=
          fun _ _ _ h1 h2 h3 => by rw [h1, h2, h3, add_zero, add_zero]
        refine hz1 _ _ _ ?_ ?_ ?_ <;> (split_ifs <;> simp only [boPSingle1, boPZero, boPAdd,
          add_zero, 𝓂           ])
    | succ n' =>
      have hlhs : ((n' + 1 : ℕ) : ℚ) * boZCoeff d i (n' + 1) =
          boEvalPencil d (n' + 1) (boPSingle0 d a b 1) +
            gaussExpect (bivMulT (bivMulT (bivHeat (boMonomial d a b)))) (n' + 1) := by
        rw [boEvalPencil_s0_pos 1 hev hb1 hab, one_mul, gaussExpect_mulT_succ]
        unfold boZCoeff; rw [hhi, if_neg hn0]
        cases n' with
        | zero =>
          dsimp only; rw [gaussExpect_mulT_succ]
          have hz0 : gaussExpect (bivMulT (bivHeat (boMonomial d a b))) 0 = 0 := by
            simp only [gaussExpect, zero_add, 𝓽               , bivMulT, zero_tsub, mul_zero, 𝒴                    ]
          rw [hz0, add_zero, 𝕅           , 𝒬           , one_mul]
        | succ n'' =>
          dsimp only; rw [gaussExpect_mulT_succ, gaussExpect_mulT_succ]
          have h := (gaussExpect_ibp_and_ito (boMonomial d a b)).2.2 n''
          push_cast at h ⊢; linarith
      rw [hlhs, bivHeat_monomial_mulT2 d a b hab, gaussExpect_add, gaussExpect_add,
        gaussExpect_add]
      unfold boRowPencil; rw [if_neg hn0]
      dsimp only; rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
      simp only [← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2, if_pos hb2, gaussExpect_scale, gaussExpect_add, gaussExpect_add,
            gaussExpect_scale]
          rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
          have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
            have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
            linarith
          have hsq := gaussExpect_mulY2_monomial d a b hab hb1 n'
          have hsc : ∀ q, q = (1 - (b : ℚ))⁻¹ * ((1 - (b : ℚ)) * q) :=
            fun q => by rw [← mul_assoc, inv_mul_cancel₀ hbm1, one_mul]
          have heq1 : gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1) +
              2 * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
              gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
              ((if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) +
                (1 - (b : ℚ))⁻¹ * gaussExpect (bivMulT (boMonomial d a b)) (n' + 1)) +
              ((if 0 < d - a - b then (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0) +
               (if 0 < a then (1 - (b : ℚ))⁻¹ * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                  (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0)) := by
            have hhead : ((b : ℚ) / (1 - (b : ℚ)) + 2) *
                gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
                gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
                if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1)) := by
              have hcoef : (b : ℚ) / (1 - (b : ℚ)) + 2 = (2 - (b : ℚ)) / (1 - (b : ℚ)) := by
                rw [div_add' _ _ _ hbm1, div_eq_div_iff hbm1 hbm1]; ring1
              rw [hcoef]; split_ifs with he2
              · rw [he2]; norm_num1; simp only [zero_mul, zero_add]
                exact boElimB0_sound (by omega) (by omega) (n' + 1)
              · rw [← boElimYNoPole_sound (by omega) (by omega) (by omega) (n' + 1),
                  show b - 1 - 1 = b - 2 by omega, show a + 1 + 1 = a + 2 by omega]
                have h2b : (1 : ℚ) - ((b - 1 : ℕ) : ℚ) = 2 - (b : ℚ) := by
                  rw [𝔥            (by omega)]; push_cast; ring1
                have h2b0 : (2 : ℚ) - (b : ℚ) ≠ 0 := by
                  have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (show 3 ≤ b by omega)
                  linarith
                have hbc : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
                  rw [𝔥            (by omega)]; simp only [𝒬           ]
                rw [h2b, hbc]; apply mul_left_cancel₀ hbm1
                simp only [div_eq_mul_inv, mul_add, mul_sub]
                have e1 := mul_inv_cancel₀ hbm1; have e2 := mul_inv_cancel₀ h2b0
                set X1 := gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1)
                set X2 := gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1)
                calc (1 - (b : ℚ)) * ((2 - (b : ℚ)) * (1 - (b : ℚ))⁻¹ * X1) + (1 - (b : ℚ)) * X2
                    = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1) +
                      (1 - (b : ℚ)) * X2 := by ring1
                  _ = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1 -
                      ((2 - (b : ℚ)) * (2 - (b : ℚ))⁻¹) * ((b : ℚ) - 1) * X2) := by
                      rw [e1, e2]; ring1
                  _ = _ := by ring1
            have hc_eq : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n' + 1) else 0) =
                if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0 := by
              split_ifs with hc; · rw [boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            have ha_eq : (if 0 < a then (a : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n' + 1) +
                4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n' + 1)
                else 0) = if 0 < a then (a : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                4 * (a : ℚ) * boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0 := by
              split_ifs with ha
              · rw [boElimTY_sound (by omega) (by omega) (by omega) (by omega),
                  boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            rw [hc_eq, ha_eq] at hsq
            rw [gaussExpect_mulT_succ, ← hhead,
              hsc (gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1)), hsq]
            split_ifs <;> (simp only [div_eq_mul_inv]; ring1)
          rw [heq1, boEvalPencil_s0_pos _ hev hb1 hab]
          set cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
          have hhd_ev : boEvalPencil d (n' + 1) (fun j => cb2 *
              (if b = 2 then boElimB0 d (a + 2) else fun k => ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                boElimYNoPole d (a + 1) (b - 1) k) j, fun _ => 0) =
              cb2 * (if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) := by
            split_ifs <;> simp only [boEvalPencil, boEvalVec, mul_assoc, ← 𝒢             , zero_mul, 𝒴                    , add_zero]
          rw [hhd_ev]
          by_cases hc : 0 < d - a - b <;> by_cases ha : 0 < a <;>
            simp only [hc, ha, ↓reduceIte, boEvalPencil_add, boEvalPencil_scale,
              boEvalPencil_zero] <;> ring1
        · rw [if_neg hb2, if_neg hb2, gaussExpect_zero, boEvalPencil_zero]
      · by_cases hc : 0 < d - a - b
        · simp only [hc, hb0, and_self, ↓reduceIte, gaussExpect_scale, gaussExpect_add,
            boEvalPencil_add, boEvalPencil_scale,
            boElimTY_sound (d := d) (a := a + 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a + 2) (b := b - 1) (by omega) (by omega)]; ring1
        · simp only [hc, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · by_cases ha : 0 < a
        · simp only [ha, hb0, and_self, ↓reduceIte, gaussExpect_add, gaussExpect_scale,
            boEvalPencil_add, boEvalPencil_scale, boEvalPencil_s0_pos _ hev hb1 hab,
            boElimTY_sound (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega)
              (by omega),
            boElimTY_sound (d := d) (a := a - 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a) (b := b - 1) hev (by omega)]; ring1
        · simp only [ha, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · rw [gaussExpect_mulT_succ, bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
          boEvalPencil_add, boEvalPencil_add]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · by_cases hc2 : 2 ≤ d - a - b
          · rw [if_pos hc2, if_pos hc2, bivMulT_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg hc2, if_neg hc2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases ha2 : 2 ≤ a
          · rw [if_pos ha2, if_pos ha2]
            rw [bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
              boEvalPencil_add, boEvalPencil_add]
            simp only [bivMulT_scale, gaussExpect_scale]
            rw [boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg ha2, if_neg ha2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases hca : 0 < d - a - b ∧ 0 < a
          · rw [if_pos hca, if_pos hca, bivMulT_add, gaussExpect_add, boEvalPencil_add,
              bivMulT_scale, bivMulT_scale, gaussExpect_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ hev (by omega) (by omega),
              boEvalPencil_s1_pos _ hev hb1 hab]
          · rw [if_neg hca, if_neg hca, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
/-- All-dimension Birkhoff-Okubo differential system `t Z_d'(t) = (A_0^{(d)} + t A_1^{(d)}) Z_d(t)`
in `Q[[t]]^{m(d)}`, with initial vector `Z_d(0) = e_0` and first component `egfSeries d`. -/
private theorem boZ_birkhoff_okubo (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boZ d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boZ d i = egfSeries d) ∧
    (∀ i : Fin (boRank d),
      PowerSeries.X * PowerSeries.derivative ℚ (boZ d i) =
        ∑ j : Fin (boRank d),
          (PowerSeries.C (boA0 d i j) + PowerSeries.C (boA1 d i j) * PowerSeries.X) *
            boZ d j) := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [boZ, PowerSeries.constantCoeff_mk]
    by_cases h0 : i.val = 0
    · have hie : i = ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 ,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩ := Fin.ext h0
      rw [if_pos h0, hie, boZCoeff, boStateAt_zero, if_pos ⟨rfl, rfl⟩]
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [𝓸           , 𝓸           , bivMul_one_right, bivMul_one_right]
      have hs := hubbard_stratonovich_egf d 0
      rw [hm0, ← hs]
      have he0 : excursions d 0 = 1 := by
        rw [excursions, Fintype.card_eq_one_iff]
        exact ⟨⟨fun x => x.elim0, fun _ => rfl⟩,
          fun ⟨w, _⟩ => Subtype.ext (funext fun x => x.elim0)⟩
      simp only [he0, 𝒬           , 𝓃                 , ne_eq, one_ne_zero, not_false_eq_true,
        div_self]
    · have hne : boStateAt d i ≠ (0, 0) := fun he =>
        h0 (congrArg Fin.val (boStateAt_inj d (he.trans (boStateAt_zero d).symm)))
      rw [if_neg h0, boZCoeff_zero_pos hne]
  · ext n; rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    unfold boZCoeff; rw [hi,
      if_pos ⟨rfl, rfl⟩, hubbard_stratonovich_egf]
    unfold boMonomial; rw [𝓸           , 𝓸           , bivMul_one_right, bivMul_one_right]
  · ext n
    have hrec := boZCoeff_recurrence d hd i n
    have hlhs : (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boZ d i)) =
        (n : ℚ) * boZCoeff d i n := by
      cases n with
      | zero => simp only [PowerSeries.coeff_zero_X_mul, CharP.cast_eq_zero, zero_mul]
      | succ n' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, boZ, PowerSeries.coeff_mk]
        push_cast; ring1
    rw [hlhs, hrec, map_sum]
    cases n with
    | zero =>
      simp only [boEvalPencil, boEvalVec, add_zero, boZ, add_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
    | succ n' =>
      simp only [boEvalPencil, boEvalVec, ← 𝒧                     ]
      refine 𝒞                rfl fun j _ => ?_
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
        mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, boZ, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
/-- All-dimension invertible first-order sparse matrix recurrence
`(n I - A_0^{(d)}) w_d(n) = n A_1^{(d)} w_d(n - 1)` with `w_d(0) = e_0` and
`w_{d, 0}(n) = a_d(n)`. -/
private theorem boVec_matrix_recurrence (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d), boVec d 0 i = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d), ∀ n : ℕ,
      boStateAt d i = (0, 0) → boVec d n i = (excursions d n : ℚ)) ∧
    (∀ n : ℕ, ∀ i : Fin (boRank d),
      ((n + 1 : ℕ) : ℚ) * boVec d (n + 1) i -
        ∑ j : Fin (boRank d), boA0 d i j * boVec d (n + 1) j =
      ((n + 1 : ℕ) : ℚ) * ∑ j : Fin (boRank d), boA1 d i j * boVec d n j) := by
  rcases boZ_birkhoff_okubo d hd with ⟨h0, hegf, _⟩
  refine ⟨fun i => ?_, fun i n hi => ?_, fun n i => ?_⟩
  · have := h0 i; rw [boZ, PowerSeries.constantCoeff_mk] at this
    simp only [boVec, 𝓃                 , 𝒬           , this, mul_ite, mul_one, mul_zero]
  · have hc := congrArg (PowerSeries.coeff n) (hegf i hi)
    rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
    have hfn : (𝒝             n : ℚ) ≠ 0 := 𝒯.2                (𝒸                     n)
    rw [boVec, hc, mul_div_cancel₀ _ hfn]
  · have hrec := boZCoeff_recurrence d hd i (n + 1)
    simp only [boEvalPencil, boEvalVec] at hrec
    have hf : (𝒝             (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (𝒝             n : ℚ) := by
      rw [𝓄                 ]; push_cast; ring1
    have hmul := congrArg ((𝒝             (n + 1) : ℚ) * ·) hrec
    simp only [boVec, 𝒢             ] at hmul ⊢
    have hs0 : (∑ j : Fin (boRank d), boA0 d i j *
        ((𝒝             (n + 1) : ℚ) * boZCoeff d j (n + 1))) =
        (𝒝             (n + 1) : ℚ) * ∑ j, boA0 d i j * boZCoeff d j (n + 1) := by
      rw [𝒢             ]; exact 𝒞                rfl fun _ _ => by ring1
    have hs1 : (∑ j : Fin (boRank d), ((n + 1 : ℕ) : ℚ) *
        (boA1 d i j * ((𝒝             n : ℚ) * boZCoeff d j n))) =
        (𝒝             (n + 1) : ℚ) * ∑ j, boA1 d i j * boZCoeff d j n := by
      rw [hf, 𝒢             ]; exact 𝒞                rfl fun _ _ => by ring1
    rw [hs0, hs1]; linarith
/-- All-dimension formal Laplace Fuchsian system
`(I - (X / S_d) A_1^{(d)}) (X W_d'(X) + W_d(X)) = (A_0^{(d)} + I) W_d(X)` in `Q[[X]]^{m(d)}`,
with `W_d(0) = e_0` and `W_{d, 0}(X) = greenSeries d`. -/
private theorem boW_fuchsian_ode (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boW d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boW d i = greenSeries d) ∧
    (∀ i : Fin (boRank d),
      (PowerSeries.X * PowerSeries.derivative ℚ (boW d i) + boW d i) -
        PowerSeries.C ((stepCount d : ℚ)⁻¹) * PowerSeries.X *
          (∑ j : Fin (boRank d), PowerSeries.C (boA1 d i j) *
            (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j)) =
      ∑ j : Fin (boRank d),
        PowerSeries.C (boA0 d i j + if i = j then 1 else 0) * boW d j) := by
  rcases boVec_matrix_recurrence d hd with ⟨hw0, hwe, hwr⟩
  have hS : (stepCount d : ℚ) ≠ 0 := by
    have : 0 < stepCount d := 𝕤           (𝕤           (by omega) (by omega)) (by omega)
    exact 𝒯.2                (by omega)
  have hth : ∀ (j : Fin (boRank d)) (n : ℕ),
      (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j) =
        ((n + 1 : ℕ) : ℚ) * boVec d n j / (stepCount d : ℚ) ^ n := by
    intro j n; rw [map_add, boW, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [PowerSeries.coeff_zero_X_mul, pow_zero, div_one, zero_add, 𝒬           ,
      one_mul]
    | succ n' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      rw [PowerSeries.coeff_mk]
      push_cast; ring1
  refine ⟨fun i => by rw [boW, PowerSeries.constantCoeff_mk]; simp only [hw0 i, pow_zero, div_one],
    fun i hi => by ext n; simp only [boW, PowerSeries.coeff_mk, hwe i n hi, greenSeries],
      fun i => ?_⟩
  ext n; rw [map_sub, map_sum, hth]
  cases n with
  | zero =>
    have hc0 : (PowerSeries.coeff 0) (PowerSeries.C ((stepCount d : ℚ)⁻¹) * PowerSeries.X *
        ∑ j, PowerSeries.C (boA1 d i j) *
          (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j)) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
    rw [hc0, sub_zero]
    have ha00 : boA0 d i ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 ,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩ = 0 := by
      have hz := boZCoeff_recurrence d hd i 0
      rcases boZ_birkhoff_okubo d hd with ⟨hz0, _, _⟩
      simp only [𝔸            , zero_mul, boEvalPencil, add_zero, boEvalVec] at hz
      rw [𝒲                           ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 , smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   ,
        zero_le]⟩ (𝒦               _)] at hz
      · have h1 := hz0 ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 ,
        smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩
        rw [boZ, PowerSeries.constantCoeff_mk, if_pos rfl] at h1
        rw [h1, mul_one] at hz; exact hz.symm
      · intro j _ hj
        have h1 := hz0 j
        rw [boZ, PowerSeries.constantCoeff_mk, if_neg (fun h => hj (Fin.ext h))] at h1
        rw [h1, mul_zero]
    simp only [𝕅           , 𝒬           , one_mul, pow_zero, div_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, boW, PowerSeries.constantCoeff_mk, hw0]
    let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, 𝒤               , 𝓛                  , 𝓙              , 𝓠                , 𝓳               , 𝓻              , 𝓥                 , smul_eq_mul, mul_one, lt_add_iff_pos_left, 𝒷                   , zero_le]⟩
    rw [𝒲                           i0 (𝒦               _)]
    · simp only [i0, ↓reduceIte, mul_one, ha00, zero_add]
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos (Fin.ext hi)]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg Fin.val h))]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hne, ↓reduceIte, mul_zero]
  | succ n' =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [PowerSeries.coeff_C_mul, hth]
    simp only [boW, PowerSeries.coeff_mk]
    have hr := hwr n' i
    have hSn : (stepCount d : ℚ) ^ (n' + 1) = (stepCount d : ℚ) * (stepCount d : ℚ) ^ n' :=
      pow_succ' _ _
    have h1 : (∑ j : Fin (boRank d), (boA0 d i j + if i = j then 1 else 0) *
        (boVec d (n' + 1) j / (stepCount d : ℚ) ^ (n' + 1))) =
        ((∑ j, boA0 d i j * boVec d (n' + 1) j) + boVec d (n' + 1) i) /
          (stepCount d : ℚ) ^ (n' + 1) := by
      simp_rw [add_mul, div_eq_mul_inv]
      rw [𝒧                     ]; simp_rw [← mul_assoc, ← 𝒹             ]
      rw [← add_mul]; congr 1; simp only [ite_mul, one_mul, zero_mul, 𝔯                , 𝒦              , ↓reduceIte]
    have h2 : (stepCount d : ℚ)⁻¹ * (∑ j : Fin (boRank d),
        boA1 d i j * (((n' + 1 : ℕ) : ℚ) * boVec d n' j / (stepCount d : ℚ) ^ n')) =
        (((n' + 1 : ℕ) : ℚ) * ∑ j, boA1 d i j * boVec d n' j) /
          (stepCount d : ℚ) ^ (n' + 1) := by
      rw [hSn, div_eq_mul_inv, mul_inv, 𝒢             , 𝒢             , 𝒹             ]
      exact 𝒞                rfl fun j _ => by simp only [div_eq_mul_inv]; ring1
    rw [h1, h2, ← sub_div]; congr 1
    have hrc : ((n' + 1 + 1 : ℕ) : ℚ) = ((n' + 1 : ℕ) : ℚ) + 1 := by push_cast; rfl
    rw [hrc]; linarith

private abbrev a : ℕ → ℕ := OMA.S_oeis_a271670.a
private noncomputable abbrev P : PowerSeries ℚ := OMA.S_oeis_a271670.P
private noncomputable abbrev differentialCoefficient : ℕ → Polynomial ℚ :=
  OMA.S_oeis_a271670.differentialCoefficient

/-- Canonical index embedding `Fin 17 -> Fin (boRank 7)` witnessing `boRank 7 = 17`. -/
private noncomputable def fcc7Fin (i : Fin 17) : Fin (boRank 7) :=
    Fin.mk i.1 (Ċ                  i.2 rfl)

/-- Constant component `f_0` of the left invariant pencil of `(A_0^(7), A_1^(7))`. -/
private noncomputable def fcc7PencilF0 (i : Fin 17) : ℚ :=
  ([0, 64, 0, -12, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℚ).getD i.1 0

/-- Degree-one component `f_1` of the left invariant pencil of `(A_0^(7), A_1^(7))`. -/
private noncomputable def fcc7PencilF1 (i : Fin 17) : ℚ :=
  ([128, 384, 192, -32, 2, 288, -168, 22, 48, -72, 15, 0, 0, 0, 0, 0, 0] : List ℚ).getD i.1 0

/-- Constant part `f_0 A_1^(7) + 6 f_1` of the exact `Q[n]`-linear shift relation on `boVec 7 n`. -/
private noncomputable def fcc7ShiftInv0 (i : Fin 17) : ℚ :=
  ([0, 768, -384, 48, 0, 576, -1056, 228, 96, -216, 60, 0, 0, 0, 0, 0, 0] : List ℚ).getD i.1 0

/-- Linear form `gamma` expressing `(84 + 12 X) U_4(X) = X sum_b gamma_b Y_b(X)`. -/
private noncomputable def fcc7ElimGamma (b : Fin 13) : ℚ :=
  ([256, 576, -336, 44, 96, -144, 30, 0, 0, 0, 0, 0, 0] : List ℚ).getD b.1 0

/-- Numerators `p_k` of the `12` nonzero finite Landau poles `r_k = p_k / q_k` for `d = 7`. -/
private noncomputable def schlesingerY (b : Fin 13) : PowerSeries ℚ :=
  ∑ j : Fin 17, PowerSeries.C (boA0 7 (fcc7Fin (schlesingerIdx b)) (fcc7Fin j) +
    if schlesingerIdx b = j then 1 else 0) * boW 7 (fcc7Fin j)

/-- Integer entries of `60 * M_0` for the seven-dimensional Schlesinger residue at `X = 0`. -/
private noncomputable def schlesingerResidue0 (a b : Fin 13) : ℚ :=
  (((schlesingerM0Z.getD a.1 []).getD b.1 0 : ℤ) : ℚ) / 60

/-- Residue matrix `M_k` at `X = landauPoles7 k` (`k : Fin 12`) of the Schlesinger system. -/
private noncomputable def schlesingerResidue (k : Fin 12) (a b : Fin 13) : ℚ :=
  (schlesingerMkData.getD k.1 []).foldr (fun t acc =>
    ((t.1 : ℚ) / (t.2.1 : ℚ)) * ((t.2.2.1.getD a.1 0 : ℤ) : ℚ) *
      ((t.2.2.2.getD b.1 0 : ℤ) : ℚ) + acc) 0

private noncomputable def schlesingerDelta : Polynomial ℚ := 𝒠            * ∏ k : Fin 12,
    (𝒜            (landauPoleDen7 k : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 k : ℚ))

/-- Degree-`<= 12` polynomial matrix `N(X)` with `Delta(X) Y'(X) = N(X) Y(X)`. -/
private noncomputable def schlesingerNumer (a b : Fin 13) : Polynomial ℚ := 𝒜            (schlesingerResidue0 a b) *
    (∏ k : Fin 12, (𝒜            (landauPoleDen7 k : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 k : ℚ))) +
  ∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) * schlesingerResidue k a b) *
    (𝒠            * ∏ l ∈ 𝒪.erase           k,
      (𝒜            (landauPoleDen7 l : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 l : ℚ)))

private abbrev PQ := PN × ℕ
private noncomputable def pqQ (x : PQ) : ℚ := ((pnVal x.1 : ℤ) : ℚ) / (x.2 : ℚ)
private noncomputable def pqOfN (n : ℕ) : PQ := (PN.pos n, 1)
private noncomputable def pqAdd (x y : PQ) : PQ :=
  if pnIsZ x.1 then y else if pnIsZ y.1 then x
  else if Nat.beq x.2 y.2 then (pnForce (pnAdd x.1 y.1), x.2)
  else if Nat.beq y.2 1 then (pnForce (pnAdd x.1 (pnMulN x.2 y.1)), x.2)
  else if Nat.beq x.2 1 then (pnForce (pnAdd (pnMulN y.2 x.1) y.1), y.2)
  else
    let g := Nat.gcd x.2 y.2
    let yd := Nat.div y.2 g
    (pnForce (pnAdd (pnMulN yd x.1) (pnMulN (Nat.div x.2 g) y.1)), Nat.mul x.2 yd)
private noncomputable def pqNeg (x : PQ) : PQ := (pnNeg x.1, x.2)
private noncomputable def pqMul (x y : PQ) : PQ :=
  if pnIsZ x.1 then (pnZ, 1) else if pnIsZ y.1 then (pnZ, 1)
  else (pnForce (pnMul x.1 y.1), Nat.mul x.2 y.2)
private noncomputable def pqNegInvN (n : ℕ) : PQ := (PN.neg 1, n)

private lemma pqAdd_q (x y : PQ) (hx : 0 < x.2) (hy : 0 < y.2) :
    pqQ (pqAdd x y) = pqQ x + pqQ y ∧ 0 < (pqAdd x y).2 := by
  unfold pqAdd
  cases hzx : pnIsZ x.1
  swap; · simp only [pqQ, ↓reduceIte, pnIsZ_v hzx, 𝒶            , zero_div, zero_add, hy, and_self]
  cases hzy : pnIsZ y.1
  swap; · simp only [pqQ, 𝒰                 , ↓reduceIte, pnIsZ_v hzy, 𝒶            , zero_div,
    add_zero, hx, and_self]
  cases heq2 : Nat.beq x.2 y.2
  swap
  · have hd : x.2 = y.2 := 𝒺                     heq2
    simp only [↓reduceIte, 𝒰                 ]
    exact ⟨by simp only [pqQ, pnForce_v, pnAdd_v, hd, 𝒿           , add_div], hx⟩
  cases hy1 : Nat.beq y.2 1
  swap
  · have hd : y.2 = 1 := 𝒺                     hy1
    have hx0 : (x.2 : ℚ) ≠ 0 := 𝒯.2                (by omega)
    simp only [↓reduceIte, 𝒰                 ]
    refine ⟨?_, hx⟩
    simp only [pqQ, pnForce_v, pnAdd_v, pnMulN_v, hd, 𝒿           , 𝒳           , 𝒵               , 𝒬           , div_one, add_div, mul_div_cancel_left₀ _ hx0]
  cases hx1 : Nat.beq x.2 1
  swap
  · have hd : x.2 = 1 := 𝒺                     hx1
    have hy0 : (y.2 : ℚ) ≠ 0 := 𝒯.2                (by omega)
    simp only [↓reduceIte, 𝒰                 ]
    refine ⟨?_, hy⟩
    simp only [pqQ, pnForce_v, pnAdd_v, pnMulN_v, hd, 𝒿           , 𝒳           , 𝒵               , 𝒬           , div_one, add_div, mul_div_cancel_left₀ _ hy0]
  simp only [𝒰                 , ↓reduceIte]
  have hg : 0 < Nat.gcd x.2 y.2 := Nat.gcd_pos_of_pos_left _ hx
  have hdx : x.2 = Nat.div x.2 (Nat.gcd x.2 y.2) * Nat.gcd x.2 y.2 :=
    (ċ                  (Nat.gcd_dvd_left x.2 y.2)).symm
  have hdy : y.2 = Nat.div y.2 (Nat.gcd x.2 y.2) * Nat.gcd x.2 y.2 :=
    (ċ                  (Nat.gcd_dvd_right x.2 y.2)).symm
  have hyd : 0 < Nat.div y.2 (Nat.gcd x.2 y.2) :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdy; omega
  refine ⟨?_, 𝕤           hx hyd⟩
  have hm : ∀ a b : ℕ, a.mul b = a * b := fun _ _ => rfl
  have hdv : ∀ a b : ℕ, a.div b = a / b := fun _ _ => rfl
  simp only [pqQ, pnForce_v, pnAdd_v, pnMulN_v, hm, hdv, 𝒿           , 𝒳           , 𝒵               , 𝓂           ]
  simp only [hdv] at hdx hdy hyd
  have hx0 : (x.2 : ℚ) ≠ 0 := 𝒯.2                (by omega)
  have hy0 : (y.2 : ℚ) ≠ 0 := 𝒯.2                (by omega)
  have hyd0 : ((y.2 / Nat.gcd x.2 y.2 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (by omega)
  have heq : (x.2 : ℚ) * ((y.2 / Nat.gcd x.2 y.2 : ℕ) : ℚ) =
      (y.2 : ℚ) * ((x.2 / Nat.gcd x.2 y.2 : ℕ) : ℚ) := by
    have h1 : x.2 * (y.2 / Nat.gcd x.2 y.2) =
        (x.2 / Nat.gcd x.2 y.2) * (y.2 / Nat.gcd x.2 y.2) * Nat.gcd x.2 y.2 := by
      conv_lhs => arg 1; rw [hdx]
      ring1
    have h2 : y.2 * (x.2 / Nat.gcd x.2 y.2) =
        (x.2 / Nat.gcd x.2 y.2) * (y.2 / Nat.gcd x.2 y.2) * Nat.gcd x.2 y.2 := by
      conv_lhs => arg 1; rw [hdy]
      ring1
    exact_mod_cast h1.trans h2.symm
  rw [div_add_div _ _ hx0 hy0, div_eq_div_iff (mul_ne_zero hx0 hyd0) (mul_ne_zero hx0 hy0)]
  have hsub : ((pnVal y.1 : ℤ) : ℚ) * (x.2 : ℚ) *
      ((x.2 : ℚ) * ((y.2 / x.2.gcd y.2 : ℕ) : ℚ)) =
      ((pnVal y.1 : ℤ) : ℚ) * (x.2 : ℚ) *
      ((y.2 : ℚ) * ((x.2 / x.2.gcd y.2 : ℕ) : ℚ)) := by rw [heq]
  linarith

private lemma pqMul_q (x y : PQ) (hx : 0 < x.2) (hy : 0 < y.2) :
    pqQ (pqMul x y) = pqQ x * pqQ y ∧ 0 < (pqMul x y).2 := by
  have hz : ∀ p : PN, pnIsZ p = true → pnVal p = 0 := fun p hp => by
    cases p with | pos n => cases n <;> [rfl; cases hp] | neg n => cases n <;> [rfl; cases hp]
  unfold pqMul
  cases h1 : pnIsZ x.1
  · cases h2 : pnIsZ y.1
    · refine ⟨?_, 𝕤           hx hy⟩
      change ((pnVal (pnForce (pnMul x.1 y.1)) : ℤ) : ℚ) / ((x.2 * y.2 : ℕ) : ℚ) =
        pqQ x * pqQ y
      rw [pqQ, pqQ, pnForce_v, pnMul_v, 𝒳           , 𝓂           , div_mul_div_comm]
    · refine ⟨?_, Ğ              ⟩
      change pqQ (pnZ, 1) = pqQ x * pqQ y
      rw [pqQ, pqQ, pqQ, hz y.1 h2]; simp only [pnVal, pnZ, 𝒡                   ,
        CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, zero_div, mul_zero]
  · refine ⟨?_, Ğ              ⟩
    change pqQ (pnZ, 1) = pqQ x * pqQ y
    rw [pqQ, pqQ, pqQ, hz x.1 h1]; simp only [pnVal, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, zero_div, zero_mul]

private noncomputable def pqEqZ60 (x : PQ) (z : ℤ) : Bool :=
  bAnd (Nat.blt 0 x.2) (pnEq (pnMulN 60 x.1) (pnMulN x.2 (pnOfZ z)))
private lemma pqEqZ60_q {x : PQ} {z : ℤ} (h : pqEqZ60 x z = true) : pqQ x = (z : ℚ) / 60 := by
  have hd : (x.2 : ℚ) ≠ 0 := 𝒯.2                (ne_of_gt (Eq.mp 𝓏          (bAnd_l h)))
  have he := pnEq_q (bAnd_r h)
  simp only [pnMulN_v, pnOfZ_v] at he; push_cast at he
  rw [pqQ, div_eq_div_iff hd (by norm_num1)]; linarith

private noncomputable def bvPQ (a b j : ℕ) : PQ :=
  match boFindAux (boStates 7) (a, b) with
  | some k => if Nat.beq j k then (PN.pos 1, 1) else (pnZ, 1)
  | none => (pnZ, 1)
private abbrev PenPQ := (ℕ → PQ) × (ℕ → PQ)
private noncomputable def pzPQ : PenPQ := (fun _ => (pnZ, 1), fun _ => (pnZ, 1))
private noncomputable def paPQ (u v : PenPQ) : PenPQ := (fun j => pqAdd (u.1 j) (v.1 j),
  fun j => pqAdd (u.2 j) (v.2 j))
private noncomputable def psPQ (s : PQ) (u : PenPQ) : PenPQ := (fun j => pqMul s (u.1 j),
  fun j => pqMul s (u.2 j))
private noncomputable def s0PQ (a b : ℕ) (s : PQ) : PenPQ :=
  (fun j => pqMul s (bvPQ a b j), fun _ => (pnZ, 1))
private noncomputable def s1PQ (a b : ℕ) (s : PQ) : PenPQ :=
  (fun _ => (pnZ, 1), fun j => pqMul s (bvPQ a b j))
private noncomputable def eb0PQ (a j : ℕ) : PQ :=
  if Nat.beq a 0 then bvPQ 0 0 j
  else pqAdd (pqAdd (pqNeg (pqMul (pqOfN (7 - a)) (bvPQ a 1 j)))
    (pqNeg (pqMul (pqOfN (a - 1)) (bvPQ (a - 2) 2 j))))
    (pqNeg (pqMul (pqOfN (4 * (a - 1))) (bvPQ (a - 2) 1 j)))
private noncomputable def etmPQ (a b : ℕ) : PenPQ :=
  if Nat.beq b 0 then (fun _ => (pnZ, 1), eb0PQ a) else s0PQ a b (PN.pos 1, 1)
private noncomputable def eynPQ (a b j : ℕ) : PQ :=
  pqMul (pqNegInvN (b - 1)) (pqAdd (pqAdd (pqMul (pqOfN (7 - a - b)) (bvPQ (a + 1) b j))
    (pqMul (pqOfN a) (bvPQ (a - 1) (b + 1) j))) (pqMul (pqOfN (4 * a)) (bvPQ (a - 1) b j)))
private noncomputable def etygPQ (a b : ℕ) : PenPQ :=
  paPQ (psPQ (PN.neg b, b - 1) (etmPQ (a + 1) (b - 1))) (fun _ => (pnZ, 1), eynPQ a b)
private noncomputable def ety1PQ : ℕ → PenPQ
  | 0 => psPQ (pqNegInvN 6) (paPQ (paPQ (s0PQ 0 1 (pqOfN 2)) (psPQ (pqOfN 6) (etmPQ 2 0)))
      (psPQ (pqOfN 4) (etmPQ 0 0)))
  | r + 1 =>
    let c := 2 * (r + 1)
    psPQ (pqNegInvN (7 - c - 1)) (paPQ (paPQ (paPQ (s0PQ c 1 (pqOfN (c + 2)))
      (psPQ (pqOfN (7 - c - 1)) (etmPQ (c + 2) 0))) (psPQ (pqOfN (4 * (c + 1))) (etmPQ c 0)))
      (paPQ (psPQ (pqOfN c) (etygPQ (2 * r + 1) 2)) (psPQ (pqOfN (4 * c)) (ety1PQ r))))
private noncomputable def etyPQ (a b : ℕ) : PenPQ :=
  if Nat.beq b 1 then ety1PQ (a / 2) else etygPQ a b
private noncomputable def rowPQ (a b : ℕ) : PenPQ :=
  if bAnd (Nat.beq a 0) (Nat.beq b 0) then psPQ (pqOfN 21) (etmPQ 2 0)
  else
    let c := 7 - a - b
    let cb2 : PQ := (PN.pos (b * (b - 1)), 2)
    let inv : PQ := pqNegInvN (b - 1)
    let p1 := if Nat.ble 2 b then
      let hd : ℕ → PQ := if Nat.beq b 2 then eb0PQ (a + 2)
        else fun j => pqMul (PN.pos (b - 2), b - 1) (eynPQ (a + 1) (b - 1) j)
      paPQ (paPQ (fun j => pqMul cb2 (hd j), fun _ => (pnZ, 1)) (s0PQ a b (pqMul cb2 inv)))
        (paPQ (if Nat.blt 0 c then psPQ (pqMul (pqMul cb2 inv) (pqOfN c)) (etyPQ (a + 1) b)
          else pzPQ)
          (if Nat.blt 0 a then
            paPQ (psPQ (pqMul (pqMul cb2 inv) (pqOfN a)) (etyPQ (a - 1) (b + 1)))
            (psPQ (pqMul (pqMul (pqMul cb2 inv) (pqOfN 4)) (pqOfN a)) (etyPQ (a - 1) b))
          else pzPQ))
      else pzPQ
    let p2 := if bAnd (Nat.blt 0 c) (Nat.blt 0 b) then paPQ (psPQ (pqOfN (c * b)) (etyPQ (a + 1) b))
      (psPQ (pqOfN (c * b)) (etmPQ (a + 2) (b - 1))) else pzPQ
    let p3 := if bAnd (Nat.blt 0 a) (Nat.blt 0 b) then
      paPQ (paPQ (psPQ (pqOfN (a * b)) (etyPQ (a - 1) (b + 1))) (s0PQ a b (pqOfN (a * b))))
        (paPQ (psPQ (pqOfN (4 * (a * b))) (etyPQ (a - 1) b))
          (psPQ (pqOfN (4 * (a * b))) (etmPQ a (b - 1)))) else pzPQ
    let ca2 : PQ := (PN.pos (a * (a - 1)), 2)
    let p4 := paPQ (paPQ (if Nat.ble 2 c then s1PQ (a + 2) b (PN.pos (c * (c - 1)), 2) else pzPQ)
      (if Nat.ble 2 a then paPQ (paPQ (s1PQ (a - 2) (b + 2) ca2)
        (s1PQ (a - 2) (b + 1) (pqMul (pqOfN 8) ca2))) (s1PQ (a - 2) b (pqMul (pqOfN 16) ca2))
      else pzPQ))
      (if bAnd (Nat.blt 0 c) (Nat.blt 0 a) then paPQ (s1PQ a (b + 1) (pqOfN (c * a)))
        (s1PQ a b (pqOfN (4 * (c * a)))) else pzPQ)
    paPQ (paPQ (paPQ (paPQ (s0PQ a b (PN.pos 1, 1)) p1) p2) p3) p4

private lemma fcc7_A01_chk :
    allFin 17 (fun i =>
      let p := ((boStates 7).drop i.1).headD (0, 0)
      let r := rowPQ p.1 p.2
      allFin 17 fun j => bAnd (pqEqZ60 (r.1 j.1) ((a0Z60.getD i.1 []).getD j.1 0))
        (pqEqZ60 (r.2 j.1) ((a1Z60.getD i.1 []).getD j.1 0))) = true := Eq.refl true

private noncomputable def penRel (p : PenPQ) (q : BoPencil 7) : Prop :=
  ∀ j : Fin (boRank 7), (pqQ (p.1 j.1) = q.1 j ∧ 0 < (p.1 j.1).2) ∧
    (pqQ (p.2 j.1) = q.2 j ∧ 0 < (p.2 j.1).2)

private lemma rowPQ_rel (a b : ℕ) (hab : a + b ≤ 7) (haev : a % 2 = 0) :
    penRel (rowPQ a b) (boRowPencil 7 a b) := by
  have hzr : penRel pzPQ (boPZero 7) := fun _ => by simp only [pqQ, pnVal, pzPQ, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, boPZero, 𝓋               , and_self]
  have hpa : ∀ {p1 p2 q1 q2}, penRel p1 q1 → penRel p2 q2 →
      penRel (paPQ p1 p2) (boPAdd 7 q1 q2) := fun h1 h2 j => by
    rcases pqAdd_q _ _ (h1 j).1.2 (h2 j).1.2 with ⟨e1, d1⟩
    rcases pqAdd_q _ _ (h1 j).2.2 (h2 j).2.2 with ⟨e2, d2⟩
    exact ⟨⟨e1.trans (by rw [(h1 j).1.1, (h2 j).1.1]; rfl), d1⟩,
      ⟨e2.trans (by rw [(h1 j).2.1, (h2 j).2.1]; rfl), d2⟩⟩
  have hps : ∀ {s : PQ} {r : ℚ} {p q}, pqQ s = r → 0 < s.2 → penRel p q →
      penRel (psPQ s p) (boPScale 7 r q) := fun hs hd hp j => by
    rcases pqMul_q _ _ hd (hp j).1.2 with ⟨e1, d1⟩
    rcases pqMul_q _ _ hd (hp j).2.2 with ⟨e2, d2⟩
    exact ⟨⟨e1.trans (by rw [hs, (hp j).1.1]; rfl), d1⟩,
      ⟨e2.trans (by rw [hs, (hp j).2.1]; rfl), d2⟩⟩
  have hbv : ∀ x y (j : Fin (boRank 7)),
      pqQ (bvPQ x y j.1) = boBasisVec 7 x y j ∧ 0 < (bvPQ x y j.1).2 := fun x y j => by
    unfold bvPQ boBasisVec
    cases boFindAux (boStates 7) (x, y) with
    | none => simp only [pqQ, pnVal, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, 𝓋               , and_self]
    | some k =>
      by_cases h : j.1 = k
      · simp only [pqQ, pnVal, h, 𝓬           , ↓reduceIte, 𝒡                   , 𝒬           , 𝔘           , ne_eq, one_ne_zero, not_false_eq_true, div_self, 𝓋               , and_self]
      · have hf : Nat.beq j.1 k = false :=
          𝒻.2                 fun hb => h (𝒺                     hb)
        simp only [pqQ, pnVal, hf, 𝒰                 , ↓reduceIte, pnZ, 𝒡                   ,
          CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, h, 𝓋               , and_self]
  have hs0 : ∀ x y {s : PQ} {r : ℚ}, pqQ s = r → 0 < s.2 →
      penRel (s0PQ x y s) (boPSingle0 7 x y r) := fun x y {_} {_} hs hd j => by
    rcases pqMul_q _ _ hd (hbv x y j).2 with ⟨e1, d1⟩
    exact ⟨⟨e1.trans (by rw [hs, (hbv x y j).1]; rfl), d1⟩,
      by simp only [pqQ, pnVal, s0PQ, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, boPSingle0, 𝓋               , and_self]⟩
  have hs1 : ∀ x y {s : PQ} {r : ℚ}, pqQ s = r → 0 < s.2 →
      penRel (s1PQ x y s) (boPSingle1 7 x y r) := fun x y {_} {_} hs hd j => by
    rcases pqMul_q _ _ hd (hbv x y j).2 with ⟨e2, d2⟩
    exact ⟨by simp only [pqQ, pnVal, s1PQ, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, boPSingle1, 𝓋               , and_self],
      ⟨e2.trans (by rw [hs, (hbv x y j).1]; rfl), d2⟩⟩
  have hofN : ∀ n : ℕ, pqQ (pqOfN n) = (n : ℚ) ∧ 0 < (pqOfN n).2 :=
    fun n => by simp only [pqQ, pnVal, pqOfN, 𝒡                   , 𝒵               , 𝒬           ,
      div_one, 𝓋               , and_self]
  have hni : ∀ {n : ℕ}, 0 < n → pqQ (pqNegInvN n) = -((n : ℚ))⁻¹ ∧ 0 < (pqNegInvN n).2 :=
    fun hn => ⟨by simp only [pqQ, pnVal, pqNegInvN, 𝒡                   , 𝒬           , 𝔩            , 𝓹           , 𝔘           , neg_div, one_div], hn⟩
  have heb0 : ∀ x (j : Fin (boRank 7)),
      pqQ (eb0PQ x j.1) = boElimB0 7 x j ∧ 0 < (eb0PQ x j.1).2 := fun x j => by
    unfold eb0PQ boElimB0
    by_cases hx : x = 0
    · subst hx; simpa only [𝓬           , ↓reduceIte] using hbv 0 0 j
    · have hf : Nat.beq x 0 = false := 𝒻.2                 fun hb => hx (𝒺                    
      (by exact hb))
      simp only [hx, hf, ↓reduceIte, 𝒰                 ]
      have m1 := pqMul_q _ _ (hofN (7 - x)).2 (hbv x 1 j).2
      have m2 := pqMul_q _ _ (hofN (x - 1)).2 (hbv (x - 2) 2 j).2
      have m3 := pqMul_q _ _ (hofN (4 * (x - 1))).2 (hbv (x - 2) 1 j).2
      have hng : ∀ p : PQ, pqQ (pqNeg p) = -pqQ p ∧ (pqNeg p).2 = p.2 :=
        fun p => ⟨by simp only [pqQ, pqNeg, pnNeg_v, 𝓹           , neg_div], rfl⟩
      have a1 := pqAdd_q (pqNeg _) (pqNeg _) m1.2 m2.2
      have a2 := pqAdd_q _ (pqNeg _) a1.2 m3.2
      refine ⟨a2.1.trans ?_, a2.2⟩
      rw [a1.1, (hng _).1, (hng _).1, (hng _).1, m1.1, m2.1, m3.1, (hofN _).1, (hofN _).1,
        (hofN _).1, (hbv x 1 j).1, (hbv (x - 2) 2 j).1, (hbv (x - 2) 1 j).1]
      push_cast; ring1
  have hetm : ∀ x y, penRel (etmPQ x y) (boElimTM 7 x y) := fun x y => by
    unfold etmPQ boElimTM
    by_cases hy : y = 0
    · subst hy; exact fun j => ⟨by simp only [pqQ, pnVal, 𝓬           , ↓reduceIte, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, 𝓋               , and_self], heb0 x j⟩
    · have hf : Nat.beq y 0 = false := 𝒻.2                 fun hb => hy (𝒺                    
      (by exact hb))
      simp only [hy, hf, ↓reduceIte, 𝒰                 ]
      exact hs0 x y (by simp only [pqQ, pnVal, 𝒡                   , 𝒬           , 𝔘           ,
        ne_eq, one_ne_zero, not_false_eq_true, div_self]) (by omega)
  have heyn : ∀ x y, 2 ≤ y → ∀ j : Fin (boRank 7),
      pqQ (eynPQ x y j.1) = boElimYNoPole 7 x y j ∧ 0 < (eynPQ x y j.1).2 := fun x y hy j => by
    unfold eynPQ boElimYNoPole
    have m1 := pqMul_q _ _ (hofN (7 - x - y)).2 (hbv (x + 1) y j).2
    have m2 := pqMul_q _ _ (hofN x).2 (hbv (x - 1) (y + 1) j).2
    have m3 := pqMul_q _ _ (hofN (4 * x)).2 (hbv (x - 1) y j).2
    have a1 := pqAdd_q _ _ m1.2 m2.2; have a2 := pqAdd_q _ _ a1.2 m3.2
    have hi : pqQ (pqNegInvN (y - 1)) = (1 - (y : ℚ))⁻¹ := by
      rw [(hni (by omega)).1, 𝔥            (by omega : 1 ≤ y), 𝒬           , ← inv_neg, neg_sub]
    have mf := pqMul_q _ _ (by dsimp only [pqNegInvN]; omega : 0 < (pqNegInvN (y - 1)).2) a2.2
    refine ⟨mf.1.trans ?_, mf.2⟩
    rw [hi, a2.1, a1.1, m1.1, m2.1, m3.1, (hofN _).1, (hofN _).1, (hofN _).1,
      (hbv _ _ j).1, (hbv _ _ j).1, (hbv _ _ j).1]; push_cast; ring1
  have hetyg : ∀ x y, 2 ≤ y → penRel (etygPQ x y) (boElimTYGe2 7 x y) := fun x y hy => by
    refine hpa (hps ?_ (by omega) (hetm _ _)) fun j =>
      ⟨by simp only [pqQ, pnVal, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, 𝓋               , and_self], heyn x y hy j⟩
    have h2 : (2 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy
    have hne : (y : ℚ) - 1 ≠ 0 := by linarith
    have hne' : (1 : ℚ) - (y : ℚ) ≠ 0 := by linarith
    have hdv : pqQ (PN.neg y, y - 1) = -(y : ℚ) / ((y : ℚ) - 1) := by
      simp only [pqQ, pnVal, 𝒡                   , 𝓹           , 𝒵               , 𝔥            (by omega : 1 ≤ y), 𝒬           ]
    rw [hdv, div_eq_div_iff hne hne']; ring1
  have hety1 : ∀ r, 2 * r + 1 < 7 → penRel (ety1PQ r) (boElimTY1 7 r) := by
    intro r; induction r with
    | zero =>
      intro _; unfold ety1PQ boElimTY1
      have p1 : ∀ n, 0 < (pqOfN n).2 := fun _ => 𝔋            0
      exact hps (by
        simpa only [𝔒                  , 𝓦             ] using (hni (by omega : 0 < 6)).1) (𝔋            5)
        (hpa (hpa (hs0 0 1 (hofN 2).1 (p1 _)) (hps (hofN 6).1 (p1 _) (hetm 2 0)))
          (hps (hofN 4).1 (p1 _) (hetm 0 0)))
    | succ r ih =>
      intro hr; unfold ety1PQ boElimTY1
      have p1 : ∀ n, 0 < (pqOfN n).2 := fun _ => 𝔋            0
      have pn : ∀ {n}, 0 < n → 0 < (pqNegInvN n).2 := fun h => h
      exact hps (hni (by omega)).1 (pn (by omega))
        (hpa (hpa (hpa (hs0 _ 1 (hofN _).1 (p1 _)) (hps (hofN _).1 (p1 _) (hetm _ 0)))
          (hps (by rw [(hofN _).1]; push_cast; ring1) (p1 _) (hetm _ 0)))
          (hpa (hps (hofN _).1 (p1 _) (hetyg _ 2 (by omega)))
            (hps (by rw [(hofN _).1]; push_cast; ring1) (p1 _) (ih (by omega)))))
  have hety : ∀ x y, 1 ≤ y → (y = 1 → 2 * (x / 2) + 1 < 7) →
      penRel (etyPQ x y) (boElimTY 7 x y) := fun x y hy h1 => by
    unfold etyPQ boElimTY
    by_cases hy1 : y = 1
    · subst hy1; exact hety1 _ (h1 rfl)
    · have hf : Nat.beq y 1 = false := 𝒻.2                 fun hb => hy1 (𝒺                    
      (by exact hb))
      simp only [hy1, hf, ↓reduceIte, 𝒰                 ]; exact hetyg x y (by omega)
  unfold rowPQ boRowPencil
  by_cases h00 : a = 0 ∧ b = 0
  · rcases h00 with ⟨rfl, rfl⟩
    exact hps (by dsimp only [pqOfN, pqQ, pnVal]; norm_num1) (𝔋            0) (hetm 2 0)
  · have hf0 : bAnd (Nat.beq a 0) (Nat.beq b 0) = false := 𝒻.2                 fun hb =>
      h00 ⟨Eq.mp 𝓖          (bAnd_l hb), Eq.mp 𝓖          (bAnd_r hb)⟩
    simp only [h00, hf0, ↓reduceIte, 𝒰                 ]
    have hcb : ∀ n : ℕ, pqQ (PN.pos (n * (n - 1)), 2) = (n : ℚ) * ((n - 1 : ℕ) : ℚ) / 2 :=
      fun n => by simp only [pqQ, pnVal, 𝒡                   , 𝓂           , 𝒳           , 𝒵               , 𝓦             ]
    have hi_eq : 2 ≤ b → pqQ (pqNegInvN (b - 1)) = (1 - (b : ℚ))⁻¹ := fun hb => by
      rw [(hni (by omega)).1, 𝔥            (by omega : 1 ≤ b), 𝒬           , ← inv_neg, neg_sub]
    refine hpa (hpa (hpa (hpa (hs0 a b (by simp only [pqQ, pnVal, 𝒡                   , 𝒬           , 𝔘           , ne_eq, one_ne_zero, not_false_eq_true,
      div_self]) (by omega)) ?hp1g) ?hp2g) ?hp3g) ?hp4g
    case hp1g =>
      by_cases hb2 : 2 ≤ b
      · simp only [hb2, Eq.mpr 𝓐          hb2, ↓reduceIte]
        have hci := pqMul_q (PN.pos (b * (b - 1)), 2) (pqNegInvN (b - 1)) (by omega) (hni (by
          omega)).2
        have hci_v : pqQ (pqMul (PN.pos (b * (b - 1)), 2) (pqNegInvN (b - 1))) =
            (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 * (1 - (b : ℚ))⁻¹ := by
          rw [hci.1, hcb, hi_eq hb2]
        refine hpa (hpa (fun j => ⟨?_, by simp only [pqQ, pnVal, pnZ, 𝒡                   ,
          CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, 𝓋               ,
          and_self]⟩) (hs0 a b hci_v hci.2))
          (hpa ?_ ?_)
        · by_cases he2 : b = 2
          · subst he2; simp only [↓reduceIte, 𝓬           ]
            rcases pqMul_q (PN.pos (2 * (2 - 1)), 2) (eb0PQ (a + 2) j.1)
              (𝔋            1) (heb0 (a + 2) j).2 with ⟨e1, d1⟩
            exact ⟨e1.trans (by rw [hcb, (heb0 (a + 2) j).1]), d1⟩
          · have hf2 : Nat.beq b 2 = false :=
              𝒻.2                 fun hb => he2 (𝒺                     hb)
            simp only [he2, hf2, ↓reduceIte, 𝒰                 ]
            have hm0 := pqMul_q (PN.pos (b - 2), b - 1) _ (by omega)
              (heyn (a + 1) (b - 1) (by omega) j).2
            have hm1 := pqMul_q (PN.pos (b * (b - 1)), 2) _ (by omega) hm0.2
            refine ⟨hm1.1.trans ?_, hm1.2⟩
            rw [hcb, hm0.1, (heyn (a + 1) (b - 1) (by omega) j).1]; congr 1; congr 1
            have h2q : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
            have hne : (b : ℚ) - 1 ≠ 0 := by linarith
            have hne' : (1 : ℚ) - (b : ℚ) ≠ 0 := by linarith
            dsimp only [pqQ, pnVal]
            rw [𝒡                   , 𝒵               , 𝔥            hb2, 𝔥            (by omega : 1 ≤ b), 𝒬           , 𝓦             , div_eq_div_iff hne hne']; ring1
        · by_cases hc : 0 < 7 - a - b
          · simp only [hc, Eq.mpr 𝓏          hc, ↓reduceIte]
            have hm := pqMul_q _ _ hci.2 (hofN (7 - a - b)).2
            exact hps (hm.1.trans (by rw [hci_v, (hofN _).1])) hm.2
              (hety _ _ (by omega) (by omega))
          · have hf : Nat.blt 0 (7 - a - b) = false :=
              𝒻.2                 fun hb => hc (Eq.mp 𝓏          hb)
            simp only [hc, hf, ↓reduceIte, 𝒰                 ]; exact hzr
        · by_cases ha : 0 < a
          · simp only [ha, Eq.mpr 𝓏          ha, ↓reduceIte]
            have hm1 := pqMul_q _ _ hci.2 (hofN a).2
            have hm4 := pqMul_q _ _ hci.2 (hofN 4).2
            have hm2 := pqMul_q _ _ hm4.2 (hofN a).2
            exact hpa (hps (hm1.1.trans (by rw [hci_v, (hofN _).1])) hm1.2
                (hety _ _ (by omega) (by omega)))
              (hps (hm2.1.trans (by rw [hm4.1, hci_v, (hofN 4).1, (hofN a).1]; push_cast; rfl))
                hm2.2 (hety _ _ (by omega) (by omega)))
          · have hf : Nat.blt 0 a = false := 𝒻.2                 fun hb => ha (Eq.mp 𝓏          hb)
            simp only [ha, hf, ↓reduceIte, 𝒰                 ]; exact hzr
      · have hf : Nat.ble 2 b = false := 𝒻.2                 fun hb => hb2 (Eq.mp 𝓐          hb)
        simp only [hb2, hf, ↓reduceIte, 𝒰                 ]; exact hzr
    case hp2g =>
      by_cases hc : 0 < 7 - a - b
      · by_cases hb1 : 0 < b
        · simp only [hc, Eq.mpr 𝓏          hc, Eq.mpr 𝓏          hb1, bAnd, ↓reduceIte]
          exact hpa (hps (by rw [(hofN _).1, 𝓂           ]) (hofN _).2
              (hety _ _ (by omega) (by omega)))
            (hps (by rw [(hofN _).1, 𝓂           ]) (hofN _).2 (hetm _ _))
        · have hb0 : b = 0 := by omega
          subst hb0; have hf0 : Nat.blt 0 0 = false := rfl
          simp only [hc, Eq.mpr 𝓏          hc, hf0, bAnd, 𝒰                 , ↓reduceIte]
          exact fun j => by simp only [pqQ, pnVal, pzPQ, pnZ, 𝒡                   ,
            CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, boPAdd, boPScale, tsub_zero,
            mul_zero, zero_mul, zero_tsub, add_zero, 𝓋               , and_self]
      · have hf : Nat.blt 0 (7 - a - b) = false :=
          𝒻.2                 fun hb => hc (Eq.mp 𝓏          hb)
        simp only [hc, hf, bAnd, ↓reduceIte, 𝒰                 ]; exact hzr
    case hp3g =>
      by_cases ha : 0 < a
      · by_cases hb1 : 0 < b
        · simp only [ha, Eq.mpr 𝓏          ha, Eq.mpr 𝓏          hb1, bAnd, ↓reduceIte]
          exact hpa (hpa (hps (by rw [(hofN _).1, 𝓂           ]) (hofN _).2
                (hety _ _ (by omega) (by omega)))
              (hs0 a b (by rw [(hofN _).1, 𝓂           ]) (hofN _).2))
            (hpa (hps (by rw [(hofN _).1]; push_cast; ring1) (hofN _).2
                (hety _ _ (by omega) (by omega)))
              (hps (by rw [(hofN _).1]; push_cast; ring1) (hofN _).2 (hetm _ _)))
        · have hb0 : b = 0 := by omega
          subst hb0; have hf0 : Nat.blt 0 0 = false := rfl
          simp only [ha, Eq.mpr 𝓏          ha, hf0, bAnd, 𝒰                 , ↓reduceIte]
          exact fun j => by simp only [pqQ, pnVal, pzPQ, pnZ, 𝒡                   ,
            CharP.cast_eq_zero, 𝒶            , 𝒬           , div_one, boPAdd, boPScale, mul_zero,
            zero_add, zero_mul, boPSingle0, add_zero, zero_tsub, 𝓋               , and_self]
      · have hf : Nat.blt 0 a = false := 𝒻.2                 fun hb => ha (Eq.mp 𝓏          hb)
        simp only [ha, hf, bAnd, ↓reduceIte, 𝒰                 ]; exact hzr
    case hp4g =>
      refine hpa (hpa ?_ ?_) ?_
      · by_cases hc2 : 2 ≤ 7 - a - b
        · simp only [hc2, Eq.mpr 𝓐          hc2, ↓reduceIte]; exact hs1 _ _ (hcb _) (by omega)
        · have hf : Nat.ble 2 (7 - a - b) = false :=
            𝒻.2                 fun hb => hc2 (Eq.mp 𝓐          hb)
          simp only [hc2, hf, ↓reduceIte, 𝒰                 ]; exact hzr
      · by_cases ha2 : 2 ≤ a
        · simp only [ha2, Eq.mpr 𝓐          ha2, ↓reduceIte]
          have m8 := pqMul_q (pqOfN 8) (PN.pos (a * (a - 1)), 2) (hofN 8).2 (𝔋            1)
          have m16 := pqMul_q (pqOfN 16) (PN.pos (a * (a - 1)), 2) (hofN 16).2 (𝔋            1)
          exact hpa (hpa (hs1 _ _ (hcb a) (by omega))
              (hs1 _ _ (m8.1.trans (by rw [(hofN 8).1, hcb]; push_cast; rfl)) m8.2))
            (hs1 _ _ (m16.1.trans (by rw [(hofN 16).1, hcb]; push_cast; rfl)) m16.2)
        · have hf : Nat.ble 2 a = false := 𝒻.2                 fun hb => ha2 (Eq.mp 𝓐          hb)
          simp only [ha2, hf, ↓reduceIte, 𝒰                 ]; exact hzr
      · by_cases hca : 0 < 7 - a - b ∧ 0 < a
        · simp only [hca, Eq.mpr 𝓏          hca.1, Eq.mpr 𝓏          hca.2, bAnd, ↓reduceIte,
            and_self]
          exact hpa (hs1 _ _ (by rw [(hofN _).1, 𝓂           ]) (hofN _).2)
            (hs1 _ _ (by rw [(hofN _).1]; push_cast; ring1) (hofN _).2)
        · have hf : bAnd (Nat.blt 0 (7 - a - b)) (Nat.blt 0 a) = false :=
            𝒻.2                 fun hb =>
              hca ⟨Eq.mp 𝓏          (bAnd_l hb), Eq.mp 𝓏          (bAnd_r hb)⟩
          simp only [hca, hf, ↓reduceIte, 𝒰                 ]; exact hzr

private lemma boRank7 : boRank 7 = 17 := rfl
private lemma stepCount7 : stepCount 7 = 84 := rfl
private lemma P_eq_green7 : P = greenSeries 7 := rfl

private lemma sum_fcc7Fin {M : Type} [AddCommMonoid M] (f : Fin (boRank 7) → M) :
    (∑ j : Fin (boRank 7), f j) = ∑ j : Fin 17, f (fcc7Fin j) :=
  Fintype.sum_equiv ⟨fun j => ⟨j.1, Ċ                  j.2 boRank7⟩, fcc7Fin,
    fun _ => rfl, fun _ => rfl⟩ f (fun j => f (fcc7Fin j)) fun _ => rfl

private noncomputable def fcc7A0Q (i j : Fin 17) : ℚ :=
  (((a0Z60.getD i.1 []).getD j.1 0 : ℤ) : ℚ) / 60
private noncomputable def fcc7A1Q (i j : Fin 17) : ℚ :=
  (((a1Z60.getD i.1 []).getD j.1 0 : ℤ) : ℚ) / 60
private noncomputable def fcc7RQ (i j : Fin 17) : ℚ :=
  fcc7A0Q i j + if Nat.beq i.1 j.1 then 1 else 0

private lemma fcc7State_le (i : Fin 17) :
    (boStateAt 7 (fcc7Fin i)).1 + (boStateAt 7 (fcc7Fin i)).2 ≤ 7 ∧
      (boStateAt 7 (fcc7Fin i)).1 % 2 = 0 := by
  have h : allFin 17 (fun i =>
      let p := ((boStates 7).drop i.1).headD (0, 0)
      bAnd (Nat.ble (p.1 + p.2) 7) (Nat.beq (p.1 % 2) 0)) = true := Eq.refl true
  exact ⟨Eq.mp 𝓐          (bAnd_l (allFin_eq h i)), Eq.mp 𝓖          (bAnd_r (allFin_eq h i))⟩

private lemma fcc7A0_eq (i j : Fin 17) : boA0 7 (fcc7Fin i) (fcc7Fin j) = fcc7A0Q i j := by
  have hr := (rowPQ_rel _ _ (fcc7State_le i).1 (fcc7State_le i).2 (fcc7Fin j)).1.1
  have hc := pqEqZ60_q (bAnd_l (allFin_eq (allFin_eq fcc7_A01_chk i) j))
  exact hr.symm.trans hc

private lemma fcc7A1_eq (i j : Fin 17) : boA1 7 (fcc7Fin i) (fcc7Fin j) = fcc7A1Q i j := by
  have hr := (rowPQ_rel _ _ (fcc7State_le i).1 (fcc7State_le i).2 (fcc7Fin j)).2.1
  have hc := pqEqZ60_q (bAnd_r (allFin_eq (allFin_eq fcc7_A01_chk i) j))
  exact hr.symm.trans hc

private lemma fcc7R_eq (i j : Fin 17) :
    boA0 7 (fcc7Fin i) (fcc7Fin j) + (if i = j then (1 : ℚ) else 0) = fcc7RQ i j := by
  rw [fcc7A0_eq, fcc7RQ]; congr 1
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, 𝓬           ]
  · have hv : ¬(Nat.beq i.1 j.1 = true) := fun hb => h (Fin.ext (𝒺                     (by
    exact hb)))
    simp only [h, ↓reduceIte, hv, 𝒰                 ]

private lemma mapCast_getD (xs : List ℤ) (k : ℕ) :
    (xs.map (fun z : ℤ => (z : ℚ))).getD k 0 = ((xs.getD k 0 : ℤ) : ℚ) := by
  induction xs generalizing k with
  | nil => simp only [Ħ           , 𝒥                         , 𝒱              , not_lt_zero,
    not_false_eq_true, getElem?_neg, 𝓨               , 𝒶            ]
  | cons _ _ ih => cases k with | zero => simp only [𝕨            , 𝒥                         , 𝒤               , 𝓙              , lt_add_iff_pos_left, 𝒷                   , zero_le,
    getElem?_pos, 𝓉                     , 𝒾               ] | succ m => simpa only [𝕨            , 𝒥                         , 𝕒                      , 𝔝                ] using ih m

private lemma f0_eq (i : Fin 17) : fcc7PencilF0 i = ((f0Z.getD i.1 0 : ℤ) : ℚ) := by
  rw [← mapCast_getD]; rfl
private lemma f1_eq (i : Fin 17) : fcc7PencilF1 i = ((f1Z.getD i.1 0 : ℤ) : ℚ) := by
  rw [← mapCast_getD]; rfl
private lemma inv0_eq (i : Fin 17) : fcc7ShiftInv0 i = ((inv0Z.getD i.1 0 : ℤ) : ℚ) := by
  rw [← mapCast_getD]; rfl
private lemma gam_eq (b : Fin 13) : fcc7ElimGamma b = ((gamZ.getD b.1 0 : ℤ) : ℚ) := by
  rw [← mapCast_getD]; rfl

private lemma rZ60_q (i j : Fin 17) : ((pnVal (rZ60 i.1 j.1) : ℤ) : ℚ) = 60 * fcc7RQ i j := by
  simp only [rZ60, pnAdd_v, pnGetM, pnOfZ_v, 𝒿           , fcc7RQ, fcc7A0Q, mul_add]
  have h60 : (60 : ℚ) * (((a0Z60.getD i.1 []).getD j.1 0 : ℤ) : ℚ) / 60 =
      (((a0Z60.getD i.1 []).getD j.1 0 : ℤ) : ℚ) := by ring1
  rw [← mul_div_assoc, h60]; congr 1
  cases Nat.beq i.1 j.1 <;> (simp only [↓reduceIte, 𝒰                 , pnVal, pnZ]; norm_num1)

/-- Left invariant pencil relation annihilating every recurrence vector `boVec 7 n`,
and the formal Laplace elimination expressing `U_4(X)` in terms of `schlesingerY`. -/
private lemma fcc7_invariant_pencil :
    (∀ n : ℕ,
      ∑ c : Fin 17, (fcc7ShiftInv0 c + (n : ℚ) * fcc7PencilF1 c) *
        boVec 7 n (fcc7Fin c) = 0) ∧
    ((84 + 12 * PowerSeries.X) *
      (∑ j : Fin 17, PowerSeries.C (boA0 7 (fcc7Fin 4) (fcc7Fin j) +
        if (4 : Fin 17) = j then 1 else 0) * boW 7 (fcc7Fin j)) =
      PowerSeries.X * ∑ b : Fin 13, PowerSeries.C (fcc7ElimGamma b) * schlesingerY b) := by
  have hc0 := fcc7PencilChk_true
  have ha0z : ∀ i j : Fin 17, (((a0Z60.getD i.1 []).getD j.1 0 : ℤ) : ℚ) =
      60 * boA0 7 (fcc7Fin i) (fcc7Fin j) := fun i j => by
    rw [fcc7A0_eq]; dsimp only [fcc7A0Q]; ring1
  have ha1z : ∀ i j : Fin 17, (((a1Z60.getD i.1 []).getD j.1 0 : ℤ) : ℚ) =
      60 * boA1 7 (fcc7Fin i) (fcc7Fin j) := fun i j => by
    rw [fcc7A1_eq]; dsimp only [fcc7A1Q]; ring1
  have hp1 : ∀ j, ∑ i : Fin 17, fcc7PencilF0 i * boA0 7 (fcc7Fin i) (fcc7Fin j) =
      -5 * fcc7PencilF0 j := fun j => by
    have h := pnEq_q (allFin_eq (bAnd_l hc0) j)
    simp only [pnSum_q, pnMul_v, pnGetM, pnOfZ_v, 𝒳           , 𝓹           , 𝔔             ,
      ← f0_eq, ha0z, show ∀ a b : ℚ, a * (60 * b) = 60 * (a * b) from fun _ _ => by ring1,
      ← 𝒢             ] at h
    linarith
  have hc1 := bAnd_r hc0
  have hp2 : ∀ j, ∑ i : Fin 17, fcc7PencilF1 i * boA1 7 (fcc7Fin i) (fcc7Fin j) =
      -16 * fcc7PencilF1 j := fun j => by
    have h := pnEq_q (allFin_eq (bAnd_l hc1) j)
    simp only [pnSum_q, pnMul_v, pnGetM, pnOfZ_v, 𝒳           , 𝓹           , 𝔔             ,
      ← f1_eq, ha1z, show ∀ a b : ℚ, a * (60 * b) = 60 * (a * b) from fun _ _ => by ring1,
      ← 𝒢             ] at h
    linarith
  have hc2 := bAnd_r hc1
  have hp3 : ∀ j, ∑ i : Fin 17, (fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j) +
      fcc7PencilF1 i * (boA0 7 (fcc7Fin i) (fcc7Fin j) + if i = j then 1 else 0)) =
      -5 * fcc7PencilF1 j - 16 * fcc7PencilF0 j := fun j => by
    have h := pnEq_q (allFin_eq (bAnd_l hc2) j)
    simp only [pnSum_q, pnAdd_v, pnMul_v, pnGetM, pnOfZ_v, 𝒿           , 𝖑           , 𝒳           , 𝓹           , 𝔔             , rZ60_q, ← f0_eq, ← f1_eq, ha1z, ← fcc7R_eq,
      show ∀ a b c d : ℚ, a * (60 * b) + c * (60 * d) = 60 * (a * b + c * d)
        from fun _ _ _ _ => by ring1, ← 𝒢             ] at h
    linarith
  have hc3 := bAnd_r hc2
  have hinv : ∀ j, fcc7ShiftInv0 j =
      (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) + 6 * fcc7PencilF1 j :=
    fun j => by
      have h := pnEq_q (allFin_eq (bAnd_l hc3) j)
      simp only [pnAdd_v, pnSum_q, pnMul_v, pnGetM, pnOfZ_v, 𝒿           , 𝒳           , 𝔔             , ← f0_eq, ← f1_eq, ← inv0_eq, ha1z,
        show ∀ a b : ℚ, a * (60 * b) = 60 * (a * b) from fun _ _ => by ring1,
        ← 𝒢             ] at h
      linarith
  have hc4 := bAnd_r hc3
  have hr4 : ∀ j, boA0 7 (fcc7Fin 4) (fcc7Fin j) + (if (4 : Fin 17) = j then 1 else 0) =
      -2 * fcc7PencilF0 j := fun j => by
    have h := pnEq_q (allFin_eq (bAnd_l hc4) j)
    have hr : ((pnVal (rZ60 4 j.1) : ℤ) : ℚ) = 60 * fcc7RQ 4 j := rZ60_q 4 j
    simp only [pnOfZ_v, 𝒳           , 𝓹           , 𝔔             , ← f0_eq] at h
    rw [← fcc7R_eq] at hr; linarith
  have hgam : ∀ j, -2 * ((∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) +
      5 * fcc7PencilF1 j) =
      -12 * (boA0 7 (fcc7Fin 4) (fcc7Fin j) + if (4 : Fin 17) = j then 1 else 0) +
      ∑ b : Fin 13, fcc7ElimGamma b * (boA0 7 (fcc7Fin (schlesingerIdx b)) (fcc7Fin j) +
        if schlesingerIdx b = j then 1 else 0) := fun j => by
    have h := pnEq_q (allFin_eq (bAnd_r hc4) j)
    have hr : ((pnVal (rZ60 4 j.1) : ℤ) : ℚ) =
        60 * (boA0 7 (fcc7Fin 4) (fcc7Fin j) + if (4 : Fin 17) = j then 1 else 0) := by
      rw [fcc7R_eq]; exact rZ60_q 4 j
    simp only [pnAdd_v, pnSum_q, pnMul_v, pnGetM, pnOfZ_v, 𝒿           , 𝒳           , 𝓹           , 𝔔             , hr, fun b => rZ60_q (schlesingerIdx b) j,
      ← f0_eq, ← f1_eq, ← gam_eq, ha1z, ← fcc7R_eq,
      show ∀ a b : ℚ, a * (60 * b) = 60 * (a * b) from fun _ _ => by ring1,
      ← 𝒢             ] at h
    linarith
  rcases boVec_matrix_recurrence 7 (by omega) with ⟨hw0, _, hwr⟩
  have hrec17 : ∀ (n : ℕ) (g : Fin 17 → ℚ),
      (∑ j : Fin 17, (((n + 1 : ℕ) : ℚ) * g j -
        ∑ i : Fin 17, g i * boA0 7 (fcc7Fin i) (fcc7Fin j)) * boVec 7 (n + 1) (fcc7Fin j)) =
      ((n + 1 : ℕ) : ℚ) * ∑ j : Fin 17,
        (∑ i : Fin 17, g i * boA1 7 (fcc7Fin i) (fcc7Fin j)) * boVec 7 n (fcc7Fin j) := by
    intro n g
    have h := 𝒞                rfl fun i (_ : i ∈ 𝒪          ) =>
      congrArg (g i * ·) (hwr n (fcc7Fin i))
    simp only [sum_fcc7Fin] at h
    have hlhs : (∑ i : Fin 17, g i * (((n + 1 : ℕ) : ℚ) * boVec 7 (n + 1) (fcc7Fin i) -
        ∑ j : Fin 17, boA0 7 (fcc7Fin i) (fcc7Fin j) * boVec 7 (n + 1) (fcc7Fin j))) =
        ∑ j : Fin 17, (((n + 1 : ℕ) : ℚ) * g j -
          ∑ i : Fin 17, g i * boA0 7 (fcc7Fin i) (fcc7Fin j)) * boVec 7 (n + 1) (fcc7Fin j) := by
      simp_rw [mul_sub, sub_mul, 𝓀                     , 𝒹             , 𝒢             ]
      congr 1
      · exact 𝒞                rfl fun i _ => by ring1
      · rw [𝒼              ]; exact 𝒞                rfl fun j _ => 𝒞                rfl fun i _ => by ring1
    have hrhs : (∑ i : Fin 17, g i * (((n + 1 : ℕ) : ℚ) *
        ∑ j : Fin 17, boA1 7 (fcc7Fin i) (fcc7Fin j) * boVec 7 n (fcc7Fin j))) =
        ((n + 1 : ℕ) : ℚ) * ∑ j : Fin 17,
          (∑ i : Fin 17, g i * boA1 7 (fcc7Fin i) (fcc7Fin j)) * boVec 7 n (fcc7Fin j) := by
      simp_rw [𝒢             , 𝒹             ]; rw [𝒼              ]
      refine 𝒞                rfl fun j _ => ?_
      rw [𝒢             ]; exact 𝒞                rfl fun i _ => by ring1
    rw [← hlhs, h, hrhs]
  have hf0_step : ∀ n : ℕ, (((n + 1 : ℕ) : ℚ) + 5) *
      (∑ j : Fin 17, fcc7PencilF0 j * boVec 7 (n + 1) (fcc7Fin j)) =
      ((n + 1 : ℕ) : ℚ) * ∑ j : Fin 17,
        (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) *
          boVec 7 n (fcc7Fin j) := fun n => by
    rw [← hrec17 n fcc7PencilF0, 𝒢             ]
    exact 𝒞                rfl fun j _ => by rw [hp1 j]; ring1
  have hS : ∀ n : ℕ, ∑ c : Fin 17, (fcc7ShiftInv0 c + (n : ℚ) * fcc7PencilF1 c) *
      boVec 7 n (fcc7Fin c) = 0 := by
    intro n; induction n with
    | zero =>
      rw [𝒲                           (0 : Fin 17) (𝒦               _)]
      · have h0 : fcc7ShiftInv0 0 = 0 := by rw [inv0_eq]; exact 𝒶            
        simp only [Fin.isValue, h0, CharP.cast_eq_zero, zero_mul, add_zero]
      · intro c _ hc
        have hv : (fcc7Fin c).1 ≠ 0 := fun h => hc (Fin.ext h)
        rw [hw0 (fcc7Fin c), if_neg hv, mul_zero]
    | succ n ih =>
      have h1 := hrec17 n fcc7PencilF1
      have hcoef : ∀ j : Fin 17, ((n + 1 : ℕ) : ℚ) * fcc7PencilF1 j -
          (∑ i : Fin 17, fcc7PencilF1 i * boA0 7 (fcc7Fin i) (fcc7Fin j)) =
          (fcc7ShiftInv0 j + ((n + 1 : ℕ) : ℚ) * fcc7PencilF1 j) + 16 * fcc7PencilF0 j := by
        intro j
        have h3 := hp3 j; rw [𝒧                     ] at h3
        have hr : (∑ i : Fin 17, fcc7PencilF1 i *
            (boA0 7 (fcc7Fin i) (fcc7Fin j) + if i = j then 1 else 0)) =
            (∑ i : Fin 17, fcc7PencilF1 i * boA0 7 (fcc7Fin i) (fcc7Fin j)) + fcc7PencilF1 j := by
          simp only [mul_add, 𝒧                     , mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', 𝒦              , ↓reduceIte]
        rw [hr] at h3; have hi := hinv j; linarith
      have h1r : (∑ j : Fin 17, (∑ i : Fin 17, fcc7PencilF1 i *
          boA1 7 (fcc7Fin i) (fcc7Fin j)) * boVec 7 n (fcc7Fin j)) =
          -16 * ∑ j : Fin 17, fcc7PencilF1 j * boVec 7 n (fcc7Fin j) := by
        simp_rw [hp2, mul_assoc, ← 𝒢             ]
      simp_rw [hcoef, add_mul, 𝒧                     ] at h1; rw [h1r] at h1
      have h1' : (∑ x : Fin 17, (fcc7ShiftInv0 x + ((n + 1 : ℕ) : ℚ) * fcc7PencilF1 x) *
          boVec 7 (n + 1) (fcc7Fin x)) +
          16 * (∑ x : Fin 17, fcc7PencilF0 x * boVec 7 (n + 1) (fcc7Fin x)) =
          -16 * ((n + 1 : ℕ) : ℚ) * ∑ x : Fin 17, fcc7PencilF1 x * boVec 7 n (fcc7Fin x) := by
        have h16 : (∑ x : Fin 17, 16 * fcc7PencilF0 x * boVec 7 (n + 1) (fcc7Fin x)) =
            16 * ∑ x : Fin 17, fcc7PencilF0 x * boVec 7 (n + 1) (fcc7Fin x) := by
          simp_rw [mul_assoc, ← 𝒢             ]
        simp only [add_mul, 𝒧                     ] at h1 ⊢; rw [h16] at h1; linarith
      have hcomb : (((n + 1 : ℕ) : ℚ) + 5) *
          (∑ x : Fin 17, (fcc7ShiftInv0 x + ((n + 1 : ℕ) : ℚ) * fcc7PencilF1 x) *
            boVec 7 (n + 1) (fcc7Fin x)) =
          -16 * ((n + 1 : ℕ) : ℚ) *
            ∑ x : Fin 17, (fcc7ShiftInv0 x + (n : ℚ) * fcc7PencilF1 x) *
              boVec 7 n (fcc7Fin x) := by
        have hf := hf0_step n
        have hsn : (∑ x : Fin 17, (fcc7ShiftInv0 x + (n : ℚ) * fcc7PencilF1 x) *
            boVec 7 n (fcc7Fin x)) =
            (∑ x : Fin 17, (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin x)) *
              boVec 7 n (fcc7Fin x)) +
            ((n : ℚ) + 6) * ∑ x : Fin 17, fcc7PencilF1 x * boVec 7 n (fcc7Fin x) := by
          rw [𝒢             , ← 𝒧                     ]
          exact 𝒞                rfl fun x _ => by rw [hinv x]; ring1
        rw [hsn]
        set A := ∑ x : Fin 17, (fcc7ShiftInv0 x + ((n + 1 : ℕ) : ℚ) * fcc7PencilF1 x) *
          boVec 7 (n + 1) (fcc7Fin x)
        set B := ∑ x : Fin 17, fcc7PencilF0 x * boVec 7 (n + 1) (fcc7Fin x)
        set C := ∑ x : Fin 17, (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin x)) *
          boVec 7 n (fcc7Fin x)
        set E := ∑ x : Fin 17, fcc7PencilF1 x * boVec 7 n (fcc7Fin x)
        have e1 : (((n + 1 : ℕ) : ℚ) + 5) * A =
            (((n + 1 : ℕ) : ℚ) + 5) * (-16 * B - 16 * ((n + 1 : ℕ) : ℚ) * E) := by
          congr 1; linarith
        have e2 : (((n + 1 : ℕ) : ℚ) + 5) * (-16 * B) = -16 * (((n + 1 : ℕ) : ℚ) * C) := by
          rw [← hf]; ring1
        rw [e1, sub_eq_add_neg, mul_add, e2]; push_cast; ring1
      rw [ih, mul_zero] at hcomb
      have hpos : (((n + 1 : ℕ) : ℚ) + 5) ≠ 0 :=
        ne_of_gt (by have : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := 𝕞               _; linarith)
      exact (mul_eq_zero.1 hcomb).resolve_left hpos
  refine ⟨hS, ?_⟩
  ext m
  have h84 : ((84 : PowerSeries ℚ)) = PowerSeries.C 84 := by symm; exact map_ofNat PowerSeries.C _
  have h12 : ((12 : PowerSeries ℚ)) = PowerSeries.C 12 := by symm; exact map_ofNat PowerSeries.C _
  rw [h84, h12, add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, map_sum, PowerSeries.coeff_C_mul,
      boW, PowerSeries.coeff_mk, pow_zero, div_one, hr4]
    rw [𝒲                           (0 : Fin 17) (𝒦               _)]
    · have h0 : fcc7PencilF0 0 = 0 := by rw [f0_eq]; exact 𝒶            
      simp only [Fin.isValue, h0, mul_zero, zero_mul]
    · intro j _ hj
      have hv : (fcc7Fin j).1 ≠ 0 := fun h => hj (Fin.ext h)
      rw [hw0 (fcc7Fin j), if_neg hv, mul_zero]
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul, map_sum, PowerSeries.coeff_C_mul, schlesingerY, boW,
      PowerSeries.coeff_mk, stepCount7, 𝓦             ]
    have hsn := hS n
    have hsn' : (∑ j : Fin 17, (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) *
        boVec 7 n (fcc7Fin j)) =
        -((n : ℚ) + 6) * ∑ j : Fin 17, fcc7PencilF1 j * boVec 7 n (fcc7Fin j) := by
      have : (∑ j : Fin 17, (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) *
          boVec 7 n (fcc7Fin j)) +
          ((n : ℚ) + 6) * ∑ j : Fin 17, fcc7PencilF1 j * boVec 7 n (fcc7Fin j) = 0 := by
        rw [← hsn, 𝒢             , ← 𝒧                     ]
        exact 𝒞                rfl fun j _ => by rw [hinv j]; ring1
      linarith
    have hf0n : (∑ j : Fin 17, fcc7PencilF0 j * boVec 7 (n + 1) (fcc7Fin j)) =
        -((n : ℚ) + 1) * ∑ j : Fin 17, fcc7PencilF1 j * boVec 7 n (fcc7Fin j) := by
      have hf := hf0_step n; rw [hsn'] at hf
      have hne : (((n + 1 : ℕ) : ℚ) + 5) ≠ 0 :=
        ne_of_gt (by have : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := 𝕞               _; linarith)
      apply mul_left_cancel₀ hne; rw [hf]; push_cast; ring1
    have h1 : 84 * (∑ x : Fin 17, (boA0 7 (fcc7Fin 4) (fcc7Fin x) +
        if (4 : Fin 17) = x then 1 else 0) * (boVec 7 (n + 1) (fcc7Fin x) / 84 ^ (n + 1))) =
        (-2 * ∑ x : Fin 17, fcc7PencilF0 x * boVec 7 (n + 1) (fcc7Fin x)) / 84 ^ n := by
      simp only [pow_succ', div_eq_mul_inv, 𝒢             , 𝒹             ]
      refine 𝒞                rfl fun x _ => ?_
      rw [hr4 x, mul_inv]; norm_num1; ring1
    have hrhs : (∑ x : Fin 13, fcc7ElimGamma x * ∑ j : Fin 17,
        (boA0 7 (fcc7Fin (schlesingerIdx x)) (fcc7Fin j) +
          if schlesingerIdx x = j then 1 else 0) * (boVec 7 n (fcc7Fin j) / 84 ^ n)) =
        12 * (∑ x : Fin 17, (boA0 7 (fcc7Fin 4) (fcc7Fin x) +
          if (4 : Fin 17) = x then 1 else 0) * (boVec 7 n (fcc7Fin x) / 84 ^ n)) +
        (-2 * ∑ j : Fin 17, ((∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) +
          5 * fcc7PencilF1 j) * boVec 7 n (fcc7Fin j)) / 84 ^ n := by
      simp_rw [𝒢             , ← mul_assoc]; rw [𝒼              ]
      trans ∑ j : Fin 17, (12 * ((boA0 7 (fcc7Fin 4) (fcc7Fin j) + if (4 : Fin 17) = j then 1
        else 0) * (boVec 7 n (fcc7Fin j) / 84 ^ n)) + (-2 * (((∑ i : Fin 17, fcc7PencilF0 i *
          boA1 7 (fcc7Fin i) (fcc7Fin j)) + 5 * fcc7PencilF1 j) * boVec 7 n (fcc7Fin j))) * (84
            ^ n)⁻¹)
      swap
      · rw [𝒧                     , ← 𝒹             , ← div_eq_mul_inv]
        congr 1
        · exact 𝒞                rfl fun _ _ => by ring1
        · congr 1; exact 𝒞                rfl fun _ _ => by ring1
      refine 𝒞                rfl fun j _ => ?_
      rw [← 𝒹             ]; have hg := hgam j; simp only [div_eq_mul_inv]
      calc (∑ i : Fin 13, fcc7ElimGamma i *
            (boA0 7 (fcc7Fin (schlesingerIdx i)) (fcc7Fin j) +
              if schlesingerIdx i = j then 1 else 0)) * (boVec 7 n (fcc7Fin j) * (84 ^ n)⁻¹)
          = (12 * (boA0 7 (fcc7Fin 4) (fcc7Fin j) + if (4 : Fin 17) = j then 1 else 0) -
              2 * ((∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) +
                5 * fcc7PencilF1 j)) * (boVec 7 n (fcc7Fin j) * (84 ^ n)⁻¹) := by
              congr 1; linarith
        _ = _ := by ring1
    rw [h1, hrhs, hf0n, add_comm (12 * _)]; congr 1; congr 1
    have hfn : (∑ j : Fin 17, ((∑ i : Fin 17, fcc7PencilF0 i *
        boA1 7 (fcc7Fin i) (fcc7Fin j)) + 5 * fcc7PencilF1 j) * boVec 7 n (fcc7Fin j)) =
        (∑ j : Fin 17, (∑ i : Fin 17, fcc7PencilF0 i * boA1 7 (fcc7Fin i) (fcc7Fin j)) *
          boVec 7 n (fcc7Fin j)) +
        5 * ∑ j : Fin 17, fcc7PencilF1 j * boVec 7 n (fcc7Fin j) := by
      rw [𝒢             , ← 𝒧                     ]
      exact 𝒞                rfl fun _ _ => by ring1
    rw [hfn, hsn']; ring1

private noncomputable def evalFac (fs : List (ℤ × ℤ × List ℤ × List ℤ)) (i j : ℕ) : ℚ :=
  fs.foldr (fun t ac => ((t.1 : ℚ) / (t.2.1 : ℚ)) * ((t.2.2.1.getD i 0 : ℤ) : ℚ) *
    ((t.2.2.2.getD j 0 : ℤ) : ℚ) + ac) 0

private noncomputable def hinfQ (i : Fin 17) (b : Fin 13) : ℚ := evalFac hinfFac i.1 b.1
private noncomputable def c62Q (i : Fin 17) (b : Fin 13) : ℚ := evalFac c62Fac i.1 b.1
private noncomputable def ckQ (k : Fin 12) (i : Fin 17) (b : Fin 13) : ℚ :=
  evalFac (ckFacData.getD k.1 []) i.1 b.1
private noncomputable def b1Q (i j : Fin 17) : ℚ := fcc7A1Q i j / 84
private noncomputable def imrB (r : ℚ) (i j : Fin 17) : ℚ :=
  (if Nat.beq i.1 j.1 then 1 else 0) - r * b1Q i j
private noncomputable def j13Q (i : Fin 17) (b : Fin 13) : ℚ :=
  if Nat.beq i.1 (schlesingerIdx b).1 then 1 else 0
private noncomputable def e4gQ (i : Fin 17) (b : Fin 13) : ℚ :=
  if Nat.beq i.1 4 then fcc7ElimGamma b else 0

private lemma facZ_scale {D : ℕ} {z : ℤ} (hp : pnIsPos (pnOfZ z) = true)
    (hd : Nat.beq (Nat.mul (Nat.div D z.toNat) z.toNat) D = true) (n : ℤ) :
    (((Nat.div D z.toNat : ℕ) : ℚ) * (n : ℚ)) = (D : ℚ) * ((n : ℚ) / (z : ℚ)) := by
  have hz : 0 < z := by simpa only [pnOfZ_v] using pnIsPos_v hp
  have hzc : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hz)
  have hz0 : (z : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hz)
  have hmul : ((Nat.div D z.toNat : ℕ) : ℚ) * (z : ℚ) = (D : ℚ) := by
    rw [← hzc]; exact_mod_cast 𝒺                     hd
  rw [← mul_div_assoc, eq_div_iff hz0, mul_right_comm, hmul]

private lemma facPN_q (D : ℕ) :
    ∀ (fs : List (ℤ × ℤ × List ℤ × List ℤ)), facZOk D fs = true →
      ∀ i j : ℕ, ((pnVal (facPN D fs i j) : ℤ) : ℚ) = (D : ℚ) * evalFac fs i j
  | [], _, _, _ => by simp only [pnVal, facPN, 𝒥                         , pnZ, 𝓓             , 𝒡                   , CharP.cast_eq_zero, 𝒶            , evalFac, mul_zero]
  | t :: ts, hok, i, j => by
    have hsc := facZ_scale (bAnd_l hok) (bAnd_l (bAnd_r hok)) t.1
    rw [facPN, evalFac, 𝓑              , 𝓑              ]
    change ((pnVal (pnForce (pnAdd _ (facPN D ts i j))) : ℤ) : ℚ) =
      (D : ℚ) * (_ + evalFac ts i j)
    simp only [pnForce_v, pnAdd_v, pnMul_v, pnMulN_v, pnOfZ_v, 𝒿           , 𝒳           , 𝒵               , mul_add]
    rw [facPN_q D ts (bAnd_r (bAnd_r hok)) i j, hsc]; ring1

private lemma evalDot_q (D : ℕ) (m : Fin 17 → PN) :
    ∀ (fs : List (ℤ × ℤ × List ℤ × List ℤ)), facZOk D fs = true → ∀ b : ℕ,
      ((pnVal (evalDot (facDot D m fs) b) : ℤ) : ℚ) =
        (D : ℚ) * ∑ j : Fin 17, ((pnVal (m j) : ℤ) : ℚ) * evalFac fs j.1 b
  | [], _, _ => by simp only [pnVal, evalDot, 𝒥                         , pnZ, facDot, 𝓓             , 𝒡                   , CharP.cast_eq_zero, 𝒶            , evalFac, mul_zero, 𝒴                    ]
  | t :: ts, hok, b => by
    have hsc := facZ_scale (bAnd_l hok) (bAnd_l (bAnd_r hok)) t.1
    have htl : ∀ x : PN, evalDot (match x with
        | PN.pos a => (PN.pos a, t.2.2.2) :: facDot D m ts
        | PN.neg a => (PN.neg a, t.2.2.2) :: facDot D m ts) b =
        pnForce (pnAdd (pnMul x (pnOfZ (t.2.2.2.getD b 0))) (evalDot (facDot D m ts) b)) := by
      intro x; cases x <;> rfl
    simp only [facDot, htl, pnForce_v, pnAdd_v, pnMul_v, pnMulN_v, pnOfZ_v, 𝒿           , 𝒳           , 𝒵               , pnSum_q, evalDot_q D m ts (bAnd_r (bAnd_r hok)) b,
      evalFac, 𝓑              , mul_add, 𝒧                     ]
    refine congrArg (· + _) ?_
    rw [hsc, 𝒢             , 𝒢             , 𝒹             ]
    exact 𝒞                rfl fun j _ => by ring1

private lemma matFacPN_q (m : Fin 17 → PN) (q : Fin 17 → ℚ) (D : ℚ) (hD : D ≠ 0)
    (hm : ∀ j, q j = ((pnVal (m j) : ℤ) : ℚ) / D) :
    ∀ (fs : List (ℤ × ℤ × List ℤ × List ℤ)), matFacPN m fs = true →
      ∀ b : ℕ, ∑ j : Fin 17, q j * evalFac fs j.1 b = 0
  | [], _, _ => by simp only [evalFac, 𝒥                         , 𝓓             , mul_zero, 𝒴                    ]
  | t :: ts, hok, b => by
    have hts := matFacPN_q m q D hD hm ts (bAnd_r hok) b
    unfold evalFac at hts ⊢
    simp only [𝓑              , mul_add, 𝒧                     ]
    rw [hts, add_zero]
    have hz : (∑ j : Fin 17, ((pnVal (m j) : ℤ) : ℚ) * (t.2.2.1.getD j.1 0 : ℚ)) = 0 := by
      have h0 := pnIsZ_v (bAnd_l hok)
      have h1 : ((pnVal (pnSum 17 fun j =>
          pnMul (m j) (pnOfZ (t.2.2.1.getD j.1 0))) : ℤ) : ℚ) = 0 := by rw [h0]; rfl
      rw [pnSum_q] at h1; simpa only [pnMul_v, pnOfZ_v, 𝒳           ] using h1
    have hfac : (∑ j : Fin 17, q j * ((t.1 : ℚ) / (t.2.1 : ℚ) *
        ((t.2.2.1.getD j.1 0 : ℚ) * (t.2.2.2.getD b 0 : ℚ)))) =
        ((t.1 : ℚ) / (t.2.1 : ℚ) * (t.2.2.2.getD b 0 : ℚ) / D) *
          ∑ j : Fin 17, ((pnVal (m j) : ℤ) : ℚ) * (t.2.2.1.getD j.1 0 : ℚ) := by
      rw [𝒢             ]; refine 𝒞                rfl fun j _ => ?_
      rw [hm j]; simp only [div_eq_mul_inv]; ring1
    simp_rw [mul_assoc]; rw [hfac, hz, mul_zero]

private lemma pnBuild_get : ∀ (n : ℕ) (f : Fin n → PN) (j : Fin n),
    (pnBuild n f).getD j.1 pnZ = f j
  | 0, _, j => Fin.elim0 j
  | k + 1, f, ⟨0, _⟩ => by simp only [pnBuild, pnCons_eq, 𝒥                         , 𝒤               , lt_add_iff_pos_left, 𝒷                   , zero_le, getElem?_pos, 𝓉                     , 𝒾               , Fin.zero_eta]
  | k + 1, f, ⟨j + 1, hj⟩ => by
    simp only [pnBuild, pnCons_eq, 𝔃        , 𝕒                      ]
    exact pnBuild_get k (fun i => f i.succ) ⟨j, 𝔛                      hj⟩

private lemma fcc7SchBridge :
    (∀ i b, ∑ j : Fin 17, b1Q i j * hinfQ j b = 0) ∧
    (∀ k : Fin 12, k ≠ 6 → ∀ i b, ∑ j : Fin 17, imrB (landauPoles7 k) i j * ckQ k j b = 0) ∧
    (∀ i b, ∑ j : Fin 17, imrB (-7) i j * c62Q j b = 0) ∧
    (∀ i b, (∑ j : Fin 17, imrB (-7) i j * ckQ 6 j b) - (∑ j : Fin 17, b1Q i j * c62Q j b) =
      -(7 / 12) * e4gQ i b) ∧
    (∀ i b, hinfQ i b - (∑ j : Fin 17, b1Q i j * ∑ k : Fin 12, ckQ k j b) =
      j13Q i b + (1 / 12) * e4gQ i b) ∧
    (∀ a b, ∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * c62Q j b = 0) ∧
    (∀ k a b, ∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * ckQ k j b =
      landauPoles7 k * schlesingerResidue k a b) ∧
    (∀ a b, (∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * hinfQ j b) -
      (if Nat.beq a.1 b.1 then 1 else 0) =
      schlesingerResidue0 a b + ∑ k : Fin 12, schlesingerResidue k a b) ∧
    (∀ (t : Fin 3) (j : Fin 17), fcc7RQ ⟨t.1 + 1, by omega⟩ j = 0) ∧
    (∀ j : Fin 17, fcc7RQ 0 j = if j = 0 then 1 else 0) ∧
    (∀ k : Fin 12, (landauPoleDen7 k : ℚ) ≠ 0) := by
  have fo := fcc7FacOk
  have fck6 := bAnd_l fo; have fc62 := bAnd_l (bAnd_r fo)
  have fmk6 := bAnd_l (bAnd_r (bAnd_r fo))
  have fo3 := bAnd_r (bAnd_r (bAnd_r fo))
  have fhi0 := bAnd_l fo3; have fck0 := bAnd_l (bAnd_r fo3)
  have fo5 := bAnd_r (bAnd_r fo3)
  have fhi1 := bAnd_l fo5; have fmk1 := bAnd_l (bAnd_r fo5)
  have fo7 := bAnd_r (bAnd_r fo5)
  have pck := bAnd_l fo7; have pmk := bAnd_l (bAnd_r fo7)
  have qdp : ∀ k : Fin 12, (landauPoleDen7 k : ℚ) ≠ 0 := fun k => ne_of_gt (by
    have h := pnIsPos_v (allFin_eq (bAnd_r (bAnd_r fo7)) k); rw [pnOfZ_v] at h; exact_mod_cast h)
  have ha1 : ∀ i j : Fin 17, ((pnVal (pnGetM a1Z60 i.1 j.1) : ℤ) : ℚ) = 5040 * b1Q i j :=
    fun i j => by simp only [pnGetM, 𝒥                         , pnOfZ_v, b1Q, fcc7A1Q]; ring1
  have himr : ∀ (pn qd : PN) (i j : Fin 17), (pnVal qd : ℚ) ≠ 0 →
      ((pnVal (imrPN pn qd i.1 j.1) : ℤ) : ℚ) =
        5040 * (pnVal qd : ℚ) * imrB ((pnVal pn : ℚ) / (pnVal qd : ℚ)) i j :=
    fun pn qd i j hqd => by
      unfold imrPN imrB
      cases Nat.beq i.1 j.1 <;>
        simp only [↓reduceIte, 𝒰                 , pnAdd_v, pnNeg_v, pnMul_v, pnMulN_v, 𝒿           , 𝓹           , 𝒳           , 𝒵               , ha1] <;>
        simp only [div_eq_mul_inv]
      · rw [show 5040 * (pnVal qd : ℚ) * (0 - (pnVal pn : ℚ) * ((pnVal qd : ℚ))⁻¹ * b1Q i j) =
            -(5040 * (pnVal pn : ℚ) * b1Q i j * (((pnVal qd : ℚ))⁻¹ * (pnVal qd : ℚ))) by ring1,
          inv_mul_cancel₀ hqd]; ring1
      · rw [show 5040 * (pnVal qd : ℚ) * (1 - (pnVal pn : ℚ) * ((pnVal qd : ℚ))⁻¹ * b1Q i j) =
            5040 * (pnVal qd : ℚ) - 5040 * (pnVal pn : ℚ) * b1Q i j *
              (((pnVal qd : ℚ))⁻¹ * (pnVal qd : ℚ)) by ring1,
          inv_mul_cancel₀ hqd]; ring1
  have himr7 : ∀ i j : Fin 17,
      ((pnVal (imrPN (PN.neg 7) (PN.pos 1) i.1 j.1) : ℤ) : ℚ) = 5040 * imrB (-7) i j :=
    fun i j => by
      have h := himr (PN.neg 7) (PN.pos 1) i j (by dsimp only [pnVal]; norm_num1)
      dsimp only [pnVal] at h; norm_num1 at h; exact h
  have hrz : ∀ i j : Fin 17, ((pnVal (rZPN i.1 j.1) : ℤ) : ℚ) = 60 * fcc7RQ i j := fun i j => by
    unfold rZPN fcc7RQ fcc7A0Q
    by_cases hij : i = j
    · subst hij; rw [if_pos (𝓬            _), if_pos (𝓬            _), pnAdd_v, pnGetM, pnOfZ_v]
      dsimp only [pnVal]; push_cast; ring1
    · have hf : Nat.beq i.1 j.1 = false :=
        𝒻.2                 fun hb => hij (Fin.ext (𝒺                     hb))
      simp only [hf, 𝒰                 , ↓reduceIte, pnGetM, 𝒥                         , pnOfZ_v,
        add_zero]; ring1
  have c1 := fcc7SchChk1_true; have c2 := fcc7SchChk2_true
  have s1 : ∀ i b, ∑ j : Fin 17, b1Q i j * hinfQ j b = 0 := fun i b =>
    matFacPN_q _ (b1Q i) 5040 (by norm_num1) (fun j => by rw [ha1]; ring1)
      hinfFac (allFin_eq (bAnd_l c1) i) b.1
  have s2 : ∀ k : Fin 12, k ≠ 6 → ∀ i b,
      ∑ j : Fin 17, imrB (landauPoles7 k) i j * ckQ k j b = 0 := fun k hk i b => by
    have hk0 := allFin_eq (bAnd_l (bAnd_r c1)) k
    rw [show Nat.beq k.1 6 = false from
      𝒻.2                 fun hb => hk (Fin.ext (𝒺                     hb))] at hk0
    have hqd := qdp k
    refine matFacPN_q _ (imrB (landauPoles7 k) i) (5040 * (landauPoleDen7 k : ℚ))
      (mul_ne_zero (by norm_num1) hqd) (fun j => ?_) _ (allFin_eq hk0 i) b.1
    rw [himr _ _ i j (by simpa only [pnOfZ_v] using hqd)]
    simp only [pnOfZ_v, landauPoles7]
    exact (mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num1) hqd)).symm
  have s3 : ∀ i b, ∑ j : Fin 17, imrB (-7) i j * c62Q j b = 0 := fun i b =>
    matFacPN_q _ (imrB (-7) i) 5040 (by norm_num1) (fun j => by rw [himr7]; ring1)
      c62Fac (allFin_eq (bAnd_l (bAnd_r (bAnd_r c1))) i) b.1
  have s4 : ∀ i b, (∑ j : Fin 17, imrB (-7) i j * ckQ 6 j b) -
      (∑ j : Fin 17, b1Q i j * c62Q j b) = -(7 / 12) * e4gQ i b := fun i b => by
    have h := pnEq_q (allFin_eq (allFin_eq (bAnd_l (bAnd_r (bAnd_r (bAnd_r c1)))) i) b)
    simp only [pnAdd_v, pnNeg_v, 𝒿           , 𝓹           , evalDot_q _ _ _ fck6,
      evalDot_q _ _ _ fc62, himr7, ha1] at h
    change (schD6 : ℚ) * (∑ j : Fin 17, 5040 * imrB (-7) i j * ckQ 6 j b) +
      -((schD6 : ℚ) * ∑ j : Fin 17, 5040 * b1Q i j * c62Q j b) = _ at h
    simp_rw [mul_assoc (5040 : ℚ), ← 𝒢             ] at h
    have hrhs : ((pnVal (if Nat.beq i.1 4 then
        pnMul (PN.neg (Nat.mul 2940 schD6)) (pnOfZ (gamZ.getD b.1 0))
        else pnZ) : ℤ) : ℚ) = (schD6 : ℚ) * (5040 * (-(7 / 12) * e4gQ i b)) := by
      unfold e4gQ; cases Nat.beq i.1 4
      · simp only [𝒰                 , ↓reduceIte, pnZ, pnVal, schD6]; push_cast; ring1
      · rw [if_pos rfl, if_pos rfl, pnMul_v, pnOfZ_v]; dsimp only [pnVal, schD6, 𝔗         ]
        rw [𝒳           , 𝓹           , 𝒡                   , 𝓂           , 𝓦             , 𝓦             , ← gam_eq]; ring1
    rw [hrhs] at h; dsimp only [schD6] at h; norm_num1 at h; linarith
  have s5 : ∀ i b, hinfQ i b - (∑ j : Fin 17, b1Q i j * ∑ k : Fin 12, ckQ k j b) =
      j13Q i b + (1 / 12) * e4gQ i b := fun i b => by
    have h := pnEq_q (allFin_eq (allFin_eq (bAnd_r (bAnd_r (bAnd_r (bAnd_r c1)))) b) i)
    simp only [pnAdd_v, pnNeg_v, pnMulN_v, 𝒿           , 𝓹           , 𝒳           , 𝒵               , facPN_q _ _ fhi0, pnSum_q, pnMul_v, pnBuild_get, ha1] at h
    have hsk : ∀ j : Fin 17, (∑ k : Fin 12,
        ((pnVal (facPN schD0 (ckFacData.getD k.1 []) j.1 b.1) : ℤ) : ℚ)) =
        (schD0 : ℚ) * ∑ k : Fin 12, ckQ k j b := fun j => by
      rw [𝒢             ]; exact 𝒞                rfl fun k _ => facPN_q _ _ (allFin_eq fck0 k) _ _
    simp_rw [hsk] at h
    have hsm : (∑ j : Fin 17, 5040 * b1Q i j * ((schD0 : ℚ) * ∑ k : Fin 12, ckQ k j b)) =
        5040 * (schD0 : ℚ) * ∑ j : Fin 17, b1Q i j * ∑ k : Fin 12, ckQ k j b := by
      rw [𝒢             ]; exact 𝒞                rfl fun _ _ => by ring1
    rw [hsm] at h; change 5040 * ((schD0 : ℚ) * hinfQ i b) + _ = _ at h
    have hr1 : ((pnVal (if Nat.beq i.1 (schlesingerIdx b).1 then PN.pos (Nat.mul 5040 schD0)
        else pnZ) : ℤ) : ℚ) = 5040 * (schD0 : ℚ) * j13Q i b := by
      unfold j13Q; cases Nat.beq i.1 (schlesingerIdx b).1 <;>
        simp only [↓reduceIte, 𝒰                 , pnZ, pnVal, schD0, 𝔗         , 𝒡                   , 𝓂           , 𝓦             , CharP.cast_eq_zero] <;> ring1
    have hr2 : ((pnVal (if Nat.beq i.1 4 then
        pnMulN (Nat.mul 420 schD0) (pnOfZ (gamZ.getD b.1 0)) else pnZ) : ℤ) : ℚ) =
        5040 * (schD0 : ℚ) * ((1 / 12) * e4gQ i b) := by
      unfold e4gQ
      cases Nat.beq i.1 4
      · simp only [𝒰                 , ↓reduceIte, pnZ, pnVal]; push_cast; ring1
      · rw [if_pos rfl, if_pos rfl, pnMulN_v, pnOfZ_v]; dsimp only [schD0]
        rw [𝒳           , ← gam_eq]; push_cast; ring1
    rw [hr1, hr2] at h; dsimp only [schD0] at h; norm_num1 at h; linarith
  have t1 : ∀ a b, ∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * c62Q j b = 0 := fun a b =>
    matFacPN_q _ (fcc7RQ (schlesingerIdx a)) 60 (by norm_num1) (fun j => by rw [hrz]; ring1)
      c62Fac (allFin_eq (bAnd_l c2) a) b.1
  have hzip : ∀ (pn qd : ℤ), (qd : ℚ) ≠ 0 →
      ∀ (cs ms : List (ℤ × ℤ × List ℤ × List ℤ)),
      facPosOk cs = true → facPosOk ms = true → facZipPN (pnOfZ pn) (pnOfZ qd) cs ms = true →
      ∀ (a b : Fin 13), ∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * evalFac cs j.1 b.1 =
        ((pn : ℚ) / (qd : ℚ)) * evalFac ms a.1 b.1 := by
    intro pn qd hqd cs; induction cs with
    | nil => intro ms _ _ hz _ _; cases ms <;> [simp only [evalFac, 𝓓             , mul_zero, 𝒴                    ]; cases hz]
    | cons ct csr ih =>
      intro ms hpc hpm hz a b; cases ms with
      | nil => cases hz
      | cons mt msr =>
        have hcd : (ct.2.1 : ℚ) ≠ 0 := ne_of_gt (by
          have h := pnIsPos_v (bAnd_l hpc); rw [pnOfZ_v] at h; exact_mod_cast h)
        have hmd : (mt.2.1 : ℚ) ≠ 0 := ne_of_gt (by
          have h := pnIsPos_v (bAnd_l hpm); rw [pnOfZ_v] at h; exact_mod_cast h)
        have hvb : (ct.2.2.2.getD b.1 0 : ℚ) = (mt.2.2.2.getD b.1 0 : ℚ) := by
          simpa only [pnOfZ_v] using pnEq_q (allFin_eq (bAnd_l hz) b)
        have hda := pnEq_q (allFin_eq (bAnd_l (bAnd_r hz)) a)
        simp only [pnMul_v, pnMulN_v, 𝒳           , 𝒵               , pnSum_q, pnOfZ_v,
          hrz] at hda
        have hfc : ∀ (t : ℤ × ℤ × List ℤ × List ℤ) (rs : List (ℤ × ℤ × List ℤ × List ℤ))
            (i j : ℕ), evalFac (t :: rs) i j =
              (t.1 : ℚ) / (t.2.1 : ℚ) * (t.2.2.1.getD i 0 : ℚ) * (t.2.2.2.getD j 0 : ℚ) +
                evalFac rs i j := fun _ _ _ _ => rfl
        simp_rw [hfc, mul_add]; rw [𝒧                     ]
        rw [ih msr (bAnd_r hpc) (bAnd_r hpm) (bAnd_r (bAnd_r hz)) a b]
        refine congrArg (· + _) ?_
        simp_rw [mul_assoc]
        have hpull : (∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j *
            ((ct.1 : ℚ) / (ct.2.1 : ℚ) *
              ((ct.2.2.1.getD j.1 0 : ℚ) * (ct.2.2.2.getD b.1 0 : ℚ)))) =
            ((ct.1 : ℚ) * (mt.2.2.2.getD b.1 0 : ℚ) / (60 * (ct.2.1 : ℚ))) *
              ∑ j : Fin 17, 60 * fcc7RQ (schlesingerIdx a) j * (ct.2.2.1.getD j.1 0 : ℚ) := by
          rw [hvb, 𝒢             ]; refine 𝒞                rfl fun j _ => ?_
          simp only [div_eq_mul_inv, mul_inv]; norm_num1; ring1
        rw [hpull, mul_comm (_ / _), mul_div_assoc', div_eq_iff (mul_ne_zero (by norm_num1) hcd)]
        apply mul_right_cancel₀ (mul_ne_zero hqd hmd)
        rw [𝓦             ] at hda
        calc (∑ j : Fin 17, 60 * fcc7RQ (schlesingerIdx a) j * (ct.2.2.1.getD j.1 0 : ℚ)) *
              ((ct.1 : ℚ) * (mt.2.2.2.getD b.1 0 : ℚ)) * ((qd : ℚ) * (mt.2.1 : ℚ))
            = (mt.2.2.2.getD b.1 0 : ℚ) *
              ((qd : ℚ) * ((ct.1 : ℚ) * (mt.2.1 : ℚ)) *
                ∑ j : Fin 17,
                  60 * fcc7RQ (schlesingerIdx a) j * (ct.2.2.1.getD j.1 0 : ℚ)) := by ring1
          _ = (mt.2.2.2.getD b.1 0 : ℚ) *
              (60 * (pn : ℚ) * ((ct.2.1 : ℚ) * ((mt.1 : ℚ) *
                (mt.2.2.1.getD a.1 0 : ℚ)))) := by rw [hda]; ring1
          _ = (pn : ℚ) / (qd : ℚ) * ((mt.1 : ℚ) / (mt.2.1 : ℚ) *
                ((mt.2.2.1.getD a.1 0 : ℚ) * (mt.2.2.2.getD b.1 0 : ℚ))) *
              (60 * (ct.2.1 : ℚ)) * ((qd : ℚ) * (mt.2.1 : ℚ)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv,
                show (pn : ℚ) * ((qd : ℚ))⁻¹ * ((mt.1 : ℚ) * ((mt.2.1 : ℚ))⁻¹ *
                  ((mt.2.2.1.getD a.1 0 : ℚ) * (mt.2.2.2.getD b.1 0 : ℚ))) *
                  (60 * (ct.2.1 : ℚ)) * ((qd : ℚ) * (mt.2.1 : ℚ)) =
                  (((qd : ℚ))⁻¹ * (qd : ℚ)) * (((mt.2.1 : ℚ))⁻¹ * (mt.2.1 : ℚ)) *
                  ((mt.2.2.2.getD b.1 0 : ℚ) * (60 * (pn : ℚ) * ((ct.2.1 : ℚ) *
                    ((mt.1 : ℚ) * (mt.2.2.1.getD a.1 0 : ℚ))))) by ring1,
                inv_mul_cancel₀ hqd, inv_mul_cancel₀ hmd]; ring1
  have t2 : ∀ k a b, ∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * ckQ k j b =
      landauPoles7 k * schlesingerResidue k a b := fun k a b => by
    by_cases hk : k = 6
    · subst hk
      have h := pnEq_q (allFin_eq (allFin_eq (bAnd_r (bAnd_l (bAnd_r c2))) a) b)
      simp only [evalDot_q _ _ _ fck6, pnMul_v, 𝒳           , facPN_q _ _ fmk6, hrz] at h
      have hp6 : landauPoles7 6 = -7 := by
        change ((-7 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = -7; norm_num1
      have hv : ((pnVal (PN.neg 420) : ℤ) : ℚ) = -420 := by dsimp only [pnVal]; norm_num1
      rw [hv] at h; rw [hp6]
      change (schD6 : ℚ) * (∑ j : Fin 17, 60 * fcc7RQ (schlesingerIdx a) j * ckQ 6 j b) =
        -420 * ((schD6 : ℚ) * schlesingerResidue 6 a b) at h
      simp_rw [mul_assoc (60 : ℚ), ← 𝒢             ] at h
      dsimp only [schD6] at h; norm_num1 at h; linarith
    · have hk0 := allFin_eq (bAnd_l (bAnd_l (bAnd_r c2))) k
      rw [show Nat.beq k.1 6 = false from
        𝒻.2                 fun hb => hk (Fin.ext (𝒺                     hb))] at hk0
      exact hzip _ _ (qdp k) _ _ (allFin_eq pck k) (allFin_eq pmk k) hk0 a b
  have t3 : ∀ a b, (∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * hinfQ j b) -
      (if Nat.beq a.1 b.1 then 1 else 0) =
      schlesingerResidue0 a b + ∑ k : Fin 12, schlesingerResidue k a b := fun a b => by
    have h := pnEq_q (allFin_eq (allFin_eq (bAnd_l (bAnd_r (bAnd_r c2))) a) b)
    simp only [pnAdd_v, pnMulN_v, 𝒿           , 𝒳           , 𝒵               ,
      evalDot_q _ _ _ fhi1, pnSum_q, hrz] at h
    have hmk : (∑ k : Fin 12,
        ((pnVal (facPN schD1 (schlesingerMkData.getD k.1 []) a.1 b.1) : ℤ) : ℚ)) =
        (schD1 : ℚ) * ∑ k : Fin 12, schlesingerResidue k a b := by
      rw [𝒢             ]; exact 𝒞                rfl fun k _ => facPN_q _ _ (allFin_eq fmk1 k) _ _
    have hm0 : ((pnVal (pnGetM schlesingerM0Z a.1 b.1) : ℤ) : ℚ) =
        60 * schlesingerResidue0 a b := by simp only [pnGetM, pnOfZ_v, schlesingerResidue0]; ring1
    have hd : ((pnVal (if Nat.beq a.1 b.1 then PN.neg (Nat.mul 60 schD1)
        else pnZ) : ℤ) : ℚ) = -(60 * (schD1 : ℚ) * if Nat.beq a.1 b.1 then 1 else 0) := by
      cases Nat.beq a.1 b.1 <;> simp only [↓reduceIte, 𝒰                 , pnZ, pnVal, schD1, 𝔗         , 𝒡                   , 𝓂           , 𝓦             , CharP.cast_eq_zero, 𝓹           ] <;> ring1
    rw [hmk, hm0, hd] at h
    change (schD1 : ℚ) * (∑ j : Fin 17, 60 * fcc7RQ (schlesingerIdx a) j * hinfQ j b) + _ = _ at h
    simp_rw [mul_assoc (60 : ℚ), ← 𝒢             ] at h
    dsimp only [schD1] at h; norm_num1 at h; linarith
  have c2r := bAnd_r (bAnd_r (bAnd_r c2))
  have t6 : ∀ (t : Fin 3) (j : Fin 17), fcc7RQ ⟨t.1 + 1, by omega⟩ j = 0 := fun t j => by
    have h : ((pnVal (rZPN (t.1 + 1) j.1) : ℤ) : ℚ) = 0 := by
      rw [pnIsZ_v (allFin_eq (allFin_eq (bAnd_l c2r) t) j)]; rfl
    rw [hrz ⟨t.1 + 1, by omega⟩ j] at h; linarith
  have t7 : ∀ j : Fin 17, fcc7RQ 0 j = if j = 0 then 1 else 0 := fun j => by
    have h := pnEq_q (allFin_eq (bAnd_r c2r) j)
    rw [show ((pnVal (rZPN 0 j.1) : ℤ) : ℚ) = 60 * fcc7RQ 0 j from hrz 0 j] at h
    by_cases hj : j = 0
    · subst hj
      rw [show (if ((0 : Fin 17).1).beq 0 = true then PN.pos 60 else pnZ) = PN.pos 60 from rfl] at h
      rw [if_pos rfl]; dsimp only [pnVal] at h; push_cast at h; linarith
    · have hf : Nat.beq j.1 0 = false :=
        𝒻.2                 fun hb => hj (Fin.ext (𝒺                     hb))
      simp only [hj, hf, 𝒰                 , ↓reduceIte, pnZ, pnVal] at h ⊢
      push_cast at h; linarith
  exact ⟨s1, s2, s3, s4, s5, t1, t2, t3, t6, t7, qdp⟩

private lemma coe_sum_ps {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) := by
  induction s using 𝔊                        with
  | empty => exact 𝓶                  
  | cons a s _ ih => rw [𝔹              , 𝔹              , 𝔺                 , ih]

private lemma ps_zero_of_b1 (b1 : Fin 17 → Fin 17 → ℚ) (D : Fin 17 → PowerSeries ℚ)
    (h : ∀ i : Fin 17, ∑ j : Fin 17, ((𝒜            (if Nat.beq i.1 j.1 then (1 : ℚ) else 0) - 𝒜            (b1 i j) * 𝒠            : Polynomial ℚ) : PowerSeries ℚ) * D j = 0) :
    ∀ j : Fin 17, D j = 0 := by
  have hterm : ∀ (i j : Fin 17) (n : ℕ),
      PowerSeries.coeff n (((𝒜            (if Nat.beq i.1 j.1 then (1 : ℚ) else 0) - 𝒜            (b1 i j) * 𝒠            : Polynomial ℚ) : PowerSeries ℚ) * D j) =
      (if i = j then PowerSeries.coeff n (D j) else 0) -
        b1 i j * (if n = 0 then 0 else PowerSeries.coeff (n - 1) (D j)) := fun i j n => by
    rw [𝖆                 , sub_mul, map_sub, 𝓮               , PowerSeries.coeff_C_mul, 𝓅                 , 𝓮               , 𝔭               , mul_assoc, PowerSeries.coeff_C_mul]
    refine congrArg₂ Sub.sub ?_ (by cases n with
      | zero => simp only [PowerSeries.coeff_zero_X_mul, mul_zero, ↓reduceIte]
      | succ n => simp only [PowerSeries.coeff_succ_X_mul, 𝓜                  , one_ne_zero,
        and_false, ↓reduceIte, add_tsub_cancel_right])
    by_cases hij : i = j
    · subst hij; rw [𝓬           ]; simp only [↓reduceIte, one_mul]
    · have hv : Nat.beq i.1 j.1 = false :=
        𝒻.2                 fun hb => hij (Fin.ext (𝒺                     hb))
      rw [hv]; simp only [𝒰                 , ↓reduceIte, zero_mul, hij]
  have hDn : ∀ (n : ℕ) (i : Fin 17), PowerSeries.coeff n (D i) = 0 := by
    intro n; induction n with
    | zero =>
      intro i; have h0 := congrArg (PowerSeries.coeff 0) (h i)
      simp only [map_sum, map_zero, hterm, ↓reduceIte, mul_zero, sub_zero, 𝔯                , 𝒦              ] at h0
      exact h0
    | succ n ih =>
      intro i; have h0 := congrArg (PowerSeries.coeff (n + 1)) (h i)
      simp only [map_sum, map_zero, hterm, 𝓭               , ↓reduceIte, 𝔙                 ,
        ih, mul_zero, sub_zero, 𝔯                , 𝒦              ] at h0
      exact h0
  exact fun j => PowerSeries.ext fun n => by rw [map_zero]; exact hDn n j

private lemma fcc7_sch_MH
    (lin : Fin 12 → Polynomial ℚ)
    (hlin_eq : ∀ k, lin k = 𝒜            (landauPoleDen7 k : ℚ) *
      (𝒠            - 𝒜            (landauPoles7 k)))
    (hlin0 : ∀ k, lin k ≠ 0)
    (Q0 : Polynomial ℚ) (Q0e : Fin 12 → Polynomial ℚ)
    (hQ0_split : ∀ k, Q0 = lin k * Q0e k) (hQ0_nz : Q0 ≠ 0)
    (hlin6 : lin 6 = 𝒠            + 𝒜            7)
    (Hp : Fin 17 → Fin 13 → Polynomial ℚ)
    (hHp_d : ∀ j b, Hp j b = 𝒜            12 * (𝒜            (hinfQ j b) *
        ((𝒠            + 𝒜            7) * Q0) +
      (∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) * ckQ k j b) *
        ((𝒠            + 𝒜            7) * Q0e k)) + 𝒜            (c62Q j b) * Q0e 6))
    (Mp : Fin 17 → Fin 17 → Polynomial ℚ)
    (hMp_d : ∀ i j, Mp i j = 𝒜            (if Nat.beq i.1 j.1 then (1 : ℚ) else 0) - 𝒜            (b1Q i j) * 𝒠           )
    (bh1 : ∀ i b, ∑ j : Fin 17, b1Q i j * hinfQ j b = 0)
    (bh2 : ∀ k : Fin 12, k ≠ 6 → ∀ i b, ∑ j : Fin 17, imrB (landauPoles7 k) i j * ckQ k j b = 0)
    (bh3 : ∀ i b, ∑ j : Fin 17, imrB (-7) i j * c62Q j b = 0)
    (bh4 : ∀ i b, (∑ j : Fin 17, imrB (-7) i j * ckQ 6 j b) -
      (∑ j : Fin 17, b1Q i j * c62Q j b) = -(7 / 12 : ℚ) * e4gQ i b)
    (bh5 : ∀ i b, hinfQ i b - (∑ j : Fin 17, b1Q i j * ∑ k : Fin 12, ckQ k j b) =
      j13Q i b + (1 / 12 : ℚ) * e4gQ i b)
    (i : Fin 17) (b : Fin 13) :
    ∑ j : Fin 17, Mp i j * Hp j b = 𝒜            (12 * j13Q i b) * ((𝒠            + 𝒜            7) * Q0) + 𝒜            (e4gQ i b) * (𝒠            * Q0) := by
  let K := FractionRing (Polynomial ℚ)
  let alg : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have halg0 : ∀ {p : Polynomial ℚ}, p ≠ 0 → alg p ≠ 0 := fun hp h0 =>
    hp ((IsFractionRing.injective (Polynomial ℚ) K) (h0.trans (map_zero alg).symm))
  have hxr0 : ∀ k : Fin 12, alg (𝒠            - 𝒜            (landauPoles7 k)) ≠ 0 :=
    fun k => halg0 (𝕲                          _)
  let xp7 : Polynomial ℚ := 𝒠            + 𝒜            7
  let Qall : Polynomial ℚ := xp7 * Q0
  let cK : ℚ → K := fun r => alg (𝒜            r)
  have hcK_add : ∀ u v, cK (u + v) = cK u + cK v := fun u v => by
    dsimp only [cK]; rw [𝖎               , map_add]
  have hcK_sub : ∀ u v, cK (u - v) = cK u - cK v := fun u v => by
    dsimp only [cK]; rw [𝕦               , map_sub]
  have hcK_mul : ∀ u v, cK (u * v) = cK u * cK v := fun u v => by
    dsimp only [cK]; rw [𝓯               , map_mul]
  have hcK_sum : ∀ {n : ℕ} (f : Fin n → ℚ), cK (∑ t, f t) = ∑ t, cK (f t) := fun f => by
    dsimp only [cK]; rw [map_sum, map_sum]
  have hxp7 : xp7 = 𝒠            - 𝒜            (-7 : ℚ) := by
    rw [map_neg, sub_neg_eq_add]
  have hxp70 : alg xp7 ≠ 0 := halg0 (by rw [hxp7]; exact 𝕲                          _)
  have hQa0 : alg Qall ≠ 0 :=
    halg0 (mul_ne_zero (by dsimp only [xp7]; rw [← hlin6]; exact hlin0 6) hQ0_nz)
  have h120 : cK 12 ≠ 0 := halg0 (𝕽.2                    (by norm_num1))
  let xr (k : Fin 12) : K := alg (𝒠            - 𝒜            (landauPoles7 k))
  have hHp_div : ∀ j : Fin 17, alg (Hp j b) / (cK 12 * alg Qall) =
      cK (hinfQ j b) + (∑ k : Fin 12, cK (ckQ k j b) / xr k) +
      cK (c62Q j b) / (alg xp7 * alg xp7) := fun j => by
    rw [div_eq_iff (mul_ne_zero h120 hQa0)]
    have h3 : ∀ x1 y1 z1 x2 y2 z2 : K, x1 = x2 → y1 = y2 → z1 = z2 →
        x1 + y1 + z1 = x2 + y2 + z2 := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    rw [add_mul, add_mul, 𝒹             , hHp_d]; dsimp only [cK, Qall, xp7]
    rw [map_mul (f := alg) (𝒜            12), map_add, map_add, map_sum,
      mul_add, mul_add, 𝒢             ]
    simp only [map_mul]
    refine h3 _ _ _ _ _ _ (by ac_rfl) (𝒞                rfl fun k _ => ?_) ?_
    · rw [hQ0_split k, hlin_eq k]; simp only [map_mul]
      have hxr : xr k ≠ 0 := hxr0 k; dsimp only [xr] at hxr ⊢
      set rx := alg (𝒠            - 𝒜            (landauPoles7 k))
      set p7 := alg (𝒠            + 𝒜            7)
      rw [show alg (𝒜            (ckQ k j b)) / rx *
          (alg (𝒜            12) * (p7 *
            (alg (𝒜            (landauPoleDen7 k : ℚ)) * rx * alg (Q0e k)))) =
          alg (𝒜            (ckQ k j b)) / rx * rx *
            (alg (𝒜            12) * p7 *
              alg (𝒜            (landauPoleDen7 k : ℚ)) * alg (Q0e k)) by ring1,
        div_mul_cancel₀ _ hxr]; ac_rfl
    · rw [hQ0_split 6, hlin6]; dsimp only [xp7] at hxp70 ⊢; simp only [map_mul]
      set p7 := alg (𝒠            + 𝒜            7)
      rw [show alg (𝒜            (c62Q j b)) / (p7 * p7) *
          (alg (𝒜            12) * (p7 * (p7 * alg (Q0e 6)))) =
          alg (𝒜            (c62Q j b)) / (p7 * p7) * (p7 * p7) *
            (alg (𝒜            12) * alg (Q0e 6)) by ring1,
        div_mul_cancel₀ _ (mul_ne_zero hxp70 hxp70)]; ac_rfl
  have hMp_lin : ∀ (j : Fin 17) (r : ℚ), alg (Mp i j) =
      cK (imrB r i j) - cK (b1Q i j) * (alg 𝒠            - cK r) := fun j r => by
    rw [hMp_d]; dsimp only [imrB, cK]
    rw [𝕦               , 𝓯               , map_sub, map_sub, map_mul, map_mul]; ring1
  apply IsFractionRing.injective (Polynomial ℚ) K; change alg _ = alg _
  apply mul_right_cancel₀ (inv_ne_zero (mul_ne_zero h120 hQa0))
  rw [map_sum, 𝒹             ]
  have hhd : ∀ j : Fin 17, alg (Mp i j * Hp j b) * (cK 12 * alg Qall)⁻¹ = alg (Mp i j) *
    (cK (hinfQ j b) + (∑ k : Fin 12, cK (ckQ k j b) / xr k) + cK (c62Q j b) / (alg xp7 *
      alg xp7)) := fun j => by rw [map_mul, mul_assoc, ← div_eq_mul_inv, hHp_div]
  rw [𝒞                rfl fun j _ => (hhd j).trans (by ring1 : _ = alg (Mp i j) * cK
    (hinfQ j b) + alg (Mp i j) * (∑ k : Fin 12, cK (ckQ k j b) / xr k) + alg (Mp i j) * (cK
      (c62Q j b) / (alg xp7 * alg xp7))), 𝒧                     , 𝒧                     ]
  have hms : ∀ j : Fin 17, alg (Mp i j) * (∑ k : Fin 12, cK (ckQ k j b) / xr k) =
      ∑ k : Fin 12, alg (Mp i j) * (cK (ckQ k j b) / xr k) := fun _ => 𝒢              _ _ _
  simp_rw [hms]
  have ht1 : (∑ j : Fin 17, alg (Mp i j) * cK (hinfQ j b)) =
      cK (hinfQ i b) - alg 𝒠            * cK (∑ j, b1Q i j * hinfQ j b) := by
    have hz : (∑ j : Fin 17, cK (if Nat.beq i.1 j.1 then (1 : ℚ) else 0) * cK (hinfQ j b)) =
        cK (hinfQ i b) := by
      rw [𝒲                           i (𝒦               i)]
      · simp only [𝓬           , ↓reduceIte, map_one, one_mul, cK]
      · intro j _ hj
        have hv : ¬(Nat.beq i.1 j.1 = true) :=
          fun hb => hj (Fin.ext (Eq.mp (@𝓖          i.1 j.1) hb).symm)
        simp only [hv, 𝒰                 , ↓reduceIte, map_zero, zero_mul, cK]
    simp_rw [hMp_d, map_sub, map_mul, sub_mul, 𝓀                     ]; rw [hz]; congr 1
    rw [hcK_sum, 𝒢             ]
    exact 𝒞                rfl fun j _ => by rw [hcK_mul]; dsimp only [cK]; ring1
  rw [ht1, bh1 i b,
    show cK 0 = 0 by simp only [map_zero, cK], mul_zero, sub_zero]
  have ht2 : (∑ x : Fin 17, ∑ k : Fin 12, alg (Mp i x) * (cK (ckQ k x b) / xr k)) =
      (cK (∑ j, imrB (-7) i j * ckQ 6 j b) / alg xp7) -
      cK (∑ j, b1Q i j * ∑ k, ckQ k j b) := by
    rw [𝒼              ]
    have hterm : ∀ k : Fin 12,
        (∑ x : Fin 17, alg (Mp i x) * (cK (ckQ k x b) / xr k)) =
        cK (∑ x, imrB (landauPoles7 k) i x * ckQ k x b) / xr k -
        cK (∑ x, b1Q i x * ckQ k x b) := fun k => by
      have hxrk : xr k ≠ 0 := hxr0 k
      simp_rw [hMp_lin _ (landauPoles7 k), sub_mul, 𝓀                     ]
      congr 1
      · rw [hcK_sum, div_eq_mul_inv, 𝒹             ]
        exact 𝒞                rfl fun x _ => by
          rw [hcK_mul, ← div_eq_mul_inv, mul_div_assoc]
      · rw [hcK_sum]; refine 𝒞                rfl fun x _ => ?_
        have heq : alg 𝒠            - cK (landauPoles7 k) = xr k := by simp only [map_sub, cK, xr]
        rw [heq, hcK_mul, mul_assoc, mul_div_cancel₀ _ hxrk]
    simp_rw [hterm, 𝓀                     ]; congr 1
    · rw [𝒲                           (6 : Fin 12) (𝒦               _)]
      · have hp6 : landauPoles7 6 = -7 := by
          change ((-7 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = -7; norm_num1
        rw [hp6]; congr 1; dsimp only [xr, xp7]
        congr 1; rw [hp6, sub_eq_add_neg, ← 𝖍               , neg_neg]
      · intro k _ hk
        rw [bh2 k hk i b]; simp only [map_zero, zero_div, cK]
    · rw [hcK_sum]; conv_lhs => arg 2; ext k; rw [hcK_sum]
      rw [𝒼              ]
      refine 𝒞                rfl fun x _ => ?_
      rw [𝒢             , hcK_sum]
  have ht3 : (∑ x : Fin 17, alg (Mp i x) * (cK (c62Q x b) / (alg xp7 * alg xp7))) =
      -(cK (∑ x, b1Q i x * c62Q x b) / alg xp7) := by
    have hexp : alg 𝒠            - cK (-7) = alg xp7 := by simp only [map_neg, sub_neg_eq_add, hxp7,
      map_add, cK]
    simp_rw [hMp_lin _ (-7), hexp, sub_mul, 𝓀                     ]
    have hz1 : (∑ x : Fin 17, cK (imrB (-7) i x) *
        (cK (c62Q x b) / (alg xp7 * alg xp7))) = 0 := by
      simp_rw [← mul_div_assoc, div_eq_mul_inv, ← 𝒹             , ← hcK_mul, ← hcK_sum]
      rw [bh3 i b]; simp only [map_zero, mul_inv_rev, zero_mul, cK]
    rw [hz1, zero_sub]; congr 1
    rw [hcK_sum, div_eq_mul_inv, 𝒹             ]; refine 𝒞                rfl fun x _ => ?_
    rw [hcK_mul, ← div_eq_mul_inv,
      show cK (b1Q i x) * alg xp7 * (cK (c62Q x b) / (alg xp7 * alg xp7)) =
        alg xp7 * (cK (b1Q i x) * cK (c62Q x b)) / (alg xp7 * alg xp7) by ring1,
      mul_div_mul_left _ _ hxp70]
  rw [ht2, ht3]
  have hi4 := bh4 i b; have hi5 := bh5 i b
  have hlhs : cK (hinfQ i b) + (cK (∑ j, imrB (-7) i j * ckQ 6 j b) / alg xp7 -
      cK (∑ j, b1Q i j * ∑ k, ckQ k j b)) + -(cK (∑ x, b1Q i x * c62Q x b) / alg xp7) =
      cK (j13Q i b + (1 / 12) * e4gQ i b) + cK (-(7 / 12) * e4gQ i b) / alg xp7 := by
    rw [← hi5, ← hi4, hcK_sub, hcK_sub]; ring1
  rw [hlhs, hcK_add, hcK_mul, hcK_mul]
  rw [show alg (𝒜            (12 * j13Q i b) * Qall + 𝒜            (e4gQ i b) * (𝒠            * Q0)) * (cK 12 * alg Qall)⁻¹ =
      alg (𝒜            (12 * j13Q i b) * Qall) / (cK 12 * alg Qall) +
      alg (𝒜            (e4gQ i b) * (𝒠            * Q0)) / (cK 12 * alg Qall) by
    rw [map_add, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]]
  have hQ00 : alg Q0 ≠ 0 := halg0 hQ0_nz
  simp only [map_mul]; rw [show alg Qall = alg xp7 * alg Q0 from map_mul alg xp7 Q0]
  have hr1 : cK (12 * j13Q i b) * (alg xp7 * alg Q0) / (cK 12 * (alg xp7 * alg Q0)) =
      cK (j13Q i b) := by
    rw [hcK_mul, mul_assoc, mul_div_mul_left _ _ h120,
      mul_div_cancel_right₀ _ (mul_ne_zero hxp70 hQ00)]
  rw [show alg (𝒜            12) * alg (𝒜            (j13Q i b)) = cK (12 * j13Q i b)
    from (hcK_mul 12 (j13Q i b)).symm, hr1, add_assoc]; congr 1
  have hr2 : alg (𝒜            (e4gQ i b)) * (alg 𝒠            * alg Q0) /
        (cK 12 * (alg xp7 * alg Q0)) =
      cK (e4gQ i b) * (alg 𝒠            / (cK 12 * alg xp7)) := by
    change cK (e4gQ i b) * _ / _ = _
    rw [← mul_assoc, ← mul_assoc (cK 12), mul_div_mul_right _ _ hQ00, mul_div_assoc]
  rw [hr2]
  have hc12 : cK (1 / 12) = (cK 12)⁻¹ := by
    apply mul_left_cancel₀ h120; rw [← hcK_mul,
      mul_inv_cancel₀ h120]; dsimp only [cK]; norm_num1; exact map_one alg
  have hc7 : cK (-(7 / 12)) = -(cK 7 * (cK 12)⁻¹) := by
    apply mul_left_cancel₀ h120
    rw [← hcK_mul, show (12 : ℚ) * -(7 / 12) = -7 by norm_num1,
      show cK (-7) = -cK 7 by dsimp only [cK]; rw [𝖍               , map_neg],
      mul_neg, ← mul_assoc, mul_comm (cK 12) (cK 7), mul_assoc,
      mul_inv_cancel₀ h120, mul_one]
  have hx7 : alg xp7 = alg 𝒠            + cK 7 := map_add alg 𝒠            (𝒜            7)
  rw [hc12, hc7]
  apply mul_left_cancel₀ (mul_ne_zero h120 hxp70)
  have hd1 : ∀ z : K, (cK 12 * alg xp7) * (z / alg xp7) = cK 12 * z := fun z => by
    rw [mul_assoc, mul_div_cancel₀ _ hxp70]
  have hd2 : ∀ z : K, (cK 12 * alg xp7) * (z / (cK 12 * alg xp7)) = z :=
    fun z => mul_div_cancel₀ z (mul_ne_zero h120 hxp70)
  have hl1 : (cK 12 * alg xp7) * ((cK 12)⁻¹ * cK (e4gQ i b)) = alg xp7 * cK (e4gQ i b) := by
    rw [mul_comm (cK 12), mul_assoc, ← mul_assoc (cK 12), mul_inv_cancel₀ h120, one_mul]
  have hl2 : (cK 12 * alg xp7) * (-(cK 7 * (cK 12)⁻¹) * cK (e4gQ i b) / alg xp7) =
      -(cK 7 * cK (e4gQ i b)) := by
    rw [hd1]; calc cK 12 * (-(cK 7 * (cK 12)⁻¹) * cK (e4gQ i b))
        = -(cK 7 * (cK 12 * (cK 12)⁻¹) * cK (e4gQ i b)) := by ring1
      _ = -(cK 7 * cK (e4gQ i b)) := by rw [mul_inv_cancel₀ h120, mul_one]
  have hr3 : (cK 12 * alg xp7) * (cK (e4gQ i b) * (alg 𝒠            / (cK 12 * alg xp7))) =
      cK (e4gQ i b) * alg 𝒠            := by
    rw [← mul_assoc, mul_comm (cK 12 * alg xp7) (cK (e4gQ i b)), mul_assoc, hd2]
  rw [mul_add, hl1, hl2, hr3, hx7, add_mul, mul_comm (alg 𝒠           ),
    add_neg_cancel_right]

/-- Exact rank-`13` Schlesinger (Fuchsian) system for the seven-dimensional f.c.c. Green vector
`schlesingerY`, with `schlesingerY 0 = P`, regular singular points solely at `X = 0`, the twelve
Landau poles `landauPoles7`, and `X = infinity`, rank-`1` finite residues outside `-7`, explicit
residue traces, and Fuchs trace balance `-42 + 55 / 2 + 29 / 2 = 0`. -/
private theorem fcc7_schlesinger_system :
    schlesingerY 0 = P ∧
    (∀ a : Fin 13, (schlesingerDelta : PowerSeries ℚ) *
      PowerSeries.derivative ℚ (schlesingerY a) =
      ∑ b : Fin 13, (schlesingerNumer a b : PowerSeries ℚ) * schlesingerY b) := by
  rcases fcc7SchBridge with ⟨bh1, bh2, bh3, bh4, bh5, bg1, bg2, bg3, bg7, bhr0, hqpos⟩
  rcases boW_fuchsian_ode 7 (by omega) with ⟨_, hwg, hwode⟩
  have hY0 : schlesingerY 0 = P := by
    unfold schlesingerY
    have hr0 := bhr0
    simp_rw [fcc7R_eq]; change (∑ j : Fin 17, PowerSeries.C (fcc7RQ 0 j) * _) = _
    simp_rw [hr0]
    rw [𝒲                           (0 : Fin 17) (𝒦               _)]
    · simp only [Fin.isValue, ↓reduceIte, map_one, hwg (fcc7Fin 0) rfl, one_mul, P_eq_green7]
    · intro j _ hj; simp only [Fin.isValue, hj, ↓reduceIte, map_zero, zero_mul]
  refine ⟨hY0, ?_⟩
  let lin (k : Fin 12) : Polynomial ℚ := 𝒜            (landauPoleDen7 k : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 k : ℚ)
  have hlin_eq : ∀ k : Fin 12, lin k = 𝒜            (landauPoleDen7 k : ℚ) * (𝒠            - 𝒜            (landauPoles7 k)) := by
    intro k; dsimp only [lin, landauPoles7]
    rw [mul_sub, ← 𝓯               , mul_div_cancel₀ _ (hqpos k)]
  have hlin0 : ∀ k : Fin 12, lin k ≠ 0 := fun k hz => by
    have := congrArg (fun p => Polynomial.coeff p 1) hz
    simp only [lin, 𝕐                   , 𝓇                     , 𝔎                     ,
      mul_one, 𝔁                      , sub_zero] at this
    exact hqpos k this
  let Q0 : Polynomial ℚ := ∏ k : Fin 12, lin k
  let Q0e (k : Fin 12) : Polynomial ℚ := ∏ l ∈ 𝒪.erase           k, lin l
  have hQ0_split : ∀ k : Fin 12, Q0 = lin k * Q0e k := fun k =>
    (Finset.mul_prod_erase 𝒪           lin (𝒦               k)).symm
  have hQ0_nz : Q0 ≠ 0 := 𝔏.2                       fun k _ => hlin0 k
  have hlin6 : lin 6 = 𝒠            + 𝒜            7 := by
    have hd : (landauPoleDen7 6 : ℚ) = 1 := by change ((1 : ℤ) : ℚ) = 1; norm_num1
    have hn : (landauPoleNum7 6 : ℚ) = -7 := by change ((-7 : ℤ) : ℚ) = -7; norm_num1
    dsimp only [lin]; rw [hd, hn, map_one, one_mul, map_neg, sub_neg_eq_add]
  let xp7 : Polynomial ℚ := 𝒠            + 𝒜            7
  let Qall : Polynomial ℚ := xp7 * Q0
  let Hp (j : Fin 17) (b : Fin 13) : Polynomial ℚ := 𝒜            12 * (𝒜            (hinfQ j b) * Qall +
      (∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) * ckQ k j b) * (xp7 * Q0e k)) + 𝒜            (c62Q j b) * Q0e 6)
  let Mp (i j : Fin 17) : Polynomial ℚ := 𝒜            (if Nat.beq i.1 j.1 then (1 : ℚ) else 0) - 𝒜            (b1Q i j) * 𝒠           
  have hMH : ∀ (i : Fin 17) (b : Fin 13), ∑ j : Fin 17, Mp i j * Hp j b = 𝒜            (12 * j13Q i b) * Qall + 𝒜            (e4gQ i b) * (𝒠            * Q0) :=
    fcc7_sch_MH lin hlin_eq hlin0 Q0 Q0e hQ0_split hQ0_nz hlin6 Hp
      (fun _ _ => rfl) Mp (fun _ _ => rfl) bh1 bh2 bh3 bh4 bh5
  let th (i : Fin 17) : PowerSeries ℚ :=
    PowerSeries.X * PowerSeries.derivative ℚ (boW 7 (fcc7Fin i)) + boW 7 (fcc7Fin i)
  let U (i : Fin 17) : PowerSeries ℚ :=
    ∑ j : Fin 17, PowerSeries.C (fcc7RQ i j) * boW 7 (fcc7Fin j)
  have hMth : ∀ i : Fin 17, ∑ j : Fin 17, (Mp i j : PowerSeries ℚ) * th j = U i := fun i => by
    have hw := hwode (fcc7Fin i)
    simp only [sum_fcc7Fin, stepCount7, fcc7A1_eq,
      show ∀ j : Fin 17, (fcc7Fin i = fcc7Fin j) = (i = j) from
        fun j => propext ⟨fun h => Fin.ext (congrArg Fin.val h), congrArg fcc7Fin⟩,
      fcc7R_eq] at hw
    dsimp only [U]; rw [← hw]
    have hsub : ∀ j : Fin 17, (Mp i j : PowerSeries ℚ) * th j =
        (if i = j then th j else 0) -
        PowerSeries.C (84 : ℚ)⁻¹ * PowerSeries.X * (PowerSeries.C (fcc7A1Q i j) * th j) := by
      intro j; dsimp only [Mp, b1Q]
      rw [𝖆                 , sub_mul, 𝓅                 , 𝓮               , 𝓮               , 𝔭               ]; congr 1
      · by_cases hij : i = j
        · subst hij; simp only [𝓬           , ↓reduceIte, map_one, one_mul]
        · have hv : ¬(Nat.beq i.1 j.1 = true) := fun hb => hij (Fin.ext
          (𝒺                     hb))
          simp only [hv, 𝒰                 , ↓reduceIte, map_zero, zero_mul, hij]
      · rw [div_eq_mul_inv, map_mul]; ring1
    simp_rw [hsub, 𝓀                     , ← 𝒢             ]
    simp only [𝔯                , 𝒦              , ↓reduceIte]; rfl
  have hpcs17 : ∀ f : Fin 17 → Polynomial ℚ,
      ((∑ i, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i, (f i : PowerSeries ℚ) :=
    fun f => coe_sum_ps 𝒪           f
  have hHth : ∀ j : Fin 17,
      ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * th j =
      ∑ b : Fin 13, (Hp j b : PowerSeries ℚ) * schlesingerY b := fun j => by
    have h1' : ∀ j : Fin 17, ∑ i : Fin 17, (Mp j i : PowerSeries ℚ) *
        (∑ b : Fin 13, (Hp i b : PowerSeries ℚ) * schlesingerY b) =
        ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * U j := fun j => by
      have hswap : (∑ i : Fin 17, (Mp j i : PowerSeries ℚ) *
          (∑ b : Fin 13, (Hp i b : PowerSeries ℚ) * schlesingerY b)) =
          ∑ b : Fin 13, ((∑ i : Fin 17, Mp j i * Hp i b : Polynomial ℚ) :
            PowerSeries ℚ) * schlesingerY b := by
        simp_rw [𝒢             , ← mul_assoc, ← 𝓅                 , hpcs17, 𝒹             ]
        exact 𝒼              
      rw [hswap]; simp_rw [hMH, 𝔺                 , add_mul, 𝒧                     ]
      have hU4 := fcc7_invariant_pencil.2
      have hU4' : ((𝒜            12 * xp7 : Polynomial ℚ) : PowerSeries ℚ) * U 4 =
          PowerSeries.X * ∑ b : Fin 13, PowerSeries.C (fcc7ElimGamma b) * schlesingerY b := by
        rw [← hU4]; congr 1
        · dsimp only [xp7]; rw [𝓅                 , 𝔺                 , 𝔭               , 𝓮               , 𝓮               , ← map_ofNat PowerSeries.C 84,
            ← map_ofNat PowerSeries.C 12, mul_add, ← map_mul]; norm_num1; ring1
        · refine 𝒞                rfl fun x _ => by rw [fcc7R_eq]
      have hpart2 : (∑ b : Fin 13, ((𝒜            (e4gQ j b) * (𝒠            * Q0) :
          Polynomial ℚ) : PowerSeries ℚ) * schlesingerY b) =
          if j = 4 then ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * U 4
          else 0 := by
        by_cases hj4 : j = 4
        · subst hj4; rw [if_pos rfl]
          have hmul : ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * U 4 =
              (Q0 : PowerSeries ℚ) *
                (((𝒜            12 * xp7 : Polynomial ℚ) : PowerSeries ℚ) * U 4) := by
            dsimp only [Qall]; simp only [𝓅                 ]; ac_rfl
          rw [hmul, hU4', ← mul_assoc, 𝒢             ]
          refine 𝒞                rfl fun b _ => ?_
          have he4 : e4gQ 4 b = fcc7ElimGamma b := rfl
          rw [he4]; simp only [𝓅                 , 𝓮               , 𝔭               ]; ring1
        · rw [if_neg hj4]; refine 𝓗                  fun b _ => ?_
          have hv : ¬(Nat.beq j.1 4 = true) := fun hb => hj4 (Fin.ext (𝒺                    
          (by exact hb)))
          simp only [e4gQ, hv, 𝒰                 , ↓reduceIte, map_zero, zero_mul, 𝓶                  ]
      rw [hpart2]
      by_cases hj0 : j = 0
      · subst hj0
        have h04 : (0 : Fin 17) ≠ 4 := fun h => by cases congrArg Fin.val h
        rw [if_neg h04, add_zero, 𝒲                           (0 : Fin 13) (𝒦               _)]
        · have h13 : j13Q 0 0 = 1 := rfl
          have hy0 : schlesingerY 0 = U 0 := by
            unfold schlesingerY U; exact 𝒞                rfl fun x _ => by
              rw [show schlesingerIdx 0 = 0 from rfl, fcc7R_eq]
          rw [h13, hy0]; simp only [mul_one]
        · intro b _ hb
          have hv : Nat.beq 0 (schlesingerIdx b).1 = false := by
            cases b with | mk bv hbv => cases bv with
              | zero => exact absurd rfl hb | succ _ => rfl
          simp only [j13Q, Fin.isValue, Fin.coe_ofNat_eq_mod, 𝖐           , hv, 𝒰                 ,
            ↓reduceIte, mul_zero, map_zero, zero_mul, 𝓶                  ]
      · by_cases hj5 : 5 ≤ j.1
        · let bj : Fin 13 := ⟨j.1 - 4, by omega⟩
          have hidx : schlesingerIdx bj = j := by
            have hbj : bj = ⟨(j.1 - 5) + 1, by omega⟩ := Fin.ext (by dsimp only [bj]; omega)
            rw [hbj]; apply Fin.ext; dsimp only [schlesingerIdx]; omega
          have hj4 : j ≠ 4 := fun h => by subst h; omega
          rw [if_neg hj4, add_zero, 𝒲                           bj (𝒦               _)]
          · have h13 : j13Q j bj = 1 := by simp only [j13Q, hidx, 𝓬           , ↓reduceIte]
            rw [h13]; simp only [𝓅                 , 𝓮               , mul_one, mul_assoc]
            congr 2
            unfold schlesingerY U; simp_rw [hidx, fcc7R_eq]
          · intro b _ hb
            have hne : j.1 ≠ (schlesingerIdx b).1 := fun he => hb (by
              cases b with | mk bv hbv => cases bv with
                | zero => exact absurd he (by change j.1 ≠ 0; omega)
                | succ b' =>
                  have he' : j.1 = b' + 5 := he
                  exact Fin.ext (by change b' + 1 = j.1 - 4; omega))
            have hv : ¬(Nat.beq j.1 (schlesingerIdx b).1 = true) :=
              fun h => hne (Eq.mp 𝓖          h)
            simp only [j13Q, hv, 𝒰                 , ↓reduceIte, mul_zero, map_zero, zero_mul, 𝓶                  ]
        · have hsum0 : (∑ b : Fin 13, ((𝒜            (12 * j13Q j b) * Qall : Polynomial ℚ) :
              PowerSeries ℚ) * schlesingerY b) = 0 := 𝓗                  fun b _ => by
            have hne : j.1 ≠ (schlesingerIdx b).1 := by
              cases b with | mk bv hbv => cases bv with
                | zero => exact fun h => hj0 (Fin.ext h)
                | succ b' => change j.1 ≠ b' + 5; omega
            have hv : Nat.beq j.1 (schlesingerIdx b).1 = false :=
              𝒻.2                 fun h => hne (Eq.mp 𝓖          h)
            simp only [j13Q, hv, 𝒰                 , ↓reduceIte, mul_zero, map_zero, zero_mul, 𝓶                  ]
          rw [hsum0, zero_add]
          by_cases hj4 : j = 4
          · subst hj4; rw [if_pos rfl]
          · rw [if_neg hj4]
            have ht : j.1 - 1 < 3 := by
              have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have : j.1 ≠ 4 := fun h => hj4 (Fin.ext h)
              omega
            have hUj : U j = 0 := 𝓗                  fun x _ => by
              have hr := bg7 ⟨j.1 - 1, ht⟩ x
              have hjx : (⟨j.1 - 1 + 1, by omega⟩ : Fin 17) = j := Fin.ext (by
                dsimp only; have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h); omega)
              rw [hjx] at hr; rw [hr, map_zero, zero_mul]
            rw [hUj, mul_zero]
    have hdiff : ∀ i : Fin 17, ∑ l : Fin 17, (Mp i l : PowerSeries ℚ) *
        (((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * th l -
          ∑ b : Fin 13, (Hp l b : PowerSeries ℚ) * schlesingerY b) = 0 := fun i => by
      simp_rw [mul_sub]; rw [𝓀                     , h1' i]
      have hswap : (∑ l : Fin 17, (Mp i l : PowerSeries ℚ) *
          (((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * th l)) =
          ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) *
            ∑ l : Fin 17, (Mp i l : PowerSeries ℚ) * th l := by
        rw [𝒢             ]; exact 𝒞                rfl fun l _ => by ring1
      rw [hswap, hMth i, sub_self]
    let D (l : Fin 17) : PowerSeries ℚ :=
      ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) * th l -
        ∑ b : Fin 13, (Hp l b : PowerSeries ℚ) * schlesingerY b
    exact sub_eq_zero.1 (ps_zero_of_b1 b1Q D hdiff j)
  intro a
  have hthY : PowerSeries.X * PowerSeries.derivative ℚ (schlesingerY a) + schlesingerY a =
      ∑ j : Fin 17, PowerSeries.C (fcc7RQ (schlesingerIdx a) j) * th j := by
    unfold schlesingerY; simp_rw [fcc7R_eq, map_sum, 𝒢             , ← 𝒧                     ]
    refine 𝒞                rfl fun j _ => ?_
    have hcd : PowerSeries.derivative ℚ (PowerSeries.C (fcc7RQ (schlesingerIdx a) j) *
        boW 7 (fcc7Fin j)) = PowerSeries.C (fcc7RQ (schlesingerIdx a) j) *
        PowerSeries.derivative ℚ (boW 7 (fcc7Fin j)) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    rw [hcd]; dsimp only [th]; rw [mul_add]
    exact congrArg₂ HAdd.hAdd (by rw [← mul_assoc, mul_comm PowerSeries.X, mul_assoc]) rfl
  have hmulY : ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) *
      (PowerSeries.X * PowerSeries.derivative ℚ (schlesingerY a) + schlesingerY a) =
      ∑ b : Fin 13, ((𝒜            12 * xp7 *
        (Q0 * 𝒜            (if a = b then (1 : ℚ) else 0) + 𝒜            (schlesingerResidue0 a b) * Q0 +
          ∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) * schlesingerResidue k a b) *
            (𝒠            * Q0e k)) : Polynomial ℚ) : PowerSeries ℚ) * schlesingerY b := by
    rw [hthY, 𝒢             ]
    simp_rw [← mul_assoc, mul_comm ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ),
      mul_assoc, hHth, 𝒢             , ← mul_assoc, ← 𝓮               , ← 𝓅                 ]
    rw [𝒼              ]; refine 𝒞                rfl fun b _ => ?_
    rw [← 𝒹             , ← hpcs17]; congr 2
    have hrc62 := bg1 a b; have hrck := fun k => bg2 k a b
    have hrh : (∑ j : Fin 17, fcc7RQ (schlesingerIdx a) j * hinfQ j b) =
        (if a = b then 1 else 0) + schlesingerResidue0 a b +
        ∑ k : Fin 12, schlesingerResidue k a b := by
      have h0 := bg3 a b
      have hi : (if Nat.beq a.1 b.1 then (1 : ℚ) else 0) = if a = b then 1 else 0 := by
        by_cases hab : a = b
        · subst hab; simp only [𝓬           , ↓reduceIte]
        · have hv : ¬(Nat.beq a.1 b.1 = true) := fun hb => hab (Fin.ext
          (𝒺                     hb))
          simp only [hv, 𝒰                 , ↓reduceIte, hab]
      rw [hi] at h0; linarith
    have hexp : (∑ x : Fin 17, 𝒜            (fcc7RQ (schlesingerIdx a) x) * Hp x b) = 𝒜            12 * (𝒜            (∑ x, fcc7RQ (schlesingerIdx a) x * hinfQ x b) * Qall +
          (∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) *
            ∑ x, fcc7RQ (schlesingerIdx a) x * ckQ k x b) * (xp7 * Q0e k)) + 𝒜            (∑ x, fcc7RQ (schlesingerIdx a) x * c62Q x b) * Q0e 6) := by
      simp_rw [Hp, ← mul_assoc, mul_comm (𝒜            (fcc7RQ _ _)) (𝒜            12),
        mul_assoc, ← 𝒢             ]; refine congrArg (𝒜            12 * ·) ?_
      simp_rw [mul_add, 𝒧                     , map_sum, 𝒹             , ← mul_assoc,
        ← 𝓯               ]
      refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd rfl ?_) rfl
      simp_rw [𝒢             ]; rw [𝒼              ]
      refine 𝒞                rfl fun k _ => ?_
      simp only [𝓯               , map_sum, 𝒹             , ← mul_assoc]
      exact 𝒞                rfl fun x _ => by ring1
    rw [hexp, hrc62, map_zero, zero_mul, add_zero, hrh]; simp_rw [hrck]
    dsimp only [Qall]; rw [mul_assoc]; refine congrArg (𝒜            12 * ·) ?_
    simp only [𝖎               , map_sum, add_mul, 𝒹             ]
    have hlin_id : ∀ k : Fin 12, 𝒜            (schlesingerResidue k a b) * (xp7 * Q0) + 𝒜            ((landauPoleDen7 k : ℚ) * (landauPoles7 k * schlesingerResidue k a b)) *
          (xp7 * Q0e k) =
        xp7 * (𝒜            ((landauPoleDen7 k : ℚ) * schlesingerResidue k a b) *
          (𝒠            * Q0e k)) := fun k => by
      rw [hQ0_split k]; dsimp only [lin, landauPoles7]
      have hqp : (landauPoleDen7 k : ℚ) *
          ((landauPoleNum7 k : ℚ) / (landauPoleDen7 k : ℚ) * schlesingerResidue k a b) =
          (landauPoleNum7 k : ℚ) * schlesingerResidue k a b := by
        rw [← mul_assoc, mul_div_cancel₀ _ (hqpos k)]
      rw [hqp, 𝓯               , 𝓯               ]; ring1
    rw [add_assoc, ← 𝒧                     ]; simp_rw [hlin_id, ← 𝒢             ]
    have h1 : ∀ u v s : Polynomial ℚ,
        u * (xp7 * Q0) + v * (xp7 * Q0) + xp7 * s =
        xp7 * (Q0 * u + v * Q0 + s) := fun _ _ _ => by ring1
    rw [h1]; simp_rw [mul_assoc]
  have hc12x : ((𝒜            12 * xp7 : Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [𝓅                 ]
    have h12p : ((𝒜            12 : Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := fun h => by
      have := congrArg (PowerSeries.coeff 0) h
      rw [𝓿                   , 𝔧                      , map_zero] at this; norm_num1 at this
    have hxp : (xp7 : PowerSeries ℚ) ≠ 0 := fun h => by
      have := congrArg (PowerSeries.coeff 0) h
      rw [𝓿                   , map_zero] at this
      simp only [xp7, 𝓡                   , 𝔦                      , 𝔧                      ,
        zero_add] at this
      norm_num1 at this
    exact mul_ne_zero h12p hxp
  have hcan : (Q0 : PowerSeries ℚ) *
      (PowerSeries.X * PowerSeries.derivative ℚ (schlesingerY a) + schlesingerY a) =
      (Q0 : PowerSeries ℚ) * schlesingerY a +
      ∑ b : Fin 13, (schlesingerNumer a b : PowerSeries ℚ) * schlesingerY b := by
    apply mul_left_cancel₀ hc12x
    have hl : ((𝒜            12 * xp7 : Polynomial ℚ) : PowerSeries ℚ) *
        ((Q0 : PowerSeries ℚ) *
          (PowerSeries.X * PowerSeries.derivative ℚ (schlesingerY a) + schlesingerY a)) =
        ((𝒜            12 * Qall : Polynomial ℚ) : PowerSeries ℚ) *
          (PowerSeries.X * PowerSeries.derivative ℚ (schlesingerY a) + schlesingerY a) := by
      dsimp only [Qall]; simp only [𝓅                 ]; ac_rfl
    rw [hl, hmulY]; symm; rw [mul_add, 𝒢             ]; symm
    have hsplit : ∀ b : Fin 13,
        ((𝒜            12 * xp7 * (Q0 * 𝒜            (if a = b then (1 : ℚ) else 0) + 𝒜            (schlesingerResidue0 a b) * Q0 +
          ∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) * schlesingerResidue k a b) *
            (𝒠            * Q0e k)) : Polynomial ℚ) : PowerSeries ℚ) * schlesingerY b =
        (if a = b then ((𝒜            12 * xp7 : Polynomial ℚ) : PowerSeries ℚ) *
          ((Q0 : PowerSeries ℚ) * schlesingerY b) else 0) +
        ((𝒜            12 * xp7 : Polynomial ℚ) : PowerSeries ℚ) *
          ((schlesingerNumer a b : PowerSeries ℚ) * schlesingerY b) := fun b => by
      have hsn : 𝒜            (schlesingerResidue0 a b) * Q0 +
          ∑ k : Fin 12, 𝒜            ((landauPoleDen7 k : ℚ) * schlesingerResidue k a b) *
            (𝒠            * Q0e k) = schlesingerNumer a b := rfl
      rw [add_assoc, hsn, mul_add, 𝔺                 , add_mul]
      refine congrArg₂ HAdd.hAdd ?_ ?_
      · by_cases hab : a = b
        · subst hab; simp only [↓reduceIte, map_one, mul_one, mul_assoc, 𝓅                 , 𝓮               ]
        · simp only [hab, ↓reduceIte, map_zero, mul_zero, 𝓶                  , zero_mul]
      · rw [𝓅                 , mul_assoc]
    simp_rw [hsplit, 𝒧                     ]
    simp only [𝔯                , 𝒦              , ↓reduceIte]
  have hD : (schlesingerDelta : PowerSeries ℚ) = PowerSeries.X * (Q0 : PowerSeries ℚ) := by
    change ((𝒠            * Q0 : Polynomial ℚ) : PowerSeries ℚ) = _
    rw [𝓅                 , 𝔭               ]
  have hadd : (Q0 : PowerSeries ℚ) * (PowerSeries.X *
      PowerSeries.derivative ℚ (schlesingerY a)) + (Q0 : PowerSeries ℚ) * schlesingerY a =
      (Q0 : PowerSeries ℚ) * schlesingerY a +
      ∑ b : Fin 13, (schlesingerNumer a b : PowerSeries ℚ) * schlesingerY b := by
    rw [← hcan, mul_add]
  rw [hD, mul_assoc]
  refine add_left_cancel (a := (Q0 : PowerSeries ℚ) * schlesingerY a) ?_
  rw [← hadd, add_comm]
  exact congrArg (· + (Q0 : PowerSeries ℚ) * schlesingerY a)
    (by rw [← mul_assoc, mul_comm PowerSeries.X, mul_assoc])

private noncomputable def zL1 (q : Polynomial ℤ) : ℕ := ∑ i ∈ q.support, (q.coeff i).natAbs
private lemma zL1_le (q : Polynomial ℤ) (s : Finset ℕ) (h : q.support ⊆ s) :
    zL1 q = ∑ i ∈ s, (q.coeff i).natAbs := 𝖞                 h fun _ _ hx => by simp only [𝕩.1                             hx, 𝕻              ]
private noncomputable def ipL1 (p : Polynomial ℚ) (B : ℕ) : Prop :=
  ∃ q : Polynomial ℤ, p = q.map (Int.castRingHom ℚ) ∧ zL1 q ≤ B
private lemma ip_zero : ipL1 0 0 := ⟨0, by simp only [𝖁                  ], by simp only [zL1, Ĭ                      , 𝕎                    , 𝕻              , 𝒴                    ,
  Std.le_refl]⟩
private lemma ip_one : ipL1 1 1 := ⟨1, by simp only [ķ                 ], by
  simpa only [zL1, 𝔰                   , 𝓱                   , ↓reduceIte, isUnit_one, 𝖜                   ] using (show ∑ i ∈ (1 : Polynomial ℤ).support,
    ((1 : Polynomial ℤ).coeff i).natAbs ≤ ∑ i ∈ ({0} : Finset ℕ),
    ((1 : Polynomial ℤ).coeff i).natAbs from 𝓲                           fun i hi => by
      simp only [𝔾                         , 𝔰                   ] at hi
      simp only [𝔉                   ]; split_ifs at hi with h <;> [exact h; exact absurd rfl hi])⟩
private lemma ip_mono {p B₁ B₂} (h : ipL1 p B₁) (hle : B₁ ≤ B₂) : ipL1 p B₂ :=
  let ⟨q, hq, hb⟩ := h; ⟨q, hq, le_trans hb hle⟩
private lemma ip_C (z : ℤ) : ipL1 (𝒜            (z : ℚ)) z.natAbs :=
  ⟨𝒜            z, by simp only [map_intCast, eq_intCast, ĺ                     ], by
    have hs : (𝒜            z).support ⊆ {0} := fun i hi => by
      simp only [𝔾                         , Polynomial.coeff_C] at hi
      rw [𝔉                   ]; split_ifs at hi with h
      · exact h
      · exact absurd rfl hi
    simpa only [zL1, eq_intCast, ge_iff_le, 𝓱                   , 𝕪                            ,
      Int.cast_eq] using 𝓲                           (f := fun i => ((𝒜            z).coeff i).natAbs) hs⟩
private lemma ip_X : ipL1 𝒠            1 :=
  ⟨𝒠           , by simp only [ļ               ], by
    rw [zL1, į                   ]
    simp only [𝓱                   , 𝔎                     , isUnit_one, 𝖜                   ,
      Std.le_refl]⟩
private lemma ip_neg {p B} (h : ipL1 p B) : ipL1 (-p) B :=
  let ⟨q, hq, hb⟩ := h; ⟨-q, by simp only [hq, ĸ                 ], by
    simpa only [zL1, ĭ                     , Polynomial.coeff_neg, 𝖀             ] using hb⟩
private lemma ip_add {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ + p₂) (B₁ + B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  let s := q₁.support ∪ q₂.support
  refine ⟨q₁ + q₂, by simp only [Ļ                 ], ?_⟩
  calc zL1 (q₁ + q₂) ≤ ∑ i ∈ s, ((q₁ + q₂).coeff i).natAbs := 𝓲                           Į                     
    _ ≤ ∑ i ∈ s, ((q₁.coeff i).natAbs + (q₂.coeff i).natAbs) := 𝔮                 fun i _ => by rw [𝓡                   ]; exact Ĕ                 _ _
    _ = zL1 q₁ + zL1 q₂ := by
        rw [𝒧                     , ← zL1_le q₁ s Finset.subset_union_left,
          ← zL1_le q₂ s Finset.subset_union_right]
    _ ≤ B₁ + B₂ := Nat.add_le_add b₁ b₂
private lemma ip_sub {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ - p₂) (B₁ + B₂) := by rw [sub_eq_add_neg]; exact ip_add h₁ (ip_neg h₂)
private lemma ip_mul {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ * p₂) (B₁ * B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  refine ⟨q₁ * q₂, by simp only [Ĺ                 ], ?_⟩
  let N := q₁.natDegree + q₂.natDegree + 1
  have hs1 : q₁.support ⊆ 𝒣            N := fun i hi =>
    𝒩.2                (by have := 𝔄                                   i hi; omega)
  have hs2 : q₂.support ⊆ 𝒣            N := fun i hi =>
    𝒩.2                (by have := 𝔄                                   i hi; omega)
  have hsm : (q₁ * q₂).support ⊆ 𝒣            N := fun i hi => 𝒩.2                (by
    have := le_trans (𝔄                                   i hi) 𝓚                          ; omega)
  calc zL1 (q₁ * q₂) ≤ ∑ k ∈ 𝒣            N, ((q₁ * q₂).coeff k).natAbs := 𝓲                           hsm
    _ ≤ ∑ k ∈ 𝒣            N, ∑ i ∈ 𝒣            (k + 1),
          (q₁.coeff i).natAbs * (q₂.coeff (k - i)).natAbs := 𝔮                 fun k _ => by
          rw [𝕑                   , 𝓍                                               ]
          have : ∀ (t : Finset ℕ) (g : ℕ → ℤ),
              (∑ x ∈ t, g x).natAbs ≤ ∑ x ∈ t, (g x).natAbs := fun t g =>
            Finset.induction_on t (by simp only [𝓩               , 𝕻              ,
              Std.le_refl]) fun a u ha ih => by
              rw [𝖟                 ha, 𝖟                 ha]
              exact le_trans (Ĕ                 _ _) (Nat.add_le_add_left ih _)
          exact le_trans (this _ _) (𝔮                 fun _ _ => by rw [𝕆             ])
    _ ≤ (∑ i ∈ 𝒣            N, (q₁.coeff i).natAbs) *
          (∑ j ∈ 𝒣            N, (q₂.coeff j).natAbs) := by
        rw [𝕈                , Finset.sum_mul_sum, ← 𝖔                  ]
        refine le_trans (le_of_eq (𝔍              (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 - x.2))
          (fun ⟨k, a⟩ hx => by
            rcases 𝓪.1                hx with ⟨hk, ha⟩
            have := 𝒩.1                hk; have := 𝒩.1                ha
            exact 𝒨.2                 ⟨𝔕.2                  ⟨𝒩.2                (by omega),
              𝒩.2                (by omega)⟩, by omega⟩)
          (fun ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ he => by
            dsimp only at he; rcases Prod.mk.inj he with ⟨he1, he2⟩
            have h1' : a₁ < k₁ + 1 := 𝒩.1                (𝓪.1                h₁).2
            have h2' : a₂ < k₂ + 1 := 𝒩.1                (𝓪.1                h₂).2
            obtain rfl : a₁ = a₂ := he1
            obtain rfl : k₁ = k₂ := by omega
            rfl)
          (fun ⟨a, b⟩ hx => by
            simp only [𝒨                , 𝔕                 , 𝒩               ] at hx
            exact ⟨⟨a + b, a⟩, 𝓪.2                ⟨𝒩.2                hx.2,
              𝒩.2                (show a < a + b + 1 by omega)⟩,
              by simp only [add_tsub_cancel_left]⟩)
          (fun _ _ => rfl)))
          (𝓲                           (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < N) _))
    _ = zL1 q₁ * zL1 q₂ := by rw [← zL1_le q₁ _ hs1, ← zL1_le q₂ _ hs2]
    _ ≤ B₁ * B₂ := 𝕥              b₁ b₂
private lemma ip_pow {p B} (h : ipL1 p B) : ∀ k, ipL1 (p ^ k) (B ^ k)
  | 0 => ip_one | k + 1 => by rw [pow_succ, pow_succ]; exact ip_mul (ip_pow h k) h
private lemma ip_sum {ι} (s : Finset ι) (f : ι → Polynomial ℚ) (b : ι → ℕ)
    (hf : ∀ i ∈ s, ipL1 (f i) (b i)) : ipL1 (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  revert hf; refine 𝔊                        s (fun _ => ip_zero) fun a t _ ih hf => ?_
  rw [𝔹              , 𝔹              ]
  exact ip_add (hf a (𝕠                    a t))
    (ih fun x hx => hf x (𝕔                      hx))
private lemma ip_prod {ι} (s : Finset ι) (f : ι → Polynomial ℚ) (b : ι → ℕ)
    (hf : ∀ i ∈ s, ipL1 (f i) (b i)) : ipL1 (∏ i ∈ s, f i) (∏ i ∈ s, b i) := by
  revert hf; refine 𝔊                        s (fun _ => ip_one) fun a t _ ih hf => ?_
  rw [𝕰               , 𝕰               ]
  exact ip_mul (hf a (𝕠                    a t))
    (ih fun x hx => hf x (𝕔                      hx))
private lemma ip_deriv {p D B} (hd : p.natDegree ≤ D) (h : ipL1 p B) :
    ipL1 p.derivative (D * B) := by
  rcases h with ⟨q, rfl, hb⟩
  have hqd : q.natDegree ≤ D := by
    rwa [Ĳ                                        Č                 ] at hd
  refine ⟨q.derivative, by simp only [Ņ                        ], ?_⟩
  calc zL1 q.derivative
      ≤ ∑ i ∈ 𝒣            D, (q.derivative.coeff i).natAbs := 𝓲                           fun i hi => 𝒩.2                (by
          rw [𝔾                         , 𝔷                          ] at hi
          have : i + 1 ≤ q.natDegree := Ľ                                  (fun h0 => hi (by
            simp only [h0, zero_mul])); omega)
    _ ≤ ∑ i ∈ 𝒣            D, D * (q.coeff (i + 1)).natAbs := 𝔮                 fun i hi => by
          rw [𝔷                          , 𝕆             ,
            show ((i : ℤ) + 1).natAbs = i + 1 by omega, mul_comm]
          exact 𝔂                    _ (𝒩.1                hi)
    _ ≤ D * zL1 q := by
        rw [← 𝒢             ]; refine ă                   D ?_
        rw [zL1_le q (𝒣            (D + 1)) fun i hi => 𝒩.2               
          (č                 (le_trans (𝔄                                   i hi) hqd)), 𝓷                     ]
        exact ę                _ _
    _ ≤ D * B := ă                   D hb
private lemma ip_foldr : ∀ (cs : List ℤ) (B : ℕ),
    cs.foldr (fun c s => c.natAbs + s) 0 ≤ B →
    ipL1 (cs.foldr (fun c acc => 𝒜            (c : ℚ) + 𝒠            * acc) 0) B
  | [], _, _ => ip_mono ip_zero (𝓼           _)
  | c :: cs, B, h => ip_mono (ip_add (ip_C c)
      (ip_mono (ip_mul ip_X (ip_foldr cs _ (le_refl _))) (by rw [one_mul]))) h
private lemma ip_eq_zero {p B M m} (hp : ipL1 p B) (hlt : B < M ^ m)
    (hev : ∀ r < m, p.eval ((M + r : ℕ) : ℚ) = 0) : p = 0 := by
  rcases hp with ⟨q, rfl, hb⟩
  have hfac : ∀ k ≤ m, ∃ s : Polynomial ℤ,
      q = s * ∏ r ∈ 𝒣            k, (𝒠            - 𝒜            ((M + r : ℕ) : ℤ)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨q, by rw [𝕓                     , mul_one]⟩
    | succ k ih =>
      intro hk; rcases ih (Nat.le_of_succ_le hk) with ⟨s, hs⟩
      have hqe : q.eval ((M + k : ℕ) : ℤ) = 0 := by
        have h0 : ((q.eval ((M + k : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
          simpa only [ŀ                          , eq_intCast] using hev k hk
        exact Č                  (h0.trans 𝒶.symm            )
      rw [hs, 𝒽                  , Ŀ                   ] at hqe
      have hp0 : (∏ r ∈ 𝒣            k,
          (𝒠            - 𝒜            ((M + r : ℕ) : ℤ)).eval ((M + k : ℕ) : ℤ)) ≠ 0 :=
        𝔏.2                       fun r hr => by
          have hrk := 𝒩.1                hr
          rw [𝕙                  , 𝓴                , 𝓎                ]
          intro he; have := Nat.cast_injective (R := ℤ) (sub_eq_zero.1 he); omega
      rcases ń.2                         ((mul_eq_zero.1 hqe).resolve_right hp0) with ⟨t, ht⟩
      exact ⟨t, by rw [hs, ht, 𝔖                     ]; ring1⟩
  rcases hfac m (le_refl m) with ⟨s, hs⟩
  let P : Polynomial ℤ := ∏ r ∈ 𝒣            m, (𝒠            - 𝒜            ((M + r : ℕ) : ℤ))
  have hp0_ge : M ^ m ≤ (P.coeff 0).natAbs := by
    have hpc : ∀ k, ((∏ r ∈ 𝒣            k,
        (𝒠            - 𝒜            ((M + r : ℕ) : ℤ))).coeff 0).natAbs =
        ∏ r ∈ 𝒣            k, (M + r) := fun k => by
      induction k with
      | zero => rw [𝕓                     , 𝕓                     , 𝕁                        ]; rfl
      | succ k ih =>
        rw [𝔖                     , Ķ                        , 𝕆             , ih, 𝕐                   , 𝔦                      , 𝔧                      ,
          zero_sub, 𝖀             , 𝔚                 , 𝔖                     ]
    dsimp only [P]; rw [hpc m]
    have hpl : ∀ k, M ^ k ≤ ∏ r ∈ 𝒣            k, (M + r) := fun k => by
      induction k with
      | zero => exact le_refl 1
      | succ k ih =>
        rw [pow_succ, 𝔖                     ]; exact 𝕥              ih (ę                M k)
    exact hpl m
  have hs0 : ∀ i, s.coeff i = 0 := fun i => by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hqi : q.coeff i = s.coeff i * P.coeff 0 := by
        rw [hs]; change (s * P).coeff i = _
        rw [𝕑                   , 𝓍                                               , 𝓔                    , 𝔤           , 𝓗                  fun j hj => by
            rw [ih j (𝒩.1                hj), zero_mul], zero_add]
      have hca : (q.coeff i).natAbs < M ^ m := lt_of_le_of_lt
        (by by_cases hi : i ∈ q.support
            · exact 𝔵                    (f := fun j => (q.coeff j).natAbs)
                (fun _ _ => 𝓼           _) hi
            · rw [𝕩.1                             hi]; exact 𝓼           _)
        (lt_of_le_of_lt hb hlt)
      rw [hqi, 𝕆             ] at hca
      rcases eq_or_ne (s.coeff i) 0 with h0 | h0
      · exact h0
      · exfalso
        have h1 : 1 ≤ (s.coeff i).natAbs := Int.natAbs_pos.2 h0
        have h2 : M ^ m ≤ (s.coeff i).natAbs * (P.coeff 0).natAbs :=
          le_trans (by rw [one_mul]; exact hp0_ge) (𝕥              h1 (le_refl _))
        omega
  have hse : s = 0 := ľ              fun i => by rw [hs0 i, 𝕎                    ]
  rw [hs, hse, zero_mul, 𝖁                  ]

private noncomputable def evalDP (sh : ℕ) : List ℕ → Polynomial ℚ
  | [] => 1
  | e :: es => (𝒠            + 𝒜            ((sh + 1 : ℕ) : ℚ)) ^ e * evalDP (sh + 1) es

private lemma evalDP_ev (n sh : ℕ) : ∀ es,
    (evalDP sh es).eval (n : ℚ) = ((evalDN (n + sh) es : ℕ) : ℚ)
  | [] => by simp only [evalDP, 𝕚                  , evalDN, 𝒬           ]
  | e :: es => by
    rw [evalDP, evalDN_cons, 𝒽                  , 𝖂                  , 𝓆                  , 𝓴                , 𝓎                , evalDP_ev n (sh + 1) es,
      show n + (sh + 1) = n + sh + 1 by omega]
    push_cast; ring1

private noncomputable def pDot (v : List (Polynomial ℚ)) : List (ℕ × ℤ) → Polynomial ℚ
  | [] => 0 | (a, k) :: r => 𝒜            (k : ℚ) * v.getD a 0 + pDot v r

private noncomputable def recSumTP (sh : ℕ) (zs : List (Polynomial ℚ)) (b0 : Polynomial ℚ) :
    List (ℕ × ℤ × List ℕ) → Polynomial ℚ
  | [] => b0
  | (iz, q, ed) :: tr => 𝒜            (q : ℚ) * evalDP sh ed * zs.getD iz 0 + recSumTP sh zs b0 tr

private noncomputable def recBackP (u : List (Polynomial ℚ)) (sh : ℕ) (zs : List (Polynomial ℚ)) :
    List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ)) → List (Polynomial ℚ)
  | [] => zs
  | (i, ci, eb, ts) :: rest =>
    recBackP u sh
      (recSumTP sh zs (𝒜            (ci : ℚ) * evalDP sh eb * u.getD i 0) ts :: zs) rest

private noncomputable def mapScaleYP (sh : ℕ) : List (List ℕ) → List (Polynomial ℚ) → List
  (Polynomial ℚ)
  | ed :: eds, z :: zs =>
    ((𝒠            + 𝒜            (sh : ℚ)) * evalDP sh ed * z) :: mapScaleYP sh eds zs
  | _, _ => []

private noncomputable def recStepP (u : List (Polynomial ℚ)) (sh : ℕ) : List (Polynomial ℚ) :=
  let zs := recBackP u sh [] recBackTbl
  recOutCols.map (pDot ((evalDP sh recE * u.getD 0 0) :: mapScaleYP sh recOutEds zs))

private noncomputable def recPoly (j : ℕ) : Polynomial ℚ :=
  (recurrenceCoefficients j).foldr (fun c r => 𝒜            (c : ℚ) + 𝒠            * r) 0

private noncomputable def recGoP : ℕ → List (Polynomial ℚ) → Polynomial ℚ → List (Polynomial ℚ)
  | 0, u, _ => u
  | j + 1, u, sc =>
    let sc' := 𝒜            120 * evalDP (j + 1) recE * sc
    match recStepP u (j + 1) with
    | h :: t => recGoP j ((h + sc' * recPoly j) :: t) sc'
    | [] => recGoP j [] sc'

private noncomputable def listEqAdd : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | a :: as, b :: bs, c :: cs => bAnd (Nat.beq (a + b) c) (listEqAdd as bs cs)
  | _, _, _ => false

private lemma evalDN_mul (m : ℕ) : ∀ {a b c : List ℕ}, listEqAdd a b c = true →
    evalDN m a * evalDN m b = evalDN m c
  | [], [], [], _ => by simp only [evalDN, mul_one]
  | a :: as, b :: bs, c :: cs, h => by
    have hab : a + b = c := Eq.mp 𝓖          (bAnd_l h)
    have ih := evalDN_mul (m + 1) (bAnd_r h)
    simp only [evalDN_cons, ← hab, pow_add]
    rw [← ih]; ring1

private noncomputable def tsLookup (off : ℕ) : List (ℕ × ℤ × List ℕ) → ℤ
  | [] => 0
  | (iz, q, _) :: tr => (if Nat.beq iz off then q else 0) + tsLookup off tr

private noncomputable def recTbOk : Bool :=
  allFin 16 fun idx =>
    let e := recBackTbl.getD idx.1 (0, 0, [], [])
    let i := e.1; let ci := e.2.1; let eb := e.2.2.1; let ts := e.2.2.2
    let ei := 16 - idx.1
    let di := (a0Z60.getD ei []).getD ei 0
    let k := ((-di).toNat / 60) - 1
    let oneK := (𝔳          6).map fun t => if Nat.beq t k then 1 else 0
    bAnd (Nat.beq i ei) (bAnd (Nat.beq ci (recRowC.getD ei 0))
    (bAnd (Nat.blt 0 ci) (bAnd (Nat.blt k 6)
    (bAnd (pnEq (pnOfZ (-(60 * ((k + 1 : ℕ) : ℤ)))) (pnOfZ di))
    (bAnd (listEqAdd eb oneK (recRowE.getD ei []))
    (bAnd (ts.all fun t => bAnd (Nat.blt t.1 idx.1)
      (listEqAdd t.2.2 (recRowE.getD (ei + 1 + t.1) []) eb))
    (allFin idx.1 fun off =>
      let r := ei + 1 + off.1
      pnEq (pnOfZ (tsLookup off.1 ts * 60 * (recRowC.getD r 0 : ℤ)))
        (pnOfZ ((a0Z60.getD r []).getD ei 0 * (ci : ℤ))))))))))
private noncomputable def recToEd : Bool :=
  allFin 16 fun idx =>
    bAnd (listEqAdd (recOutEds.getD idx.1 []) (recRowE.getD (idx.1 + 1) []) recE)
      (Nat.ble 1 (recRowE.getD (idx.1 + 1) []).sum)
private noncomputable def recToCol : Bool :=
  bAnd (Nat.beq recOutCols.length 17) (allFin 17 fun c =>
    let col := recOutCols.getD c.1 []
    bAnd (col.all fun p => Nat.blt p.1 17) (allFin 17 fun i =>
      pnEq (pnOfZ (spLookup i.1 col * (recRowC.getD i.1 0 : ℤ)))
        (pnOfZ (2 * (a1Z60.getD i.1 []).getD c.1 0))))
private noncomputable def recTr0 : Bool :=
  bAnd (allFin 16 fun idx => pnIsZ (pnGetM a0Z60 (idx.1 + 1) 0))
    (bAnd (allFin 17 fun i => Nat.blt 0 (recRowC.getD i.1 0))
      (allFin 16 fun j => Nat.ble (recurrenceCoefficients j.1).length 57))
private noncomputable def recTblChk : Bool := bAnd recTbOk (bAnd recToEd (bAnd recToCol recTr0))

private lemma recTblChk_true : recTblChk = true := Eq.refl true

private lemma recBackP_app (u : List (Polynomial ℚ)) (sh : ℕ)
    (l1 l2 : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ))) (zs : List (Polynomial ℚ)) :
    recBackP u sh zs (l1 ++ l2) = recBackP u sh (recBackP u sh zs l1) l2 := by
  induction l1 generalizing zs with | nil => rfl | cons _ _ ih => exact ih _

private lemma recBackP_len (u : List (Polynomial ℚ)) (sh : ℕ)
    (l : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ))) (zs : List (Polynomial ℚ)) :
    (recBackP u sh zs l).length = zs.length + l.length := by
  induction l generalizing zs with
  | nil => simp only [recBackP, 𝒱              , add_zero]
  | cons _ _ ih => simp only [recBackP, map_natCast, 𝒥                         , ih, 𝒤               ]; omega

private lemma recBackP_old (u : List (Polynomial ℚ)) (sh : ℕ)
    (l : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ))) (zs : List (Polynomial ℚ)) (k : ℕ) :
    (recBackP u sh zs l).getD (l.length + k) 0 = zs.getD k 0 := by
  induction l generalizing zs k with
  | nil => simp only [recBackP, 𝒱              , zero_add, 𝒥                         ]
  | cons e r ih =>
    rcases e with ⟨ui, ci, eb, ts⟩
    rw [recBackP, 𝒤               , show r.length + 1 + k = r.length + (k + 1) by omega, ih]; rfl

private noncomputable def p32 : ℕ → ℕ | 0 => 1 | k + 1 => Nat.mul 32 (p32 k)
private lemma p32_eq : ∀ k, p32 k = 32 ^ k
  | 0 => rfl | k + 1 => by rw [p32, show ∀ a b : ℕ, a.mul b = a * b from fun _ _ => rfl, p32_eq
    k, pow_succ']
private noncomputable def esSum : List ℕ → ℕ | [] => 0 | e :: es => Nat.add e (esSum es)
private noncomputable def bkZGo (zs : List ℕ)
    : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ)) → List ℕ
  | [] => zs
  | (_, ci, eb, ts) :: r =>
    let v := ts.foldr (fun (iz, q, ed) ac =>
      Nat.add (Nat.mul (Nat.mul (zAbs q) (p32 (esSum ed))) (zs.getD iz 0)) ac)
      (Nat.mul ci (p32 (esSum eb)))
    match v with | 0 => bkZGo (0 :: zs) r | n => bkZGo (n :: zs) r
private noncomputable def recBkZ : List ℕ := bkZGo [] recBackTbl
private noncomputable def recYB : List ℕ := p32 (esSum recE) :: (𝔳          16).map fun k =>
  Nat.mul (Nat.mul 16 (p32 (esSum (recOutEds.getD k [])))) (recBkZ.getD k 0)
private noncomputable def recStepL1Chk : Bool :=
  bAnd (recBackTbl.all fun (_, _, eb, ts) =>
    bAnd (Nat.ble eb.length 6) (ts.all fun (_, _, ed) => Nat.ble ed.length 6))
    (bAnd (recOutEds.all fun ed => Nat.ble ed.length 6)
      (recOutCols.all fun col => Nat.ble
        (col.foldr (fun (a, k) ac => Nat.add (Nat.mul (zAbs k) (recYB.getD a 0)) ac) 0)
        (Nat.pow (Nat.pow 2 55) 2)))
private lemma recStepL1Chk_true : recStepL1Chk = true := Eq.refl true

private lemma evalDP_ip {sh : ℕ} (hsh : sh ≤ 15) :
    ∀ (k : ℕ) (es : List ℕ), k + es.length ≤ 6 →
      ipL1 (evalDP (sh + k) es) (32 ^ esSum es)
  | _, [], _ => ip_one
  | k, e :: es, hk => by
    rw [evalDP, esSum, show Nat.add e (esSum es) = e + esSum es from rfl, pow_add]
    refine ip_mul (ip_pow (ip_mono (ip_add ip_X (ip_C ((sh + k + 1 : ℕ) : ℤ)))
      (by rw [𝔚                 ]; simp only [𝒤               ] at hk; omega)) e) ?_
    simpa only [Nat.add_assoc] using evalDP_ip hsh (k +
      1) es (by simp only [𝒤               ] at hk; omega)

private noncomputable def pw2 (k : ℕ) : ℕ := 2 ^ k

private lemma recStepP_ip (u : List (Polynomial ℚ)) (sh B : ℕ) (hsh : sh ≤ 15)
    (hu : ∀ i, ipL1 (u.getD i 0) B) :
    (recStepP u sh).length = 17 ∧ ∀ c, ipL1 ((recStepP u sh).getD c 0) (pw2 110 * B) := by
  refine ⟨by unfold recStepP; simp only [𝒥                         , recOutCols, 𝔩            , 𝕨            , Ħ           , 𝒤               , 𝒱              , zero_add, 𝓧            ],
    fun c => ?_⟩
  have hbkOk := bAnd_l recStepL1Chk_true
  have hedOk := bAnd_l (bAnd_r recStepL1Chk_true)
  have hcOk := bAnd_r (bAnd_r recStepL1Chk_true)
  have hed : ∀ es, es.length ≤ 6 → ipL1 (evalDP sh es) (32 ^ esSum es) :=
    fun es hl => by simpa only [𝕝           ] using evalDP_ip hsh 0 es (by simpa only
      [𝕅           ] using hl)
  have hbk : ∀ tbl (zp : List (Polynomial ℚ)) (zb : List ℕ),
      (∀ e ∈ tbl, e.2.2.1.length ≤ 6 ∧ ∀ t ∈ e.2.2.2, t.2.2.length ≤ 6) →
      (∀ i, ipL1 (zp.getD i 0) (zb.getD i 0 * B)) →
      ∀ i, ipL1 ((recBackP u sh zp tbl).getD i 0) ((bkZGo zb tbl).getD i 0 * B) := by
    intro tbl; induction tbl with
    | nil => intro _ _ _ hz; exact hz
    | cons e r ih =>
      rcases e with ⟨ui, ci, eb, ts⟩; intro zp zb hok hz
      rcases hok _ (𝔫                  ..) with ⟨heb, hts⟩
      have hbg : ∀ v : ℕ, (match v with | 0 => bkZGo (0 :: zb) r | n => bkZGo (n :: zb) r) =
        bkZGo (v :: zb) r := fun v => by cases v <;> rfl
      dsimp only [bkZGo]; rw [hbg]
      apply ih _ _ (fun x hx => hok x (𝔟                    _ hx))
      intro k; cases k <;> [skip; exact hz _]
      simp only [𝓈                  ]
      have hb0 : ipL1 (𝒜            (ci : ℚ) * evalDP sh eb * u.getD ui 0)
          (Nat.mul ci (p32 (esSum eb)) * B) := by
        simpa only [map_natCast, 𝒥                         , mul_assoc, p32_eq, 𝔗         , 𝒵               , 𝔚                 ] using
          ip_mul (ip_mul (ip_C (ci : ℤ)) (hed eb heb)) (hu ui)
      have hst : ∀ tr, (∀ t ∈ tr, t.2.2.length ≤ 6) →
          ipL1 (recSumTP sh zp (𝒜            (ci : ℚ) * evalDP sh eb * u.getD ui 0) tr)
            (tr.foldr (fun (iz, q, ed) ac => Nat.add (Nat.mul (Nat.mul (zAbs q)
              (p32 (esSum ed))) (zb.getD iz 0)) ac)
              (Nat.mul ci (p32 (esSum eb))) * B) := by
        intro tr; induction tr with
        | nil => intro _; exact hb0
        | cons t tr iht =>
          rcases t with ⟨iz, q, ed⟩; intro ht
          dsimp only [recSumTP, 𝓑              ]
          rw [show ∀ a b : ℕ, a.add b = a + b from fun _ _ => rfl, add_mul]
          refine ip_add ?_ (iht fun x hx => ht x (𝔟                    _ hx))
          have hm : ∀ a b : ℕ, a.mul b = a * b := fun _ _ => rfl
          rw [hm, hm, zAbs_eq, p32_eq, mul_assoc (q.natAbs * 32 ^ esSum ed)]
          exact ip_mul (ip_mul (ip_C q) (hed ed (ht _ (𝔫                  ..)))) (hz iz)
      exact hst ts hts
  have hzb := hbk recBackTbl [] [] (fun e he => by
    have h1 := 𝔴.1                hbkOk e he
    exact ⟨Eq.mp 𝓐          (bAnd_l h1), fun t ht =>
      Eq.mp 𝓐          (𝔴.1                (bAnd_r h1) t ht)⟩) (fun _ => by simp only
        [𝒥                         , 𝒱              , not_lt_zero, not_false_eq_true, getElem?_neg, 𝓨               , zero_mul, ip_zero])
  let yp : List (Polynomial ℚ) :=
    (evalDP sh recE * u.getD 0 0) :: mapScaleYP sh recOutEds (recBackP u sh [] recBackTbl)
  have hyp : ∀ a, ipL1 (yp.getD a 0) (recYB.getD a 0 * B) := fun a => by
    cases a
    · exact ip_mul (hed recE (by simp only [recE, 𝒤               , 𝒱              , zero_add, 𝓧            , Std.le_refl])) (hu 0)
    · rename_i k
      by_cases hk : k < 16
      · have hms : ∀ (eds : List (List ℕ)) (zs : List (Polynomial ℚ)) idx,
            idx < eds.length → idx < zs.length → (mapScaleYP sh eds zs).getD idx 0 =
            (𝒠            + 𝒜            (sh : ℚ)) * evalDP sh (eds.getD idx []) *
              zs.getD idx 0 := by
          intro eds; induction eds with
          | nil => intro _ _ h; simp only [𝒱              , not_lt_zero] at h
          | cons d dr ih =>
            intro zs idx h1 h2; cases zs <;> [simp only [𝒱              , not_lt_zero] at h2; skip]
            cases idx
            · rfl
            · refine ih _ _ ?_ ?_
              · simp only [𝒤               ] at h1; omega
              · simp only [𝒤               ] at h2; omega
        have hl1 : recOutEds.length = 16 := rfl
        have hl2 : (recBackP u sh [] recBackTbl).length = 16 := by rw [recBackP_len]; rfl
        have hyk : recYB.getD (k + 1) 0 =
            16 * 32 ^ esSum (recOutEds.getD k []) * recBkZ.getD k 0 := by
          simp only [𝔃        , recYB, p32_eq, 𝔗         , 𝕒                      , 𝓙              , 𝓠                , hk, getElem?_pos, List.getElem_map, List.getElem_range, 𝒾               ]
        have hdk : (recOutEds.getD k []).length ≤ 6 := by
          have hmem : recOutEds.getD k [] ∈ recOutEds := by
            simp only [𝔃        , 𝓊                        (hl1 ▸ hk), 𝒾               , 𝕏               ]
          exact Eq.mp 𝓐          (𝔴.1                hedOk _ hmem)
        dsimp only [yp]; rw [𝓁                  , hms _ _ k (hl1 ▸ hk) (hl2 ▸ hk), hyk]
        rw [mul_assoc (16 * 32 ^ esSum (recOutEds.getD k []))]
        have hsh16 : ipL1 (𝒠            + 𝒜            (sh : ℚ)) 16 :=
          ip_mono (ip_add ip_X (ip_C (sh : ℤ))) (by rw [𝔚                 ]; omega)
        exact ip_mul (ip_mul hsh16 (hed _ hdk)) (hzb k)
      · have hge : (mapScaleYP sh recOutEds (recBackP u sh [] recBackTbl)).getD k 0 = 0 := by
          have hml : ∀ (eds : List (List ℕ)) (zs : List (Polynomial ℚ)),
              (mapScaleYP sh eds zs).length ≤ eds.length := by
            intro eds; induction eds with
            | nil => simp only [mapScaleYP, 𝒱              , Std.le_refl, implies_true]
            | cons _ dr ih => intro zs; cases zs <;> simp only [mapScaleYP, 𝒱              , 𝒤               , le_add_iff_nonneg_left, zero_le, map_natCast, add_le_add_iff_right,
              ih]
          have : recOutEds.length ≤ k := by change 16 ≤ k; omega
          simp only [𝔃        , 𝕟                     (le_trans (hml _ _) this), 𝓨               ]
        dsimp only [yp]; rw [𝓁                  , hge]; exact ip_mono ip_zero (𝓼           _)
  have hpd : ∀ col, ipL1 (pDot yp col)
      (col.foldr (fun (a, k) ac => Nat.add (Nat.mul (zAbs k) (recYB.getD a 0)) ac) 0 * B) := by
    intro col; induction col with
    | nil => simp only [pDot, 𝒥                         , 𝔗         , Ĉ         , 𝓓             ,
      zero_mul, ip_zero]
    | cons p r ih =>
      rcases p with ⟨a, k⟩
      simp only [pDot, 𝓑              ,
        (show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl),
        (show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl), add_mul, mul_assoc]
      exact ip_add (ip_mul (by rw [zAbs_eq]; exact ip_C k) (hyp a)) ih
  unfold recStepP
  by_cases hc : c < recOutCols.length
  · have hle := Eq.mp 𝓐          (𝔴.1                hcOk _ (𝕏                hc))
    simp only [𝔃        , 𝔝                , 𝓊                        hc, 𝕕              , 𝒾               ]
    refine ip_mono (hpd _) (𝔂                    B ?_)
    have hpw : Nat.pow (Nat.pow 2 55) 2 = pw2 110 := by
      change (2 ^ 55) ^ 2 = 2 ^ 110; rw [← pow_mul]
    rwa [← hpw]
  · rw [𝔃        , 𝔝                , 𝕟                     (𝕗                hc), 𝕵              , 𝓨               ]
    exact ip_mono ip_zero (𝓼           _)

private lemma mapScale_rel (n sh : ℕ) :
    ∀ (eds : List (List ℕ)) (zp : List (Polynomial ℚ)) (zn : List PN),
      zp.length = zn.length →
      (∀ k, ((pnVal (pnGetL zn k) : ℤ) : ℚ) = (zp.getD k 0).eval (n : ℚ)) →
      ∀ k, ((pnVal (pnGetL (mapScaleY (n + sh) eds zn) k) : ℤ) : ℚ) =
        ((mapScaleYP sh eds zp).getD k 0).eval (n : ℚ)
  | [], _, _, _, _, _ => by simp only [pnVal, mapScaleY, pnGetL, pnZ, 𝒡                   ,
    CharP.cast_eq_zero, 𝒶            , mapScaleYP, 𝒥                         , 𝒱              ,
    not_lt_zero, not_false_eq_true, getElem?_neg, 𝓨               , 𝓰                   ]
  | _ :: _, [], [], _, _, _ => by simp only [pnVal, mapScaleY, pnGetL, pnZ, 𝒡                   ,
    CharP.cast_eq_zero, 𝒶            , mapScaleYP, 𝒥                         , 𝒱              ,
    not_lt_zero, not_false_eq_true, getElem?_neg, 𝓨               , 𝓰                   ]
  | _ :: _, [], _ :: _, hl, _, _ => by cases hl
  | _ :: _, _ :: _, [], hl, _, _ => by cases hl
  | ed :: er, p :: pr, z :: zr, hl, hr, k => by
    simp only [mapScaleY, mapScaleYP]; rw [pnGetL_cons]
    cases k with
    | zero =>
      have h0 := hr 0; simp only [pnGetL, 𝓈                  ] at h0
      simp only [pnGetL, 𝓈                  , pnMulN_v,
        (show ∀ a b : ℕ, a.mul b = a * b from fun _ _ => rfl), 𝒳           , 𝒿           , 𝒵               , 𝓂           , 𝓫           , h0, evalDP_ev, 𝒽                  , 𝓆                  , 𝓴                , 𝓎                ]
    | succ k' =>
      exact mapScale_rel n sh er pr zr (𝔓.inj        hl) (fun j => hr (j + 1)) k'

private lemma a0_tri_split (yv : Fin 17 → ℚ) (i : Fin 17) :
    (∑ r : Fin 17, yv r * fcc7A0Q r i) = yv i * fcc7A0Q i i +
      ∑ off : Fin (16 - i.1), yv ⟨i.1 + 1 + off.1, by omega⟩ *
        fcc7A0Q ⟨i.1 + 1 + off.1, by omega⟩ i := by
  have htri : ∀ r : Fin 17, r.1 < i.1 → fcc7A0Q r i = 0 := fun r hlt => by
    have hz := pnIsZ_v (allFin_eq (allFin_eq a0TriChk_true i) ⟨r.1, hlt⟩)
    dsimp only [pnGetM] at hz; rw [pnOfZ_v] at hz; dsimp only [fcc7A0Q]; rw [hz]; norm_num1
  rw [← Finset.add_sum_erase _ _ (𝒦               i)]; congr 1
  rw [← Finset.sum_filter_of_ne (p := fun r : Fin 17 => i.1 < r.1) fun r hr hnz => by
    have hne : r.1 ≠ i.1 := fun h => (𝕱.1                hr).1 (Fin.ext h)
    exact Nat.lt_of_le_of_ne (Nat.not_lt.1 fun hlt => hnz (by rw [htri r hlt, mul_zero])) hne.symm]
  have hfe : (𝒪.erase           i).filter (fun r : Fin 17 => i.1 < r.1) =
      𝒪.filter           (fun r : Fin 17 => i.1 < r.1) := by
    ext r; simp only [𝒨                , 𝕱               , 𝒦              , and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun e => by subst e; exact Nat.lt_irrefl _ h, h⟩⟩
  rw [hfe]; symm
  exact 𝔍              (fun (o : Fin (16 - i.1)) _ => (⟨i.1 + 1 + o.1, by omega⟩ : Fin 17))
    (fun o _ => 𝒨.2                 ⟨𝒦               _, by dsimp only; omega⟩)
    (fun a _ b _ h => Fin.ext (by have h1 := congrArg Fin.val h; dsimp only at h1; omega))
    (fun r hr => by
      have := (𝒨.1                 hr).2
      exact ⟨⟨r.1 - i.1 - 1, by omega⟩, 𝒦               _, Fin.ext (by dsimp only; omega)⟩)
    (fun _ _ => rfl)

private lemma evalDN_oneK (m k0 : ℕ) (hk0 : k0 < 6) :
    evalDN m ((𝔳          6).map fun t => if Nat.beq t k0 then 1 else 0) = m + k0 + 1 := by
  have h1 : ∀ (u : ℕ) (l : List ℕ), (∀ x ∈ l, x = 0) → evalDN u l = 1 := by
    intro u l; induction l generalizing u with
    | nil => intro _; rfl
    | cons x xs ihx =>
      intro hl; rw [evalDN_cons, hl _ 𝔫                 , pow_zero, one_mul]
      exact ihx (u + 1) fun y hy => hl y (𝔟                    _ hy)
  have h : ∀ (r s k : ℕ), k < r →
      evalDN s ((𝔳          r).map fun t => if Nat.beq t k then 1 else 0) = s + k + 1 := by
    intro r; induction r with
    | zero => intro _ _ hk; omega
    | succ r ih =>
      intro s k hk; rw [List.range_succ_eq_map, 𝕨            , List.map_map, evalDN_cons]
      cases k with
      | zero =>
        rw [show (if Nat.beq 0 0 = true then 1 else 0) = 1 from rfl, pow_one,
          h1 (s + 1) _ fun x hx => by
          rcases 𝕘.1            hx with ⟨_, _, rfl⟩; rfl, mul_one, 𝕝           ]
      | succ k' =>
        rw [if_neg (by simp only [𝓖         , Ė               , 𝓜                  , one_ne_zero,
          and_false, not_false_eq_true]), pow_zero, one_mul]
        have hm : List.map ((fun t => if Nat.beq t (k' + 1) then 1 else 0) ∘ 𝔓       )
            (𝔳          r) = (𝔳          r).map fun t => if Nat.beq t k' then 1 else 0 :=
          List.map_congr_left fun _ _ => rfl
        rw [hm, ih (s + 1) k' (𝔛                      hk)]; omega
  exact h 6 m k0 hk0

private lemma recSumTP_ev (sh n m idx i1 : ℕ) (hm : n + sh = m) (z0 zp : List (Polynomial ℚ))
    (b0 : Polynomial ℚ) (eb : List ℕ)
    (hpos : ∀ es : List ℕ, (0 : ℚ) < ((evalDN m es : ℕ) : ℚ))
    (hz : ∀ off < idx, z0.getD off 0 = zp.getD (i1 + off) 0) :
    ∀ l : List (ℕ × ℤ × List ℕ),
      (∀ t ∈ l, t.1 < idx ∧ evalDN m t.2.2 *
        evalDN m (recRowE.getD (i1 + 1 + t.1) []) = evalDN m eb) →
      (recSumTP sh z0 b0 l).eval (n : ℚ) = b0.eval (n : ℚ) +
        ∑ off : Fin idx, ((tsLookup off.1 l : ℤ) : ℚ) * ((evalDN m eb : ℕ) : ℚ) /
          ((evalDN m (recRowE.getD (i1 + 1 + off.1) []) : ℕ) : ℚ) *
          (zp.getD (i1 + off.1) 0).eval (n : ℚ)
  | [], _ => by simp only [recSumTP, tsLookup, 𝒶            , zero_mul, 𝒥                         ,
    zero_div, 𝒴                    , add_zero]
  | ⟨iz, q, ed⟩ :: tr, hl => by
    rcases hl _ 𝔫                  with ⟨hiz, hed⟩
    simp only [recSumTP, 𝓆                  , 𝒽                  , 𝓎                , evalDP_ev, hm,
      recSumTP_ev sh n m idx i1 hm z0 zp b0 eb hpos hz tr fun x hx =>
        hl x (𝔟                    _ hx),
      tsLookup, 𝒿           , add_mul, add_div, 𝒧                     ]
    rw [← add_assoc, add_comm (_ * _ * (z0.getD iz 0).eval _), add_assoc]; congr 1
    symm; rw [𝒲                           ⟨iz, hiz⟩ (𝒦               _)]
    · simp only [𝓬           , ↓reduceIte]; rw [hz iz hiz]
      have hedq : ((evalDN m eb : ℕ) : ℚ) = ((evalDN m ed : ℕ) : ℚ) *
          ((evalDN m (recRowE.getD (i1 + 1 + iz) []) : ℕ) : ℚ) := by
        exact_mod_cast hed.symm
      rw [hedq, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt (hpos _))]
    · intro o _ ho
      rw [if_neg (fun hb => ho (Fin.ext (Eq.mp 𝓖          hb).symm))]; simp only [𝒶            ,
        zero_mul, 𝒥                         , zero_div]

private lemma recStepP_rel (u : List (Polynomial ℚ)) (v : List PN) (n sh : ℕ)
    (hrel : ∀ i, ((pnVal (pnGetL v i) : ℤ) : ℚ) = (u.getD i 0).eval (n : ℚ)) :
    (recStep v (n + sh)).length = 17 ∧
    (∀ c, ((pnVal (pnGetL (recStep v (n + sh)) c) : ℤ) : ℚ) =
      ((recStepP u sh).getD c 0).eval (n : ℚ)) ∧
    (∀ c, (recStepP u sh).getD c 0 =
      pDot ((evalDP sh recE * u.getD 0 0) ::
        mapScaleYP sh recOutEds (recBackP u sh [] recBackTbl)) (recOutCols.getD c [])) ∧
    (∀ k, ((pnVal (pnGetL (pnCons (pnMulN (evalDN (n + sh) recE) (pnGetL v 0))
        (mapScaleY (n + sh) recOutEds (recBackGo v (n + sh) [] recBackTbl))) k) : ℤ) : ℚ) =
      (((evalDP sh recE * u.getD 0 0) ::
        mapScaleYP sh recOutEds (recBackP u sh [] recBackTbl)).getD k 0).eval (n : ℚ)) := by
  have hst : ∀ (zp : List (Polynomial ℚ)) (zn : List PN) (bp : Polynomial ℚ) (bn : PN) ts,
      (∀ k, ((pnVal (pnGetL zn k) : ℤ) : ℚ) = (zp.getD k 0).eval (n : ℚ)) →
      ((pnVal bn : ℤ) : ℚ) = bp.eval (n : ℚ) →
      ((pnVal (recSumT (n + sh) zn bn ts) : ℤ) : ℚ) = (recSumTP sh zp bp ts).eval (n : ℚ) := by
    intro zp zn bp bn ts hz hb; induction ts with
    | nil => exact hb
    | cons t tr ih =>
      rcases t with ⟨iz, q, ed⟩
      simp only [recSumT, recSumTP, pnAdd_v, pnMulZ_v, pnMulN_v, 𝒿           , 𝒳           , 𝒵               , 𝓆                  , 𝒽                  , 𝓎                ,
        evalDP_ev, hz, ih]; ring1
  have hbk : ∀ tbl (zp : List (Polynomial ℚ)) (zn : List PN),
      (∀ k, ((pnVal (pnGetL zn k) : ℤ) : ℚ) = (zp.getD k 0).eval (n : ℚ)) →
      ∀ k, ((pnVal (pnGetL (recBackGo v (n + sh) zn tbl) k) : ℤ) : ℚ) =
        ((recBackP u sh zp tbl).getD k 0).eval (n : ℚ) := by
    intro tbl; induction tbl with
    | nil => intro _ _ hz; exact hz
    | cons e rest ih =>
      rcases e with ⟨i, ci, eb, ts⟩; intro zp zn hz; refine ih _ _ fun k => ?_
      rw [pnGetL_cons]; cases k with
      | zero =>
        refine hst zp zn _ _ ts hz ?_
        simp only [pnMulN_v, (show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl), 𝒳           , 𝒵               , 𝓂           , hrel, 𝒽                  , 𝓎                , evalDP_ev, mul_assoc]
      | succ k' => exact hz k'
  have hdot : ∀ (yp : List (Polynomial ℚ)) (yn : List PN) (col : List (ℕ × ℤ)),
      (∀ k, ((pnVal (pnGetL yn k) : ℤ) : ℚ) = (yp.getD k 0).eval (n : ℚ)) →
      ((pnVal (pnDot yn col) : ℤ) : ℚ) = (pDot yp col).eval (n : ℚ) := by
    intro yp yn col hy; induction col with
    | nil => simp only [pnVal, pnDot, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            ,
      pDot, 𝓰                   ]
    | cons e r ih =>
      rcases e with ⟨a, k⟩
      simp only [pnDot_step, 𝒿           , 𝒳           , hy, 𝒥                         , ih, pDot,
        map_intCast, 𝓆                  , 𝒽                  , 𝕹                      ]
  have hbk_len : ∀ tbl (zn : List PN),
      (recBackGo v (n + sh) zn tbl).length = zn.length + tbl.length := by
    intro tbl; induction tbl with
    | nil => simp only [recBackGo, 𝒱              , add_zero, implies_true]
    | cons e r ih =>
      rcases e with ⟨_, _, _, _⟩; intro zn; dsimp only [recBackGo]; rw [ih,
        pnCons_eq]; simp only [𝔗         , 𝒤               ]; omega
  have hmc_len : ∀ ys (cols : List (List (ℕ × ℤ))), (mapCols ys cols).length = cols.length := by
    intro ys cols; induction cols with
    | nil => rfl
    | cons col cs ih => rw [mapCols, pnCons_eq, 𝒤               , 𝒤               , ih]
  have hy_rel_t : ∀ tbl k,
      ((pnVal (pnGetL (pnCons (pnMulN (evalDN (n + sh) recE) (pnGetL v 0))
        (mapScaleY (n + sh) recOutEds (recBackGo v (n + sh) [] tbl))) k) : ℤ) : ℚ) =
      (((evalDP sh recE * u.getD 0 0) ::
        mapScaleYP sh recOutEds (recBackP u sh [] tbl)).getD k 0).eval (n : ℚ) := fun tbl k => by
    rw [pnGetL_cons]; cases k with
    | zero => simp only [pnGetL, pnMulN_v, 𝒳           , 𝒵               , hrel 0, 𝒥                         , 𝒤               , lt_add_iff_pos_left, 𝒷                   ,
      zero_le, getElem?_pos, 𝓉                     , 𝒾               , 𝒽                  ,
      evalDP_ev]
    | succ k' =>
      exact mapScale_rel n sh recOutEds (recBackP u sh [] tbl)
        (recBackGo v (n + sh) [] tbl) (by rw [recBackP_len, hbk_len]; rfl)
        (hbk tbl [] [] fun _ => by simp only [pnVal, pnGetL, pnZ, 𝒡                   ,
          CharP.cast_eq_zero, 𝒶            , 𝒥                         , 𝒱              ,
          not_lt_zero, not_false_eq_true, getElem?_neg, 𝓨               , 𝓰                   ]) k'
  have hmap_g : ∀ (tbl : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ))) (zp : List (Polynomial ℚ)),
      recBackP u sh [] tbl = zp → ∀ c,
      (recOutCols.map (pDot ((evalDP sh recE * u.getD 0 0) :: mapScaleYP sh recOutEds
        (recBackP u sh [] tbl)))).getD c 0 =
      pDot ((evalDP sh recE * u.getD 0 0) :: mapScaleYP sh recOutEds zp)
        (recOutCols.getD c []) := fun tbl zp hzp c => by
    rw [hzp]; by_cases hc : c < recOutCols.length
    · simp only [𝔃        , 𝔝                , 𝓊                        hc, 𝕕              , 𝒾               ]
    · simp only [𝔃        , 𝔝                , 𝕟                     (𝕗                hc), 𝕵              , 𝓨               , pDot]
  have hsr : ∀ tbl (z : List PN), recBackGo v (n + sh) [] tbl = z → ∀ c,
      pnVal (pnGetL (mapCols (pnCons (pnMulN (evalDN (n + sh) recE) (pnGetL v 0))
        (mapScaleY (n + sh) recOutEds (recBackGo v (n + sh) [] tbl))) recOutCols) c) =
      pnVal (pnDot (pnCons (pnMulN (evalDN (n + sh) recE) (pnGetL v 0))
        (mapScaleY (n + sh) recOutEds z)) (recOutCols.getD c [])) := by
    intro tbl z h c; rw [← h]; exact mapCols_get _ _ c
  have hcol17 : recOutCols.length = 17 :=
    Eq.mp 𝓖          (bAnd_l (bAnd_l (bAnd_r (bAnd_r recTblChk_true))))
  refine ⟨by unfold recStep; rw [hmc_len, hcol17], fun c => ?_,
    hmap_g recBackTbl _ rfl, hy_rel_t recBackTbl⟩
  obtain ⟨zp, hzp⟩ : ∃ zp, recBackP u sh [] recBackTbl = zp := ⟨_, rfl⟩
  obtain ⟨zn, hzn⟩ : ∃ zn, recBackGo v (n + sh) [] recBackTbl = zn := ⟨_, rfl⟩
  have hy := hy_rel_t recBackTbl; rw [hzp, hzn] at hy
  rw [show pnVal (pnGetL (recStep v (n + sh)) c) = _ from hsr recBackTbl zn hzn c,
    show (recStepP u sh).getD c 0 = _ from hmap_g recBackTbl zp hzp c]
  exact hdot _ _ _ hy

private lemma recStepP_yv (u zp : List (Polynomial ℚ)) (n sh : ℕ) (hsh : 0 < sh)
    (hzp : recBackP u sh [] recBackTbl = zp) :
    let m := n + sh
    let yv : Fin 17 → ℚ := fun i =>
      if i.1 = 0 then (u.getD 0 0).eval (n : ℚ) / (m : ℚ)
      else (zp.getD (i.1 - 1) 0).eval (n : ℚ) /
        (((recRowC.getD i.1 0 : ℕ) : ℚ) * ((evalDN m (recRowE.getD i.1 []) : ℕ) : ℚ))
    ∀ i : Fin 17, (m : ℚ) * yv i - (∑ r : Fin 17, yv r * fcc7A0Q r i) =
      (u.getD i.1 0).eval (n : ℚ) := by
  have hbOk : recTbOk = true := bAnd_l recTblChk_true
  have hr0 : recTr0 = true := bAnd_r (bAnd_r (bAnd_r recTblChk_true))
  have hrc_pos : ∀ i : Fin 17, 0 < recRowC.getD i.1 0 :=
    fun i => Eq.mp 𝓏          (allFin_eq (bAnd_l (bAnd_r hr0)) i)
  have htk_g : ∀ (tbl : List (ℕ × ℕ × List ℕ × List (ℕ × ℤ × List ℕ))) idx,
      idx < tbl.length → tbl.take (idx + 1) =
      tbl.take idx ++ [tbl.getD idx (0, 0, [], [])] := fun tbl idx hlt => by
    simp only [List.take_add_one, 𝓊                        hlt, Option.toList_some, 𝒥                         , 𝒾               ]
  have hlen16 : recBackTbl.length = 16 := rfl
  have htk_step : ∀ idx < 16, recBackTbl.take (idx + 1) =
      recBackTbl.take idx ++ [recBackTbl.getD idx (0, 0, [], [])] :=
    fun idx hidx => htk_g recBackTbl idx (hlen16.symm ▸ hidx)
  intro m yv i
  have hm0 : (m : ℚ) ≠ 0 := 𝒯.2                (by omega)
  have hposD : ∀ es, (0 : ℚ) < ((evalDN m es : ℕ) : ℚ) :=
    fun es => by exact_mod_cast evalDN_pos m es
  by_cases hi0 : i.1 = 0
  · have hs0 : (∑ r : Fin 17, yv r * fcc7A0Q r i) = 0 := 𝓗                  fun r _ => by
      by_cases hr : r.1 = 0
      · obtain rfl : r = 0 := Fin.ext hr; obtain rfl : i = 0 := Fin.ext hi0
        have h00 : fcc7A0Q 0 0 = 0 := by change ((0 : ℤ) : ℚ) / 60 = 0; norm_num1
        rw [h00, mul_zero]
      · have hz := pnIsZ_v (allFin_eq (bAnd_l hr0) ⟨r.1 - 1, by omega⟩)
        simp only [pnGetM, pnOfZ_v, show r.1 - 1 + 1 = r.1 by omega] at hz
        dsimp only [fcc7A0Q]; rw [hi0, hz]; simp only [𝒶            , zero_div, mul_zero]
    rw [hs0, sub_zero]; dsimp only [yv]; rw [if_pos hi0, mul_div_cancel₀ _ hm0, hi0]
  · let idx := 16 - i.1
    have hidx : idx < 16 := by omega
    have hexp : 16 - idx = i.1 := by omega
    have hbi := allFin_eq hbOk ⟨idx, hidx⟩
    rcases he : recBackTbl.getD idx (0, 0, [], []) with ⟨ii, ci, eb, ts⟩
    simp only [he] at hbi
    have hii : ii = i.1 := (Eq.mp 𝓖          (bAnd_l hbi)).trans hexp
    have hci : ci = recRowC.getD i.1 0 := hexp ▸ Eq.mp 𝓖          (bAnd_l (bAnd_r hbi))
    have hcip : 0 < ci := Eq.mp 𝓏          (bAnd_l (bAnd_r (bAnd_r hbi)))
    have hk6 : (-(a0Z60.getD i.1 []).getD i.1 0).toNat / 60 - 1 < 6 :=
      hexp ▸ Eq.mp 𝓏          (bAnd_l (bAnd_r (bAnd_r (bAnd_r hbi))))
    have hdi := pnEq_v (bAnd_l (bAnd_r (bAnd_r (bAnd_r (bAnd_r hbi)))))
    simp only [pnOfZ_v, hexp] at hdi
    set k := (-(a0Z60.getD i.1 []).getD i.1 0).toNat / 60 - 1
    have hebi := evalDN_mul m (bAnd_l (bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r hbi))))))
    simp only [hexp] at hebi; rw [evalDN_oneK m k hk6] at hebi
    have hrb7 := bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r hbi)))))
    have htsa := 𝔴.1                (bAnd_l hrb7)
    have htsq := bAnd_r hrb7
    set z0 := recBackP u sh [] (recBackTbl.take idx)
    have hz_old : ∀ off < idx, z0.getD off 0 = zp.getD (i.1 + off) 0 := fun off _ => by
      symm; rw [← hzp, ← 𝖓                     idx recBackTbl, recBackP_app]
      have hdl : (recBackTbl.drop idx).length = i.1 := by
        simp only [Ē               , hlen16]; omega
      simpa only [𝒥                         , hdl] using
        recBackP_old u sh (recBackTbl.drop idx) z0 off
    have hzp_i : zp.getD (i.1 - 1) 0 =
        recSumTP sh z0 (𝒜            (ci : ℚ) * evalDP sh eb * u.getD ii 0) ts := by
      rw [← hzp, ← 𝖓                     (idx + 1) recBackTbl, recBackP_app]
      have hdl : (recBackTbl.drop (idx + 1)).length = i.1 - 1 := by
        simp only [Ē               ,
        hlen16, 𝕳                ]; omega
      have h0 := recBackP_old u sh (recBackTbl.drop (idx + 1))
        (recBackP u sh [] (recBackTbl.take (idx + 1))) 0
      simp only [hdl, add_zero] at h0; rw [h0, htk_step idx hidx, recBackP_app, he]; rfl
    have hcev : (zp.getD (i.1 - 1) 0).eval (n : ℚ) =
        (ci : ℚ) * ((evalDN m eb : ℕ) : ℚ) *
        ((u.getD i.1 0).eval (n : ℚ) +
          ∑ off : Fin idx, yv ⟨i.1 + 1 + off.1, by omega⟩ *
            fcc7A0Q ⟨i.1 + 1 + off.1, by omega⟩ i) := by
      have hbf : (𝒜            (ci : ℚ) * evalDP sh eb * u.getD ii 0).eval (n : ℚ) =
          (ci : ℚ) * ((evalDN m eb : ℕ) : ℚ) * (u.getD i.1 0).eval (n : ℚ) := by
        simp only [𝒽                  , 𝓎                , evalDP_ev, hii]; rfl
      rw [hzp_i, recSumTP_ev sh n m idx i.1 rfl z0 zp _ eb hposD hz_old ts (fun t ht => by
        have h0 := htsa t ht
        exact ⟨Eq.mp 𝓏          (bAnd_l h0), hexp ▸ evalDN_mul m (bAnd_r h0)⟩),
        hbf, mul_add, 𝒢             ]; congr 1
      refine 𝒞                rfl fun off _ => ?_
      have hq := pnEq_q (allFin_eq htsq off)
      simp only [pnOfZ_v, hexp, 𝒳           , 𝒵               , 𝔔             ] at hq
      set r := i.1 + 1 + off.1
      have hr17 : r < 17 := by omega
      have hcr0 : ((recRowC.getD r 0 : ℕ) : ℚ) ≠ 0 :=
        𝒯.2                (ne_of_gt (hrc_pos ⟨r, hr17⟩))
      have hdr0 : ((evalDN m (recRowE.getD r []) : ℕ) : ℚ) ≠ 0 := ne_of_gt (hposD _)
      dsimp only [yv, fcc7A0Q]
      rw [if_neg (by omega : r ≠ 0), show r - 1 = i.1 + off.1 by omega]
      have hq' : ((tsLookup off.1 ts : ℤ) : ℚ) =
          (((a0Z60.getD r []).getD i.1 0 : ℤ) : ℚ) * (ci : ℚ) /
            (60 * ((recRowC.getD r 0 : ℕ) : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero (by norm_num1) hcr0)]; linarith
      have hfd : ∀ a c rc eb0 d z : ℚ,
          a * c / (60 * rc) * eb0 / d * z = c * eb0 * (z / (rc * d) * (a / 60)) :=
        fun _ _ _ _ _ _ => by simp only [div_eq_mul_inv, mul_inv]; ring1
      rw [hq']; exact hfd _ _ _ _ _ _
    have hsplit := a0_tri_split yv i
    have hdiag : (m : ℚ) - fcc7A0Q i i = ((m + k + 1 : ℕ) : ℚ) := by
      dsimp only [fcc7A0Q]; rw [← hdi]; push_cast; ring1
    have hmk0 : ((m + k + 1 : ℕ) : ℚ) ≠ 0 := 𝒯.2                (by omega)
    have hci0 : (ci : ℚ) ≠ 0 := 𝒯.2                (by omega)
    have hdeb0 : ((evalDN m eb : ℕ) : ℚ) ≠ 0 := ne_of_gt (hposD _)
    have hyvi : ((m + k + 1 : ℕ) : ℚ) * yv i = (u.getD i.1 0).eval (n : ℚ) +
        ∑ off : Fin idx, yv ⟨i.1 + 1 + off.1, by omega⟩ *
          fcc7A0Q ⟨i.1 + 1 + off.1, by omega⟩ i := by
      have hfd2 : ∀ a b c x : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
          a * (b * c * x / (b * (c * a))) = x := fun _ _ _ _ ha hb hc => by
            rw [mul_div_assoc', div_eq_iff (mul_ne_zero hb (mul_ne_zero hc ha))]; ring1
      dsimp only [yv]; rw [if_neg hi0, ← hci, ← hebi, hcev, 𝓂           ]
      exact hfd2 _ _ _ _ hmk0 hci0 hdeb0
    rw [hsplit]
    have : (m : ℚ) * yv i - yv i * fcc7A0Q i i = ((m + k + 1 : ℕ) : ℚ) * yv i := by
      rw [← hdiag]; ring1
    linarith

private lemma recStepP_col (u : List (Polynomial ℚ)) (v : List PN) (yn : List PN)
    (n sh m : ℕ) (yv : Fin 17 → ℚ)
    (hev : ∀ c, ((pnVal (pnGetL (recStep v m) c) : ℤ) : ℚ) =
      ((recStepP u sh).getD c 0).eval (n : ℚ))
    (hsc : recStep v m = mapCols yn recOutCols)
    (hyn_eq : ∀ i : Fin 17, ((pnVal (pnGetL yn i.1) : ℤ) : ℚ) =
      ((recRowC.getD i.1 0 : ℕ) : ℚ) * ((evalDN m recE : ℕ) : ℚ) * ((m : ℚ) * yv i))
    (hyv : ∀ i : Fin 17, (m : ℚ) * yv i - (∑ r : Fin 17, yv r * fcc7A0Q r i) =
      (u.getD i.1 0).eval (n : ℚ)) (hmpos : 0 < m) :
    ∑ c : Fin 17, ((recStepP u sh).getD c.1 0).eval (n : ℚ) * boVec 7 (m - 1) (fcc7Fin c) =
      120 * ((evalDN m recE : ℕ) : ℚ) *
        ∑ c : Fin 17, (u.getD c.1 0).eval (n : ℚ) * boVec 7 m (fcc7Fin c) := by
  have hoCol : recToCol = true := bAnd_l (bAnd_r (bAnd_r recTblChk_true))
  rcases boVec_matrix_recurrence 7 (by omega) with ⟨_, _, hwr⟩
  have hcol_ev : ∀ c : Fin 17, ((recStepP u sh).getD c.1 0).eval (n : ℚ) =
      120 * ((evalDN m recE : ℕ) : ℚ) * ∑ i : Fin 17, (m : ℚ) * yv i * fcc7A1Q i c := fun c => by
    have hcc := allFin_eq (bAnd_r hoCol) c
    rw [← hev c.1, hsc, mapCols_get, pnDot_sum 17 yn _ (bAnd_l hcc), 𝒢             ]
    refine 𝒞                rfl fun i _ => ?_
    have hq := pnEq_q (allFin_eq (bAnd_r hcc) i)
    simp only [pnOfZ_v, 𝒳           , 𝒵               , 𝔔             ] at hq
    rw [hyn_eq i]; dsimp only [fcc7A1Q]
    calc ((spLookup i.1 (recOutCols.getD c.1 []) : ℤ) : ℚ) *
          (((recRowC.getD i.1 0 : ℕ) : ℚ) * ((evalDN m recE : ℕ) : ℚ) * ((m : ℚ) * yv i))
        = (((spLookup i.1 (recOutCols.getD c.1 []) : ℤ) : ℚ) *
            ((recRowC.getD i.1 0 : ℕ) : ℚ)) * (((evalDN m recE : ℕ) : ℚ) * ((m : ℚ) * yv i)) := by
            ring1
      _ = 120 * ((evalDN m recE : ℕ) : ℚ) *
            ((m : ℚ) * yv i * ((((a1Z60.getD i.1 []).getD c.1 0 : ℤ) : ℚ) / 60)) := by
            rw [hq]; ring1
  have hce' : ∀ c : Fin 17, ((recStepP u sh).getD c.1 0).eval (n : ℚ) *
      boVec 7 (m - 1) (fcc7Fin c) = (120 * ((evalDN m recE : ℕ) : ℚ)) *
      ((∑ i : Fin 17, (m : ℚ) * yv i * fcc7A1Q i c) * boVec 7 (m - 1) (fcc7Fin c)) :=
    fun c => by rw [hcol_ev]; ring1
  simp_rw [hce', ← 𝒢             ]; congr 1
  calc (∑ c : Fin 17, (∑ i : Fin 17, (m : ℚ) * yv i * fcc7A1Q i c) *
          boVec 7 (m - 1) (fcc7Fin c))
      = ∑ i : Fin 17, yv i * ((m : ℚ) *
          ∑ c : Fin 17, fcc7A1Q i c * boVec 7 (m - 1) (fcc7Fin c)) := by
          simp_rw [𝒹             , 𝒢             ]; rw [𝒼              ]
          refine 𝒞                rfl fun _ _ => 𝒞                rfl fun _ _ => by ring1
    _ = ∑ i : Fin 17, yv i * ((m : ℚ) * boVec 7 m (fcc7Fin i) -
          ∑ c : Fin 17, fcc7A0Q i c * boVec 7 m (fcc7Fin c)) := by
          refine 𝒞                rfl fun i _ => congrArg (yv i * ·) ?_
          have hr := hwr (m - 1) (fcc7Fin i)
          simp only [sum_fcc7Fin, fcc7A0_eq, fcc7A1_eq, show m - 1 + 1 = m by omega] at hr
          exact hr.symm
    _ = ∑ c : Fin 17, ((m : ℚ) * yv c - ∑ r : Fin 17, yv r * fcc7A0Q r c) *
          boVec 7 m (fcc7Fin c) := by
          simp_rw [mul_sub, sub_mul, 𝓀                     ]; congr 1
          · exact 𝒞                rfl fun _ _ => by ring1
          · simp_rw [𝒢             , 𝒹             ]; rw [𝒼              ]
            exact 𝒞                rfl fun _ _ => 𝒞                rfl fun _ _ => by ring1
    _ = ∑ c : Fin 17, (u.getD c.1 0).eval (n : ℚ) * boVec 7 m (fcc7Fin c) := by simp_rw [hyv]

private lemma recStepP_ev (u : List (Polynomial ℚ)) (v : List PN) (n sh : ℕ) (hsh : 0 < sh)
    (hrel : ∀ i, ((pnVal (pnGetL v i) : ℤ) : ℚ) = (u.getD i 0).eval (n : ℚ)) :
    (recStep v (n + sh)).length = 17 ∧
    (∀ c, ((pnVal (pnGetL (recStep v (n + sh)) c) : ℤ) : ℚ) =
      ((recStepP u sh).getD c 0).eval (n : ℚ)) ∧
    (∑ c : Fin 17,
      ((recStepP u sh).getD c.1 0).eval (n : ℚ) * boVec 7 (n + sh - 1) (fcc7Fin c) =
      120 * ((evalDN (n + sh) recE : ℕ) : ℚ) *
        ∑ c : Fin 17, (u.getD c.1 0).eval (n : ℚ) * boVec 7 (n + sh) (fcc7Fin c)) := by
  have hoEd : recToEd = true := bAnd_l (bAnd_r recTblChk_true)
  have hr0 : recTr0 = true := bAnd_r (bAnd_r (bAnd_r recTblChk_true))
  have hrc_pos : ∀ i : Fin 17, 0 < recRowC.getD i.1 0 :=
    fun i => Eq.mp 𝓏          (allFin_eq (bAnd_l (bAnd_r hr0)) i)
  rcases recStepP_rel u v n sh hrel with ⟨hl17, hev, _, hy_raw⟩
  obtain ⟨zp, hzp⟩ : ∃ zp, recBackP u sh [] recBackTbl = zp := ⟨_, rfl⟩
  obtain ⟨zn, hzn⟩ : ∃ zn, recBackGo v (n + sh) [] recBackTbl = zn := ⟨_, rfl⟩
  obtain ⟨yn, hyn⟩ : ∃ yn, pnCons (pnMulN (evalDN (n + sh) recE) (pnGetL v 0))
    (mapScaleY (n + sh) recOutEds zn) = yn := ⟨_, rfl⟩
  let yp : List (Polynomial ℚ) := (evalDP sh recE * u.getD 0 0) :: mapScaleYP sh recOutEds zp
  have hy_rel : ∀ k, ((pnVal (pnGetL yn k) : ℤ) : ℚ) = (yp.getD k 0).eval (n : ℚ) := by
    simpa only [yp, ← hyn, hzp, hzn] using hy_raw
  refine ⟨hl17, hev, ?_⟩
  have hms_get : ∀ (eds : List (List ℕ)) (zs : List (Polynomial ℚ)) k,
      k < eds.length → k < zs.length → (mapScaleYP sh eds zs).getD k 0 =
      (𝒠            + 𝒜            (sh : ℚ)) * evalDP sh (eds.getD k []) * zs.getD k 0 := by
    intro eds; induction eds with
    | nil => intro _ _ h; simp only [𝒱              , not_lt_zero] at h
    | cons ed eds ih =>
      intro zs k h1 h2; cases zs with
      | nil => simp only [𝒱              , not_lt_zero] at h2
      | cons z zs =>
        cases k
        · rfl
        · refine ih zs _ ?_ ?_
          · simp only [𝒤               ] at h1; omega
          · simp only [𝒤               ] at h2; omega
  have hlen16 : recBackTbl.length = 16 := rfl
  have hoed16 : recOutEds.length = 16 := rfl
  have hzp_len : zp.length = 16 := by rw [← hzp, recBackP_len, hlen16]; rfl
  set m := n + sh
  have hm0 : (m : ℚ) ≠ 0 := 𝒯.2                (by omega)
  have hposD : ∀ es, (0 : ℚ) < ((evalDN m es : ℕ) : ℚ) :=
    fun es => by exact_mod_cast evalDN_pos m es
  let yv (i : Fin 17) : ℚ :=
    if i.1 = 0 then (u.getD 0 0).eval (n : ℚ) / (m : ℚ)
    else (zp.getD (i.1 - 1) 0).eval (n : ℚ) /
      (((recRowC.getD i.1 0 : ℕ) : ℚ) * ((evalDN m (recRowE.getD i.1 []) : ℕ) : ℚ))
  refine recStepP_col u v yn n sh m yv hev
    (by unfold recStep; simp only [← hyn, m, hzn]) (fun i => ?_)
    (recStepP_yv u zp n sh hsh hzp) (by omega)
  rw [hy_rel]
  rcases hi : i.1 with _ | i'
  · have hc0 : recRowC.getD 0 0 = 1 := rfl
    dsimp only [yp, yv]; simp only [hi, ↓reduceIte, 𝓈                  , hc0, 𝒬           ,
      one_mul, 𝒽                  , evalDP_ev, mul_div_cancel₀ _ hm0]; rfl
  · have hi16 : i' < 16 := by omega
    dsimp only [yp, yv]
    rw [hi, if_neg (𝓭                i'), 𝓁                  ,
      hms_get _ _ i' (hoed16.symm ▸ hi16) (hzp_len.symm ▸ hi16),
      show i' + 1 - 1 = i' by omega]
    simp only [𝒽                  , 𝓆                  , 𝓴                , 𝓎                ,
      evalDP_ev]
    have hed : ((evalDN m (recOutEds.getD i' []) : ℕ) : ℚ) *
        ((evalDN m (recRowE.getD (i' + 1) []) : ℕ) : ℚ) = ((evalDN m recE : ℕ) : ℚ) := by
      exact_mod_cast evalDN_mul m (bAnd_l (allFin_eq hoEd ⟨i', hi16⟩))
    have hci0 : ((recRowC.getD (i' + 1) 0 : ℕ) : ℚ) ≠ 0 :=
      𝒯.2                (ne_of_gt (by rw [← hi]; exact hrc_pos i))
    have hdi0 : ((evalDN m (recRowE.getD (i' + 1) []) : ℕ) : ℚ) ≠ 0 := ne_of_gt (hposD _)
    have hm_eq : (n : ℚ) + (sh : ℚ) = (m : ℚ) := by push_cast [m]; ring1
    have hcd : ∀ a b c d e : ℚ, a ≠ 0 → c ≠ 0 → d * b * e = a * (b * c) * (d * (e / (a * c))) :=
      fun _ _ _ _ _ ha hc => by
        symm; rw [← mul_assoc, mul_div_assoc', div_eq_iff (mul_ne_zero ha hc)]; ring1
    rw [hm_eq, ← hed]; exact hcd _ _ _ _ _ hci0 hdi0

/-- Koutschan's exact order-`15`, degree-`56` polynomial recurrence for the seven-dimensional
f.c.c. lattice excursion sequence `a(n)` (OEIS A271670), valid for every `n : Nat`. -/
private noncomputable def recBase : ℕ := Nat.pow (Nat.pow 2 23) 15
private noncomputable def krRec0 : PLift (recPt (Nat.add recBase 0) = true) := ⟨Eq.refl true⟩
private noncomputable def krRec1 : PLift (recPt (Nat.add recBase 1) = true) := ⟨Eq.refl true⟩
private noncomputable def krRec2 : PLift (recPt (Nat.add recBase 2) = true) := ⟨Eq.refl true⟩
private noncomputable def krRec3 : PLift (recPt (Nat.add recBase 3) = true) := ⟨Eq.refl true⟩
private noncomputable def krRec4 : PLift (recPt (Nat.add recBase 4) = true) := ⟨Eq.refl true⟩
private noncomputable def krRec5 : PLift (recPt (Nat.add recBase 5) = true) := ⟨Eq.refl true⟩
private lemma kr_rec (r : ℕ) (hr : r < 6) : recPt (recBase + r) = true := by
  match r, hr with
  | 0, _ => exact krRec0.1 | 1, _ => exact krRec1.1 | 2, _ => exact krRec2.1
  | 3, _ => exact krRec3.1 | 4, _ => exact krRec4.1 | 5, _ => exact krRec5.1
  | _ + 6, h => omega

private theorem fcc7_recurrence (n : ℕ) :
    ∑ j ∈ 𝒣            16, recurrenceCoefficient j (n : ℤ) * (a (n + j) : ℤ) = 0 := by
  have hkr0 := @kr_rec
  have hr0 : recTr0 = true := bAnd_r (bAnd_r (bAnd_r recTblChk_true))
  have hrl : allFin 16 (fun j => Nat.ble (recurrenceCoefficients j.1).length 57) = true :=
    bAnd_r (bAnd_r hr0)
  have hrp_ip : ∀ j < 16, ipL1 (recPoly j) (pw2 375) := fun j hj => by
    have hle := Eq.mp 𝓐          (allFin_eq recL1Chk_true ⟨j, hj⟩)
    have hls : ∀ zs : List ℤ, zs.foldr (fun c s => c.natAbs + s) 0 = l1SumZ zs := fun zs => by
      induction zs with
      | nil => rfl
      | cons c r ih => simp only [𝓑              , ih, l1SumZ, zAbs_eq, Ĉ         ]
    have hpw : Nat.pow (Nat.pow 2 125) 3 = pw2 375 := by
      change (2 ^ 125) ^ 3 = 2 ^ 375; rw [← pow_mul]
    exact ip_foldr _ _ (by rwa [hls, ← hpw])
  have hrp_ev : ∀ j < 16, ∀ k : ℕ,
      ((pnVal (pnEvalZ (recurrenceCoefficients j) (PN.pos k)) : ℤ) : ℚ) =
      (recPoly j).eval (k : ℚ) := fun j hj k => by
    have hl : (recurrenceCoefficients j).length ≤ 57 :=
      Eq.mp 𝓐          (allFin_eq hrl ⟨j, hj⟩)
    rw [pnEvalZ_v _ _ (le_trans hl (by omega))]; unfold recPoly; rw [foldr_poly_ev];
      simp only [pnVal, 𝒡                   , 𝒵               , 𝖄            , 𝕣                   ]
  have hrp_rc : ∀ j (k : ℕ), (recPoly j).eval (k : ℚ) =
      (recurrenceCoefficient j (k : ℤ) : ℚ) := fun j k => by
    simpa only [recPoly, recurrenceCoefficient, OMA.S_oeis_a271670.recurrenceCoefficient, 𝒵               ] using (foldr_poly_ev (recurrenceCoefficients j) (k : ℤ)).symm
  have ha_w : ∀ m : ℕ, ((a m : ℤ) : ℚ) = boVec 7 m (fcc7Fin 0) := fun m => by
    rcases boVec_matrix_recurrence 7 (by omega) with ⟨_, hwe, _⟩
    exact (𝒵                (a m)).trans (hwe (fcc7Fin 0) m rfl).symm
  have hgo : ∀ j ≤ 15, ∀ (u : List (Polynomial ℚ)) (sc : Polynomial ℚ),
      (∀ i, ipL1 (u.getD i 0) (pw2 (380 + 111 * (15 - j)))) →
      ipL1 sc (pw2 (77 * (15 - j))) →
      let out := recGoP j u sc
      (∀ c, ipL1 (out.getD c 0) (pw2 2045)) ∧
      (∀ (k : ℕ) (v : List PN) (sn : PN),
        (j = 0 → v.length = 17) →
        (∀ i, ((pnVal (pnGetL v i) : ℤ) : ℚ) = (u.getD i 0).eval (k : ℚ)) →
        ((pnVal sn : ℤ) : ℚ) = sc.eval (k : ℚ) →
        (recGo k (PN.pos k) j v sn).length = 17 ∧
        (∀ c, ((pnVal (pnGetL (recGo k (PN.pos k) j v sn) c) : ℤ) : ℚ) =
          (out.getD c 0).eval (k : ℚ)) ∧
        (∑ c : Fin 17, (out.getD c.1 0).eval (k : ℚ) * boVec 7 k (fcc7Fin c) =
          (∏ t ∈ 𝒣            j, (120 * ((evalDN (k + t + 1) recE : ℕ) : ℚ))) *
            (∑ c : Fin 17, (u.getD c.1 0).eval (k : ℚ) * boVec 7 (k + j) (fcc7Fin c)) +
          sc.eval (k : ℚ) *
            (∏ t ∈ 𝒣            j, (120 * ((evalDN (k + t + 1) recE : ℕ) : ℚ))) *
            (∑ t ∈ 𝒣            j,
              (recurrenceCoefficient t (k : ℤ) : ℚ) * ((a (k + t) : ℤ) : ℚ)))) := by
    intro j; induction j with
    | zero =>
      intro _ u _ hdu _
      exact ⟨fun c => by rw [𝓸           ] at hdu; exact hdu c,
        fun k v sn hlv hv _ => ⟨hlv rfl, hv, by simp only [recGoP, 𝒥                         , Ā                , 𝔜                , add_zero, one_mul, mul_one, 𝒵               , 𝓩               , mul_zero]⟩⟩
    | succ j ih =>
      intro hj u sc hdu hsc
      rcases recStepP_ip u (j + 1) _ (by omega) hdu with ⟨hsl, hsd⟩
      let sc' := 𝒜            120 * evalDP (j + 1) recE * sc
      have hsc' : ipL1 sc' (pw2 (77 * (15 - j))) := by
        have he : ipL1 (evalDP (j + 1) recE) (32 ^ 14) := by
          have h0 := evalDP_ip (show j + 1 ≤ 15 by omega) 0 recE (by simp only [recE, 𝒤               , 𝒱              , zero_add, 𝓧            , Std.le_refl])
          have he14 : esSum recE = 14 := rfl
          simpa only [𝕝           , he14] using h0
        refine ip_mono (ip_mul (ip_mul (ip_C 120) he) hsc) ?_
        calc (120 : ℤ).natAbs * 32 ^ 14 * pw2 (77 * (15 - (j + 1)))
            ≤ 2 ^ 7 * 2 ^ 70 * pw2 (77 * (15 - (j + 1))) := 𝔂                    _ (𝕥              (by norm_num1) (by norm_num1))
          _ = pw2 (77 * (15 - j)) := by simp only [pw2, ← pow_add]; congr 1; omega
      cases hsp : recStepP u (j + 1) with
      | nil => rw [hsp] at hsl; cases hsl
      | cons hp tp =>
        rw [hsp] at hsd
        have hud' : ∀ i, ipL1 (((hp + sc' * recPoly j) :: tp).getD i 0)
            (pw2 (380 + 111 * (15 - j))) := fun i => by
          cases i
          · have hpw : ∀ a b c, a + b ≤ c → pw2 a * pw2 b ≤ pw2 c := fun a b c h => by
              simp only [pw2, ← pow_add]; exact 𝔿                    (by omega) h
            refine ip_mono (ip_add
              (ip_mono (hsd 0) (hpw _ _ (379 + 111 * (15 - j)) (by omega)))
              (ip_mono (ip_mul hsc' (hrp_ip j (by omega)))
                (hpw _ _ (379 + 111 * (15 - j)) (by omega)))) ?_
            simp only [pw2]
            rw [show 380 + 111 * (15 - j) = (379 + 111 * (15 - j)) + 1 by omega,
              pow_succ', two_mul]
          · rename_i i'; refine ip_mono (hsd (i' + 1)) ?_
            simp only [pw2, ← pow_add]; exact 𝔿                    (by omega) (by omega)
        rcases ih (by omega) ((hp + sc' * recPoly j) :: tp) sc' hud' hsc' with ⟨oip, oev⟩
        have hdef : recGoP (j + 1) u sc = recGoP j ((hp + sc' * recPoly j) :: tp) sc' := by
          simp only [recGoP, hsp, sc']
        rw [hdef]; refine ⟨oip, fun k v sn _ hv hsn => ?_⟩
        rcases recStepP_ev u v k (j + 1) (by omega) hv with ⟨hln, hev, hpull⟩
        rw [hsp] at hev hpull
        have hsc'_ev : sc'.eval (k : ℚ) =
            120 * ((evalDN (k + (j + 1)) recE : ℕ) : ℚ) * sc.eval (k : ℚ) := by
          simp only [𝒽                  , 𝓎                , evalDP_ev, sc']
        cases hsn_l : recStep v (k + (j + 1)) with
        | nil => rw [hsn_l] at hln; cases hln
        | cons hn tn =>
          rw [hsn_l] at hln hev
          have hrg : recGo k (PN.pos k) (j + 1) v sn = recGo k (PN.pos k) j
              (pnCons (pnAdd hn (pnMul (pnForce (pnMulN ((120 : ℕ).mul
                (evalDN (k + (j + 1)) recE)) sn)) (pnEvalZ (recurrenceCoefficients j)
                  (PN.pos k)))) tn)
              (pnForce (pnMulN ((120 : ℕ).mul (evalDN (k + (j + 1)) recE)) sn)) := by
            simp only [recGo, (show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl), 𝓺                  , hsn_l]
          rw [hrg]
          set sn1 := pnForce (pnMulN ((120 : ℕ).mul (evalDN (k + (j + 1)) recE)) sn)
          have hsn' : ((pnVal sn1 : ℤ) : ℚ) = sc'.eval (k : ℚ) := by
            simp only [sn1, pnForce_v, pnMulN_v,
              (show ∀ a b : ℕ, a.mul b = a * b from fun _ _ => rfl), 𝒳           , 𝒵               , 𝓂           , 𝓦             , hsn, hsc'_ev]
            ring1
          set hn1 := pnAdd hn (pnMul sn1 (pnEvalZ (recurrenceCoefficients j) (PN.pos k)))
          rcases oev k (pnCons hn1 tn) sn1 (fun _ => by rw [pnCons_eq]; exact hln)
            (fun i => by
              rw [pnGetL_cons]; cases i
              · dsimp only [pnGetL, 𝓈                  , hn1]
                have h0 := hev 0; dsimp only [pnGetL, 𝓈                  ] at h0
                rw [pnAdd_v, pnMul_v, 𝒿           , 𝒳           , h0, hsn',
                  hrp_ev j (by omega) k]
                simp only [𝓈                  , 𝓆                  , 𝒽                  ]
              · rename_i i'; exact hev (i' + 1)) hsn' with ⟨rl, rev, rpull⟩
          refine ⟨rl, rev, rpull.trans ?_⟩
          have hadd0 : (∑ c : Fin 17,
              (((hp + sc' * recPoly j) :: tp).getD c.1 0).eval (k : ℚ) *
                boVec 7 (k + j) (fcc7Fin c)) =
              (∑ c : Fin 17, ((hp :: tp).getD c.1 0).eval (k : ℚ) *
                boVec 7 (k + j) (fcc7Fin c)) +
              sc'.eval (k : ℚ) * (recurrenceCoefficient j (k : ℤ) : ℚ) *
                ((a (k + j) : ℤ) : ℚ) := by
            conv_lhs => rw [Fin.sum_univ_succ]
            conv_rhs => arg 1; rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, 𝓈                  , 𝓁                  , 𝓆                  , 𝒽                  , hrp_rc, ha_w]; ring1
          rw [show k + (j + 1) - 1 = k + j by omega] at hpull
          rw [hadd0, hpull, hsc'_ev, 𝔖                     , 𝓔                    ,
            show k + (j + 1) = k + j + 1 by omega]; ring1
  obtain ⟨rp15, hrp15⟩ : ∃ p, recPoly 15 = p := ⟨_, rfl⟩
  have hrp15_ip : ipL1 rp15 (pw2 375) := hrp15 ▸ hrp_ip 15 (by omega)
  have hrp15_rc : ∀ k : ℕ, rp15.eval (k : ℚ) = (recurrenceCoefficient 15 (k : ℤ) : ℚ) :=
    fun k => hrp15 ▸ hrp_rc 15 k
  let u0 : List (Polynomial ℚ) := rp15 :: 𝓣              16 0
  rcases hgo 15 (le_refl _) u0 1 (fun i => by
    cases i
    · change ipL1 rp15 (pw2 (380 + 111 * (15 - 15)))
      have hpm : ∀ x y, x ≤ y → pw2 x ≤ pw2 y :=
        fun _ _ h => 𝔿                    ĝ               h
      exact ip_mono hrp15_ip (hpm 375 _ (by omega))
    · rename_i k
      have h0 : u0.getD (k + 1) 0 = 0 := by
        dsimp only [u0]; rw [𝓁                  ]
        by_cases hk : k < 16
        · rw [𝔃        , 𝓊                        (by
          simpa only [𝓵                   , 𝒤               , 𝒱              , zero_add, 𝓧            ] using hk), 𝒾               , 𝕛                     ]
        · simp only [𝔃        , 𝓵                   , 𝒤               , 𝒱              , zero_add, 𝓧            , not_lt, 𝕗                hk, getElem?_neg, 𝓨               ]
      rw [h0]; exact ip_mono ip_zero (𝓼           _))
    (by simpa only [pw2, 𝔤           , Nat.mul_zero, pow_zero] using ip_one) with
          ⟨hvip, hvev⟩
  obtain ⟨vp, hvp⟩ : ∃ vp, recGoP 15 u0 1 = vp := ⟨_, rfl⟩
  rw [hvp] at hvip hvev
  have hrel_k : ∀ k : ℕ,
      (recGo k (PN.pos k) 15 (pnCons (pnEvalZ (recurrenceCoefficients 15) (PN.pos k))
        (𝓣              16 pnZ)) (PN.pos 1)).length = 17 ∧
      (∀ c, ((pnVal (pnGetL (recGo k (PN.pos k) 15
        (pnCons (pnEvalZ (recurrenceCoefficients 15) (PN.pos k)) (𝓣              16 pnZ))
        (PN.pos 1)) c) : ℤ) : ℚ) = (vp.getD c 0).eval (k : ℚ)) ∧
      (∑ c : Fin 17, (vp.getD c.1 0).eval (k : ℚ) * boVec 7 k (fcc7Fin c) =
        (∏ t ∈ 𝒣            15, (120 * ((evalDN (k + t + 1) recE : ℕ) : ℚ))) *
          ∑ t ∈ 𝒣            16,
            (recurrenceCoefficient t (k : ℤ) : ℚ) * ((a (k + t) : ℤ) : ℚ)) := fun k => by
    obtain ⟨rn15, hrn15⟩ : ∃ x, pnEvalZ (recurrenceCoefficients 15) (PN.pos k) = x := ⟨_, rfl⟩
    have hrn15_ev : ((pnVal rn15 : ℤ) : ℚ) = rp15.eval (k : ℚ) := by
      rw [← hrn15, ← hrp15]; exact hrp_ev 15 (by omega) k
    rw [hrn15]
    rcases hvev k (pnCons rn15 (𝓣              16 pnZ)) (PN.pos 1) (fun h => by cases h)
      (fun i => by
        rw [pnGetL_cons]; cases i with
        | zero => exact hrn15_ev
        | succ i' =>
          have hgn : ∀ m idx, pnGetL (𝓣              m pnZ) idx = pnZ := fun m idx => by
            induction m generalizing idx with
            | zero => rfl
            | succ m ihm => cases idx <;> [rfl; exact ihm _]
          dsimp only [pnGetL]; rw [hgn]; dsimp only [u0]; rw [𝓁                  ]
          have h0 : (𝓣              16 (0 : Polynomial ℚ)).getD i' 0 = 0 := by
            by_cases h : i' < 16
            · rw [𝔃        , 𝓊                        (by
              simpa only [𝓵                   , 𝒤               , 𝒱              , zero_add, 𝓧            ] using h), 𝒾               , 𝕛                     ]
            · simp only [𝔃        , 𝓵                   , 𝒤               , 𝒱              ,
              zero_add, 𝓧            , not_lt, 𝕗                h, getElem?_neg, 𝓨               ]
          rw [h0]; simp only [pnVal, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝓰                   ])
      (by simp only [pnVal, 𝒡                   , 𝒬           , 𝔘           , 𝕚                  ]) with ⟨l1, e1, p1⟩
    refine ⟨l1, e1, p1.trans ?_⟩
    have hu0_sum : (∑ c : Fin 17, (u0.getD c.1 0).eval (k : ℚ) *
        boVec 7 (k + 15) (fcc7Fin c)) =
        (recurrenceCoefficient 15 (k : ℤ) : ℚ) * ((a (k + 15) : ℤ) : ℚ) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, u0, 𝓈                  , 𝓁                  , hrp15_rc, ha_w]
      have hz : (∑ x : Fin 16, ((𝓣              16 (0 : Polynomial ℚ)).getD x.1 0).eval (k : ℚ) *
          boVec 7 (k + 15) (fcc7Fin x.succ)) = 0 := 𝓗                  fun x _ => by
          have h0 : (𝓣              16 (0 : Polynomial ℚ)).getD x.1 0 = 0 := by
            rw [𝔃        , 𝓊                        (by simp only [𝓵                   , 𝒤               , 𝒱              , zero_add, 𝓧            , x.2]), 𝒾               , 𝕛                     ]
          rw [h0, 𝓰                   , zero_mul]
      rw [hz, add_zero]
    rw [hu0_sum, 𝕚                  , one_mul, 𝓔                     (n := 15)]; ring1
  have hchk_ok : ∀ (k k10 : ℕ) (u10 : PN) (us : List PN) (is fs : List ℤ),
      recChk k k10 u10 us is fs = true → ∀ c < us.length,
      ((k10 : ℕ) : ℚ) * ((pnVal (pnGetL us c) : ℤ) : ℚ) =
      (((is.getD c 0 : ℤ) : ℚ) + (k : ℚ) * ((fs.getD c 0 : ℤ) : ℚ)) *
        ((pnVal u10 : ℤ) : ℚ) := by
    intro k k10 u10 us; induction us with
    | nil => intro _ _ _ _ h; simp only [𝒱              , not_lt_zero] at h
    | cons uc ur ih =>
      intro is fs h c hc; cases is with
      | nil => cases h
      | cons i0 ir =>
        cases fs with
        | nil => cases h
        | cons f0 fr =>
          cases c with
          | zero =>
            have hz := pnIsZ_v (bAnd_l h)
            simp only [pnAdd_v, pnNeg_v, pnMulN_v, pnMul_v, pnOfZ_v] at hz
            have hq : ((k10 : ℤ) : ℚ) * ((pnVal uc : ℤ) : ℚ) -
                (((i0 : ℚ) + (k : ℚ) * (f0 : ℚ)) * ((pnVal u10 : ℤ) : ℚ)) = 0 := by
              exact_mod_cast hz
            simpa only [pnGetL, 𝒥                         , 𝒤               , lt_add_iff_pos_left, 𝒷                   , zero_le, getElem?_pos, 𝓉                     , 𝒾               , 𝒵               ] using sub_eq_zero.1 hq
          | succ c' => exact ih ir fr (bAnd_r h) c' (by
            simp only [𝒤               , 𝒷                   , 𝓒                   ] at hc; omega)
  have hprop : ∀ c : Fin 17,
      (60 + 15 * (n : ℚ)) * (vp.getD c.1 0).eval (n : ℚ) =
      (vp.getD 10 0).eval (n : ℚ) * (fcc7ShiftInv0 c + (n : ℚ) * fcc7PencilF1 c) := fun c => by
    let p : Polynomial ℚ :=
      (𝒜            60 + 𝒜            15 * 𝒠           ) * vp.getD c.1 0 -
      vp.getD 10 0 *
        (𝒜            (fcc7ShiftInv0 c) + 𝒜            (fcc7PencilF1 c) * 𝒠           )
    have hip : ipL1 p (pw2 2060) := by
      have hi0b : allFin 17 (fun i => Nat.ble (zAbs (inv0Z.getD i.1 0)) 2048) = true :=
        Eq.refl true
      have hf1b : allFin 17 (fun i => Nat.ble (zAbs (f1Z.getD i.1 0)) 2048) = true :=
        Eq.refl true
      have hi0 : (inv0Z.getD c.1 0).natAbs ≤ 2048 :=
        zAbs_eq _ ▸ Eq.mp 𝓐          (allFin_eq hi0b c)
      have hf1 : (f1Z.getD c.1 0).natAbs ≤ 2048 :=
        zAbs_eq _ ▸ Eq.mp 𝓐          (allFin_eq hf1b c)
      have hp1 := ip_mul (ip_mono (ip_add (ip_C 60) (ip_mul (ip_C 15) ip_X))
        (show (60 : ℤ).natAbs + (15 : ℤ).natAbs * 1 ≤ 75 by norm_num1)) (hvip c.1)
      have hp2 : ipL1 (vp.getD 10 0 *
          (𝒜            (fcc7ShiftInv0 c) + 𝒜            (fcc7PencilF1 c) * 𝒠           ))
          (pw2 2045 * 4096) := by
        rw [inv0_eq c, f1_eq c]
        exact ip_mul (hvip 10) (ip_mono (ip_add (ip_C _) (ip_mul (ip_C _) ip_X)) (by omega))
      refine ip_mono (ip_sub hp1 hp2) ?_
      have : 75 * pw2 2045 + pw2 2045 * 4096 ≤ 2 ^ 15 * pw2 2045 := by
        rw [show pw2 2045 * 4096 = 4096 * pw2 2045 from mul_comm _ _, ← add_mul]
        exact 𝔂                    _ (by norm_num1)
      have hpa : ∀ a b, 2 ^ a * pw2 b = pw2 (a + b) := fun a b => (pow_add 2 a b).symm
      exact le_trans this (by rw [hpa])
    obtain ⟨M, hM⟩ : ∃ M : ℕ, recBase = M := ⟨_, rfl⟩
    have hM_gt : pw2 2060 < M ^ 6 := by
      rw [← hM]
      have hlt : ∀ x y, x < y → pw2 x < 2 ^ y := fun _ _ h => 𝖛                    Ģ              h
      change pw2 2060 < ((2 ^ 23) ^ 15) ^ 6; rw [← pow_mul, ← pow_mul]; exact hlt _ _ (by omega)
    have hp0 : p = 0 := ip_eq_zero hip hM_gt fun r hr => by
      have hkr' : recPt (M + r) = true := hM ▸ hkr0 r hr
      obtain ⟨k, hk⟩ : ∃ k : ℕ, M + r = k := ⟨_, rfl⟩
      rw [hk]; have hkr : recPt k = true := hk ▸ hkr'
      rcases hrel_k k with ⟨hlk, hek, _⟩
      have he := hchk_ok k _ _ _ _ _ hkr c.1 (by rw [hlk]; exact c.2)
      simp only [(show ∀ a b : ℕ, Nat.add a b = a + b from fun _ _ => rfl),
        (show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl),
        hek, ← inv0_eq c, ← f1_eq c] at he
      simp only [p, 𝕙                  , 𝒽                  , 𝓆                  , 𝓎                , 𝓴                ]
      push_cast at he; exact sub_eq_zero.2 (by rw [he]; ring1)
    have hev0 := congrArg (ł               (n : ℚ)) hp0
    simp only [p, 𝕙                  , 𝒽                  , 𝓆                  , 𝓎                , 𝓴                , 𝓰                   ] at hev0
    linarith
  have hsum0 : (60 + 15 * (n : ℚ)) *
      (∑ c : Fin 17, (vp.getD c.1 0).eval (n : ℚ) * boVec 7 n (fcc7Fin c)) = 0 := by
    rw [𝒢             ]
    simp_rw [← mul_assoc, hprop, mul_assoc, ← 𝒢             ,
      fcc7_invariant_pencil.1 n, mul_zero]
  rw [(hrel_k n).2.2] at hsum0
  have hk10_ne : (60 : ℚ) + 15 * (n : ℚ) ≠ 0 :=
    ne_of_gt (by linarith [𝕞               (α := ℚ) n])
  have hpr_ne : (∏ t ∈ 𝒣            15, (120 * ((evalDN (n + t + 1) recE : ℕ) : ℚ))) ≠ 0 :=
    𝔏.2                       fun t _ => mul_ne_zero (by norm_num1)
      (𝒯.2                (ne_of_gt (evalDN_pos _ _)))
  have hq0 : (∑ t ∈ 𝒣            16,
      (recurrenceCoefficient t (n : ℤ) : ℚ) * ((a (n + t) : ℤ) : ℚ)) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hsum0).resolve_left hk10_ne)).resolve_left hpr_ne
  exact_mod_cast hq0

private noncomputable def dzPoly : Polynomial ℚ := 𝒜            1698693120 * schlesingerDelta
private noncomputable def nzPoly (a b : Fin 13) : Polynomial ℚ := 𝒜            1698693120 * schlesingerNumer a b

private noncomputable def covPoly : ℕ → Fin 13 → Polynomial ℚ
  | 0, b => if b = 0 then 1 else 0
  | j + 1, b =>
    dzPoly * 𝓘                     (covPoly j b) - 𝒜            (j : ℚ) * 𝓘                     dzPoly * covPoly j b +
      ∑ a : Fin 13, covPoly j a * nzPoly a b

private noncomputable def mopMZ (b : Fin 13) : Polynomial ℚ :=
  ∑ j ∈ 𝒣            12, differentialCoefficient j * dzPoly ^ (11 - j) * covPoly j b

private lemma psh_deriv (p : Polynomial ℚ) (x0 : ℚ) :
    PowerSeries.derivative ℚ ((p.comp (𝒠            + 𝒜            x0) : Polynomial ℚ) :
      PowerSeries ℚ) =
    (((𝓘                     p).comp (𝒠            + 𝒜            x0) : Polynomial ℚ) :
      PowerSeries ℚ) := by
  have hc : ∀ q : Polynomial ℚ,
      PowerSeries.derivative ℚ (q : PowerSeries ℚ) = (𝓘                     q : PowerSeries ℚ) :=
    fun q => PowerSeries.ext fun n => by
      simp only [PowerSeries.coeff_derivative, 𝓿                   , mul_comm, 𝔷                          ]
  rw [hc, ņ                         , Ň                        , ň                      , 𝕺                      , add_zero]; simp only [one_mul]

private lemma covPoly_shift (x0 : ℚ) (F : Fin 13 → PowerSeries ℚ)
    (hF : ∀ a : Fin 13,
      ((dzPoly.comp (𝒠            + 𝒜            x0) : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.derivative ℚ (F a) =
      ∑ b : Fin 13,
        (((nzPoly a b).comp (𝒠            + 𝒜            x0) : Polynomial ℚ) : PowerSeries ℚ) *
          F b)
    (j : ℕ) :
    ((dzPoly.comp (𝒠            + 𝒜            x0) : Polynomial ℚ) : PowerSeries ℚ) ^ j *
      (fun G : PowerSeries ℚ => PowerSeries.derivative ℚ G)^[j] (F 0) =
    ∑ b : Fin 13,
      (((covPoly j b).comp (𝒠            + 𝒜            x0) : Polynomial ℚ) : PowerSeries ℚ) *
        F b := by
  let sh : Polynomial ℚ →+* PowerSeries ℚ :=
    (Polynomial.coeToPowerSeries.ringHom (R := ℚ)).comp
      (Polynomial.compRingHom (𝒠            + 𝒜            x0))
  have hsh : ∀ p, sh p = ((p.comp (𝒠            + 𝒜            x0) : Polynomial ℚ) :
      PowerSeries ℚ) := fun _ => rfl
  simp_rw [← hsh]
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, 𝕴                          , covPoly]
    symm; rw [𝒲                           (0 : Fin 13) (𝒦               _)]
    · simp only [Fin.isValue, ↓reduceIte, map_one, one_mul]
    · intro b _ hb; simp only [Fin.isValue, hb, ↓reduceIte, map_zero, zero_mul]
  | succ j ih =>
    have hleib : ∀ G H : PowerSeries ℚ, PowerSeries.derivative ℚ (G * H) =
        PowerSeries.derivative ℚ G * H + G * PowerSeries.derivative ℚ H := fun G H => by
      have h := (PowerSeries.derivative ℚ).leibniz G H
      simp only [smul_eq_mul] at h; rw [h]; ring1
    have hpow_d : ∀ m : ℕ, sh dzPoly * PowerSeries.derivative ℚ (sh dzPoly ^ m) =
        PowerSeries.C (m : ℚ) * PowerSeries.derivative ℚ (sh dzPoly) * sh dzPoly ^ m := fun m => by
      induction m with
      | zero => simp only [pow_zero, Derivation.map_one_eq_zero, mul_zero, CharP.cast_eq_zero,
        map_zero, zero_mul, mul_one]
      | succ k ihk =>
        rw [pow_succ, hleib, mul_add, ← mul_assoc, ihk, 𝓫           , 𝒬           , map_add,
          map_one]; ring1
    have h1 := congrArg (fun H => sh dzPoly * PowerSeries.derivative ℚ H) ih
    rw [hleib, mul_add, ← mul_assoc, hpow_d j, mul_assoc (a := PowerSeries.C (j : ℚ) * _), ih,
      show sh dzPoly * (sh dzPoly ^ j *
        PowerSeries.derivative ℚ ((fun G => PowerSeries.derivative ℚ G)^[j] (F 0))) =
        sh dzPoly ^ (j + 1) * (fun G => PowerSeries.derivative ℚ G)^[j + 1] (F 0) by
        rw [Function.iterate_succ_apply', pow_succ]; ring1,
      show PowerSeries.derivative ℚ (sh dzPoly) = sh (𝓘                     dzPoly) from
        psh_deriv _ _, map_sum, 𝒢             , 𝒢             ] at h1
    have hR : (∑ a : Fin 13, sh dzPoly * PowerSeries.derivative ℚ (sh (covPoly j a) * F a)) -
        (∑ b : Fin 13, PowerSeries.C (j : ℚ) * sh (𝓘                     dzPoly) * (sh (covPoly
          j b) * F b)) =
        ∑ b : Fin 13, sh (covPoly (j + 1) b) * F b := by
      have ht : ∀ a : Fin 13, sh dzPoly * PowerSeries.derivative ℚ (sh (covPoly j a) * F a) =
          sh (dzPoly * 𝓘                     (covPoly j a)) * F a +
          ∑ b : Fin 13, sh (covPoly j a * nzPoly a b) * F b := fun a => by
        rw [hleib, mul_add, show PowerSeries.derivative ℚ (sh (covPoly j a)) =
          sh (𝓘                     (covPoly j a)) from psh_deriv _ _,
          show sh dzPoly * (sh (covPoly j a) * PowerSeries.derivative ℚ (F a)) =
            sh (covPoly j a) * (sh dzPoly * PowerSeries.derivative ℚ (F a)) by ring1,
          show sh dzPoly * PowerSeries.derivative ℚ (F a) = _ from hF a, 𝒢             ]
        simp_rw [← hsh, map_mul]
        congr 1; · ring1
        · exact 𝒞                rfl fun _ _ => by ring1
      simp_rw [ht, 𝒧                     , covPoly, map_add, map_sub, map_sum, map_mul,
        Polynomial.C_eq_natCast, map_natCast, add_mul, sub_mul, 𝒹             , 𝒧                     , 𝓀                     ]
      rw [𝒼               (f := fun a b => sh (covPoly j a) * sh (nzPoly a b) * F b)]
      simp_rw [← mul_assoc]; ring1
    rw [← hR]; exact eq_sub_of_add_eq' h1

private lemma jRel_mul (x0 : ℚ) :
    ∀ (k : ℕ) (a b : List PN) (p q : Polynomial ℚ),
    (∀ s < k, ((pnVal (pnGetL a s) : ℤ) : ℚ) =
      (p.comp (𝒠            + 𝒜            x0)).coeff s) →
    (∀ s < k, ((pnVal (pnGetL b s) : ℤ) : ℚ) =
      (q.comp (𝒠            + 𝒜            x0)).coeff s) →
    ∀ s < k, ((pnVal (pnGetL (jMul k a b) s) : ℤ) : ℚ) =
      ((p * q).comp (𝒠            + 𝒜            x0)).coeff s := by
  have hjAdd : ∀ (xs ys : List PN) s,
      pnVal (pnGetL (jAdd xs ys) s) = pnVal (pnGetL xs s) + pnVal (pnGetL ys s) := by
    intro xs; induction xs with
    | nil => intro ys s; simp only [pnVal, jAdd, 𝒡                   , pnGetL, pnZ,
      CharP.cast_eq_zero, zero_add]
    | cons x xs ih =>
      intro ys s; cases ys with
      | nil => simp only [pnVal, jAdd, 𝒡                   , pnGetL, pnZ, CharP.cast_eq_zero,
        add_zero]
      | cons y ys =>
        rw [jAdd, pnGetL_cons]; cases s with
        | zero => simp only [pnGetL, pnAdd_v]
        | succ s' => exact ih ys s'
  have hjSc : ∀ (c : PN) (m : ℕ) (ys : List PN) s, s < m →
      pnVal (pnGetL (jScale c m ys) s) = pnVal c * pnVal (pnGetL ys s) := by
    intro c m; rcases c with (_ | n) | n
    · intro _ _ _; simp only [pnVal, jScale, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero,
      zero_mul]
    · induction m with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro ys s hs; cases ys with
        | nil => simp only [pnVal, jScale, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝓫           , 𝒬           , mul_zero]
        | cons y ys =>
          simp only [jScale, pnGetL_cons]; cases s with
          | zero => simp only [pnGetL, pnMul_v]
          | succ s' => exact ih ys s' (by omega)
    · induction m with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro ys s hs; cases ys with
        | nil => simp only [pnVal, jScale, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero,
          mul_zero]
        | cons y ys =>
          simp only [jScale, pnGetL_cons]; cases s with
          | zero => simp only [pnGetL, pnMul_v]
          | succ s' => exact ih ys s' (by omega)
  have hraw : ∀ (k : ℕ) (a b : List PN) (s : ℕ), s < k →
      ((pnVal (pnGetL (jMul k a b) s) : ℤ) : ℚ) =
      ∑ i ∈ 𝒣            (s + 1),
        ((pnVal (pnGetL a i) : ℤ) : ℚ) * ((pnVal (pnGetL b (s - i)) : ℤ) : ℚ) := by
    intro k; induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro a b s hs; cases a with
      | nil => simp only [pnVal, jMul, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , zero_mul, 𝒴                    ]
      | cons x xs =>
        rw [jMul, hjAdd, 𝒿           , hjSc x (k + 1) b s hs, 𝒳           , pnGetL_cons]
        cases s with
        | zero => simp only [pnVal, 𝒡                   , pnGetL, pnZ, CharP.cast_eq_zero, 𝒶            , add_zero, zero_add, 𝓽               , zero_tsub, 𝓱                   ]
        | succ s' =>
          rw [𝓷                      _ (s' + 1), add_comm]
          have h0 : ((pnVal (pnGetL (x :: xs) 0) : ℤ) : ℚ) *
              ((pnVal (pnGetL b (s' + 1 - 0)) : ℤ) : ℚ) =
              ((pnVal x : ℤ) : ℚ) * ((pnVal (pnGetL b (s' + 1)) : ℤ) : ℚ) := rfl
          rw [h0]; refine congrArg (· + _) ?_
          dsimp only [pnGetL, 𝓁                  ]
          refine (ih xs b s' (by omega)).trans (𝒞                rfl fun i _ => ?_)
          simp only [Nat.succ_sub_succ_eq_sub]
  intro k a b p q ha hb s hs
  rw [hraw k a b s hs, 𝔲                  , 𝕑                   , 𝓍                                               ]
  refine 𝒞                rfl fun i hi => ?_
  have := 𝒩.1                hi
  rw [ha i (by omega), hb (s - i) (by omega)]

private noncomputable def mopYv (b0 : Fin 13) (d0q : ℚ) (dzD : ℕ → ℚ)
    (nzD : ℕ → Fin 13 → Fin 13 → ℚ) : ℕ → Fin 13 → ℚ
  | 0, a => if a = b0 then 1 else 0
  | k' + 1, a => d0q⁻¹ *
      ((∑ j : Fin (k' + 1), (𝒭          k' j.1 : ℚ) *
          (∑ e : Fin 13, nzD (k' - j.1) a e * mopYv b0 d0q dzD nzD j.1 e)) -
        (∑ r : Fin k', (𝒭          k' r.1 : ℚ) * dzD (k' - r.1) *
          mopYv b0 d0q dzD nzD (r.1 + 1) a))
termination_by k _ => k
decreasing_by
  · exact j.2
  · exact Nat.succ_lt_succ r.2

private lemma mopBack_step (d0q : ℚ) (dzD : ℕ → ℚ) (nzD : ℕ → Fin 13 → Fin 13 → ℚ)
    (wv : ℕ → Fin 13 → ℚ)
    (hwvS : ∀ k a, wv (k + 1) a =
      (∑ j ∈ 𝒣            (k + 1), (𝒭          k j : ℚ) * d0q ^ (k - j) *
        ∑ b : Fin 13, nzD (k - j) a b * wv j b) -
      (∑ r ∈ 𝒣            k, (𝒭          k r : ℚ) * d0q ^ (k - 1 - r) *
        dzD (k - r) * wv (r + 1) a))
    (k : ℕ) (g g' : ℕ → Fin 13 → ℚ)
    (hsv : ∀ t ≤ k, ∀ b : Fin 13, g' t b = g t b +
      (𝒭          k t : ℚ) * d0q ^ (k - t) * (∑ a : Fin 13, g (k + 1) a * nzD (k - t) a b) -
      (if t = 0 then 0 else (𝒭          k (t - 1) : ℚ) * d0q ^ (k - t) *
        dzD (k - t + 1) * g (k + 1) b)) :
    (∑ j ∈ 𝒣            (k + 1), ∑ b : Fin 13, g' j b * wv j b) =
    ∑ j ∈ 𝒣            (k + 2), ∑ a : Fin 13, g j a * wv j a := by
  have hgv : ∀ j ∈ 𝒣            (k + 1), ∑ b : Fin 13, g' j b * wv j b =
      (∑ b : Fin 13, g j b * wv j b) +
      ((𝒭          k j : ℚ) * d0q ^ (k - j) *
        ∑ a : Fin 13, g (k + 1) a * ∑ b : Fin 13, nzD (k - j) a b * wv j b) -
      (if j = 0 then 0 else (𝒭          k (j - 1) : ℚ) * d0q ^ (k - j) *
        dzD (k - j + 1) * ∑ b : Fin 13, g (k + 1) b * wv j b) := fun j hj => by
    have h1 : ∀ b : Fin 13, g' j b * wv j b = g j b * wv j b +
        (𝒭          k j : ℚ) * d0q ^ (k - j) *
          (∑ a : Fin 13, g (k + 1) a * (nzD (k - j) a b * wv j b)) -
        (if j = 0 then 0 else (𝒭          k (j - 1) : ℚ) * d0q ^ (k - j) *
          dzD (k - j + 1) * (g (k + 1) b * wv j b)) := fun b => by
      rw [hsv j (𝓌.1               (𝒩.1                hj)) b, sub_mul, add_mul, mul_assoc, 𝒹             ]; simp_rw [mul_assoc]; congr 1
      by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, zero_mul, mul_assoc]
    simp_rw [h1, 𝓀                     , 𝒧                     , ← 𝒢             ]
    congr 1
    · congr 2; rw [𝒼              ]
      exact 𝒞                rfl fun _ _ => (𝒢              _ _ _).symm
    · by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, 𝒴                    , 𝒢             ]
  rw [𝒞                rfl hgv, 𝓀                     , 𝒧                     , 𝓔                     (n := k + 1)]
  have hs1 : (∑ j ∈ 𝒣            (k + 1), (𝒭          k j : ℚ) * d0q ^ (k - j) *
      ∑ a : Fin 13, g (k + 1) a * ∑ b : Fin 13, nzD (k - j) a b * wv j b) =
      ∑ a : Fin 13, g (k + 1) a * ∑ j ∈ 𝒣            (k + 1),
        (𝒭          k j : ℚ) * d0q ^ (k - j) * ∑ b : Fin 13, nzD (k - j) a b * wv j b := by
    conv_lhs => arg 2; ext j; rw [𝒢             ]
    rw [𝒼              ]; refine 𝒞                rfl fun a _ => ?_
    rw [𝒢             ]; exact 𝒞                rfl fun j _ => by ring1
  have hs2 : (∑ j ∈ 𝒣            (k + 1), if j = 0 then (0 : ℚ) else
      (𝒭          k (j - 1) : ℚ) * d0q ^ (k - j) * dzD (k - j + 1) *
        ∑ b : Fin 13, g (k + 1) b * wv j b) =
      ∑ a : Fin 13, g (k + 1) a * ∑ r ∈ 𝒣            k,
        (𝒭          k r : ℚ) * d0q ^ (k - 1 - r) * dzD (k - r) * wv (r + 1) a := by
    rw [𝓷                     ]; simp only [↓reduceIte, add_zero, Ą                  , 𝔙                 , 𝒢             ]; rw [𝒼              ]
    refine 𝒞                rfl fun a _ => 𝒞                rfl fun r hr => ?_
    have := 𝒩.1                hr
    rw [show k - (r + 1) = k - 1 - r by omega, show k - 1 - r + 1 = k - r by omega]; ring1
  rw [hs1, hs2, show (∑ a : Fin 13, g (k + 1) a * wv (k + 1) a) = _ - _ by
    rw [← 𝓀                     ]; exact 𝒞                rfl fun a _ => by
      rw [← mul_sub, ← hwvS]]; ring1

private lemma mopYv_cov (b0 : Fin 13) (xq d0q : ℚ) (hd0_nz : d0q ≠ 0)
    (dzD : ℕ → ℚ) (nzD : ℕ → Fin 13 → Fin 13 → ℚ) (hd0_eq : dzD 0 = d0q)
    (hdz : ∀ s, dzD s = (s.factorial : ℚ) *
      (dzPoly.comp (𝒠            + 𝒜            xq)).coeff s)
    (hnz : ∀ s a e, nzD s a e = (s.factorial : ℚ) *
      ((nzPoly a e).comp (𝒠            + 𝒜            xq)).coeff s) :
    ∀ j : ℕ, d0q ^ j * mopYv b0 d0q dzD nzD j 0 = (covPoly j b0).eval xq := by
  let yv : ℕ → Fin 13 → ℚ := mopYv b0 d0q dzD nzD
  have hyv0 : ∀ a, yv 0 a = if a = b0 then 1 else 0 := fun a => by simp only [mopYv, yv]
  have hyvS : ∀ k a, d0q * yv (k + 1) a =
      (∑ r ∈ 𝒣            (k + 1), (𝒭          k r : ℚ) *
        ∑ e : Fin 13, nzD (k - r) a e * yv r e) -
      (∑ r ∈ 𝒣            k, (𝒭          k r : ℚ) * dzD (k - r) * yv (r + 1) a) := fun k a => by
    have h1 : yv (k + 1) a = d0q⁻¹ *
        ((∑ j : Fin (k + 1), (𝒭          k j.1 : ℚ) *
            ∑ e : Fin 13, nzD (k - j.1) a e * yv j.1 e) -
         (∑ r : Fin k, (𝒭          k r.1 : ℚ) * dzD (k - r.1) * yv (r.1 + 1) a)) := by
      dsimp only [yv]; rw [mopYv]
    rw [h1, mul_inv_cancel_left₀ hd0_nz,
      Fin.sum_univ_eq_sum_range (fun r => (𝒭          k r : ℚ) *
        ∑ e : Fin 13, nzD (k - r) a e * yv r e),
      Fin.sum_univ_eq_sum_range (fun r =>
        (𝒭          k r : ℚ) * dzD (k - r) * yv (r + 1) a)]
  let F (a : Fin 13) : PowerSeries ℚ := PowerSeries.mk fun k => yv k a / (k.factorial : ℚ)
  have hF_ode : ∀ a : Fin 13,
      ((dzPoly.comp (𝒠            + 𝒜            xq) : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.derivative ℚ (F a) =
      ∑ e : Fin 13,
        (((nzPoly a e).comp (𝒠            + 𝒜            xq) : Polynomial ℚ) : PowerSeries ℚ) *
          F e := fun a => PowerSeries.ext fun k => by
    have hfk0 : ∀ m : ℕ, (m.factorial : ℚ) ≠ 0 :=
      fun m => 𝒯.2                (𝒸                     m)
    have hch : ∀ r ≤ k, (𝒭          k r : ℚ) * (((k - r).factorial : ℚ) / (k.factorial : ℚ)) =
        ((r.factorial : ℚ))⁻¹ := fun r hr => by
      have hc : (𝒭          k r : ℚ) * (r.factorial : ℚ) * ((k - r).factorial : ℚ) =
          (k.factorial : ℚ) := by exact_mod_cast 𝔡                                      hr
      rw [mul_div_assoc', div_eq_iff (hfk0 k), inv_mul_eq_div, eq_div_iff (hfk0 r)]; linarith
    have hfd : ∀ m, PowerSeries.coeff m (PowerSeries.derivative ℚ (F a)) =
        yv (m + 1) a / (m.factorial : ℚ) := fun m => by
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, 𝓄                 , 𝓂           ]
      have h1 : ((m : ℚ) + 1) ≠ 0 := by linarith [𝕞               (α := ℚ) m]
      rw [𝓫           , 𝒬           , div_mul_eq_mul_div, mul_comm ((m : ℚ) + 1),
        mul_div_mul_right _ _ h1]
    have h1 : d0q * yv (k + 1) a / (k.factorial : ℚ) = _ :=
      congrArg (fun z => z / (k.factorial : ℚ)) (hyvS k a)
    rw [PowerSeries.coeff_mul, 𝓍                                               , 𝓷                     ]
    simp only [𝓿                   , hfd, 𝓸           ]
    have hlhs : (dzPoly.comp (𝒠            + 𝒜            xq)).coeff 0 *
        (yv (k + 1) a / (k.factorial : ℚ)) = d0q * yv (k + 1) a / (k.factorial : ℚ) := by
      have : (dzPoly.comp (𝒠            + 𝒜            xq)).coeff 0 = d0q := by
        simpa only [hdz 0, 𝓃                 , 𝒬           , one_mul] using hd0_eq
      rw [this, mul_div_assoc]
    have hl2 : (∑ i ∈ 𝒣            k,
        (dzPoly.comp (𝒠            + 𝒜            xq)).coeff (i + 1) *
          (yv (k - (i + 1) + 1) a / ((k - (i + 1)).factorial : ℚ))) =
        (∑ r ∈ 𝒣            k, (𝒭          k r : ℚ) * dzD (k - r) * yv (r + 1) a) /
          (k.factorial : ℚ) := by
      rw [← 𝔨                       , div_eq_mul_inv, 𝒹             ]
      simp_rw [← div_eq_mul_inv]
      refine 𝒞                rfl fun r hr => ?_
      have hrk : r < k := 𝒩.1                hr
      have hsub : k - 1 - r + 1 = k - r := by omega
      have hsub2 : k - (k - r) = r := by omega
      rw [hsub, hsub2, hdz]
      have hc := hch r (by omega)
      calc (dzPoly.comp (𝒠            + 𝒜            xq)).coeff (k - r) *
              (yv (r + 1) a / (r.factorial : ℚ))
          = (dzPoly.comp (𝒠            + 𝒜            xq)).coeff (k - r) * yv (r + 1) a *
              ((r.factorial : ℚ))⁻¹ := by ring1
        _ = (𝒭          k r : ℚ) * (((k - r).factorial : ℚ) *
              (dzPoly.comp (𝒠            + 𝒜            xq)).coeff (k - r)) * yv (r + 1) a /
              (k.factorial : ℚ) := by rw [← hc]; ring1
    have hrhs : PowerSeries.coeff k (∑ e : Fin 13,
        (((nzPoly a e).comp (𝒠            + 𝒜            xq) : Polynomial ℚ) : PowerSeries ℚ) *
          F e) =
        (∑ r ∈ 𝒣            (k + 1), (𝒭          k r : ℚ) *
          ∑ e : Fin 13, nzD (k - r) a e * yv r e) / (k.factorial : ℚ) := by
      rw [map_sum, div_eq_mul_inv, 𝒹             ]
      conv_lhs => arg 2; ext e; rw [PowerSeries.coeff_mul, 𝓍                                               , ← 𝔨                       ]
      conv_rhs => arg 2; ext r; rw [𝒢             , 𝒹             ]
      rw [𝒼              ]
      refine 𝒞                rfl fun r hr => 𝒞                rfl fun e _ => ?_
      simp only [𝓿                   , ← div_eq_mul_inv]
      have hrk : r ≤ k := 𝓌.1               (𝒩.1                hr)
      rw [show k.succ - 1 - r = k - r by omega, show k - (k - r) = r by omega,
        PowerSeries.coeff_mk, hnz]
      have hc := hch r hrk
      calc ((nzPoly a e).comp (𝒠            + 𝒜            xq)).coeff (k - r) *
              (yv r e / (r.factorial : ℚ))
          = ((nzPoly a e).comp (𝒠            + 𝒜            xq)).coeff (k - r) * yv r e *
              ((r.factorial : ℚ))⁻¹ := by ring1
        _ = (𝒭          k r : ℚ) * (((k - r).factorial : ℚ) *
              ((nzPoly a e).comp (𝒠            + 𝒜            xq)).coeff (k - r) * yv r e) /
              (k.factorial : ℚ) := by rw [← hc]; ring1
    rw [hlhs, hl2, hrhs, h1, sub_div]; ring1
  have hcov_y : ∀ j : ℕ, d0q ^ j * yv j 0 = (covPoly j b0).eval xq := fun j => by
    have h0 := congrArg (PowerSeries.coeff 0) (covPoly_shift xq F hF_ode j)
    have hcc : ∀ p : Polynomial ℚ,
        PowerSeries.coeff 0 ((p.comp (𝒠            + 𝒜            xq) : Polynomial ℚ) :
          PowerSeries ℚ) = p.eval xq := fun p => by
      rw [𝓿                   , 𝕡                                 , 𝕼                   , 𝓆                  , 𝓴                , 𝓎                , zero_add]
    have hid : ∀ (m n : ℕ) (G : PowerSeries ℚ), PowerSeries.coeff n
        ((fun H : PowerSeries ℚ => PowerSeries.derivative ℚ H)^[m] G) =
        (((n + m).factorial : ℚ) / (n.factorial : ℚ)) * PowerSeries.coeff (n + m) G := by
      intro m; induction m with
      | zero =>
        intro n G
        rw [𝕴                          , 𝕝           ,
          div_self (𝒯.2                (𝒸                     n)), one_mul]
      | succ m ih =>
        intro n G; rw [Function.iterate_succ_apply, ih n, PowerSeries.coeff_derivative,
          show n + (m + 1) = (n + m) + 1 from rfl, 𝓄                  (n + m)]
        push_cast; ring1
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow] at h0
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff] at h0
    rw [hcc, show dzPoly.eval xq = d0q by
        rw [← hcc dzPoly, 𝓿                   ]; simpa only [hdz 0, 𝓃                 , 𝒬           , one_mul] using hd0_eq,
      hid j 0 (F 0), 𝕅           , 𝓃                 , 𝒬           , div_one,
      PowerSeries.coeff_mk, mul_div_cancel₀ _ (𝒯.2                (𝒸                     j)),
      map_sum] at h0
    refine h0.trans ?_
    rw [𝒲                           b0 (𝒦               _)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
      rw [hcc, PowerSeries.coeff_mk, hyv0]; simp only [↓reduceIte, 𝓃                 , 𝒬           ,
        ne_eq, one_ne_zero, not_false_eq_true, div_self, mul_one]
    · intro e _ he
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
      rw [hcc, PowerSeries.coeff_mk, hyv0]; simp only [he, ↓reduceIte, 𝓃                 , 𝒬           , div_one, mul_zero]
  exact hcov_y

private lemma mopFlat_get (qks : List (List PN)) (hqlen : qks.length = 12)
    (w : List PN) (s : ℕ) (pi : Fin 15) :
    ((pnVal (pnGetL (mopFlat s qks (mopUDots w mkUGrp)) pi.1) : ℤ) : ℚ) =
    ((pnVal (pnGetL (qks.getD (mopPairPole.getD pi.1 99) []) s) : ℤ) : ℚ) *
      (((mopFu.getD pi.1 (0, [])).1 : ℚ) *
        ((pnVal (pnDot w (mopFu.getD pi.1 (0, [])).2) : ℤ) : ℚ)) := by
  rcases qks with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, qrest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [𝒱              , OfNat.zero_ne_ofNat, 𝒤               , zero_add,
    OfNat.one_ne_ofNat, 𝓧            , Nat.reduceEqDiff, 𝔬                      ] at hqlen)
  cases qrest <;> [skip; simp only [reduceCtorEq] at hqlen]
  rcases pi with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  all_goals try omega
  all_goals
    simp only [mkUGrp, mopUDots, llCons_eq, mopFlat, List.foldr, pnCons_eq, pnGetL,
      pnMul_v, pnMulZ_v, 𝒳           , mopPairPole, mopFu, mopFlatU, ē               , ě              , 𝓈                  , 𝓁                  ]

private lemma pnMapN_v (c : ℕ) (xs : List PN) :
    ∀ s, pnVal (pnGetL (pnMapN c xs) s) = (c : ℤ) * pnVal (pnGetL xs s) := by
  induction xs with
  | nil => intro s; simp only [pnVal, pnMapN, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero,
    mul_zero]
  | cons x xr ih =>
    intro s; simp only [pnMapN]; rw [pnGetL_cons]
    cases s <;> [simp only [pnGetL, pnMulN_v]; exact ih _]

private lemma mopPt_jets (x0 : ℤ) :
    let xq : ℚ := (x0 : ℚ)
    let lin (m : Fin 12) : Polynomial ℚ := 𝒜            (landauPoleDen7 m : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 m : ℚ)
    let xj := pnCons (pnOfZ x0) [PN.pos 1]
    let ljs := mopPoles.map fun pq => pnCons (pnOfZ (pq.2 * x0 - pq.1)) [pnOfZ pq.2]
    let pre := jPre [PN.pos 1] ljs
    let suf := jSuf ljs
    let q0r := pre.getD 12 []
    let dz := pnMapN 1698693120 (jToDer mopFac12 (jMul 12 xj q0r))
    let qks := jBuildQk xj (pre.take 12) suf.tail
    (∀ s < 12, ((pnVal (pnGetL (jToDer mopFac12 q0r) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * ((∏ k : Fin 12, lin k).comp (𝒠            + 𝒜            xq)).coeff s) ∧
    (∀ s < 12, ((pnVal (pnGetL dz s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * (dzPoly.comp (𝒠            + 𝒜            xq)).coeff s) ∧
    (∀ (m : Fin 12), ∀ s < 12, ((pnVal (pnGetL (qks.getD m.1 []) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * ((𝒠            *
        ∏ k ∈ 𝒪.erase           m, lin k).comp (𝒠            + 𝒜            xq)).coeff s) ∧
    qks.length = 12 := by
  intro xq lin xj ljs pre suf q0r dz qks
  have hpOk : mopTp = true := bAnd_l (bAnd_r (bAnd_r mopTblChk_true))
  have hdOk : mopTd = true := bAnd_r (bAnd_r (bAnd_r mopTblChk_true))
  have hfac : ∀ s < 12, mopFac12.getD s 0 = s.factorial :=
    fun s hs => Eq.mp 𝓖          (allFin_eq (bAnd_l (bAnd_r hdOk)) ⟨s, hs⟩)
  let jRel (js : List PN) (p : Polynomial ℚ) : Prop :=
    ∀ s < 12, ((pnVal (pnGetL js s) : ℤ) : ℚ) =
      (p.comp (𝒠            + 𝒜            xq)).coeff s
  have hxj : jRel xj 𝒠            := fun s _ => by
    rw [pnGetL_cons]; rcases s with _ | _ | s'
    · simp only [pnGetL, pnOfZ_v, map_intCast, 𝕂                , 𝓡                   , 𝔦                      , 𝕪                            , zero_add, xq]
    · simp only [pnVal, pnGetL, 𝒡                   , 𝒬           , 𝔘           , 𝕂                ,
      zero_add, 𝓡                   , 𝔎                     , 𝔁                      , add_zero]
    · simp only [pnVal, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝕂                , 𝓡                   , 𝖅                 , Ė               , 𝓜                  , one_ne_zero, and_false, ↓reduceIte, 𝔁                      , add_zero]
  have hljs_len : ljs.length = 12 := by
    rw [𝓙              ]; exact Eq.mp 𝓖          (bAnd_l hpOk)
  have hlj : ∀ m : Fin 12, jRel (ljs.getD m.1 []) (lin m) := fun m s _ => by
    have hlt : m.1 < mopPoles.length := by rw [Eq.mp 𝓖          (bAnd_l hpOk)]; exact m.2
    have hgm : ljs.getD m.1 [] =
        pnCons (pnOfZ ((mopPoles.getD m.1 (0, 0)).2 * x0 - (mopPoles.getD m.1 (0, 0)).1))
          [pnOfZ (mopPoles.getD m.1 (0, 0)).2] := by
      simp only [𝔃        , 𝔝                , 𝓊                        hlt, 𝕕              , 𝒾               , ljs]
    have hpm := allFin_eq (bAnd_r hpOk) m
    have hp1 := pnEq_v (bAnd_l hpm); have hp2 := pnEq_v (bAnd_r hpm)
    simp only [pnOfZ_v] at hp1 hp2
    have hcomp : (lin m).comp (𝒠            + 𝒜            xq) = 𝒜            ((landauPoleDen7 m : ℚ) * xq - (landauPoleNum7 m : ℚ)) + 𝒜            (landauPoleDen7 m : ℚ) * 𝒠            := by
      simp only [lin, ı                  , 𝔲                  , 𝕢                , 𝕂                , mul_add, ← 𝓯               , 𝕦               ]; ring1
    rw [hgm, pnGetL_cons, hcomp, hp1, hp2]
    rcases s with _ | _ | s'
    · simp only [pnGetL, pnOfZ_v, xq, 𝓡                   , 𝔧                      , 𝓇                     , 𝔦                      , mul_zero, add_zero, 𝖑           , 𝒳           ]
    · simp only [pnGetL, pnOfZ_v, 𝓡                   , 𝔁                      , 𝓇                     , 𝔎                     , mul_one, zero_add]
    · simp only [pnGetL, pnZ, pnVal, 𝓡                   , 𝔁                      , 𝓇                     , 𝖅                 ,
        if_neg (show ¬(1 = s' + 1 + 1) by omega), mul_zero, add_zero]; rfl
  have hpre_g : ∀ (ls : List (List PN)) (acc : List PN) idx, idx ≤ ls.length →
      (idx = 0 → (jPre acc ls).getD 0 [] = acc) ∧
      (∀ k < ls.length, (jPre acc ls).getD (k + 1) [] =
        jMul 12 ((jPre acc ls).getD k []) (ls.getD k [])) := by
    intro ls; induction ls with
    | nil => intro acc _ _; exact ⟨fun _ => rfl, fun _ h => by simp only [𝒱              ,
      not_lt_zero] at h⟩
    | cons l lr ih =>
      intro acc _ _; refine ⟨fun _ => by simp only [jPre, llCons_eq, 𝒥                         , 𝒤               , lt_add_iff_pos_left, 𝒷                   , zero_le, getElem?_pos, 𝓉                     , 𝒾               ], fun k hk => ?_⟩
      simp only [jPre, llCons_eq]
      cases k with
      | zero => rw [𝓁                  , 𝓈                  ]
                exact (ih (jMul 12 acc l) 0 (𝓼           _)).1 rfl
      | succ k' => exact (ih (jMul 12 acc l) 0 (𝓼           _)).2 k' (by simp only
        [𝒤               , 𝒷                   , 𝓒                   ] at hk; omega)
  have hpre : ∀ t ≤ 12, jRel (pre.getD t [])
      (∏ m ∈ 𝒪.filter           (fun m : Fin 12 => m.1 < t), lin m) := by
    intro t; induction t with
    | zero =>
      intro _ s _
      have h0 : 𝒪.filter           (fun m : Fin 12 => m.1 < 0) = ∅ := by
        ext m; simp only [not_lt_zero, Finset.filter_false, 𝔢                  ]
      change ((pnVal (pnGetL ((jPre [PN.pos 1] ljs).getD 0 []) s) : ℤ) : ℚ) = _
      rw [h0, 𝔜                , (hpre_g ljs [PN.pos 1] 0 (𝓼           _)).1 rfl]
      cases s <;> [simp only [pnVal, pnGetL, 𝒡                   , 𝒬           , 𝔘           , 𝔱                  , 𝕁                        ]; simp only [pnVal, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝔱                  , 𝔰                   , 𝓜                  , one_ne_zero, and_false, ↓reduceIte]]
    | succ t ih =>
      intro ht
      have hstep := (hpre_g ljs [PN.pos 1] 0 (𝓼           _)).2 t (by omega)
      have hf : 𝒪.filter           (fun m : Fin 12 => m.1 < t + 1) =
          insert ⟨t, ht⟩ (𝒪.filter           (fun m : Fin 12 => m.1 < t)) := by
        ext m; simp only [𝒨                , 𝕉                , 𝒦              , true_and,
          Fin.ext_iff]; omega
      rw [hf, 𝖘                  (by simp only [𝒨                , 𝒦              ,
        lt_self_iff_false, and_false, not_false_eq_true]),
        mul_comm]; change jRel ((jPre [PN.pos 1] ljs).getD _
        []) _
      rw [hstep]; exact jRel_mul xq 12 _ _ _ _ (ih (by omega)) (hlj ⟨t, ht⟩)
  have hsuf_len : ∀ ls : List (List PN), (jSuf ls).length = ls.length + 1 := by
    intro ls; induction ls with | nil => rfl | cons _ lr ih => simp only [jSuf,
      List.headD_eq_head?_getD, llCons_eq, 𝒤               , ih]
  have hsuf : ∀ t ≤ 12, jRel (suf.getD t [])
      (∏ m ∈ 𝒪.filter           (fun m : Fin 12 => t ≤ m.1), lin m) := by
    have hback : ∀ r ≤ 12, jRel ((jSuf (ljs.drop (12 - r))).getD 0 [])
        (∏ m ∈ 𝒪.filter           (fun m : Fin 12 => 12 - r ≤ m.1), lin m) ∧
        ∀ u ≤ 12 - r, suf.getD (12 - r) [] = (jSuf (ljs.drop (12 - r))).getD 0 [] := by
      intro r; induction r with
      | zero =>
        intro _; refine ⟨fun s _ => ?_, fun _ _ => ?_⟩
        · have h0 : 𝒪.filter           (fun m : Fin 12 => 12 ≤ m.1) = ∅ := by
            ext m; simp only [𝒨                , 𝒦              , Nat.not_le_of_lt m.2, and_false, 𝔢                  ]
          have hd : ljs.drop 12 = [] := List.drop_eq_nil_of_le (by omega)
          rw [h0, 𝔜                , hd]
          cases s <;> [simp only [pnVal, jSuf, 𝒥                         , 𝒤               , 𝒱              , zero_add, 𝓋               , getElem?_pos, 𝓉                     , 𝒾               , pnGetL, 𝒡                   , 𝒬           , 𝔘           , 𝔱                  , 𝕁                        ];
            simp only [pnVal, jSuf, 𝒥                         , 𝒤               , 𝒱              ,
              zero_add, 𝓋               , getElem?_pos, 𝓉                     , 𝒾               ,
              pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒶            , 𝔱                  , 𝔰                   , 𝓜                  , one_ne_zero,
              and_false, ↓reduceIte]]
        · have hgs : ∀ ls : List (List PN), (jSuf ls).getD ls.length [] = [PN.pos 1] := by
            intro ls; induction ls with
            | nil => rfl
            | cons _ lr ih =>
              simp only [jSuf, llCons_eq, 𝒤               , 𝓁                  , ih]
          dsimp only [suf]; rw [𝓸           , ← hljs_len, hgs, List.drop_length]; rfl
      | succ r ih =>
        intro hr
        have hlt : 12 - (r + 1) < ljs.length := by omega
        have hdr : ljs.drop (12 - (r + 1)) =
            ljs.getD (12 - (r + 1)) [] :: ljs.drop (12 - r) := by
          rw [show 12 - r = 12 - (r + 1) + 1 by omega, ← List.cons_getElem_drop_succ (h := hlt), 𝔃        , 𝓊                        hlt, 𝒾               ]
        have hh : ∀ ne : List (List PN), ne.headD [] = ne.getD 0 [] := fun ne => by cases ne <;> rfl
        have hf : 𝒪.filter           (fun m : Fin 12 => 12 - (r + 1) ≤ m.1) =
            insert ⟨12 - (r + 1), by omega⟩
              (𝒪.filter           (fun m : Fin 12 => 12 - r ≤ m.1)) := by
          ext m; simp only [𝒨                , 𝕉                , 𝒦              , true_and,
            Fin.ext_iff]; omega
        refine ⟨?_, fun _ _ => ?_⟩
        · rw [hdr, jSuf, llCons_eq, 𝓈                  , hh, hf, 𝖘                  (by
              simp only [tsub_le_iff_right, 𝕳                , 𝒨                , 𝒦              , true_and, not_le]; omega)]
          exact jRel_mul xq 12 _ _ _ _ (hlj ⟨12 - (r + 1), by omega⟩) (ih (by omega)).1
        · have hgd : ∀ (ls : List (List PN)) k, k ≤ ls.length →
              (jSuf ls).getD k [] = (jSuf (ls.drop k)).getD 0 [] := by
            intro ls; induction ls with
            | nil =>
              intro k hk; have : k = 0 := by
                simp only [𝒱              ,
                nonpos_iff_eq_zero] at hk; omega
              subst this; rfl
            | cons _ lr ihl =>
              intro k hk; cases k with
              | zero => rfl
              | succ k' =>
                rw [jSuf, llCons_eq, 𝓁                  , List.drop_succ_cons]
                exact ihl k' (by simp only [𝒤               , add_le_add_iff_right] at hk; omega)
          exact hgd ljs (12 - (r + 1)) (by omega)
    intro t ht; rcases hback (12 - t) (by omega) with ⟨hj, he⟩
    rw [show 12 - (12 - t) = t by omega] at hj he; rw [he t (le_refl t)]; exact hj
  have hjDer : ∀ (js : List PN) (p : Polynomial ℚ), jRel js p → ∀ s < 12,
      ((pnVal (pnGetL (jToDer mopFac12 js) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * (p.comp (𝒠            + 𝒜            xq)).coeff s := by
    have hg : ∀ (fs : List ℕ) (xs : List PN) s, s < fs.length →
        pnVal (pnGetL (jToDer fs xs) s) = (fs.getD s 0 : ℤ) * pnVal (pnGetL xs s) := by
      intro fs; induction fs with
      | nil => intro _ _ h; simp only [𝒱              , not_lt_zero] at h
      | cons f fr ih =>
        intro xs s hs; cases xs with
        | nil => simp only [pnVal, jToDer, pnGetL, pnZ, 𝒡                   , CharP.cast_eq_zero, 𝒥                         , mul_zero]
        | cons x xr =>
          rw [jToDer, pnGetL_cons]; cases s with
          | zero => simp only [pnGetL, pnMulN_v, 𝒥                         , 𝒤               ,
            lt_add_iff_pos_left, 𝒷                   , zero_le, getElem?_pos, 𝓉                     , 𝒾               ]
          | succ s' => exact ih xr s' (by
            simp only [𝒤               , 𝒷                   , 𝓒                   ] at hs; omega)
    intro js p hp s hs
    have hfl : mopFac12.length = 12 := rfl
    rw [hg mopFac12 js s (by omega), 𝒳           , 𝒵               , hfac s hs, hp s hs]
  have hQ0_eq : (∏ m ∈ 𝒪.filter           (fun m : Fin 12 => m.1 < 12), lin m) =
      ∏ m : Fin 12, lin m := 𝔈                 (by ext m; simp only [Fin.is_lt, 𝖚                 , 𝒦              ]) fun _ _ => rfl
  have hq0_rel : ∀ s < 12, ((pnVal (pnGetL (jToDer mopFac12 q0r) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) *
        ((∏ m : Fin 12, lin m).comp (𝒠            + 𝒜            xq)).coeff s := by
    intro s hs; rw [← hQ0_eq]; exact hjDer q0r _ (hpre 12 (le_refl _)) s hs
  have hdz_rel : ∀ s < 12, ((pnVal (pnGetL dz s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * (dzPoly.comp (𝒠            + 𝒜            xq)).coeff s := by
    intro s hs
    dsimp only [dz]; rw [pnMapN_v, 𝒳           , 𝒵               ,
      hjDer _ _ (jRel_mul xq 12 _ _ _ _ hxj (hQ0_eq ▸ hpre 12 (le_refl _))) s hs]
    simp only [dzPoly, schlesingerDelta, lin, 𝔲                  , 𝕢                , 𝓇                     ]; push_cast; ring1
  have hqk_get : ∀ (ps ss : List (List PN)) k, k < ps.length → k < ss.length →
      (jBuildQk xj ps ss).getD k [] =
      jToDer mopFac12 (jMul 12 xj (jMul 12 (ps.getD k []) (ss.getD k []))) := by
    intro ps; induction ps with
    | nil => intro _ _ h; simp only [𝒱              , not_lt_zero] at h
    | cons p pr ih =>
      intro ss k h1 h2; cases ss with
      | nil => simp only [𝒱              , not_lt_zero] at h2
      | cons u ur =>
        simp only [jBuildQk, llCons_eq]
        cases k <;> [rfl; exact ih ur _ (by
          simp only [𝒤               , 𝒷                   , 𝓒                   ] at h1; omega) (by
            simp only [𝒤               , 𝒷                   , 𝓒                   ] at h2; omega)]
  have hpre_len : pre.length = 13 := by
    have : ∀ ls acc, (jPre acc ls).length = ls.length + 1 := by
      intro ls; induction ls with
      | nil => simp only [jPre, 𝒤               , 𝒱              , zero_add, implies_true]
      | cons _ _ ih => intro a; simp only [jPre, llCons_eq, 𝒤               , ih]
    dsimp only [pre]; rw [this, hljs_len]
  have hqk_rel : ∀ (m : Fin 12), ∀ s < 12, ((pnVal (pnGetL (qks.getD m.1 []) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * ((𝒠            * ∏ l ∈ 𝒪.erase           m, lin l).comp
        (𝒠            + 𝒜            xq)).coeff s := fun m s hs => by
    have hl1 : m.1 < (pre.take 12).length := by simp only [Đ               , hpre_len,
      Nat.reduceLeDiff, inf_of_le_left, m.2]
    have hl2 : m.1 < suf.tail.length := by simp only [đ               , hsuf_len, hljs_len, 𝓧            , 𝔒                  , m.2, suf]
    have hg1 : (pre.take 12).getD m.1 [] = pre.getD m.1 [] := by
      have hm13 : m.1 < pre.length := by omega
      simp only [𝔃        , m.2, List.getElem?_take_of_lt, 𝓊                        hm13, 𝒾               ]
    have hg2 : suf.tail.getD m.1 [] = suf.getD (m.1 + 1) [] := by cases suf <;> rfl
    dsimp only [qks]; rw [hqk_get _ _ m.1 hl1 hl2, hg1, hg2]
    have hpr_eq : (∏ l ∈ 𝒪.filter           (fun l : Fin 12 => l.1 < m.1), lin l) *
        (∏ l ∈ 𝒪.filter           (fun l : Fin 12 => m.1 + 1 ≤ l.1), lin l) =
        ∏ l ∈ 𝒪.erase           m, lin l := by
      rw [← Finset.prod_union (𝖏.2                    fun l h1 h2 => by
        simp only [Fin.val_fin_lt, 𝒨                , 𝒦              , true_and, 𝓒                   ] at h1 h2; omega)]
      refine 𝔈                 (by
        ext l; simp only [𝕍               , 𝒨                , 𝕱               , 𝒦              , true_and, and_true]; omega) fun _ _ => rfl
    rw [← hpr_eq]
    exact hjDer _ _ (jRel_mul xq 12 _ _ _ _ hxj
      (jRel_mul xq 12 _ _ _ _ (hpre m.1 (by omega)) (hsuf (m.1 + 1) (by omega)))) s hs
  have hqlen : qks.length = 12 := by
    have hbl : ∀ (ps ss : List (List PN)),
        (jBuildQk xj ps ss).length = min ps.length ss.length := by
      intro ps; induction ps with
      | nil => simp only [jBuildQk, 𝒱              , zero_le, inf_of_le_left, implies_true]
      | cons _ _ ih => intro ss; cases ss <;> simp only [jBuildQk, 𝒱              , 𝒤               , le_add_iff_nonneg_left, zero_le, inf_of_le_right, llCons_eq, ih,
        Nat.succ_min_succ, 𝓺                  ]
    dsimp only [qks]; rw [hbl, Đ               , đ               , hpre_len, hsuf_len, hljs_len]
    omega
  exact ⟨hq0_rel, hdz_rel, hqk_rel, hqlen⟩

private lemma mopPt_sound {x0 : ℤ} (hok : mopPt x0 = true) (b0 : Fin 13) :
    (mopMZ b0).eval (x0 : ℚ) = 0 := by
  have hm0Ok : mopTm0 = true := bAnd_l mopTblChk_true
  have hvOk : mopTv = true := bAnd_l (bAnd_r mopTblChk_true)
  have hpOk : mopTp = true := bAnd_l (bAnd_r (bAnd_r mopTblChk_true))
  have hdOk : mopTd = true := bAnd_r (bAnd_r (bAnd_r mopTblChk_true))
  have hbin : ∀ k < 11, ∀ r ≤ k, (mopBinom.getD k []).getD r 0 = 𝒭          k r :=
    fun k hk r hr => Eq.mp 𝓖         
      (allFin_eq (allFin_eq (bAnd_r (bAnd_r hdOk)) ⟨k, hk⟩) ⟨r, č                 hr⟩)
  let xq : ℚ := (x0 : ℚ)
  let lin (m : Fin 12) : Polynomial ℚ := 𝒜            (landauPoleDen7 m : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 m : ℚ)
  let xp := pnOfZ x0
  let xj := pnCons xp [PN.pos 1]
  let ljs := mopPoles.map fun pq => pnCons (pnOfZ (pq.2 * x0 - pq.1)) [pnOfZ pq.2]
  let pre := jPre [PN.pos 1] ljs
  let suf := jSuf ljs
  let q0r := pre.getD 12 []
  let dz := pnMapN 1698693120 (jToDer mopFac12 (jMul 12 xj q0r))
  let d0 := pnGetL dz 0
  unfold mopPt at hok
  change (if pnIsZ d0 then false else _) = true at hok
  have hd0_nz : ((pnVal d0 : ℤ) : ℚ) ≠ 0 := by
    cases hz : pnIsZ d0
    · intro hq; have hv : pnVal d0 = 0 := by exact_mod_cast hq
      cases hd : d0 with
      | pos a =>
        rw [hd] at hv hz
        have : a = 0 := by
          simp only [pnVal, 𝒡                   , ą                  ] at hv; omega
        subst this; cases hz
      | neg a =>
        rw [hd] at hv hz
        have : a = 0 := by
          simp only [pnVal, 𝒡                   , neg_eq_zero, ą                  ] at hv; omega
        subst this; cases hz
    · rw [hz] at hok; cases hok
  have hd0f : pnIsZ d0 = false := by cases h : pnIsZ d0 <;> [rfl; (rw [h] at hok; cases hok)]
  rw [hd0f] at hok; dsimp only at hok
  let qks := jBuildQk xj (pre.take 12) suf.tail
  obtain ⟨hq0_rel0, hdz_rel0, hqk_rel0, hqlen0⟩ := mopPt_jets x0
  have hq0_rel : ∀ s < 12, ((pnVal (pnGetL (jToDer mopFac12 q0r) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) *
        ((∏ k : Fin 12, lin k).comp (𝒠            + 𝒜            xq)).coeff s := hq0_rel0
  have hdz_rel : ∀ s < 12, ((pnVal (pnGetL dz s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * (dzPoly.comp (𝒠            + 𝒜            xq)).coeff s := hdz_rel0
  have hqk_rel : ∀ (m : Fin 12), ∀ s < 12, ((pnVal (pnGetL (qks.getD m.1 []) s) : ℤ) : ℚ) =
      (s.factorial : ℚ) * ((𝒠            *
        ∏ k ∈ 𝒪.erase           m, lin k).comp
          (𝒠            + 𝒜            xq)).coeff s := hqk_rel0
  have hqlen : qks.length = 12 := hqlen0
  let d0q : ℚ := ((pnVal d0 : ℤ) : ℚ)
  let dzD (s : ℕ) : ℚ := (s.factorial : ℚ) * (dzPoly.comp (𝒠            + 𝒜            xq)).coeff s
  let nzD (s : ℕ) (a b : Fin 13) : ℚ :=
    (s.factorial : ℚ) * ((nzPoly a b).comp (𝒠            + 𝒜            xq)).coeff s
  have hd0_eq : dzD 0 = d0q := (hdz_rel 0 (by omega)).symm
  let yv : ℕ → Fin 13 → ℚ := mopYv b0 d0q dzD nzD
  have hyv0 : ∀ a, yv 0 a = if a = b0 then 1 else 0 := fun a => by simp only [mopYv, yv]
  have hyvS : ∀ k a, d0q * yv (k + 1) a =
      (∑ r ∈ 𝒣            (k + 1), (𝒭          k r : ℚ) *
        ∑ e : Fin 13, nzD (k - r) a e * yv r e) -
      (∑ r ∈ 𝒣            k, (𝒭          k r : ℚ) * dzD (k - r) * yv (r + 1) a) := fun k a => by
    have h1 : yv (k + 1) a = d0q⁻¹ *
        ((∑ j : Fin (k + 1), (𝒭          k j.1 : ℚ) *
            ∑ e : Fin 13, nzD (k - j.1) a e * yv j.1 e) -
         (∑ r : Fin k, (𝒭          k r.1 : ℚ) * dzD (k - r.1) * yv (r.1 + 1) a)) := by
      dsimp only [yv]; rw [mopYv]
    rw [h1, mul_inv_cancel_left₀ hd0_nz,
      Fin.sum_univ_eq_sum_range (fun r => (𝒭          k r : ℚ) *
        ∑ e : Fin 13, nzD (k - r) a e * yv r e),
      Fin.sum_univ_eq_sum_range (fun r =>
        (𝒭          k r : ℚ) * dzD (k - r) * yv (r + 1) a)]
  have hcov_y : ∀ j : ℕ, d0q ^ j * yv j 0 = (covPoly j b0).eval xq :=
    mopYv_cov b0 xq d0q hd0_nz dzD nzD hd0_eq (fun _ => rfl) (fun _ _ _ => rfl)
  let wv (j : ℕ) (a : Fin 13) : ℚ := d0q ^ j * yv j a
  have hwvS : ∀ k a, wv (k + 1) a =
      (∑ r ∈ 𝒣            (k + 1), (𝒭          k r : ℚ) * d0q ^ (k - r) *
        ∑ e : Fin 13, nzD (k - r) a e * wv r e) -
      (∑ r ∈ 𝒣            k, (𝒭          k r : ℚ) * d0q ^ (k - 1 - r) *
        dzD (k - r) * wv (r + 1) a) := fun k a => by
    dsimp only [wv]; rw [pow_succ, mul_assoc, hyvS, mul_sub, 𝒢             , 𝒢             ]
    refine congrArg₂ Sub.sub ?_ ?_
    · refine 𝒞                rfl fun r hr => ?_
      have hrk : r ≤ k := 𝓌.1               (𝒩.1                hr)
      simp_rw [𝒢             ]
      refine 𝒞                rfl fun e _ => ?_
      have hp : d0q ^ k = d0q ^ (k - r) * d0q ^ r := by rw [← pow_add, 𝕇                  hrk]
      rw [hp]; ring1
    · refine 𝒞                rfl fun r hr => ?_
      have hrk : r < k := 𝒩.1                hr
      have hp : d0q ^ k = d0q ^ (k - 1 - r) * d0q ^ (r + 1) := by
        rw [← pow_add, show k - 1 - r + (r + 1) = k by omega]
      rw [hp]; ring1
  let dp := mopPows d0 (PN.pos 1) 11
  have hdp : ∀ s ≤ 11, ((pnVal (pnGetL dp s) : ℤ) : ℚ) = d0q ^ s := by
    have : ∀ m (acc : PN) s, s ≤ m →
        ((pnVal (pnGetL (mopPows d0 acc m) s) : ℤ) : ℚ) = ((pnVal acc : ℤ) : ℚ) * d0q ^ s := by
      intro m; induction m with
      | zero =>
        intro acc s hs; have hs0 : s = 0 := by omega
        subst hs0; simp only [mopPows, pnGetL, pow_zero, mul_one]
      | succ m ih =>
        intro acc s hs; rw [mopPows, pnGetL_cons]; cases s with
        | zero => simp only [pnGetL, pow_zero, mul_one]
        | succ s' =>
          dsimp only [pnGetL]; rw [ih _ s' (by omega), pnForce_v, pnMul_v, 𝒳           , pow_succ]
          dsimp only [d0q]; ring1
    intro s hs; simpa only [pnVal, 𝒡                   , 𝒬           , 𝔘           ,
      one_mul] using this 11 (PN.pos 1) s hs
  let q0 := jToDer mopFac12 q0r
  let gVal (gs : List (List PN)) (j : ℕ) (a : Fin 13) : ℚ :=
    ((pnVal (pnGetL (gs.getD j []) a.1) : ℤ) : ℚ)
  have htail_g : ∀ (xs : List PN) i, pnGetL xs.tail i = pnGetL xs (i + 1) := by
    intro xs i; cases xs <;> [simp only [ģ            , pnGetL]; rfl]
  have hupd_row : ∀ (cd qs : PN) (fl m0w row : List PN) (vcs : List (List (ℕ × ℤ))) idx,
      idx < vcs.length →
      pnVal (pnGetL (mopUpdRow cd qs fl m0w row vcs) idx) =
      pnVal (pnGetL row idx) + pnVal cd *
        (pnVal qs * pnVal (pnGetL m0w idx) + pnVal (pnDot fl (vcs.getD idx []))) := by
    intro cd qs fl m0w row vcs; induction vcs generalizing m0w row with
    | nil => intro _ h; simp only [𝒱              , not_lt_zero] at h
    | cons vc vcr ih =>
      intro idx h; rw [mopUpdRow, pnGetL_cons]; cases idx with
      | zero => simp only [pnGetL, pnAdd_v, pnMul_v, 𝒥                         , 𝒤               ,
        lt_add_iff_pos_left, 𝒷                   , zero_le, getElem?_pos, 𝓉                     , 𝒾               ]
      | succ i' =>
        have htl : ∀ (l : List PN) k, pnGetL l.tail k = pnGetL l (k + 1) := fun l k => by cases
          l <;> simp only [ģ            , pnGetL, List.tail_cons]
        simp only [pnGetL, 𝓁                  ]
        rw [ih _ _ i' (by
          simp only [𝒤               , 𝒷                   , 𝓒                   ] at h; omega), htail_g, htail_g]
  have hsub_row : ∀ (sc : PN) m (r w : List PN) idx, idx < m →
      pnVal (pnGetL (mopSubRow sc m r w) idx) =
      pnVal (pnGetL r idx) - pnVal sc * pnVal (pnGetL w idx) := by
    intro sc m; induction m with
    | zero => intro _ _ _ h; omega
    | succ m ih =>
      intro r w idx h; rw [mopSubRow, pnGetL_cons]; cases idx with
      | zero => simp only [pnGetL, pnAdd_v, pnNeg_v, pnMul_v]; ring1
      | succ i' =>
        dsimp only [pnGetL]; rw [ih _ _ i' (by omega), htail_g, htail_g]
  have hstep_mat : ∀ (w : List PN) (s : ℕ), s < 12 → ∀ b : Fin 13,
      let m0w := pnMapN 28311552 (mapCols w m0Cols)
      let fl := mopFlat s qks (mopUDots w mkUGrp)
      ((pnVal (pnGetL q0 s) : ℤ) : ℚ) * ((pnVal (pnGetL m0w b.1) : ℤ) : ℚ) +
        ((pnVal (pnDot fl (mkVCols.getD b.1 [])) : ℤ) : ℚ) =
      ∑ a : Fin 13, ((pnVal (pnGetL w a.1) : ℤ) : ℚ) * nzD s a b := by
    intro w s hs b m0w fl
    have hm0b : ((pnVal (pnGetL m0w b.1) : ℤ) : ℚ) =
        ∑ a : Fin 13, ((pnVal (pnGetL w a.1) : ℤ) : ℚ) *
          (1698693120 * schlesingerResidue0 a b) := by
      dsimp only [m0w]; rw [pnMapN_v, 𝒳           , 𝒵               , mapCols_get]
      have hcb := allFin_eq (bAnd_r hm0Ok) b
      rw [pnDot_sum 13 w _ (bAnd_l hcb), 𝒢             ]
      refine 𝒞                rfl fun a _ => ?_
      have he := pnEq_q (allFin_eq (bAnd_r hcb) a)
      simp only [pnOfZ_v, pnGetM] at he
      rw [he]; dsimp only [schlesingerResidue0]; push_cast; ring1
    have hfl_g : ∀ pi : Fin 15,
        ((pnVal (pnGetL fl pi.1) : ℤ) : ℚ) =
        ((pnVal (pnGetL (qks.getD (mopPairPole.getD pi.1 99) []) s) : ℤ) : ℚ) *
          (((mopFu.getD pi.1 (0, [])).1 : ℚ) *
            ((pnVal (pnDot w (mopFu.getD pi.1 (0, [])).2) : ℤ) : ℚ)) :=
      mopFlat_get qks hqlen w s
    have hflb : ((pnVal (pnDot fl (mkVCols.getD b.1 [])) : ℤ) : ℚ) =
        ∑ a : Fin 13, ((pnVal (pnGetL w a.1) : ℤ) : ℚ) *
          ∑ m : Fin 12, ((pnVal (pnGetL (qks.getD m.1 []) s) : ℤ) : ℚ) *
            (1698693120 * (landauPoleDen7 m : ℚ) * schlesingerResidue m a b) := by
      have hvb := allFin_eq (bAnd_l (bAnd_r (bAnd_r (bAnd_r hvOk)))) b
      have hua := bAnd_l (bAnd_r (bAnd_r hvOk))
      have hmeq := bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r hvOk))))
      rw [pnDot_sum 15 fl _ hvb]
      have hstep1 :
          (∑ pi : Fin 15, ((spLookup pi.1 (mkVCols.getD b.1 []) : ℤ) : ℚ) *
          ((pnVal (pnGetL fl pi.1) : ℤ) : ℚ)) =
          ∑ a : Fin 13, ((pnVal (pnGetL w a.1) : ℤ) : ℚ) *
            ∑ pi : Fin 15, ((pnVal (pnGetL (qks.getD (mopPairPole.getD pi.1 99) []) s) : ℤ) : ℚ) *
              (((mopFu.getD pi.1 (0, [])).1 * spLookup a.1 (mopFu.getD pi.1 (0, [])).2 *
                spLookup pi.1 (mkVCols.getD b.1 []) : ℤ) : ℚ) := by
        have hpi : ∀ pi : Fin 15, ((spLookup pi.1 (mkVCols.getD b.1 []) : ℤ) : ℚ) *
            ((pnVal (pnGetL fl pi.1) : ℤ) : ℚ) =
            ∑ a : Fin 13, ((pnVal (pnGetL w a.1) : ℤ) : ℚ) *
              (((pnVal (pnGetL (qks.getD (mopPairPole.getD pi.1 99) []) s) : ℤ) : ℚ) *
                (((mopFu.getD pi.1 (0, [])).1 * spLookup a.1 (mopFu.getD pi.1 (0, [])).2 *
                  spLookup pi.1 (mkVCols.getD b.1 []) : ℤ) : ℚ)) := fun pi => by
          rw [hfl_g pi, pnDot_sum 13 w _ (allFin_eq hua pi)]
          simp_rw [𝒢             , 𝒳           ]
          exact 𝒞                rfl fun _ _ => by ring1
        simp_rw [hpi]; rw [𝒼              ]
        exact 𝒞                rfl fun _ _ => (𝒢              _ _ _).symm
      rw [hstep1]; refine 𝒞                rfl fun a _ => congrArg (_ * ·) ?_
      have hpp : ∀ pi : Fin 15, mopPairPole.getD pi.1 99 < 12 := fun pi => by
        have : allFin 15 (fun p => Nat.blt (mopPairPole.getD p.1 99) 12) = true := Eq.refl true
        exact Eq.mp 𝓏          (allFin_eq this pi)
      have hgrp : (∑ pi : Fin 15,
          ((pnVal (pnGetL (qks.getD (mopPairPole.getD pi.1 99) []) s) : ℤ) : ℚ) *
            (((mopFu.getD pi.1 (0, [])).1 * spLookup a.1 (mopFu.getD pi.1 (0, [])).2 *
              spLookup pi.1 (mkVCols.getD b.1 []) : ℤ) : ℚ)) =
          ∑ m : Fin 12, ((pnVal (pnGetL (qks.getD m.1 []) s) : ℤ) : ℚ) *
            ∑ pi : Fin 15, (if Nat.beq (mopPairPole.getD pi.1 99) m.1 then
              (((mopFu.getD pi.1 (0, [])).1 * spLookup a.1 (mopFu.getD pi.1 (0, [])).2 *
                spLookup pi.1 (mkVCols.getD b.1 []) : ℤ) : ℚ) else 0) := by
        simp_rw [𝒢             ]; rw [𝒼              ]
        refine 𝒞                rfl fun pi _ => ?_
        symm; rw [𝒲                           ⟨mopPairPole.getD pi.1 99, hpp pi⟩
          (𝒦               _)]
        · simp only [𝓬           , ↓reduceIte]
        · intro m _ hm
          rw [if_neg (fun hb => hm (Fin.ext (Eq.mp 𝓖          hb).symm)), mul_zero]
      rw [hgrp]; refine 𝒞                rfl fun m _ => congrArg (_ * ·) ?_
      have hmq := pnEq_q (allFin_eq (allFin_eq (allFin_eq hmeq m) a) b)
      have fmk := allFin_eq
        (bAnd_l (bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r fcc7FacOk))))))) m
      rw [mopSumPN_q, pnMul_v, 𝒳           , pnOfZ_v, facPN_q _ _ fmk] at hmq
      rw [Fin.sum_univ_eq_sum_range (fun pi => if Nat.beq (mopPairPole.getD pi 99) m.1 then
        (((mopFu.getD pi (0, [])).1 * spLookup a.1 (mopFu.getD pi (0, [])).2 *
          spLookup pi (mkVCols.getD b.1 []) : ℤ) : ℚ) else 0), hmq]
      change (landauPoleDen7 m : ℚ) * ((1698693120 : ℚ) * schlesingerResidue m a b) = _
      ring1
    rw [hm0b, hflb, hq0_rel s hs, 𝒢             , ← 𝒧                     ]
    refine 𝒞                rfl fun a _ => ?_
    simp_rw [hqk_rel _ s hs]
    dsimp only [nzD, nzPoly, schlesingerNumer, lin]
    simp only [𝔲                  , Polynomial.add_comp, İ                  , 𝕢                , 𝓇                     , 𝓡                   , 𝔅                         , mul_add, 𝒢             ]
    exact congrArg₂ HAdd.hAdd (by ring1) (𝒞                rfl fun _ _ => by ring1)
  have hback_inv : ∀ (k1 : ℕ), k1 ≤ 11 → ∀ gs : List (List PN), k1 + 1 ≤ gs.length →
      (∑ j ∈ 𝒣            (k1 + 1), ∑ a : Fin 13, gVal gs j a * wv j a) =
      gVal (mopBack dp dz q0 qks k1 gs) 0 b0 := by
    intro k1; induction k1 with
    | zero =>
      intro _ gs _
      rw [mopBack, 𝓽               , 𝓱                   ]
      dsimp only [wv]; simp_rw [pow_zero, one_mul, hyv0]
      rw [𝒲                           b0 (𝒦               _)]
      · simp only [↓reduceIte, mul_one]
      · intro a _ ha; simp only [ha, ↓reduceIte, mul_zero]
    | succ k ih =>
      intro hk1 gs hgl
      let w := gs.getD (k + 1) []
      let m0w := pnMapN 28311552 (mapCols w m0Cols)
      let uds := mopUDots w mkUGrp
      let bk := mopBinom.getD k []
      let gs' := mopUpdAll k 0 bk dp dz q0 qks uds m0w w gs
      have hupd_g : ∀ (r : ℕ) (ls : List (List PN)), r + ls.length = gs.length →
          (k + 1 - r ≤ (mopUpdAll k r bk dp dz q0 qks uds m0w w ls).length) ∧
          ∀ t, r ≤ t → t ≤ k →
            ∀ b : Fin 13, gVal (mopUpdAll k r bk dp dz q0 qks uds m0w w ls) (t - r) b =
              ((pnVal (pnGetL (ls.getD (t - r) []) b.1) : ℤ) : ℚ) +
              (𝒭          k t : ℚ) * d0q ^ (k - t) *
                (∑ a : Fin 13, gVal gs (k + 1) a * nzD (k - t) a b) -
              (if t = 0 then 0 else
                (𝒭          k (t - 1) : ℚ) * d0q ^ (k - t) * dzD (k - t + 1) *
                  gVal gs (k + 1) b) := by
        intro r ls; induction ls generalizing r with
        | nil => intro hl; simp only [𝒱              , 𝕝           ] at hl; refine ⟨by omega,
          fun t h1 h2 => by omega⟩
        | cons row rest ihr =>
          intro hl
          by_cases hrk : r ≤ k
          · rcases ihr (r + 1) (by simp only [𝒤               ] at hl; omega) with ⟨hlen', hval'⟩
            simp only [mopUpdAll, Eq.mpr 𝓐          hrk, ↓reduceIte, llCons_eq, 𝒤               ]
            refine ⟨by change _ ≤ (mopUpdAll k (r + 1) _ _ _ _ _ _ _ _ _).length + 1; omega,
              fun t hrt htk b => ?_⟩
            by_cases htr : t = r
            · subst htr; simp only [𝔤           , gVal, 𝓈                  , (show ∀ a b : ℕ,
            Nat.sub a b = a - b from fun _ _ => rfl), 𝓺                  ]
              have hvc : b.1 < mkVCols.length := by
                rw [Eq.mp 𝓖          (bAnd_l hvOk)]; exact b.2
              have hcd : ((pnVal (pnForce (pnMulN (bk.getD t 0) (pnGetL dp (k - t)))) : ℤ) : ℚ) =
                  (𝒭          k t : ℚ) * d0q ^ (k - t) := by
                rw [pnForce_v, pnMulN_v, 𝒳           , 𝒵               ,
                  hbin k (by omega) t htk, hdp (k - t) (by omega)]
              have hr1 : ((pnVal (pnGetL (mopUpdRow
                  (pnForce (pnMulN (bk.getD t 0) (pnGetL dp (k - t))))
                  (pnGetL q0 (k - t)) (mopFlat (k - t) qks uds) m0w row mkVCols) b.1) : ℤ) : ℚ) =
                  ((pnVal (pnGetL row b.1) : ℤ) : ℚ) + (𝒭          k t : ℚ) * d0q ^ (k - t) *
                    (∑ a : Fin 13, gVal gs (k + 1) a * nzD (k - t) a b) := by
                rw [hupd_row _ _ _ _ _ _ b.1 hvc, 𝒿           , 𝒳           , 𝒿           , 𝒳           , hcd, hstep_mat w (k - t) (by omega) b]
              cases t with
              | zero => simpa only [↓reduceIte, sub_zero, 𝓸           ] using hr1
              | succ t' =>
                simp only [Ą                  , ↓reduceIte, 𝔙                 ]
                rw [hsub_row _ 13 _ _ b.1 b.2, 𝖑           , 𝒳           , hr1, pnForce_v,
                  pnMul_v, pnMulN_v, 𝒳           , 𝒳           , 𝒵               ,
                  hbin k (by omega) t' (by omega), hdp (k - (t' + 1)) (by omega),
                  hdz_rel (k - (t' + 1) + 1) (by omega)]
            · have hpos : t - r = (t - (r + 1)) + 1 := by omega
              simp only [gVal, hpos, 𝓁                  ]
              exact hval' t (by omega) htk b
          · have hbf : Nat.ble r k = false := 𝒻.2                 fun hb => hrk (Eq.mp
            𝓐          hb)
            simp only [mopUpdAll, hbf]; refine ⟨by omega, fun t h1 h2 => by omega⟩
      rcases hupd_g 0 gs (by simp only [zero_add]) with ⟨hsl', hsv'⟩
      have hstep_sum := mopBack_step d0q dzD nzD wv hwvS k (gVal gs) (gVal gs')
        fun t htk b => by simpa only [𝓸           ] using hsv' t (𝓼           t) htk b
      have hmb : mopBack dp dz q0 qks (k + 1) gs = mopBack dp dz q0 qks k gs' := rfl
      rw [hmb, ← ih (by omega) gs' (by simpa only [𝓒                   , tsub_zero] using hsl'),
        hstep_sum]
  let gInit := mopInitG xp dp 12
  have hgi_len : gInit.length = 12 := by simp only [mopInitG, 𝓺                  , 𝓧            , 𝕿         , tsub_self, tsub_zero, 𝓵                   , Nat.reduceSub, 𝔒                  ,
    zero_add, llCons_eq, 𝒤               , 𝒱              , gInit]
  have hgi_get : ∀ j < 12, gInit.getD j [] =
      pnCons (pnMul (pnEvalZ (differentialCoefficients j) xp) (pnGetL dp (11 - j)))
        (𝓣              12 pnZ) := by
    have : ∀ m j, m ≤ 12 → j < m → (mopInitG xp dp m).getD j [] =
        pnCons (pnMul (pnEvalZ (differentialCoefficients (12 - m + j)) xp)
          (pnGetL dp (11 - (12 - m + j)))) (𝓣              12 pnZ) := by
      intro m; induction m with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro j hm hj; cases j with
        | zero => simp only [mopInitG, 𝓺                  , 𝕿         , 𝕳                , 𝓵                   , llCons_eq, 𝒥                         , 𝒤               ,
          lt_add_iff_pos_left, 𝒷                   , zero_le, getElem?_pos, 𝓉                     , 𝒾               , add_zero]
        | succ j' =>
          simp only [mopInitG, llCons_eq, 𝓁                  ]
          rw [ih j' (by omega) (by omega), show 12 - m + j' = 12 - (m + 1) + (j' + 1) by omega]
    intro j hj; simpa only [𝒥                         , 𝓵                   , tsub_self,
      zero_add] using this 12 j (le_refl _) hj
  have hinit_sum : (∑ j ∈ 𝒣            12, ∑ a : Fin 13, gVal gInit j a * wv j a) =
      (mopMZ b0).eval xq := by
    unfold mopMZ; rw [Ł                        ]
    refine 𝒞                rfl fun j hj => ?_
    have hj12 : j < 12 := 𝒩.1                hj
    rw [𝒲                           (0 : Fin 13) (𝒦               _)]
    · dsimp only [gVal, wv]; rw [hgi_get j hj12, pnGetL_cons]
      simp only [pnGetL, pnMul_v, 𝒳           , hdp (11 - j) (by omega), hcov_y j]
      have hdl : (differentialCoefficients j).length ≤ 58 + j :=
        Eq.mp 𝓐          (allFin_eq (bAnd_l hdOk) ⟨j, hj12⟩)
      rw [pnEvalZ_v _ _ (by omega), show pnVal xp = x0 from pnOfZ_v x0, foldr_poly_ev]
      simp only [𝒽                  , 𝖂                  , differentialCoefficient,
        OMA.S_oeis_a271670.differentialCoefficient, xq]
      have : dzPoly.eval xq = d0q := by
        have h0 := hdz_rel 0 (by omega)
        simp only [𝓃                 , 𝒬           , one_mul, 𝕡                                 , 𝕼                   , 𝓆                  , 𝓴                , 𝓎                ,
          zero_add] at h0
        exact h0.symm
      rw [this]
    · intro a _ ha
      have ha0 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
      rcases hv : a.1 with _ | a'
      · exact absurd hv ha0
      · have hgn : ∀ m i, pnGetL (𝓣              m pnZ) i = pnZ := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm => intro i; cases i <;> [rfl; exact ihm _]
        dsimp only [gVal]; rw [hgi_get j hj12, pnGetL_cons, hv]
        dsimp only [pnGetL]; rw [hgn]; simp only [pnVal, pnZ, 𝒡                   ,
          CharP.cast_eq_zero, 𝒶            , zero_mul]
  have hallz : ∀ m (xs : List PN), mopAllZ m xs = true → ∀ i < m, pnVal (pnGetL xs i) = 0 := by
    intro m; induction m with
    | zero => intro _ _ _ h; omega
    | succ m ih =>
      intro xs h i hi; cases i with
      | zero => exact pnIsZ_v (bAnd_l h)
      | succ i' => rw [← htail_g]; exact ih xs.tail (bAnd_r h) i' (by omega)
  have hz0 := hallz 13 _ hok b0.1 b0.2
  rw [← hinit_sum, hback_inv 11 (le_refl _) gInit (by omega)]
  dsimp only [gVal]; rw [hz0]; simp only [𝒶            ]

/-- Koutschan's exact order-`11`, degree-`68` linear differential equation with polynomial
coefficients annihilating the formal power series `P(X) = sum_{n >= 0} a(n) (X / 84)^n` of
seven-dimensional f.c.c. lattice excursions (OEIS A271670). -/
private noncomputable def mopBase : ℕ := Nat.pow (Nat.pow 2 11) 21
private noncomputable def krMop0 :
    PLift (mopPt (𝔣         (Nat.add mopBase 0)) = true) := ⟨Eq.refl true⟩
private noncomputable def krMop1 :
    PLift (mopPt (𝔣         (Nat.add mopBase 1)) = true) := ⟨Eq.refl true⟩
private noncomputable def krMop2 :
    PLift (mopPt (𝔣         (Nat.add mopBase 2)) = true) := ⟨Eq.refl true⟩
private noncomputable def krMop3 :
    PLift (mopPt (𝔣         (Nat.add mopBase 3)) = true) := ⟨Eq.refl true⟩
private noncomputable def krMop4 :
    PLift (mopPt (𝔣         (Nat.add mopBase 4)) = true) := ⟨Eq.refl true⟩
private noncomputable def krMop5 :
    PLift (mopPt (𝔣         (Nat.add mopBase 5)) = true) := ⟨Eq.refl true⟩
private lemma kr_mop (r : ℕ) (hr : r < 6) : mopPt (𝔣         (mopBase + r)) = true := by
  match r, hr with
  | 0, _ => exact krMop0.1 | 1, _ => exact krMop1.1 | 2, _ => exact krMop2.1
  | 3, _ => exact krMop3.1 | 4, _ => exact krMop4.1 | 5, _ => exact krMop5.1
  | _ + 6, h => omega

private theorem fcc7_differential_equation :
    (∑ j ∈ 𝒣            12, (differentialCoefficient j : PowerSeries ℚ) *
      (fun F : PowerSeries ℚ => PowerSeries.derivative ℚ F)^[j] P) = 0 := by
  have hkm0 := @kr_mop
  have hmop_zero : ∀ b : Fin 13, mopMZ b = 0 := fun b => by
    have hdL := bAnd_l difL1Chk_true
    have hm0L := bAnd_l (bAnd_r difL1Chk_true)
    have hmkL := bAnd_r (bAnd_r difL1Chk_true)
    have hm0Ok : mopTm0 = true := bAnd_l mopTblChk_true
    let lin (m : Fin 12) : Polynomial ℚ := 𝒜            (landauPoleDen7 m : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 m : ℚ)
    have hlin_ip : ∀ m : Fin 12,
        ipL1 (lin m) ((landauPoleDen7 m : ℤ).natAbs + (landauPoleNum7 m).natAbs) := fun m =>
      ip_sub (by
        simpa only [map_intCast,
        mul_one] using ip_mul (ip_C (landauPoleDen7 m : ℤ)) ip_X) (ip_C (landauPoleNum7 m))
    have hprd_ip : ∀ S : Finset (Fin 12), ipL1 (∏ m ∈ S, lin m) (2 ^ 45) := fun S => by
      have hfn0 : allFin 12 (fun i =>
          Nat.beq (Nat.add (zAbs (landauPoleDen7 i)) (zAbs (landauPoleNum7 i)))
            (([2, 10, 22, 12, 4, 9, 8, 23, 68, 15, 22, 36] : List ℕ).getD i.1 0)) = true :=
        Eq.refl true
      have hfn1 : allFin 12 (fun i =>
          Nat.ble 1 (([2, 10, 22, 12, 4, 9, 8, 23, 68, 15, 22, 36] : List ℕ).getD i.1 0)) = true :=
        Eq.refl true
      have hfn : ∀ m : Fin 12, (landauPoleDen7 m : ℤ).natAbs + (landauPoleNum7 m).natAbs =
          ([2, 10, 22, 12, 4, 9, 8, 23, 68, 15, 22, 36] : List ℕ).getD m.1 0 := fun m => by
        rw [← zAbs_eq, ← zAbs_eq]; exact Eq.mp 𝓖          (allFin_eq hfn0 m)
      refine ip_mono (ip_prod S lin _ fun m _ => hlin_ip m) (le_trans
        (Finset.prod_le_prod_of_subset_of_one_le' (𝓾                  S) fun m _ _ => by
          rw [hfn m]; exact Eq.mp 𝓐          (allFin_eq hfn1 m)) ?_)
      simp_rw [hfn]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
      change 2 * (10 * (22 * (12 * (4 * (9 * (8 * (23 * (68 * (15 * (22 * (36 * 1))))))))))) ≤
        2 ^ 45
      norm_num1
    have hdz_ip : ipL1 dzPoly (2 ^ 76) := by
      unfold dzPoly schlesingerDelta
      exact ip_mono (ip_mul (ip_C 1698693120) (ip_mul ip_X (hprd_ip 𝒪          ))) (by norm_num1)
    have hnz_ip : ∀ a c : Fin 13, ipL1 (nzPoly a c) (2 ^ 95) := fun a c => by
      have hm0e : (1698693120 : ℚ) * schlesingerResidue0 a c =
          ((28311552 * spLookup a.1 (m0Cols.getD c.1 []) : ℤ) : ℚ) := by
        have h1 := pnEq_v (allFin_eq (bAnd_r (allFin_eq (bAnd_r hm0Ok) c)) a)
        simp only [pnGetM, pnOfZ_v] at h1
        unfold schlesingerResidue0; rw [← h1]; push_cast; ring1
      have hm0i : ipL1 (𝒜            (1698693120 * schlesingerResidue0 a c)) (2 ^ 38) := by
        rw [hm0e]; refine ip_mono (ip_C _) ?_
        simpa only [𝒥                         , 𝕆             , Int.reduceAbs, ĥ            ,
          zAbs_eq, 𝔗         , ć         ] using
          Eq.mp 𝓐          (allFin_eq (allFin_eq hm0L a) c)
      have hmki : ∀ m : Fin 12,
          ipL1 (𝒜            (1698693120 * ((landauPoleDen7 m : ℚ) * schlesingerResidue m a c)))
            (2 ^ 46) := fun m => by
        have fmk := allFin_eq
          (bAnd_l (bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r (bAnd_r fcc7FacOk))))))) m
        set z := pnVal (pnMul (pnOfZ (landauPoleDen7 m))
          (facPN schD1 (schlesingerMkData.getD m.1 []) a.1 c.1))
        have he : (1698693120 : ℚ) * ((landauPoleDen7 m : ℚ) * schlesingerResidue m a c) =
            (z : ℚ) := by
          simp only [z, pnMul_v, 𝒳           , pnOfZ_v, facPN_q _ _ fmk]
          change _ = (landauPoleDen7 m : ℚ) * ((1698693120 : ℚ) * schlesingerResidue m a c)
          ring1
        rw [he]; refine ip_mono (ip_C z) ?_
        have hle := Eq.mp 𝓐          (allFin_eq (allFin_eq (allFin_eq hmkL m) a) c)
        simpa only [z, 𝒥                         , ĥ            , ge_iff_le, pnAbs_eq, ć         ] using hle
      have hnz_rw : nzPoly a c = 𝒜            (1698693120 * schlesingerResidue0 a c) * (∏ m : Fin 12, lin m) +
          ∑ m : Fin 12, 𝒜            (1698693120 *
            ((landauPoleDen7 m : ℚ) * schlesingerResidue m a c)) *
            (𝒠            * ∏ l ∈ 𝒪.erase           m, lin l) := by
        unfold nzPoly schlesingerNumer
        simp only [lin, mul_add, ← mul_assoc, 𝓯               , 𝒢             ]
      rw [hnz_rw]
      exact ip_mono (ip_add (ip_mul hm0i (hprd_ip 𝒪          ))
        (ip_sum 𝒪           _ (fun _ => 2 ^ 46 * (1 * 2 ^ 45)) fun m _ =>
          ip_mul (hmki m) (ip_mul ip_X (hprd_ip _)))) (by norm_num1)
    have hlin_d : ∀ m : Fin 12, (lin m).natDegree ≤ 1 := fun m =>
      le_trans (𝕭                           _ _) (max_le
        (le_trans (𝔀                             _ _) (by simp only [𝕊                     ,
          Std.le_refl])) (by simp only [map_intCast, ĳ                           , zero_le]))
    have hsum_d : ∀ {ι : Type} (S : Finset ι) (f : ι → Polynomial ℚ) (D : ℕ),
        (∀ i ∈ S, (f i).natDegree ≤ D) → (∑ i ∈ S, f i).natDegree ≤ D := fun S f D => 𝔊                        S (by simp only [𝔢                  , IsEmpty.forall_iff,
        implies_true, 𝓩               , 𝕀                        , zero_le]) fun a s _ ih hf => by
        rw [𝔹              ]
        exact le_trans (𝔶                           _ _) (max_le
          (hf a (𝕠                    a s)) (ih fun i hi => hf i (𝕔                      hi)))
    have hprd_d : ∀ S : Finset (Fin 12), (∏ m ∈ S, lin m).natDegree ≤ S.card := fun S => 𝔊                        S (by simp only [𝔜                , 𝕷                       , 𝕬                , Std.le_refl]) fun a s _ ih => by
        rw [𝕰               , Finset.card_cons]
        exact le_trans 𝓚                           (by have := hlin_d a; omega)
    have hdz_deg : dzPoly.natDegree ≤ 13 := by
      change (𝒜            1698693120 * (𝒠            * ∏ m : Fin 12, lin m)).natDegree ≤ 13
      refine le_trans (𝔀                             _ _)
        (le_trans 𝓚                           ?_)
      have := hprd_d 𝒪          ; rw [𝕊                     ]; simp only [𝔞               , 𝔌               ] at this; omega
    have hnz_deg : ∀ a c : Fin 13, (nzPoly a c).natDegree ≤ 12 := fun a c => by
      rw [show nzPoly a c = 𝒜            (1698693120 * schlesingerResidue0 a c) * (∏ m : Fin 12, lin m) +
          ∑ m : Fin 12, 𝒜            (1698693120 *
            ((landauPoleDen7 m : ℚ) * schlesingerResidue m a c)) *
            (𝒠            * ∏ l ∈ 𝒪.erase           m, lin l) by
        unfold nzPoly schlesingerNumer
        simp only [lin, mul_add, ← mul_assoc, 𝓯               , 𝒢             ]]
      refine le_trans (𝔶                           _ _) (max_le
        (le_trans (𝔀                             _ _) (by
          simpa only [𝔞               , 𝔌               ] using hprd_d 𝒪          ))
        (hsum_d _ _ 12 fun m _ => le_trans (𝔀                             _ _)
          (le_trans 𝓚                           (by
            have := hprd_d (𝒪.erase           m)
            rw [Finset.card_erase_of_mem (𝒦               m)] at this
            rw [𝕊                     ]; simp only [𝔞               , 𝔌               , 𝔒                  ] at this; omega))))
    have hcov_deg : ∀ j c, (covPoly j c).natDegree ≤ 12 * j := by
      intro j; induction j with
      | zero => intro c; unfold covPoly; by_cases h : c = 0 <;> simp only [h, Fin.isValue,
        ↓reduceIte, 𝕷                       , mul_zero, Std.le_refl, 𝕀                        ]
      | succ j ih =>
        intro c; unfold covPoly
        refine le_trans (𝔶                           _ _) (max_le
          (le_trans (𝕭                           _ _) (max_le ?_
            (le_trans 𝓚                           (by
              have h1 := le_trans (𝔀                             (j : ℚ) _)
                (ĵ                                  dzPoly)
              have h2 := ih c; omega))))
          (hsum_d _ _ _ fun a _ =>
            le_trans 𝓚                           (by have := ih a; have := hnz_deg a c; omega)))
        by_cases hd0 : 𝓘                     (covPoly j c) = 0
        · simp only [hd0, mul_zero, 𝕀                        , zero_le]
        · refine le_trans 𝓚                           ?_
          have hne : (covPoly j c).natDegree ≠ 0 := fun h0 => hd0 (by
            rw [Ń                                    h0, 𝕺                      ])
          have := Ĵ                                  hne
          have := ih c; omega
    have hcov_ip : ∀ j ≤ 11, ∀ c : Fin 13, ipL1 (covPoly j c) (pw2 (100 * j)) := by
      intro j; induction j with
      | zero =>
        intro _ c; unfold covPoly; change ipL1 _ 1
        by_cases h : c = 0 <;> simp only [h, ↓reduceIte]
        · exact ip_one
        · exact ip_mono ip_zero (by omega)
      | succ j ih =>
        intro hj c; unfold covPoly; have ihj := ih (by omega)
        refine ip_mono (ip_add (ip_sub (ip_mul hdz_ip (ip_deriv (hcov_deg j c) (ihj c)))
          (ip_mul (ip_mul (ip_C (j : ℤ)) (ip_deriv hdz_deg hdz_ip)) (ihj c)))
          (ip_sum 𝒪           _ (fun _ => pw2 (100 * j) * 2 ^ 95) fun a _ =>
            ip_mul (ihj a) (hnz_ip a c))) ?_
        simp only [𝔚                 , 𝔆               , 𝔞               , 𝔌               ,
          smul_eq_mul]
        have hpa : 2 ^ 100 * pw2 (100 * j) = pw2 (100 * (j + 1)) := by
          dsimp only [pw2]; rw [← pow_add]; congr 1; omega
        calc 2 ^ 76 * (12 * j * pw2 (100 * j)) + j * (13 * 2 ^ 76) * pw2 (100 * j) +
              13 * (pw2 (100 * j) * 2 ^ 95)
            = (25 * j * 2 ^ 76 + 13 * 2 ^ 95) * pw2 (100 * j) := by ring1
          _ ≤ 2 ^ 100 * pw2 (100 * j) := 𝔂                    _ (le_trans
              (Nat.add_le_add_right (𝔂                    _ (show 25 * j ≤ 250 by omega)) _)
              (by norm_num1))
          _ = pw2 (100 * (j + 1)) := hpa
    have hdif_ip : ∀ j < 12, ipL1 (differentialCoefficient j) (pw2 280) := fun j hj => by
      have hle := Eq.mp 𝓐          (allFin_eq hdL ⟨j, hj⟩)
      have hls : ∀ zs : List ℤ, zs.foldr (fun c s => c.natAbs + s) 0 = l1SumZ zs := fun zs => by
        induction zs with | nil => rfl | cons c r ih => simp only [𝓑              , ih, l1SumZ,
          zAbs_eq, Ĉ         ]
      have hpw : Nat.pow (Nat.pow 2 140) 2 = pw2 280 := by
        change (2 ^ 140) ^ 2 = 2 ^ 280; rw [← pow_mul]
      exact ip_foldr _ _ (by rwa [hls, ← hpw])
    have hm_ip : ipL1 (mopMZ b) (12 * pw2 1380) :=
      ip_mono (ip_sum (𝒣            12) _ (fun _ => pw2 1380) fun j hj => by
        have hj12 := 𝒩.1                hj
        refine ip_mono (ip_mul (ip_mul (hdif_ip j hj12) (ip_pow hdz_ip (11 - j)))
          (hcov_ip j (by omega) b)) ?_
        have hpm : ∀ u v w t, u + v + w ≤ t → pw2 u * 2 ^ v * pw2 w ≤ pw2 t :=
          fun u v w t h => by
            simp only [pw2, ← pow_add]; exact 𝔿                    (by omega) h
        rw [← pow_mul]; exact hpm _ _ _ _ (by omega)) (by simp only [𝔆               ,
          Finset.card_range, smul_eq_mul, Std.le_refl])
    obtain ⟨M, hM⟩ : ∃ M : ℕ, mopBase = M := ⟨_, rfl⟩
    refine ip_eq_zero (M := M) (m := 6) hm_ip (by
      rw [← hM]; change 12 * pw2 1380 < ((2 ^ 11) ^ 21) ^ 6
      have hp0 : ∀ k, 0 < pw2 k := fun _ => ĩ           ĝ              
      have h1 : 12 * pw2 1380 < 2 ^ 4 * pw2 1380 :=
        Nat.mul_lt_mul_of_pos_right (show 12 < 16 by omega) (hp0 1380)
      have h2 : ∀ u v x y z, u + v < x * (y * z) → 2 ^ u * pw2 v < ((2 ^ x) ^ y) ^ z :=
        fun u v x y z h => by
          rw [pw2, ← pow_add, ← pow_mul, ← pow_mul]; exact 𝖛                    Ģ              h
      exact lt_trans h1 (h2 4 1380 11 21 6 (by omega))) fun r hr => by
      have h0 := mopPt_sound (hM ▸ hkm0 r hr) b
      rwa [𝒡                   , 𝒵               ] at h0
  rcases fcc7_schlesinger_system with ⟨hY0, hYode⟩
  have hcov0 : ∀ j : ℕ, (dzPoly : PowerSeries ℚ) ^ j *
      (fun F : PowerSeries ℚ => PowerSeries.derivative ℚ F)^[j] P =
      ∑ b : Fin 13, (covPoly j b : PowerSeries ℚ) * schlesingerY b := fun j => by
    have h := covPoly_shift 0 schlesingerY (fun a => by
      simp only [Polynomial.C_0, add_zero, 𝖌                , dzPoly, nzPoly, 𝓅                 ]
      simp_rw [mul_assoc, ← 𝒢             ]; rw [hYode a]) j
    simpa only [map_zero, add_zero, 𝖌                , Fin.isValue, hY0] using h
  have hmul0 : (dzPoly : PowerSeries ℚ) ^ 11 *
      (∑ j ∈ 𝒣            12, (differentialCoefficient j : PowerSeries ℚ) *
        (fun F : PowerSeries ℚ => PowerSeries.derivative ℚ F)^[j] P) = 0 := by
    rw [𝒢             ]
    have ht : ∀ j ∈ 𝒣            12, (dzPoly : PowerSeries ℚ) ^ 11 *
        ((differentialCoefficient j : PowerSeries ℚ) *
          (fun F : PowerSeries ℚ => PowerSeries.derivative ℚ F)^[j] P) =
        ∑ b : Fin 13, ((differentialCoefficient j * dzPoly ^ (11 - j) *
          covPoly j b : Polynomial ℚ) : PowerSeries ℚ) * schlesingerY b := fun j hj => by
      have hj11 : j ≤ 11 := by have := 𝒩.1                hj; omega
      have hsp : (dzPoly : PowerSeries ℚ) ^ 11 =
          (dzPoly : PowerSeries ℚ) ^ (11 - j) * (dzPoly : PowerSeries ℚ) ^ j := by
        rw [← pow_add, 𝕇                  hj11]
      calc (dzPoly : PowerSeries ℚ) ^ 11 * ((differentialCoefficient j : PowerSeries ℚ) *
              (fun F : PowerSeries ℚ => PowerSeries.derivative ℚ F)^[j] P)
          = (differentialCoefficient j : PowerSeries ℚ) * (dzPoly : PowerSeries ℚ) ^ (11 - j) *
              ((dzPoly : PowerSeries ℚ) ^ j *
                (fun F : PowerSeries ℚ => PowerSeries.derivative ℚ F)^[j] P) := by rw [hsp]; ring1
        _ = ∑ b : Fin 13, ((differentialCoefficient j * dzPoly ^ (11 - j) *
              covPoly j b : Polynomial ℚ) : PowerSeries ℚ) * schlesingerY b := by
              rw [hcov0 j, 𝒢             ]
              exact 𝒞                rfl fun _ _ => by push_cast; ring1
    rw [𝒞                rfl ht, 𝒼              ]
    refine 𝓗                  fun b _ => ?_
    rw [← 𝒹             ]
    have hcoe : (∑ x ∈ 𝒣            12, ((differentialCoefficient x * dzPoly ^ (11 - x) *
        covPoly x b : Polynomial ℚ) : PowerSeries ℚ)) = ((mopMZ b : Polynomial ℚ) :
        PowerSeries ℚ) := (coe_sum_ps _ _).symm
    rw [hcoe, hmop_zero b, 𝓶                  , zero_mul]
  have hdz_nz : (dzPoly : PowerSeries ℚ) ≠ 0 := fun hz => by
    have hp : dzPoly = 0 := Polynomial.coe_inj.1 (by simpa only [𝓶                  ] using hz)
    have hqpos := fcc7SchBridge.2.2.2.2.2.2.2.2.2.2
    have hpr_nz : (∏ k : Fin 12, (𝒜            (landauPoleDen7 k : ℚ) * 𝒠            - 𝒜            (landauPoleNum7 k : ℚ))) ≠ 0 :=
      𝔏.2                       fun k _ h0 => hqpos k (by
        have h1 := congrArg (fun p => p.coeff 1) h0
        simpa only [𝕐                   , 𝓇                     , 𝔎                     , 𝔁                      , 𝕎                    , mul_one, sub_zero] using h1)
    exact mul_ne_zero (𝕽.2                    (by norm_num1))
      (mul_ne_zero Polynomial.X_ne_zero hpr_nz) hp
  exact (mul_eq_zero.1 hmul0).resolve_left (pow_ne_zero 11 hdz_nz)

end OeisA271670

theorem OMA.solution : type_of% @OMA.S_oeis_a271670.main :=
  ⟨OeisA271670.fcc7_recurrence, OeisA271670.fcc7_differential_equation⟩
