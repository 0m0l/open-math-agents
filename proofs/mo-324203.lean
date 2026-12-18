import OMAStatements.S_mo_324203
import Mathlib
open Complex renaming exp → 𝒞,norm_real → 𝒲,ofReal_re → 𝒷,continuousAt_cpow_const_of_re_pos → 𝒸,GammaSeq → 𝒹,ofReal → 𝒿,slitPlane → 𝓂,cpow_ne_zero_iff_of_exponent_ne_zero → 𝓃,Gamma → 𝓇,mem_slitPlane_iff → 𝓍,mul_re → 𝓜,ofReal_im → 𝓠,cpow_def_of_ne_zero → 𝓭,slitPlane_ne_zero → 𝓱,norm_exp → 𝓵,abs_re_le_norm → 𝓹,exp_add → 𝓺,sub_re → 𝓿,norm_natCast → 𝔀,ofReal_exp → 𝔇,exp_int_mul_two_pi_mul_I → 𝔏,mul_im → 𝔟,Gamma_ne_zero → 𝔮,ext → 𝔰,ofReal_zero → 𝔹,ofReal_tsum → 𝔾,exp_nat_mul → 𝕀,ofReal_one → 𝕒,ofReal_mul → 𝕓,ofReal_log → 𝕔,ofReal_add → 𝕕,zero_cpow → 𝕚,cpow_one → 𝕦,cpow_neg → 𝕧,sub_im → ĕ,sq_norm → Ė,slitPlane_arg_ne_pi → ė,re → Ę,one_re → ę,one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero → Ě,ofReal_sub → ě,ofReal_pow → Ĝ,ofReal_neg → ĝ,ofReal_natCast → Ğ,ofReal_eq_zero → ğ,ofReal_cpow → Ġ,ofRealCLM → ġ,norm_log_one_sub_inv_sub_self_le → Ģ,norm_add_eq_iff → ģ,normSq_apply → Ĥ,natCast_re → ĥ,natCast_im → Ħ,mem_slitPlane_of_norm_lt_one → ħ,log_ofReal_mul → Ĩ,log_inv → ĩ,log → Ī,intCast_re → ī,intCast_im → Ĭ,im → ĭ,hasStrictDerivAt_cpow_const → Į,hasDerivAt_exp → į,exp_zero → İ,exp_ne_zero → ı,exp_eq_one_iff → Ĳ,div_re → ĳ,differentiableOn_tsum_of_summable_norm → Ĵ,cpow_ne_zero_iff → ĵ,cpow_mul_nat → Ķ,cpow_add → ķ,continuous_re → ĸ,continuous_ofReal → Ĺ,continuous_im → ĺ,arg_real_mul → Ļ,arg_ofReal_of_nonneg → ļ,arg_eq_zero_iff → Ľ,add_re → ľ,GammaSeq_tendsto_Gamma → Ŀ
open ENNReal renaming ofReal → 𝒥,tsum_mul_left → 𝒶,tsum_mul_right → 𝓅,tsum_comp_le_tsum_of_injective → 𝓊,ofReal_le_ofReal → 𝓐,tsum_prod' → 𝓓,one_ne_top → 𝓔,ofReal_pow → 𝓖,ofReal_one → 𝓗,toReal_ofReal → 𝓧,ofReal_sum_of_nonneg → 𝓪,tsum_eq_iSup_sum → 𝓴,toReal_natCast → 𝓸,ofReal_lt_ofReal_iff_of_nonneg → 𝔁,toReal_add → 𝔄,ofReal_mul → 𝔅,tsum_add → 𝔒,toReal → 𝔞,toReal_le_toReal → 𝔥,tsum_sigma' → 𝔸,toReal_one → 𝕎,toReal_mul → 𝕏,mul_ne_top → 𝕐,tsum_le_tsum → 𝖚,tsum_geometric → 𝖛,toReal_zero → 𝖜,toReal_mono → 𝖝,toReal_lt_toReal → 𝖞,toReal_inv → 𝖟,toReal_div → Ā,tendsto_toReal → ā,summable_toReal → Ă,pow_ne_top → ă,ofReal_tsum_of_nonneg → Ą,ofReal_toReal → ą,ofReal_sub → Ć,ofReal_prod_of_nonneg → ć,ofReal_pos → Ĉ,ofReal_ne_top → ĉ,ofReal_le_one → Ċ,ofReal_le_ofReal_iff → ċ,ofReal_inv_of_pos → Č,ofReal_eq_one → č,ofReal_eq_coe_nnreal → Ď,mul_le_mul_iff_left → ď,lt_iff_exists_nnreal_btwn → Đ,div_le_iff → đ,continuous_ofReal → Ē,coe_ne_top → ē,add_ne_top → Ĕ
open Filter.Eventually renaming of_forall → 𝓢
open Finset renaming range → 𝒢,mem_image → 𝒯,mem_filter → 𝒰,sum_congr → 𝒾,card_image_of_injOn → 𝓀,sum_range_succ → 𝓈,disjoint_left → 𝓨,card_le_card → 𝓬,abs_sum_le_sum_abs → 𝓳,sum_sub_distrib → 𝓼,sum_le_sum_of_subset_of_nonneg → 𝔂,sum_le_sum → 𝔑,sum_const → 𝔖,mem_range → 𝔗,card_union_of_disjoint → 𝔚,sum_mul → 𝔣,prod_mul_distrib → 𝔪,sum_add_distrib → 𝔬,prod_range_succ → 𝔭,tsum_subtype → 𝕍,sum_biUnion → 𝕘,mem_biUnion → 𝕙,sum_filter → 𝕤,prod_const → 𝕥,card_pos → 𝕫,le_sup → 𝕯,card → 𝕳,univ → ŀ,union_subset → Ł,sum_subset → ł,sum_sdiff → Ń,sum_neg_distrib → ń,sum_div → Ņ,sum_boole → ņ,sum_apply → Ň,single_le_sum → ň,range_mono → ŉ,prod_ne_zero_iff → Ŋ,prod_le_prod → ŋ,prod_ite → Ō,prod_const_one → ō,prod_congr → Ŏ,prod_attach → ŏ,not_nonempty_empty → Ő,mul_sum → ő,mem_val → Œ,mem_union → œ,mem_sdiff → Ŕ,mem_product → ŕ,mem_insert_self → Ŗ,mem_insert_of_mem → ŗ,induction_on → Ř,eq_empty_iff_forall_notMem → ř,card_univ → Ś,card_le_univ → ś,card_image_le → Ŝ,card_biUnion → ŝ,biUnion_subset → Ş
open Fintype renaming card → 𝔩,prod_equiv → 𝕌,card_fin → 𝕣,equivFin → 𝖙
open Function renaming comp_def → 𝒩,Periodic → 𝒻,comp_apply → 𝓌,Injective → 𝓒
open List renaming getD_eq_getElem → 𝒬,map_congr_left → 𝓑,map_map → 𝓽,mem_cons_of_mem → 𝔃,mem_cons → 𝔎,mem_cons_self → 𝔐,mem_map → 𝔔,length_cons → 𝔛,countP_cons_of_neg → 𝔴,countP_le_length → 𝕊,countP_eq_zero → 𝕢
open Multiset renaming mem_toFinset → 𝒵,map_cons → 𝓁,singleton_add → 𝓚,mem_singleton → 𝓛,mem_map → 𝓦,prod_cons → 𝓮,sum_cons → 𝓰,count_eq_zero → 𝓷,induction_on → 𝓻,length_sort → 𝓾,eq_zero_of_forall_notMem → 𝔈,mem_cons → 𝔉,card_map → 𝔊,mem_singleton_self → 𝔙,single_le_sum → 𝔦,mem_cons_self → 𝔧,map_injective → 𝔨,pmap_eq_map → 𝔫,countP_map → 𝔱,cons_erase → 𝔲,coe_countP → 𝔳,map_pmap → 𝕆,sort_eq → 𝕗,map_id → 𝕡,card → 𝕪,toFinsupp → 𝖄,toFinset_sum_count_nsmul_eq → 𝖅,sum_singleton → 𝖆,sumAddMonoidHom → 𝖇,prod_pos → 𝖈,pairwise_sort → 𝖉,one_le_prod_map → 𝖊,mem_toList → 𝖋,mem_sort → 𝖌,mem_of_le → 𝖍,map_singleton → 𝖎,map_map → 𝖏,mapAddMonoidHom → 𝖐,map → 𝖑,ext → 𝖒,erase_le → 𝖓,erase_cons_head → 𝖔,cons_add → 𝖕,coe_nil → 𝖖,coe_card → 𝖗,add_cons → 𝖘
open Nat renaming exists_eq_succ_of_ne_zero → 𝒪,lt_succ_self → 𝓩,infinite_setOfPred_prime → 𝔤,factorial → 𝔯,cast_one → 𝕁,cast_add → 𝕂,add_comm → 𝕃,factorial_ne_zero → 𝕖,zero_le → 𝕝,lt_floor_add_one → 𝕠,add_sub_cancel → 𝕩,cast_ne_zero → 𝕮,not_lt_zero → 𝕰,cast_nonneg → 𝕱,add_assoc → 𝕶,mul_comm → 𝕷,floor_le → 𝕸,cast_sub → 𝕹,Prime → 𝕻
open Polynomial renaming eval_natCast → 𝕼,eval_mul → 𝕽,eval_add → 𝕾,eval_X → 𝕿,eval → 𝖀,ascPochhammer_smeval_eq_eval → 𝖁
open Real renaming exp → 𝒜,norm_of_nonneg → 𝒦,norm_eq_abs → 𝒱,rpow_le_rpow_of_exponent_ge → 𝒳,log → 𝒴,exp_pos → 𝓆,continuousAt_const_rpow → 𝓉,rpow_pos_of_pos → 𝓋,sqrt → 𝓎,exp_nonneg → 𝓘,exp_le_exp → 𝓙,exp_add → 𝓣,rpow_zero → 𝓥,rpow_def_of_pos → 𝓫,dist_eq → 𝓯,log_le_sub_one_of_pos → 𝓲,rpow_mul → 𝓶,rpow_one → 𝔍,sq_sqrt → 𝔓,mul_exp_neg_le_exp_neg_one → 𝔘,log_nonpos → 𝔢,exp_neg → 𝔵,exp_log → 𝔶,tendsto_exp_atBot → 𝔷,lt_sqrt_self_iff → 𝕄,rpow_right_inj → 𝕞,continuous_exp → 𝕟,rpow_natCast → 𝕨,rpow_nonneg → 𝕬,rpow_neg → 𝕲,log_div → 𝕴,exp_sum → 𝕵
open Ring renaming choose → 𝔜,multichoose_eq → š
open Set renaming InjOn → 𝕭
open Set.Finite renaming mem_toFinset → 𝓏


/-!
For the asymptotic enumeration of rooted unlabeled trees, see Richard Otter,
The Number of Trees, Annals of Mathematics 49 (1948), 583–599,
https://doi.org/10.2307/1969046. Here the coefficient estimate is established
using a local square-root expansion and integration by parts on the circle.

The GammaSeq helper lemmas noted below use this Apache-2.0 source:
https://github.com/xiangyazi24/AnalyticCombinatorics/blob/7a1157d76b30c95d646f2e908762702859fb83b8/AnalyticCombinatorics/Ch4/Analytic/SingularityGeneral.lean
-/

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_324203

private theorem eval_bounds (t : Tower) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ≤ t.eval x ∧ t.eval x ≤ 1 := by
  induction t with
  | var => exact ⟨le_rfl, hx.2⟩
  | pow a b ha hb =>
    change x ≤ a.eval x ^ b.eval x ∧ a.eval x ^ b.eval x ≤ 1
    have apos := hx.1.trans_le ha.1
    have bpos := hx.1.trans_le hb.1
    constructor
    · apply ha.1.trans
      simpa only [𝔍            ] using 𝒳                                apos ha.2 hb.2
    · simpa only [𝓥             ] using 𝒳                                apos ha.2 bpos.le

private theorem eval_continuous (t : Tower) : ContinuousOn t.eval (Ioc (0 : ℝ) 1) := by
  induction t with
  | var => exact continuous_id.continuousOn
  | pow a b ha hb =>
    exact ha.rpow hb fun x hx => Or.inl (hx.1.trans_le (eval_bounds a hx).1).ne'

private def comb : ℕ → Tower
  | 0 => .var
  | n + 1 => .pow (comb n) .var

private theorem comb_size (n : ℕ) : (comb n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb, Tower.size, ih]

private def lowerComb (n : ℕ) : Tower := .pow .var (comb n)

private noncomputable def towerIntegral (t : Tower) : ℝ :=
  ∫ x in Ioc (0 : ℝ) 1, t.eval x

private theorem integral_of_tower (t : Tower) :
    integral01 (fun x : Dom => t.eval x) = towerIntegral t := by
  unfold integral01 towerIntegral
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [hx]

private theorem one_integrable : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
  integrableOn_const (measure_Ioc_lt_top.ne)

private theorem tower_integrable (t : Tower) : IntegrableOn t.eval (Ioc (0 : ℝ) 1) := by
  apply one_integrable.mono'
    ((eval_continuous t).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
  simpa only [𝒱               , abs_of_nonneg (hx.1.le.trans (eval_bounds t hx).1)] using
    (eval_bounds t hx).2

private theorem integral_one : (∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
  simp

private theorem integral_variable : (∫ x : ℝ in Ioc (0 : ℝ) 1, x) = 1/2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private theorem tower_integral_bounds (t : Tower) :
    1/2 ≤ towerIntegral t ∧ towerIntegral t ≤ 1 := by
  have aeBounds : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ≤ t.eval x ∧ t.eval x ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
    exact eval_bounds t hx
  have hvar : IntegrableOn (fun x : ℝ => x) (Ioc 0 1) := by
    apply ((continuous_id.intervalIntegrable (μ := volume) 0 1).1)
  constructor
  · rw [← integral_variable]
    exact integral_mono_ae hvar (tower_integrable t) (aeBounds.mono fun _ h => h.1)
  · rw [← integral_one]
    exact integral_mono_ae (tower_integrable t) one_integrable (aeBounds.mono fun _ h => h.2)

private theorem size_pos (t : Tower) : 0 < t.size := by
  cases t with
  | var => decide
  | pow a b =>
    dsimp [Tower.size]
    induction a with
    | var => simp [Tower.size]
    | pow a₁ a₂ ha₁ ha₂ =>
      dsimp [Tower.size] at *
      omega

open Classical in
private noncomputable def boundedTowers : ℕ → Finset Tower
  | 0 => ∅
  | n + 1 => insert .var (((boundedTowers n) ×ˢ (boundedTowers n)).image fun (a,b) => .pow a b)

private theorem mem_boundedTowers (n : ℕ) {t : Tower} (ht : t.size ≤ n) : t ∈ boundedTowers n := by
  classical
  induction n generalizing t with
  | zero => exact (not_le_of_gt (size_pos t) ht).elim
  | succ n ih =>
    rw [boundedTowers]
    cases t with
    | var => exact Ŗ                      _ _
    | pow a b =>
      have ha := size_pos a
      have hb := size_pos b
      change a.size + b.size ≤ n + 1 at ht
      refine ŗ                        (𝒯.mpr                ⟨(a,b), ?_, rfl⟩)
      exact ŕ.mpr                  ⟨ih (t := a) (by omega), ih (t := b) (by omega)⟩

private theorem finite_S (n : ℕ) : (S n).Finite := by
  apply ((boundedTowers n).finite_toSet.image (fun (t : Tower) (x : Dom) => t.eval x)).subset
  rintro f ⟨t, ht, rfl⟩
  exact ⟨t, mem_boundedTowers n ht.le, rfl⟩

end OMA.S_mo_324203
open Set Filter
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The immediate subtrees of the root of a tower, before forgetting their order. -/
def children : Tower → List Tower
  | .var => []
  | .pow a b => b :: children a

noncomputable def primeLabel (n : ℕ) : ℕ := Nat.nth 𝕻         n

private theorem label_prime (n : ℕ) : 𝕻         (primeLabel n) :=
  Nat.nth_mem_of_infinite 𝔤                            n

private theorem label_strict : StrictMono primeLabel := Nat.nth_strictMono 𝔤                           

private theorem lt_label (n : ℕ) : n < primeLabel n := by
  have h : n + 2 ≤ primeLabel n := by
    induction n with
    | zero => exact Nat.nth_prime_zero_eq_two.ge
    | succ k ih =>
      have h : primeLabel k < primeLabel (k + 1) := label_strict (𝓩                k)
      omega
  omega

/-- The integer label of an unlabelled rooted tree, using one prime for each child label. -/
noncomputable def code : Tower → ℕ
  | .var => 1
  | .pow a b => code a * primeLabel (code b)

/-- The multiset of labels of the immediate subtrees. -/
noncomputable def childCodes (t : Tower) : Multiset ℕ := ((children t).map code : List ℕ)

theorem code_pos (t : Tower) : 0 < code t := by
  induction t with
  | var => decide
  | pow a b ha hb => exact Nat.mul_pos ha (label_prime _).pos

theorem code_product (t : Tower) : (childCodes t |>.map primeLabel).prod = code t := by
  induction t with
  | var => rfl
  | pow a b ha hb =>
    rw [show childCodes (Tower.pow a b) = code b ::ₘ childCodes a from rfl, 𝓁                ,
      𝓮                 , ha, mul_comm]
    rfl

theorem code_eq_iff (a b : Tower) : code a = code b ↔ childCodes a = childCodes b := by
  constructor
  · intro h
    have ofCode (t : Tower) : (childCodes t).map primeLabel = (t |> code |> Nat.primeFactorsList : List ℕ) := by
      apply Quotient.sound
      apply Nat.primeFactorsList_unique
      · exact code_product t
      · intro p hp
        obtain ⟨i, _, rfl⟩ := 𝔔.mp            hp
        exact label_prime i
    apply (𝔨                      (f := primeLabel) label_strict.injective)
    rw [ofCode, ofCode, h]
  · intro h
    rw [← code_product a, ← code_product b, h]

theorem child_lt_code {t z : Tower} (hz : z ∈ children t) : code z < code t := by
  induction t with
  | var => simp [children] at hz
  | pow a b ha hb =>
    have hb' : 0 < primeLabel (code b) := (label_prime _).pos
    have ha' : 0 < code a := code_pos a
    have left : code a ≤ code a * primeLabel (code b) := Nat.le_mul_of_pos_right _ hb'
    have right : primeLabel (code b) ≤ code a * primeLabel (code b) := Nat.le_mul_of_pos_left _ ha'
    rcases 𝔎.mp             hz with rfl | hz
    · exact (lt_label _).trans_le right
    · exact (ha hz).trans_le left

theorem eval_children (t : Tower) {x : ℝ} (hx : 0 < x) :
    t.eval x = x ^ (((children t).map (fun c => c.eval x)).prod : ℝ) := by
  induction t with
  | var => simp [Tower.eval, children]
  | pow a b ha hb =>
    change (a.eval x) ^ (b.eval x) = x ^ ((b.eval x) * ((children a).map (fun c => c.eval x)).prod)
    rw [ha, ← 𝓶             hx.le, mul_comm]

theorem size_children (t : Tower) : t.size = 1 + ((children t).map Tower.size).sum := by
  induction t with
  | var => rfl
  | pow a b ha hb =>
    change a.size + b.size = 1 + (b.size + ((children a).map Tower.size).sum)
    rw [ha]
    omega

open Classical in
noncomputable def representative (k : ℕ) : Tower :=
  if h : ∃ t : Tower, code t = k then h.choose else .var

theorem zz00 {k : ℕ} (h : ∃ t : Tower, code t = k) : code (representative k) = k := by
  classical
  rw [representative, dif_pos h]
  exact h.choose_spec

/-- Identical root labels give identical size and the same analytic function on positive bases. -/
theorem code_congr (a b : Tower) (h : code a = code b) :
    a.size = b.size ∧ EqOn a.eval b.eval (Ioi (0 : ℝ)) := by
  suffices ∀ n : ℕ, ∀ u v : Tower, code u = n → code v = n →
      u.size = v.size ∧ EqOn u.eval v.eval (Ioi (0 : ℝ)) from this _ a b rfl h.symm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hu hv
    have hcodes := (code_eq_iff u v).mp (hu.trans hv.symm)
    have hperm : ((children u).map code).Perm ((children v).map code) := Quotient.exact hcodes
    have congrChild {t z : Tower} (ht : code t = n) (hz : z ∈ children t) :
        z.size = (representative (code z)).size ∧ EqOn z.eval (representative (code z)).eval (Ioi (0 : ℝ)) :=
      ih (code z) (ht ▸ child_lt_code hz) z (representative (code z)) rfl (zz00 ⟨z, rfl⟩)
    constructor
    · have hsize (t : Tower) (ht : code t = n) :
          ((children t).map Tower.size) = ((children t).map code).map (fun k => (representative k).size) := by
        rw [𝓽           ]
        exact 𝓑                   (fun _ hz => (congrChild ht hz).1)
      rw [size_children u, size_children v, hsize u hu, hsize v hv,
        (hperm.map (fun k => (representative k).size)).sum_eq]
    · intro x hx
      have heval (t : Tower) (ht : code t = n) :
          ((children t).map (fun z => z.eval x)) =
            ((children t).map code).map (fun k => (representative k).eval x) := by
        rw [𝓽           ]
        exact 𝓑                   (fun _ hz => (congrChild ht hz).2 hx)
      rw [eval_children u hx, eval_children v hx, heval u hu, heval v hv,
        (hperm.map (fun k => (representative k).eval x)).prod_eq]

theorem tower_pos (t : Tower) {x : ℝ} (hx : 0 < x) : 0 < t.eval x := by
  induction t with
  | var => exact hx
  | pow a b ha _ => exact 𝓋                    ha _

theorem tower_one_le (t : Tower) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ t.eval x := by
  induction t with
  | var => exact hx
  | pow a b ha hb => exact Real.one_le_rpow ha (zero_le_one.trans hb)

theorem tower_analytic (t : Tower) : AnalyticOnNhd ℝ t.eval (Ioi (0 : ℝ)) := by
  induction t with
  | var => exact analyticOnNhd_id
  | pow a b ha hb =>
    have ha := ha.log (fun x hx => tower_pos a hx)
    have h := (ha.mul hb).rexp
    refine AnalyticOnNhd.congr isOpen_Ioi h ?_
    intro x hx
    exact (𝓫                    (tower_pos a hx) (b.eval x)).symm

/-- Agreement on the catalogue domain extends to every positive base. -/
theorem eval_eqOn_pos {a b : Tower} (h : ∀ x : Dom, a.eval x = b.eval x) :
    EqOn a.eval b.eval (Ioi (0 : ℝ)) := by
  apply (tower_analytic a).eqOn_of_preconnected_of_eventuallyEq (tower_analytic b) (convex_Ioi _).isPreconnected
    (z₀ := (1/2 : ℝ)) (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1/2 by norm_num) (show (1/2 : ℝ) < 1 by norm_num)] with x hx
  exact h ⟨x, ⟨hx.1, hx.2.le⟩⟩

end PowerTowerRootCode

open Asymptotics Filter Finset
open scoped Topology

namespace FiniteGrowth

/-- A nonempty finite family totally compared by little-o has a dominant element. -/
theorem dominant {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ → ℝ)
    (hne : s.Nonempty)
    (compare : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i =o[atTop] w j ∨ w j =o[atTop] w i) :
    ∃ j ∈ s, ∀ i ∈ s, i ≠ j → w i =o[atTop] w j := by
  induction s using Ř                   with
  | empty => exact (Ő                         hne).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, mem_insert_self _ _, fun i hi h => ?_⟩
      exact (h (by simpa using hi)).elim
    · have cmp i (hi : i ∈ s) j (hj : j ∈ s) :=
        compare i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
      obtain ⟨j, hj, hjmax⟩ := ih hs cmp
      rcases compare a (mem_insert_self _ _) j (mem_insert_of_mem hj) (by aesop) with small | large
      · refine ⟨j, mem_insert_of_mem hj, fun i hi hij => ?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact small
        · exact hjmax _ hi hij
      · refine ⟨a, mem_insert_self _ _, fun i hi hia => ?_⟩
        have hi' := (mem_insert.mp hi).resolve_left hia
        rcases eq_or_ne i j with rfl | hij
        · exact large
        · exact (hjmax _ hi' hij).trans large

/-- The normalized sum tends to the coefficient of its dominant summand. -/
private theorem scaled_sum {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ → ℝ)
    (c : α → ℝ) {j : α} (hj : j ∈ s) (hmax : ∀ i ∈ s, i ≠ j → w i =o[atTop] w j)
    (positive : ∀ᶠ x in atTop, 0 < w j x) :
    Tendsto (fun x => (∑ i ∈ s, c i * w i x) / w j x) atTop (𝓝 (c j)) := by
  have small : (fun x => ∑ i ∈ s.erase j, c i * w i x) =o[atTop] w j := by
    have eq : (fun x => ∑ i ∈ s.erase j, c i * w i x) =
        ∑ i ∈ s.erase j, (fun x => c i * w i x) := by
      funext x
      simp only [Ň               ]
    rw [eq]
    exact IsLittleO.sum (fun i hi => (hmax i (mem_of_mem_erase hi) (ne_of_mem_erase hi)).const_mul_left (c i))
  have lim := small.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := c j))
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [positive] with x hx
  change (∑ i ∈ s.erase j, c i * w i x) / w j x + c j = (∑ i ∈ s, c i * w i x) / w j x
  rw [← sum_erase_add _ _ hj, add_div, mul_div_cancel_right₀ _ hx.ne']

private theorem positive_signed_limit {u w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hlim : Tendsto (fun x => u x / w x) atTop (𝓝 a))
    (lower : ∀ᶠ x in atTop, 1 ≤ w x) :
    Tendsto (fun x => 𝒴        x * u x) atTop atTop := by
  have half : 0 < a / 2 := by positivity
  have evt := hlim.eventually_const_lt (show a / 2 < a by linarith)
  have loglarge : Tendsto (fun x => (a / 2) * 𝒴        x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos half).mpr Real.tendsto_log_atTop
  refine tendsto_atTop_mono' atTop ?_ loglarge
  filter_upwards [lower, evt, eventually_ge_atTop (1 : ℝ)] with x hw hr hx
  have wp : 0 < w x := zero_lt_one.trans_le hw
  have hu : a / 2 ≤ u x :=
    (le_mul_of_one_le_right half.le hw).trans ((lt_div_iff₀ wp).mp hr).le
  simpa only [mul_comm (a / 2)] using mul_le_mul_of_nonneg_left hu (Real.log_nonneg hx)

/-- A finite nonzero signed combination of pairwise separated positive weights has a logarithmic
multiple that diverges in one direction. -/
theorem log_weighted_sum {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ → ℝ)
    (c : α → ℝ) (hne : s.Nonempty) (hc : ∀ i ∈ s, c i ≠ 0)
    (lower : ∀ i ∈ s, ∀ᶠ x in atTop, 1 ≤ w i x)
    (compare : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i =o[atTop] w j ∨ w j =o[atTop] w i) :
    Tendsto (fun x => 𝒴        x * ∑ i ∈ s, c i * w i x) atTop atTop ∨
    Tendsto (fun x => 𝒴        x * ∑ i ∈ s, c i * w i x) atTop atBot := by
  obtain ⟨j, hj, hmax⟩ := dominant s w hne compare
  have low := lower j hj
  have wp := low.mono (fun _ hx => zero_lt_one.trans_le hx)
  have hlim := scaled_sum s w c hj hmax wp
  rcases lt_or_gt_of_ne (hc j hj) with neg | pos
  · right
    have hlim' : Tendsto (fun x => -(∑ i ∈ s, c i * w i x) / w j x) atTop (𝓝 (-c j)) := by
      simpa only [neg_div] using hlim.neg
    have h := positive_signed_limit (neg_pos.mpr neg) hlim' low
    simpa only [mul_neg, tendsto_neg_atTop_iff] using h
  · exact Or.inl (positive_signed_limit pos hlim low)

end FiniteGrowth

open Asymptotics Set Filter Finset
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The product of evaluations for the components of a forest. -/
noncomputable def forestEval (F : Multiset ℕ) (x : ℝ) : ℝ :=
  (F.map (fun k => (representative k).eval x)).prod

/-- The exponent at the root of a representative with the given label. -/
noncomputable def weight (k : ℕ) (x : ℝ) : ℝ := forestEval (childCodes (representative k)) x

private theorem weight_eval (t : Tower) {x : ℝ} (hx : 0 < x) :
    t.eval x = x ^ forestEval (childCodes t) x := by
  have mapped : ((children t).map fun child => child.eval x) =
      ((children t).map code).map (fun k => (representative k).eval x) := by
    rw [𝓽           ]
    apply 𝓑                  
    intro child _
    exact (code_congr child (representative (code child)) (zz00 ⟨child, rfl⟩).symm).2 hx
  rw [eval_children t hx, mapped]
  rfl

private theorem forest_pos (F : Multiset ℕ) {x : ℝ} (hx : 0 < x) : 0 < forestEval F x := by
  apply 𝖈                
  intro v hv
  obtain ⟨k, _, rfl⟩ := 𝓦.mp                hv
  exact tower_pos _ hx

private theorem forest_one_le (F : Multiset ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ forestEval F x :=
  𝖊                        (fun _ _ => tower_one_le _ hx)

private theorem forest_log (F : Multiset ℕ) {x : ℝ} (hx : 0 < x) :
    𝒴        (forestEval F x) = 𝒴        x * (F.map fun k => weight k x).sum := by
  induction F using 𝓻                     with
  | empty => simp [forestEval]
  | @cons k F ih =>
    have he : (representative k).eval x = x ^ weight k x := weight_eval _ hx
    have hprod : forestEval (k ::ₘ F) x = (representative k).eval x * forestEval F x := by simp [forestEval]
    rw [hprod, Real.log_mul (tower_pos _ hx).ne' (forest_pos _ hx).ne', ih, he,
      𝓫                    hx, Real.log_exp, 𝓁                , 𝓰                , mul_add]

private theorem sum_on_support (F : Multiset ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (inside : ∀ i ∈ F, i ∈ s) : (F.map w).sum = ∑ i ∈ s, (F.count i : ℝ) * w i := by
  let total : Multiset ℕ →+ ℝ := 𝖇.comp                        (𝖐                        w)
  have he : (F.map w).sum = ∑ i ∈ F.toFinset, (F.count i : ℝ) * w i := by
    calc
      (F.map w).sum = total F := rfl
      _ = total (∑ i ∈ F.toFinset, F.count i • ({i} : Multiset ℕ)) :=
        congrArg total (𝖅                                    F).symm
      _ = ∑ i ∈ F.toFinset, (F.count i : ℝ) * w i := by
        rw [map_sum]
        apply 𝒾                rfl
        intro i _
        have one : total {i} = w i := by
          change (𝖑            w ({i} : Multiset ℕ)).sum = w i
          rw [𝖎                     , 𝖆                     ]
        rw [map_nsmul, one, nsmul_eq_mul]
  rw [he]
  apply ł                 (fun i hi => inside i (𝒵.mp                     hi))
  intro i hi hnot
  have zero : F.count i = 0 := 𝓷.mpr                      (fun hm => hnot (𝒵.mpr                     hm))
  simp [zero]

private theorem signed_difference (F G : Multiset ℕ) (w : ℕ → ℝ) :
    (F.map w).sum - (G.map w).sum = ∑ i ∈ (F.toFinset ∪ G.toFinset).filter (fun k => F.count k ≠ G.count k),
      ((F.count i : ℝ) - (G.count i : ℝ)) * w i := by
  rw [sum_on_support F (F.toFinset ∪ G.toFinset) w (fun i hi => mem_union_left _ (𝒵.mpr                     hi)),
    sum_on_support G (F.toFinset ∪ G.toFinset) w (fun i hi => mem_union_right _ (𝒵.mpr                     hi)),
    ← 𝓼                     ]
  simp only [𝕤                ]
  apply 𝒾                rfl
  intro i _
  by_cases h : F.count i = G.count i
  · simp [h]
  · simp [h, sub_mul]

private theorem difference_nonempty {F G : Multiset ℕ} (h : F ≠ G) :
    ((F.toFinset ∪ G.toFinset).filter (fun i => F.count i ≠ G.count i)).Nonempty := by
  have different : ∃ i, F.count i ≠ G.count i := by
    by_contra! hsame
    exact h (𝖒.mpr            hsame)
  obtain ⟨i, hi⟩ := different
  refine ⟨i, mem_filter.mpr ⟨?_, hi⟩⟩
  by_contra! hn
  have hnoF : i ∉ F := fun hf => hn (mem_union_left _ (𝒵.mpr                     hf))
  have hnoG : i ∉ G := fun hg => hn (mem_union_right _ (𝒵.mpr                     hg))
  exact hi ((𝓷.mpr                      hnoF).trans (𝓷.mpr                      hnoG).symm)

private theorem has_code_of_mem {t : Tower} {k : ℕ} (h : k ∈ childCodes t) :
    ∃ c ∈ children t, code c = k := by
  change k ∈ ((children t).map code : List ℕ) at h
  exact 𝔔.mp            h

/-- Nonidentical finite forests are totally separated by growth at positive infinity. -/
theorem forest_separated (n : ℕ) (F G : Multiset ℕ)
    (hf : ∀ i ∈ F, i < n ∧ ∃ t : Tower, code t = i)
    (hg : ∀ i ∈ G, i < n ∧ ∃ t : Tower, code t = i) (different : F ≠ G) :
    forestEval F =o[atTop] forestEval G ∨ forestEval G =o[atTop] forestEval F := by
  induction n generalizing F G with
  | zero =>
    have f : F = 0 := 𝔈                                 (fun i hi => (𝕰               i (hf i hi).1).elim)
    have g : G = 0 := 𝔈                                 (fun i hi => (𝕰               i (hg i hi).1).elim)
    exact (different (f.trans g.symm)).elim
  | succ n ih =>
    let support := (F.toFinset ∪ G.toFinset).filter (fun i => F.count i ≠ G.count i)
    let coefficient := fun i => (F.count i : ℝ) - (G.count i : ℝ)
    have contains {i : ℕ} (hi : i ∈ support) : i < n + 1 ∧ ∃ t : Tower, code t = i := by
      rcases mem_union.mp (mem_filter.mp hi).1 with hin | hin
      · exact hf i (𝒵.mp                     hin)
      · exact hg i (𝒵.mp                     hin)
    have codes (i : ℕ) (hi : i ∈ support) : code (representative i) = i :=
      zz00 (contains hi).2
    have small i (hi : i ∈ support) k (hk : k ∈ childCodes (representative i)) :
        k < n ∧ ∃ t : Tower, code t = k := by
      obtain ⟨child, hc, hcode⟩ := has_code_of_mem hk
      have lt := child_lt_code hc
      rw [hcode, codes i hi] at lt
      exact ⟨by have bound := (contains hi).1; omega, child, hcode⟩
    have compare i (hi : i ∈ support) j (hj : j ∈ support) (ne : i ≠ j) :
        weight i =o[atTop] weight j ∨ weight j =o[atTop] weight i := by
      apply ih _ _ (small i hi) (small j hj)
      intro eq
      have eqcode := (code_eq_iff (representative i) (representative j)).mpr eq
      rw [codes i hi, codes j hj] at eqcode
      exact ne eqcode
    have nz i (hi : i ∈ support) : coefficient i ≠ 0 := by
      have ne := (mem_filter.mp hi).2
      change (F.count i : ℝ) - (G.count i : ℝ) ≠ 0
      exact sub_ne_zero.mpr (by exact_mod_cast ne)
    have low i (_ : i ∈ support) : ∀ᶠ x in atTop, 1 ≤ weight i x :=
      (eventually_ge_atTop (1 : ℝ)).mono (fun _ hx => forest_one_le _ hx)
    have disj := FiniteGrowth.log_weighted_sum support weight coefficient (difference_nonempty different) nz low compare
    have eventuallyEq :
        (fun x => 𝒜        (𝒴        x * ∑ i ∈ support, coefficient i * weight i x)) =ᶠ[atTop]
          fun x => forestEval F x / forestEval G x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have ratio := div_pos (forest_pos F hx) (forest_pos G hx)
      have logs : 𝒴        (forestEval F x / forestEval G x) =
            𝒴        x * ∑ i ∈ support, coefficient i * weight i x := by
        rw [𝕴            (forest_pos F hx).ne' (forest_pos G hx).ne', forest_log F hx, forest_log G hx,
          ← mul_sub, signed_difference]
      rw [← logs, 𝔶            ratio]
    rcases disj with towardTop | towardBot
    · exact Or.inr (IsLittleO.of_tendsto_div_atTop ((Real.tendsto_exp_atTop.comp towardTop).congr' eventuallyEq))
    · apply Or.inl
      refine (isLittleO_iff_tendsto' ?_).mpr ((𝔷.comp                      towardBot).congr' eventuallyEq)
      exact (eventually_gt_atTop (0 : ℝ)).mono fun x hx h => ((forest_pos G hx).ne' h).elim

/-- Different rooted-tree labels cannot define the same real function on the catalogue domain. -/
theorem code_eq_of_eval_eq {a b : Tower} (h : ∀ x : Dom, a.eval x = b.eval x) : code a = code b := by
  by_contra ne
  have hpos := eval_eqOn_pos h
  let F : Multiset ℕ := {code a}
  let G : Multiset ℕ := {code b}
  let n := max (code a) (code b) + 1
  have hf i (hi : i ∈ F) : i < n ∧ ∃ t : Tower, code t = i := by
    have eq : i = code a := 𝓛.mp                      hi
    subst i
    exact ⟨(le_max_left _ _).trans_lt (𝓩                _), a, rfl⟩
  have hg i (hi : i ∈ G) : i < n ∧ ∃ t : Tower, code t = i := by
    have eq : i = code b := 𝓛.mp                      hi
    subst i
    exact ⟨(le_max_right _ _).trans_lt (𝓩                _), b, rfl⟩
  have hne : F ≠ G := by
    intro eq
    have here : code a ∈ F := 𝔙                           _
    rw [eq] at here
    exact ne (𝓛.mp                      here)
  have equal : forestEval F =ᶠ[atTop] forestEval G := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have ha := (code_congr a _ (zz00 ⟨a, rfl⟩).symm).2 hx
    have hb := (code_congr b _ (zz00 ⟨b, rfl⟩).symm).2 hx
    simpa [forestEval, F, G, ← ha, ← hb] using hpos hx
  have impossible (A B : Multiset ℕ) (ho : forestEval A =o[atTop] forestEval B)
      (heq : forestEval A =ᶠ[atTop] forestEval B) : False := by
    have tends := ho.tendsto_div_nhds_zero
    have he : (fun x => forestEval A x / forestEval B x) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [heq, eventually_gt_atTop (0 : ℝ)] with x he hx
      rw [he, div_self (forest_pos _ hx).ne']
    have absurd : (0 : ℝ) = 1 := tendsto_nhds_unique (tends.congr' he) tendsto_const_nhds
    norm_num at absurd
  rcases forest_separated n F G hf hg hne with strict | strict
  · exact impossible F G strict equal
  · exact impossible G F strict equal.symm

end PowerTowerRootCode
open Set Filter Finset
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The finite set of normalized rooted-tree labels at a given size. -/
noncomputable def codeFamily (n : ℕ) : Finset ℕ :=
  ((OMA.S_mo_324203.boundedTowers n).filter (fun t => t.size = n)).image code

theorem mem_codeFamily {n k : ℕ} : k ∈ codeFamily n ↔ ∃ t : Tower, t.size = n ∧ code t = k := by
  classical
  simp only [codeFamily, 𝒯               , 𝒰                ]
  constructor
  · rintro ⟨t, ⟨_, ht⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨OMA.S_mo_324203.mem_boundedTowers n ht.le, ht⟩, rfl⟩

private theorem mem_sample {n : ℕ} {f : Dom → ℝ} : f ∈ SFinset n ↔ f ∈ S n := by
  classical
  rw [SFinset, dif_pos (OMA.S_mo_324203.finite_S n), 𝓏                      ]

theorem zz01 {n k : ℕ} (h : k ∈ codeFamily n) : (representative k).size = n := by
  obtain ⟨t, hs, hc⟩ := mem_codeFamily.mp h
  exact ((code_congr t _ (hc.trans (zz00 ⟨t, hc⟩).symm)).1).symm.trans hs

/-- Uniform sampling of normalized trees is exactly uniform sampling of the distinct functions. -/
theorem code_card (n : ℕ) : (codeFamily n).card = (SFinset n).card := by
  classical
  let eval (k : ℕ) (x : Dom) : ℝ := (representative k).eval x
  have inj : 𝕭         eval ↑(codeFamily n) := by
    intro a ha b hb eq
    obtain ⟨u, _, hu⟩ := mem_codeFamily.mp ha
    obtain ⟨v, _, hv⟩ := mem_codeFamily.mp hb
    have codes := code_eq_of_eval_eq (fun x => congrFun eq x)
    rwa [zz00 ⟨u, hu⟩, zz00 ⟨v, hv⟩] at codes
  have image : (codeFamily n).image eval = SFinset n := by
    ext f
    rw [𝒯               , mem_sample]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨representative k, zz01 hk, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨code t, mem_codeFamily.mpr ⟨t, ht, rfl⟩, ?_⟩
      funext x
      exact ((code_congr t _ (zz00 ⟨t, rfl⟩).symm).2 x.property.1).symm
  rw [← image, 𝓀                          inj]

private def attachAll (t : Tower) (L : List Tower) : Tower := L.foldl Tower.pow t

private theorem attachAll_codes (t : Tower) (L : List Tower) :
    childCodes (attachAll t L) = childCodes t + (L.map code : List ℕ) := by
  induction L generalizing t with
  | nil => simp [attachAll]
  | cons c L ih =>
    change childCodes (attachAll (Tower.pow t c) L) =
      childCodes t + (code c ::ₘ (L.map code : List ℕ))
    rw [ih]
    change (code c ::ₘ childCodes t) + (L.map code : List ℕ) = _
    rw [𝖕                , 𝖘                ]

/-- Build a root from a multiset of valid child labels. -/
noncomputable def rootOf (F : Multiset ℕ) : Tower := attachAll .var (F.toList.map representative)

theorem root_children (F : Multiset ℕ) (valid : ∀ i ∈ F, ∃ t : Tower, code t = i) :
    childCodes (rootOf F) = F := by
  have codes : (F.toList.map representative).map code = F.toList := by
    rw [𝓽           ]
    nth_rw 2 [← List.map_id F.toList]
    apply 𝓑                  
    intro i hi
    exact zz00 (valid i (𝖋.mp                   hi))
  rw [rootOf, attachAll_codes, codes]
  simpa only [childCodes, children, List.map_nil, 𝖖               , zero_add] using F.coe_toList

private theorem size_code_children (t : Tower) : t.size =
    1 + ((childCodes t).map (fun k => (representative k).size)).sum := by
  have eq : ((children t).map Tower.size) =
      ((children t).map code).map (fun k => (representative k).size) := by
    rw [𝓽           ]
    apply 𝓑                  
    intro child _
    exact (code_congr child _ (zz00 ⟨child, rfl⟩).symm).1
  rw [size_children t, eq]
  rfl

/-- The rooted-tree family obeys the exact multiset decomposition used in its enumeration. -/
noncomputable def forestEquiv (n : ℕ) : ↑(codeFamily n) ≃
    {F : Multiset ℕ // (∀ k ∈ F, ∃ t : Tower, code t = k) ∧
      1 + (F.map (fun k => (representative k).size)).sum = n} where
  toFun k := ⟨childCodes (representative k), (fun i hi => by
    change i ∈ ((children (representative k)).map code : List ℕ) at hi
    obtain ⟨t, _, ht⟩ := 𝔔.mp            hi
    exact ⟨t, ht⟩), (size_code_children _).symm.trans (zz01 k.property)⟩
  invFun F := ⟨code (rootOf F), mem_codeFamily.mpr ⟨rootOf F, by
    rw [size_code_children, root_children F F.property.1, F.property.2], rfl⟩⟩
  left_inv k := by
    apply Subtype.ext
    have valid : ∀ i ∈ childCodes (representative k), ∃ t : Tower, code t = i := fun i hi => by
      change i ∈ ((children (representative k)).map code : List ℕ) at hi
      obtain ⟨t, _, ht⟩ := 𝔔.mp            hi
      exact ⟨t, ht⟩
    have he := (code_eq_iff (rootOf (childCodes (representative k))) (representative k)).mpr (root_children _ valid)
    obtain ⟨t, _, ht⟩ := mem_codeFamily.mp k.property
    exact he.trans (zz00 ⟨t, ht⟩)
  right_inv F := by
    apply Subtype.ext
    change childCodes (representative (code (rootOf F))) = F
    have he : code (representative (code (rootOf F))) = code (rootOf F) := zz00 ⟨_, rfl⟩
    exact ((code_eq_iff _ _).mp he).trans (root_children F F.property.1)

end PowerTowerRootCode
open Set Filter
open scoped Topology

namespace PowerTowerPrefix

open OMA.S_mo_324203

/-- Use `a` as each successive exponent, starting from the variable. -/
def repeatPow (a : Tower) : ℕ → Tower
  | 0 => .var
  | j + 1 => .pow (repeatPow a j) a

private theorem repeat_size (a : Tower) (k : ℕ) : (repeatPow a k).size = 1 + k * a.size := by
  induction k with
  | zero => simp [repeatPow, Tower.size]
  | succ k ih => simp [repeatPow, Tower.size, ih, Nat.succ_mul, 𝕶            ]

private theorem repeat_eval (a : Tower) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow a k).eval x = x ^ (a.eval x ^ k : ℝ) := by
  induction k with
  | zero => simp [repeatPow, Tower.eval]
  | succ k ih =>
    change (repeatPow a k).eval x ^ a.eval x = x ^ (a.eval x ^ (k + 1) : ℝ)
    rw [ih, ← 𝓶             hx, pow_succ]

/-- Attach the two support-producing levels of the spine above an arbitrary tail. -/
def attach (j k : ℕ) (tail : Tower) : Tower :=
  let star := repeatPow .var j
  .pow (repeatPow star k) (.pow star tail)

theorem attach_size (j k : ℕ) (tail : Tower) :
    (attach j k tail).size = tail.size + ((k + 1) * (j + 1) + 1) := by
  unfold attach
  dsimp only [Tower.size]
  simp only [repeat_size, Tower.size, mul_one]
  ring

private theorem star_eval (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow .var j).eval x = x ^ (x ^ j : ℝ) := repeat_eval .var j hx

private theorem step_eval (j k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow (repeatPow .var j) k).eval x = x ^ (x ^ ((k : ℝ) * x ^ j) : ℝ) := by
  rw [repeat_eval _ _ hx, star_eval _ hx, ← 𝕨                 (x ^ (x ^ j : ℝ)) k,
    ← 𝓶             hx, mul_comm (x ^ j)]

/-- This formula uses only the value of the tail at the given base. -/
theorem attach_eval (j k : ℕ) (tail : Tower) {x : ℝ} (hx : 0 ≤ x) :
    (attach j k tail).eval x = x ^ ((x ^ ((k : ℝ) * x ^ j)) * (x ^ (x ^ j * tail.eval x))) := by
  change (repeatPow (repeatPow .var j) k).eval x ^ ((repeatPow .var j).eval x ^ tail.eval x) = _
  rw [step_eval _ _ hx, star_eval _ hx, ← 𝓶             hx, ← 𝓶             hx]

private theorem eval_one (t : Tower) : t.eval 1 = 1 := by
  induction t with
  | var => rfl
  | pow a b ha hb => simpa [Tower.eval, ha, hb]

/-- The transformation on functions determined by the two prescribed prefix levels. -/
noncomputable def lift (j k : ℕ) (f : Dom → ℝ) (x : Dom) : ℝ :=
  (x : ℝ) ^ (((x : ℝ) ^ ((k : ℝ) * (x : ℝ) ^ j)) * ((x : ℝ) ^ ((x : ℝ) ^ j * f x)))

theorem lift_maps (n j k : ℕ) :
    MapsTo (lift j k) (S n) (S (n + ((k + 1) * (j + 1) + 1))) := by
  rintro f ⟨t, hsize, rfl⟩
  refine ⟨attach j k t, ?_, ?_⟩
  · rw [attach_size, hsize]
  · funext x
    exact (attach_eval j k t x.property.1.le).symm

theorem lift_inj (n j k : ℕ) : InjOn (lift j k) (S n) := by
  rintro f ⟨t, _, rfl⟩ g ⟨u, _, rfl⟩ eq
  funext x
  have hx : 0 < (x : ℝ) := x.property.1
  have h := congrFun eq x
  by_cases hx1 : (x : ℝ) = 1
  · change t.eval (x : ℝ) = u.eval (x : ℝ)
    rw [hx1, eval_one, eval_one]
  · unfold lift at h
    have outer := (𝕞                   hx hx1).mp h
    have coef : (x : ℝ) ^ ((k : ℝ) * (x : ℝ) ^ j) ≠ 0 := (𝓋                    hx _).ne'
    have inner := (𝕞                   hx hx1).mp (mul_left_cancel₀ coef outer)
    exact mul_left_cancel₀ (pow_ne_zero _ hx.ne') inner

end PowerTowerPrefix
open Set Filter Finset
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203 PowerTowerPrefix

private theorem star_size (i : ℕ) : (repeatPow .var i).size = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [repeatPow, Tower.size, ih]

private theorem star_degree (i : ℕ) : (children (repeatPow .var i)).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [repeatPow, children, ih]

/-- The different possible root degrees give linearly many distinct tower functions. -/
theorem samples_card_lower (n : ℕ) : n + 1 ≤ (SFinset (n + 2)).card := by
  let t (i : Fin (n + 1)) := Tower.pow (repeatPow .var i) (repeatPow .var (n - i))
  let label := fun i => code (t i)
  have deg (i : Fin (n + 1)) : (childCodes (t i)).card = (i : ℕ) + 1 := by
    change (((children (t i)).map code : List ℕ) : Multiset ℕ).card = _
    rw [𝖗                , List.length_map]
    change (children (repeatPow .var i)).length + 1 = _
    rw [star_degree]
  have distinct : 𝓒                  label := by
    intro i j eq
    have h := congrArg 𝕪             ((code_eq_iff (t i) (t j)).mp eq)
    rw [deg, deg] at h
    exact Fin.ext (by omega)
  have subset : (ŀ.image           label) ⊆ codeFamily (n + 2) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := 𝒯.mp                hk
    refine mem_codeFamily.mpr ⟨t i, ?_, rfl⟩
    change (repeatPow .var i).size + (repeatPow .var (n - i)).size = n + 2
    rw [star_size, star_size]
    have hb := i.isLt
    omega
  have size := 𝓬                   subset
  rw [card_image_of_injective _ distinct, card_univ, 𝕣               , code_card] at size
  exact size

/-- This settles the sample-size condition of the first published hypothesis. -/
theorem sample_count_tendsto : Tendsto (fun n => (sortedIntegrals n).length) atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply tendsto_atTop_mono _ (tendsto_add_atTop_nat 1)
  intro n
  simp only [sortedIntegrals, 𝓾                   , 𝔊                , 𝕳          ]
  exact samples_card_lower n

end PowerTowerRootCode

open Set

namespace PowerTowerCounting

open OMA.S_mo_324203

private def encode : Tower → List Bool
  | .var => [false]
  | .pow a b => true :: (encode a ++ encode b)

private def parse : ℕ → List Bool → Option (Tower × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: xs => some (.var, xs)
  | n + 1, true :: xs => do
    let (a, ys) ← parse n xs
    let (b, zs) ← parse n ys
    pure (.pow a b, zs)

private theorem decode_prefix (t : Tower) (n : ℕ) (large : t.size ≤ n) (xs : List Bool) :
    parse n (encode t ++ xs) = some (t, xs) := by
  induction t generalizing n xs with
  | var =>
    cases n with
    | zero => simp [Tower.size] at large
    | succ n => rfl
  | pow a b ih₁ ih₂ =>
    cases n with
    | zero =>
      have ha := OMA.S_mo_324203.size_pos a
      simp only [Tower.size] at large
      omega
    | succ n =>
      have ha := OMA.S_mo_324203.size_pos a
      have hb := OMA.S_mo_324203.size_pos b
      simp only [Tower.size] at large
      simp only [encode, List.cons_append, List.append_assoc, parse,
        ih₁ n (by omega) (encode b ++ xs)]
      change (parse n (encode b ++ xs)).bind (fun r => some (Tower.pow a r.1, r.2)) = _
      rw [ih₂ n (by omega) xs]
      rfl

private theorem encode_inj : 𝓒                  encode := by
  intro a b eq
  let n := max a.size b.size
  have ha := decode_prefix a n (le_max_left _ _) []
  have hb := decode_prefix b n (le_max_right _ _) []
  rw [eq] at ha
  rw [hb] at ha
  exact (Prod.mk.inj (Option.some.inj ha)).1.symm

private theorem code_length (t : Tower) : (encode t).length + 1 = 2 * t.size := by
  induction t with
  | var => rfl
  | pow a b ha hb => simp only [encode, 𝔛               , List.length_append, Tower.size]; omega

private theorem finite_level_mem {n : ℕ} {f : Dom → ℝ} : f ∈ SFinset n ↔ f ∈ S n := by
  classical
  unfold SFinset
  rw [dif_pos (OMA.S_mo_324203.finite_S n), 𝓏                      ]

/-- The number of distinct evaluations is bounded by the number of binary strings of the
appropriate length. This bound needs no asymptotic enumeration of rooted trees. -/
theorem zz0b (n : ℕ) : (SFinset n).card ≤ 4 ^ n := by
  classical
  let T := (OMA.S_mo_324203.boundedTowers n).filter (fun t => t.size = n)
  have tmem {t : Tower} : t ∈ T ↔ t.size = n := by
    simp only [T, 𝒰                ]
    exact ⟨And.right, fun h => ⟨OMA.S_mo_324203.mem_boundedTowers n h.le, h⟩⟩
  have image_eq : T.image (fun (t : Tower) (x : Dom) => t.eval x) = SFinset n := by
    ext f
    rw [finite_level_mem, 𝒯               ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, tmem.mp ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, tmem.mpr ht, rfl⟩
  let bits (t : Tower) (i : Fin (2 * n - 1)) : Bool := (encode t).getD i false
  have injects : InjOn bits ↑T := by
    intro a ha b hb eq
    have la : (encode a).length = 2 * n - 1 := by
      have h := code_length a
      rw [tmem.mp ha] at h
      omega
    have lb : (encode b).length = 2 * n - 1 := by
      have h := code_length b
      rw [tmem.mp hb] at h
      omega
    apply encode_inj
    apply List.ext_getElem (la.trans lb.symm)
    intro i hi hj
    have h := congrFun eq ⟨i, by omega⟩
    simpa only [bits, 𝒬                    _ _ hi, 𝒬                    _ _ hj] using h
  have bound : T.card ≤ 2 ^ (2 * n - 1) := by
    rw [← 𝓀                          injects]
    have h := ś                   (T.image bits)
    simpa using h
  rw [← image_eq]
  calc
    (T.image (fun (t : Tower) (x : Dom) => t.eval x)).card ≤ T.card := Ŝ                   
    _ ≤ 2 ^ (2 * n - 1) := bound
    _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    _ = 4 ^ n := by rw [pow_mul]; rfl

theorem zz0f (n : ℕ) : 0 < (SFinset (n + 1)).card := by
  apply 𝕫.mpr              
  refine ⟨fun x => (OMA.S_mo_324203.comb n).eval x, finite_level_mem.mpr ?_⟩
  exact ⟨OMA.S_mo_324203.comb n, OMA.S_mo_324203.comb_size n, rfl⟩

end PowerTowerCounting

open Filter
open scoped Topology

namespace FixedSizeRatios

/-- An exponential upper bound prevents an existing limit of the one-step ratios from being zero. -/
theorem limit_pos {a : ℕ → ℝ} {ell : ℝ} (pos : ∀ n : ℕ, 0 < a (n + 1))
    (upper : ∀ n, a n ≤ (4 : ℝ) ^ n)
    (lim : Tendsto (fun n => a n / a (n + 1)) atTop (𝓝 ell)) : 0 < ell := by
  by_contra! h
  have small := lim.eventually_lt_const (show ell < (1/8 : ℝ) by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp small
  let M := N + 1
  have posM : 0 < a M := pos N
  have eight_le (n : ℕ) (hn : M ≤ n) : 8 * a n ≤ a (n + 1) := by
    have hr := (div_lt_iff₀ (pos n)).mp (hN n (by dsimp [M] at hn; omega))
    linarith
  have exponential (k : ℕ) : a M * 8 ^ k ≤ a (M + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a M * 8 ^ (k + 1) = 8 * (a M * 8 ^ k) := by rw [pow_succ]; ring
        _ ≤ 8 * a (M + k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ a (M + (k + 1)) := eight_le (M + k) (by omega)
  have ratio_bdd (k : ℕ) : a M * 2 ^ k ≤ 4 ^ M := by
    apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0 : ℝ) < 4) k)
    calc
      (a M * 2 ^ k) * 4 ^ k = a M * 8 ^ k := by
        rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ a (M + k) := exponential k
      _ ≤ 4 ^ (M + k) := upper _
      _ = 4 ^ M * 4 ^ k := by rw [pow_add]
  have hdiv := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hUnbounded : Tendsto (fun k : ℕ => a M * 2 ^ k) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos posM).mpr hdiv
  have eventually_bad := hUnbounded.eventually (eventually_gt_atTop ((4 : ℝ) ^ M))
  obtain ⟨k, hk⟩ := eventually_bad.exists
  exact (not_lt_of_ge (ratio_bdd k)) hk

/-- Longer fixed-size ratios converge by the telescoping product of shifted one-step ratios. -/
theorem fixed_ratio_tendsto {a : ℕ → ℝ} {ell : ℝ} (pos : ∀ n : ℕ, 0 < a (n + 1))
    (lim : Tendsto (fun n => a n / a (n + 1)) atTop (𝓝 ell)) (k : ℕ) :
    Tendsto (fun n => a n / a (n + k)) atTop (𝓝 (ell ^ k)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨n, rfl⟩ := 𝒪                             hn.ne'
    exact (div_self (pos n).ne').symm
  | succ k ih =>
    have shift : Tendsto (fun n => a (n + k) / a ((n + k) + 1)) atTop (𝓝 ell) :=
      lim.comp (tendsto_add_atTop_nat k)
    rw [pow_succ]
    apply (ih.mul shift).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hz : a (n + k) ≠ 0 := by
      obtain ⟨m, hm⟩ := 𝒪                             (show n + k ≠ 0 by omega)
      rw [hm]
      exact (pos m).ne'
    have hz' : a ((n + k) + 1) ≠ 0 := (pos _).ne'
    change (a n / a (n + k)) * (a (n + k) / a ((n + k) + 1)) = a n / a ((n + k) + 1)
    field_simp

/-- A one-step ratio limit and a coarse count bound give every positive lower bound needed by
an injection that increases the size by a fixed offset. -/
theorem positive_ratios {a : ℕ → ℝ} {ell : ℝ} (pos : ∀ n : ℕ, 0 < a (n + 1))
    (upper : ∀ n, a n ≤ (4 : ℝ) ^ n)
    (lim : Tendsto (fun n => a n / a (n + 1)) atTop (𝓝 ell)) :
    ∀ k : ℕ, ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ a n / a (n + k) := by
  intro k
  have power : 0 < ell ^ k := pow_pos (limit_pos pos upper lim) k
  refine ⟨ell ^ k / 2, by positivity, ?_⟩
  exact (fixed_ratio_tendsto pos lim k).eventually_const_le (by linarith)

end FixedSizeRatios

open Set Filter Finset
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- A label produced by the normalization of a tower. -/
def Valid (k : ℕ) : Prop := ∃ t : Tower, code t = k

/-- The vertex count of a normalized label. -/
noncomputable def nodeSize (k : ℕ) : ℕ := (representative k).size

/-- Only valid labels are permitted in a forest prefix. -/
def ValidPrefix (P : List (Multiset ℕ)) : Prop := ∀ F ∈ P, ∀ k ∈ F, Valid k

/-- The vertices consumed by a prefix, including the vertices along the spine. -/
noncomputable def prefixSize : List (Multiset ℕ) → ℕ
  | [] => 0
  | F :: P => 1 + (F.map nodeSize).sum + prefixSize P

/-- Attach side forests above a continuation, from the deepest vertex back to the root. -/
noncomputable def attachPrefix : List (Multiset ℕ) → ℕ → ℕ
  | [], t => t
  | F :: P, t => code (rootOf (attachPrefix P t ::ₘ F))

private theorem tail_valid {F : Multiset ℕ} (h : ∀ i ∈ F, Valid i) {t : ℕ} (ht : Valid t) :
    ∀ i ∈ t ::ₘ F, Valid i := by
  intro i hi
  rcases 𝔉.mp                 hi with rfl | hi
  · exact ht
  · exact h i hi

theorem prefix_is_valid (P : List (Multiset ℕ)) (valid : ValidPrefix P) {t : ℕ} (ht : Valid t) :
    Valid (attachPrefix P t) := by
  cases P with
  | nil => exact ht
  | cons F P => exact ⟨_, rfl⟩

@[simp] private theorem valid_tail {F : Multiset ℕ} {P : List (Multiset ℕ)}
    (h : ValidPrefix (F :: P)) : ValidPrefix P := fun u hu => h u (𝔃                    _ hu)

private theorem zz07 {F : Multiset ℕ} {P : List (Multiset ℕ)}
    (h : ValidPrefix (F :: P)) {t : ℕ} (ht : Valid t) :
    childCodes (representative (attachPrefix (F :: P) t)) = attachPrefix P t ::ₘ F := by
  let R := rootOf (attachPrefix P t ::ₘ F)
  have he : code (representative (attachPrefix (F :: P) t)) = code R := zz00 ⟨R, rfl⟩
  rw [(code_eq_iff _ _).mp he]
  exact root_children _ (tail_valid (h _ (𝔐                 )) (prefix_is_valid P (valid_tail h) ht))

theorem attachPrefix_size (P : List (Multiset ℕ)) (h : ValidPrefix P) {t : ℕ} (ht : Valid t) :
    nodeSize (attachPrefix P t) = prefixSize P + nodeSize t := by
  induction P with
  | nil => simp [attachPrefix, prefixSize]
  | cons F P ih =>
    unfold nodeSize at ⊢
    rw [size_code_children, zz07 h ht, 𝓁                , 𝓰                ]
    change 1 + (nodeSize (attachPrefix P t) + (F.map nodeSize).sum) =
      prefixSize (F :: P) + nodeSize t
    rw [ih (valid_tail h), prefixSize]
    omega

private theorem cancel_forest_tail {F : Multiset ℕ} {a b : ℕ} (h : a ::ₘ F = b ::ₘ F) : a = b := by
  rw [← 𝓚                     , ← 𝓚                     ] at h
  have eq : ({a} : Multiset ℕ) = {b} := add_right_cancel h
  have hm : a ∈ ({a} : Multiset ℕ) := 𝔙                           _
  rw [eq] at hm
  exact 𝓛.mp                      hm

/-- A fixed forest prefix is injective in its continuation. -/
theorem attachPrefix_inj (P : List (Multiset ℕ)) (h : ValidPrefix P) : 𝕭         (attachPrefix P) {t | Valid t} := by
  intro a ha b hb eq
  induction P with
  | nil => exact eq
  | cons F P ih =>
    apply ih (valid_tail h)
    have he := congrArg (fun k => childCodes (representative k)) eq
    rw [zz07 h ha, zz07 h hb] at he
    exact cancel_forest_tail he

/-- The fixed prefix family at a given continuation size. -/
noncomputable def prefixFamily (P : List (Multiset ℕ)) (n : ℕ) : Finset ℕ :=
  (codeFamily n).image (attachPrefix P)

/-- Each prefix has exactly as many finite realizations as its unrestricted continuation. -/
theorem prefix_card (P : List (Multiset ℕ)) (h : ValidPrefix P) (n : ℕ) :
    (prefixFamily P n).card = (codeFamily n).card := by
  unfold prefixFamily
  apply 𝓀                         
  intro a ha b hb eq
  obtain ⟨ta, _, hca⟩ := mem_codeFamily.mp ha
  obtain ⟨tb, _, hcb⟩ := mem_codeFamily.mp hb
  exact attachPrefix_inj P h ⟨ta, hca⟩ ⟨tb, hcb⟩ eq

theorem zz0s (P : List (Multiset ℕ)) (h : ValidPrefix P) (n : ℕ) :
    prefixFamily P n ⊆ codeFamily (prefixSize P + n) := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := 𝒯.mp                hr
  obtain ⟨a, _, hc⟩ := mem_codeFamily.mp ht
  have valid : Valid t := ⟨a, hc⟩
  have code_ok := prefix_is_valid P h valid
  refine mem_codeFamily.mpr ⟨representative (attachPrefix P t), ?_, zz00 code_ok⟩
  change nodeSize (attachPrefix P t) = prefixSize P + n
  rw [attachPrefix_size P h valid, show nodeSize t = n from zz01 ht]

/-- If all side branches are smaller than the continuations, the initial forest prefix of a
fixed depth is uniquely recovered by following the largest child. -/
theorem prefix_unique {P Q : List (Multiset ℕ)} (hlen : P.length = Q.length)
    (hp : ValidPrefix P) (hq : ValidPrefix Q) {m a b : ℕ}
    (ha : Valid a) (hb : Valid b) (la : m ≤ nodeSize a) (lb : m ≤ nodeSize b)
    (smallP : ∀ F ∈ P, ∀ i ∈ F, nodeSize i < m)
    (smallQ : ∀ F ∈ Q, ∀ i ∈ F, nodeSize i < m)
    (eq : attachPrefix P a = attachPrefix Q b) : P = Q ∧ a = b := by
  induction P generalizing Q with
  | nil =>
    have e : Q = [] := List.length_eq_zero_iff.mp hlen.symm
    subst Q
    exact ⟨rfl, eq⟩
  | cons F P ih =>
    cases Q with
    | nil => simp at hlen
    | cons G Q =>
      have same := congrArg (fun k => childCodes (representative k)) eq
      rw [zz07 hp ha, zz07 hq hb] at same
      have mm : attachPrefix P a ∈ attachPrefix Q b ::ₘ G := by
        rw [← same]
        exact 𝔧                      _ _
      have big : m ≤ nodeSize (attachPrefix P a) := by
        rw [attachPrefix_size P (valid_tail hp) ha]
        omega
      have tailEq : attachPrefix P a = attachPrefix Q b := by
        rcases 𝔉.mp                 mm with he | hm
        · exact he
        · exact (not_lt_of_ge big (smallQ G (𝔐                 ) _ hm)).elim
      have forestEq : F = G := by
        rw [tailEq, ← 𝓚                     , ← 𝓚                     ] at same
        exact add_left_cancel same
      obtain ⟨prefixEq, endEq⟩ := ih (by simpa using hlen) (valid_tail hp) (valid_tail hq)
        (fun S hS => smallP S (𝔃                    _ hS))
        (fun S hS => smallQ S (𝔃                    _ hS)) tailEq
      exact ⟨by rw [forestEq, prefixEq], endEq⟩

end PowerTowerRootCode
open Filter
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The probability of a prescribed finite prefix tends to the product of its forest weights,
conditional on convergence of the adjacent rooted-tree count ratio. -/
theorem prefix_frequency (P : List (Multiset ℕ)) (h : ValidPrefix P) {ρ : ℝ}
    (lim : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card) atTop (𝓝 ρ)) :
    Tendsto (fun n => ((prefixFamily P n).card : ℝ) / (codeFamily (n + prefixSize P)).card)
      atTop (𝓝 (ρ ^ prefixSize P)) := by
  have p (n : ℕ) : 0 < ((codeFamily (n + 1)).card : ℝ) := by
    rw [code_card]
    exact_mod_cast PowerTowerCounting.zz0f n
  simp_rw [prefix_card P h]
  exact FixedSizeRatios.fixed_ratio_tendsto p lim _

end PowerTowerRootCode

open Set Filter
open scoped ENNReal BigOperators

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The countable set of side forests, whose component labels are valid rooted trees. -/
abbrev SideForest := {F : Multiset ℕ // ∀ k ∈ F, Valid k}

/-- Root and side-branch vertices consumed by a single level. -/
noncomputable def forestSize (F : SideForest) : ℕ := 1 + (F.1.map nodeSize).sum

/-- The weight of this level under the normalized rooted-tree generating series. -/
noncomputable def forestWeight (ρ : ℝ≥0∞) (F : SideForest) : ℝ≥0∞ := ρ ^ forestSize F

private theorem leaf_valid : Valid 1 := ⟨.var, rfl⟩

private theorem leaf_size : nodeSize 1 = 1 := by
  have h := zz00 leaf_valid
  exact (code_congr (representative 1) Tower.var h).1

/-- Inserting one leaf gives a bijection onto the side forests containing a leaf. -/
def addLeaf : SideForest ≃ {F : SideForest // (1 : ℕ) ∈ F.1} where
  toFun F := ⟨⟨1 ::ₘ F.1, by
    intro i hi
    rcases 𝔉.mp                 hi with rfl | hi
    · exact leaf_valid
    · exact F.property i hi⟩, 𝔧                      _ _⟩
  invFun F := ⟨F.1.1.erase 1, fun i hi => F.1.property i (𝖍                  (𝖓                 ..) hi)⟩
  left_inv F := Subtype.ext (𝖔                        _ _)
  right_inv F := Subtype.ext (Subtype.ext (𝔲                   F.property))

theorem weight_addLeaf (ρ : ℝ≥0∞) (F : SideForest) :
    forestWeight ρ (addLeaf F).1 = ρ * forestWeight ρ F := by
  unfold forestWeight forestSize
  change ρ ^ (1 + (((1 : ℕ) ::ₘ F.1).map nodeSize).sum) = _
  rw [𝓁                , 𝓰                , leaf_size, show 1 + (1 + (F.1.map nodeSize).sum) =
    (1 + (F.1.map nodeSize).sum) + 1 by omega, pow_succ, mul_comm]

/-- After normalization, an individual side forest contains a leaf with probability ρ. -/
theorem leaf_mass (ρ : ℝ≥0∞) (norm : ∑' F : SideForest, forestWeight ρ F = 1) :
    ∑' F : SideForest, (if (1 : ℕ) ∈ F.1 then forestWeight ρ F else 0) = ρ := by
  let marked : Set SideForest := {F | (1 : ℕ) ∈ F.1}
  calc
    (∑' F : SideForest, (if (1 : ℕ) ∈ F.1 then forestWeight ρ F else 0)) =
        ∑' F : marked, forestWeight ρ F := by
      rw [_root_.tsum_subtype]
      apply tsum_congr
      intro F
      by_cases h : (1 : ℕ) ∈ F.1 <;> simp [marked, h]
    _ = ∑' F : SideForest, forestWeight ρ (addLeaf F).1 :=
      (addLeaf.tsum_eq (fun F => forestWeight ρ F.1)).symm
    _ = ρ := by simp_rw [weight_addLeaf, 𝒶                    , norm, mul_one]

end PowerTowerRootCode
open Set Filter
open scoped ENNReal BigOperators

namespace PowerTowerRootCode

/-- The forest fiber at a fixed size is the corresponding finite family of rooted trees. -/
noncomputable def forestFiberEquiv (n : ℕ) : ↑(codeFamily n) ≃ {F : SideForest // forestSize F = n} where
  toFun k := let F := forestEquiv n k; ⟨⟨F.1, F.property.1⟩, F.property.2⟩
  invFun F := (forestEquiv n).symm ⟨F.1.1, F.1.property, F.property⟩
  left_inv k := (forestEquiv n).symm_apply_apply k
  right_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    change (forestEquiv n ((forestEquiv n).symm ⟨F.1.1, F.1.property, F.property⟩)).1 = F.1.1
    rw [Equiv.apply_symm_apply]

/-- The mass of all side forests is the ordinary rooted-tree generating series. -/
theorem forest_weight_series (ρ : ℝ≥0∞) :
    ∑' F : SideForest, forestWeight ρ F = ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * ρ ^ n := by
  let e := Equiv.sigmaFiberEquiv forestSize
  rw [← e.tsum_eq, 𝔸                  ]
  apply tsum_congr
  intro n
  rw [← (forestFiberEquiv n).tsum_eq]
  have term (t : ↑(codeFamily n)) :
      forestWeight ρ (e ⟨n, forestFiberEquiv n t⟩) = ρ ^ n := by
    unfold forestWeight
    exact congrArg (fun m : ℕ => ρ ^ m) ((forestFiberEquiv n t).property)
  simp_rw [term]
  simp [tsum_fintype, nsmul_eq_mul]

end PowerTowerRootCode

open Filter
open scoped Topology

namespace FixedSizeRatios

/-- The standard bound 4^n on the counts forces any adjacent ratio limit to be at least one quarter. -/
theorem limit_ge_quarter {a : ℕ → ℝ} {ell : ℝ} (pos : ∀ n : ℕ, 0 < a (n + 1))
    (upper : ∀ n, a n ≤ (4 : ℝ) ^ n)
    (lim : Tendsto (fun n => a n / a (n + 1)) atTop (𝓝 ell)) : (1 / 4 : ℝ) ≤ ell := by
  by_contra! h
  have ell_pos := limit_pos pos upper lim
  let δ := (ell + 1/4) / 2
  have δpos : 0 < δ := by dsimp [δ]; linarith
  have δsmall : δ < 1 / 4 := by dsimp [δ]; linarith
  have δlarge : ell < δ := by dsimp [δ]; linarith
  let c := 1 / δ
  have c4 : 4 < c := (lt_div_iff₀ δpos).mpr (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_lt_const δlarge)
  let M := N + 1
  have posM : 0 < a M := pos N
  have growth (n : ℕ) (hn : M ≤ n) : c * a n ≤ a (n + 1) := by
    have h := (div_lt_iff₀ (pos n)).mp (hN n (by dsimp [M] at hn; omega))
    dsimp only [c]
    rw [one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ δpos).mpr
    simpa [mul_comm] using h.le
  have exponential (k : ℕ) : a M * c ^ k ≤ a (M + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a M * c ^ (k + 1) = c * (a M * c ^ k) := by rw [pow_succ]; ring
        _ ≤ c * a (M + k) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ a (M + (k + 1)) := growth (M + k) (by omega)
  have impossible (k : ℕ) : a M * (c / 4) ^ k ≤ (4 : ℝ) ^ M := by
    apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0 : ℝ) < 4) k)
    calc
      (a M * (c / 4) ^ k) * 4 ^ k = a M * c ^ k := by
        rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      _ ≤ a (M + k) := exponential k
      _ ≤ 4 ^ (M + k) := upper _
      _ = 4 ^ M * 4 ^ k := by rw [pow_add]
  have hum : Tendsto (fun k : ℕ => a M * (c / 4) ^ k) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos posM).mpr
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by norm_num : (0 : ℝ) < 4)).mpr c4))
  obtain ⟨k, hk⟩ := (hum.eventually (eventually_gt_atTop ((4 : ℝ) ^ M))).exists
  exact ((impossible k).not_gt) hk

end FixedSizeRatios


open Finset Filter
open scoped ENNReal BigOperators Topology

namespace FiniteLeafConcentration

/-- The sum of products over all sequences of a fixed length factors into a power. -/
theorem tsum_weights {α : Type*} (w : α → ℝ≥0∞) (m : ℕ) :
    (∑' f : Fin m → α, ∏ i, w (f i)) = (∑' a : α, w a) ^ m := by
  induction m with
  | zero =>
    let e : PUnit.{1} ≃ (Fin 0 → α) :=
      { toFun := fun _ i => i.elim0
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun f => funext (fun i => i.elim0) }
    rw [← e.tsum_eq]
    simp
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).tsum_eq, 𝓓                 ]
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      𝒶                    , ih, 𝓅                     ]
    rw [pow_succ, mul_comm]

/-- The tilted product estimate used to bound the number of unmarked levels. -/
theorem tilted_weights {α : Type*} (w : α → ℝ≥0∞) (marked : α → Prop) [DecidablePred marked]
    (m : ℕ) (q : ℝ≥0∞) :
    (∑' f : Fin m → α, (∏ i, w (f i)) * q ^ ((univ.filter fun i => marked (f i)).card)) =
      (∑' a : α, w a * (if marked a then q else 1)) ^ m := by
  rw [← tsum_weights (fun a => w a * (if marked a then q else 1)) m]
  apply tsum_congr
  intro f
  rw [𝔪                      ]
  congr 1
  rw [Ō              , 𝕥                , ō                    , mul_one]

/-- The exponential moment contracts whenever the success probability is at least one quarter. -/
theorem tilt_bound {α : Type*} (w : α → ℝ≥0∞) (marked : α → Prop) [DecidablePred marked]
    (h : ∑' a, w a = 1) (hm : (1 / 4 : ℝ≥0∞) ≤ ∑' a, if marked a then w a else 0) :
    (∑' a, w a * (if marked a then (9 / 10 : ℝ≥0∞) ^ 6 else 1)) ≤
      (9 / 10 : ℝ≥0∞) * (99 / 100) := by
  let yes := ∑' a, if marked a then w a else 0
  let no := ∑' a, if marked a then 0 else w a
  let q : ℝ≥0∞ := (9 / 10 : ℝ≥0∞) ^ 6
  have hsum : yes + no = 1 := by
    dsimp only [yes, no]
    rw [← 𝔒               , ← h]
    exact tsum_congr fun a => by by_cases ha : marked a <;> simp [ha]
  have htilt : (∑' a, w a * (if marked a then q else 1)) = yes * q + no := by
    dsimp only [yes, no]
    rw [← 𝓅                     , ← 𝔒               ]
    exact tsum_congr fun a => by by_cases ha : marked a <;> simp [ha]
  have hy : yes ≠ ∞ := ne_top_of_le_ne_top 𝓔                  (by rw [← hsum]; exact le_self_add)
  have hn : no ≠ ∞ := ne_top_of_le_ne_top 𝓔                  (by rw [← hsum]; exact le_add_self)
  have hq : q ≠ ∞ := by dsimp [q]; finiteness
  have hr : ((9 / 10 : ℝ≥0∞) * (99 / 100)) ≠ ∞ := by finiteness
  have hsumR : yes.toReal + no.toReal = 1 := by
    simpa only [𝔄                  hy hn, 𝕎                 ] using congrArg 𝔞              hsum
  have hmR : (1 / 4 : ℝ) ≤ yes.toReal := by
    simpa using (𝔥                        (by finiteness : (1 / 4 : ℝ≥0∞) ≠ ∞) hy).mpr hm
  change (∑' a, w a * (if marked a then q else 1)) ≤ _
  rw [htilt]
  apply (𝔥                        (Ĕ.mpr                  ⟨𝕐                  hy hq, hn⟩) hr).mp
  rw [𝔄                  (𝕐                  hy hq) hn, 𝕏                 , 𝕏                 ]
  have qR : q.toReal = (9 / 10 : ℝ) ^ 6 := by norm_num [q]
  rw [qR]
  norm_num at hmR ⊢
  linarith

/-- The probability of fewer than one marked level in six is exponentially small. -/
theorem few_marked {α : Type*} (w : α → ℝ≥0∞) (marked : α → Prop) [DecidablePred marked]
    (h : ∑' a, w a = 1) (hm : (1 / 4 : ℝ≥0∞) ≤ ∑' a, if marked a then w a else 0) (m : ℕ) :
    (∑' f : Fin m → α, if 6 * (univ.filter fun i => marked (f i)).card < m then ∏ i, w (f i) else 0)
      ≤ (99 / 100 : ℝ≥0∞) ^ m := by
  let p : ℝ≥0∞ := 9 / 10
  let q : ℝ≥0∞ := p ^ 6
  let mass : ℝ≥0∞ := ∑' f : Fin m → α,
    if 6 * (univ.filter fun i => marked (f i)).card < m then ∏ i, w (f i) else 0
  have ppos : p ≠ 0 := by norm_num [p]
  have pfin : p ≠ ∞ := by dsimp [p]; finiteness
  have le1 : p ≤ 1 := by
    dsimp only [p]
    apply (đ                  (by norm_num : (10 : ℝ≥0∞) ≠ 0) (by finiteness)).mpr
    norm_num
  have bound : mass * p ^ m ≤ (p * (99 / 100 : ℝ≥0∞)) ^ m := by
    unfold mass
    rw [← 𝓅                     ]
    calc
      _ ≤ ∑' f : Fin m → α, (∏ i, w (f i)) * q ^ ((univ.filter fun i => marked (f i)).card) := by
        apply 𝖚                   
        intro f
        split
        · rename_i smaller
          dsimp only [q]
          rw [← pow_mul]
          exact mul_le_mul_right (pow_le_pow_right_of_le_one' le1 smaller.le) _
        · simp
      _ ≤ (p * (99 / 100 : ℝ≥0∞)) ^ m := by
        rw [tilted_weights]
        exact pow_le_pow_left' (tilt_bound w marked h hm) m
  rw [mul_pow, mul_comm (p ^ m)] at bound
  exact (ď                           (pow_ne_zero _ ppos) (ă                  pfin)).mp bound

end FiniteLeafConcentration


namespace PowerTowerSpine

open Finset Set

noncomputable def branch (a y : ℝ) : ℝ := 𝒜        (-a * y)

/-- The derivative over a pair of tower spine vertices is controlled by the inner coefficient. -/
theorem pair_bound (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖branch a (branch b y) - branch a (branch b x)‖ ≤ (b * 𝒜        (-1)) * ‖y - x‖ := by
  have hd (z : ℝ) (c : ℝ) : HasDerivAt (branch c) ((-c) * branch c z) z := by
    unfold branch
    convert (hasDerivAt_const_mul (-c) (x := z)).exp using 1
    ring
  have hpair (z : ℝ) : HasDerivAt (fun u => branch a (branch b u))
      (b * ((a * branch b z) * 𝒜        (-(a * branch b z)))) z := by
    have eq : b * ((a * branch b z) * 𝒜        (-(a * branch b z))) =
        ((-a) * branch a (branch b z)) * ((-b) * branch b z) := by
      simp only [branch, neg_mul]
      ring
    rw [eq]
    change HasDerivAt (branch a ∘ branch b)
      (((-a) * branch a (branch b z)) * ((-b) * branch b z)) z
    exact (hd (branch b z) a).comp z (hd z b)
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hpair z).differentiableAt) (fun z _ => ?_) (mem_univ x) (mem_univ y)
  have hz : 0 ≤ a * branch b z := mul_nonneg ha (𝓘               _)
  rw [(hpair z).deriv, 𝒦                   (mul_nonneg hb (mul_nonneg hz (𝓘               _)))]
  exact mul_le_mul_of_nonneg_left (𝔘                               _) hb

/-- Evaluate a list of consecutive pairs from the root to the tail. -/
noncomputable def pairs {m : ℕ} (a b : Fin m → ℝ) (y : ℝ) : ℝ :=
  match m with
  | 0 => y
  | k + 1 => branch (a 0) (branch (b 0) (pairs (m := k) (fun i => a i.succ) (fun i => b i.succ) y))

private theorem pairs_prod {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (x y : ℝ) : ‖pairs a b y - pairs a b x‖ ≤ (∏ i, b i * 𝒜        (-1)) * ‖y - x‖ := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    rw [pairs, pairs, Fin.prod_univ_succ, mul_assoc]
    refine (pair_bound _ _ _ _ (ha 0) (hb 0)).trans ?_
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun i => ha i.succ) (fun i => hb i.succ))
      (mul_nonneg (hb 0) (𝓘               _))

/-- A lower bound on the mean inner leaf multiplicity gives a contraction bound independent
of the logarithm of the base. -/
theorem pairs_uniform_of_mean {m : ℕ} (a b leaves : Fin m → ℝ) (t x y q : ℝ) (hq : 0 < q)
    (ht : 0 ≤ t) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hcoeff : ∀ i, b i ≤ t * 𝒜        (-(t * leaves i)))
    (hleaves : (m : ℝ) / q ≤ ∑ i, leaves i) :
    ‖pairs a b y - pairs a b x‖ ≤ (q * 𝒜        (-2)) ^ m * ‖y - x‖ := by
  apply (pairs_prod a b ha hb x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    (∏ i, b i * 𝒜        (-1)) ≤ ∏ i : Fin m, (t * 𝒜        (-1)) * 𝒜        (-(t * leaves i)) := by
      apply ŋ                   (fun i _ => mul_nonneg (hb i) (𝓘               _))
      intro i _
      simpa only [mul_assoc, mul_comm (𝒜        (-(t * leaves i)))] using
        mul_le_mul_of_nonneg_right (hcoeff i) (𝓘               (-1))
    _ = (t * 𝒜        (-1)) ^ m * 𝒜        (-(t * ∑ i, leaves i)) := by
      rw [𝔪                      , 𝕥                , Ś               , 𝕣               ,
        ← 𝕵           , ń                     , ← ő             ]
    _ ≤ (t * 𝒜        (-1)) ^ m * 𝒜        (-(t * ((m : ℝ) / q))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply 𝓙.mpr              
      exact neg_le_neg (mul_le_mul_of_nonneg_left hleaves ht)
    _ = (t * 𝒜        (-(t / q)) * 𝒜        (-1)) ^ m := by
      rw [show -(t * ((m : ℝ) / q)) = (m : ℝ) * -(t / q) by ring, Real.exp_nat_mul, ← mul_pow]
      congr 1
      ring
    _ ≤ (q * 𝒜        (-2)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      have h := mul_le_mul_of_nonneg_right (𝔘                               (t / q))
        (𝓘               (-1))
      calc
        t * 𝒜        (-(t / q)) * 𝒜        (-1) =
            q * (t / q * 𝒜        (-(t / q)) * 𝒜        (-1)) := by field_simp
        _ ≤ q * (𝒜        (-1) * 𝒜        (-1)) := by gcongr
        _ = q * 𝒜        (-2) := by rw [← 𝓣           ]; norm_num

theorem contraction_rate_six : 6 * 𝒜        (-2) < 1 := by
  rw [𝔵           , ← div_eq_mul_inv, div_lt_iff₀ (𝓆            (2 : ℝ)), one_mul,
    show (2 : ℝ) = 1 + 1 by norm_num, 𝓣           ]
  nlinarith [Real.exp_one_gt_d9]

end PowerTowerSpine

open Finset Set Filter
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203 PowerTowerSpine

/-- The nonnegative exponent coefficient at a spine vertex. -/
noncomputable def forestCoef (F : Multiset ℕ) (x : ℝ) : ℝ := (-𝒴        x) * forestEval F x

private theorem forest_le_one (F : Multiset ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : forestEval F x ≤ 1 := by
  induction F using 𝓻                     with
  | empty => simp [forestEval]
  | @cons k F ih =>
    have he : forestEval (k ::ₘ F) x = (representative k).eval x * forestEval F x := by simp [forestEval]
    rw [he]
    refine (mul_le_of_le_one_left (forest_pos F hx.1).le ?_).trans ih
    exact (OMA.S_mo_324203.eval_bounds (representative k) hx).2

private theorem forest_leaf_factor {F : Multiset ℕ} (h : (1 : ℕ) ∈ F) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : forestEval F x ≤ x := by
  have leaf_eval : (representative 1).eval x = x :=
    (code_congr (representative 1) Tower.var (zz00 leaf_valid)).2 hx.1
  have he : forestEval F x = x * forestEval (F.erase 1) x := by
    nth_rw 1 [← 𝔲                   h]
    rw [forestEval, 𝓁                , 𝓮                 , leaf_eval]
    rfl
  rw [he]
  exact mul_le_of_le_one_right hx.1.le (forest_le_one _ hx)

private theorem coef_bounded (F : Multiset ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    forestCoef F x ≤ (-𝒴        x) * 𝒜        (-((-𝒴        x) * if (1 : ℕ) ∈ F then 1 else 0)) := by
  have hlog : 0 ≤ -𝒴        x := neg_nonneg.mpr (𝔢               hx.1.le hx.2)
  unfold forestCoef
  apply mul_le_mul_of_nonneg_left _ hlog
  by_cases h : (1 : ℕ) ∈ F
  · simp only [if_pos h, mul_one, neg_neg, 𝔶            hx.1]
    exact forest_leaf_factor h hx
  · simp only [if_neg h, mul_zero, neg_zero, Real.exp_zero]
    exact forest_le_one F hx

private theorem coef_nonneg (F : Multiset ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 ≤ forestCoef F x :=
  mul_nonneg (neg_nonneg.mpr (𝔢               hx.1.le hx.2)) (forest_pos F hx.1).le

private theorem eval_prefix_cons (F : Multiset ℕ) (P : List (Multiset ℕ)) (h : ValidPrefix (F :: P))
    {t : ℕ} (ht : Valid t) {x : ℝ} (hx : 0 < x) :
    (representative (attachPrefix (F :: P) t)).eval x =
      branch (forestCoef F x) ((representative (attachPrefix P t)).eval x) := by
  rw [weight_eval _ hx, zz07 h ht, forestEval, 𝓁                , 𝓮                 ,
    𝓫                    hx]
  change 𝒜        (𝒴        x * ((representative (attachPrefix P t)).eval x * forestEval F x)) = _
  unfold branch forestCoef
  congr 1
  ring

/-- The two side forests of each consecutive pair, in root-to-tail order. -/
def pairedPrefix {m : ℕ} (p : Fin m → SideForest × SideForest) : List (Multiset ℕ) :=
  match m with
  | 0 => []
  | n + 1 => (p 0).1.1 :: (p 0).2.1 :: pairedPrefix (m := n) (fun i => p i.succ)

private theorem paired_valid {m : ℕ} (p : Fin m → SideForest × SideForest) : ValidPrefix (pairedPrefix p) := by
  induction m with
  | zero => intro F hF; simp [pairedPrefix] at hF
  | succ m ih =>
    intro F hF
    rw [pairedPrefix] at hF
    rcases 𝔎.mp             hF with rfl | hF
    · exact (p 0).1.property
    · rcases 𝔎.mp             hF with rfl | hF
      · exact (p 0).2.property
      · exact ih _ _ hF

private theorem prefix_eval_pairs {m : ℕ} (p : Fin m → SideForest × SideForest) {t : ℕ}
    (ht : Valid t) {x : ℝ} (hx : 0 < x) :
    (representative (attachPrefix (pairedPrefix p) t)).eval x =
      pairs (fun i => forestCoef (p i).1.1 x) (fun i => forestCoef (p i).2.1 x)
        ((representative t).eval x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := paired_valid p
    rw [pairedPrefix] at h ⊢
    rw [eval_prefix_cons _ _ h ht hx, eval_prefix_cons _ _ (valid_tail h) ht hx, pairs, ih]

/-- A prefix whose even positions contain a sufficient number of leaf forests has a uniformly
small effect from changing the continuation. -/
theorem paired_prefix_oscillation {m : ℕ} (p : Fin m → SideForest × SideForest) {a b : ℕ}
    (ha : Valid a) (hb : Valid b) (good : m ≤ 6 * (univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖(representative (attachPrefix (pairedPrefix p) a)).eval x -
      (representative (attachPrefix (pairedPrefix p) b)).eval x‖ ≤ (6 * 𝒜        (-2)) ^ m := by
  let leaves : Fin m → ℝ := fun i => if (1 : ℕ) ∈ (p i).2.1 then 1 else 0
  have hs : (∑ i, leaves i) = ((univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card : ℝ) := by
    simp [leaves, ņ               ]
  have mass : (m : ℝ) / 6 ≤ ∑ i, leaves i := by
    rw [hs]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    rw [mul_comm]
    exact_mod_cast good
  have logpos : 0 ≤ -𝒴        x := neg_nonneg.mpr (𝔢               hx.1.le hx.2)
  have first := OMA.S_mo_324203.eval_bounds (representative a) hx
  have second := OMA.S_mo_324203.eval_bounds (representative b) hx
  have tail : ‖(representative a).eval x - (representative b).eval x‖ ≤ 1 := by
    rw [𝒱               , abs_le]
    constructor <;> linarith [hx.1.le]
  rw [prefix_eval_pairs p ha hx.1, prefix_eval_pairs p hb hx.1]
  apply (pairs_uniform_of_mean (fun i => forestCoef (p i).1.1 x) (fun i => forestCoef (p i).2.1 x)
    leaves (-𝒴        x) ((representative b).eval x) ((representative a).eval x) 6 (by norm_num)
    logpos (fun i => coef_nonneg _ hx) (fun i => coef_nonneg _ hx) (fun i => coef_bounded _ hx) mass).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left tail (show 0 ≤ (6 * 𝒜        (-2)) ^ m by positivity)

end PowerTowerRootCode


open Finset Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The probability weight of two independent side forests. -/
noncomputable def pairWeight (ρ : ℝ≥0∞) (F : SideForest × SideForest) : ℝ≥0∞ :=
  forestWeight ρ F.1 * forestWeight ρ F.2

/-- Except for mass at most 0.99^m, at least m/6 inner positions contain a leaf. -/
theorem paired_concentration (ρ : ℝ≥0∞) (hr : (1 / 4 : ℝ≥0∞) ≤ ρ)
    (norm : ∑' F : SideForest, forestWeight ρ F = 1) (m : ℕ) :
    (∑' p : Fin m → SideForest × SideForest,
      if 6 * (univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card < m then ∏ i, pairWeight ρ (p i) else 0)
      ≤ (99 / 100 : ℝ≥0∞) ^ m := by
  have pairNorm : ∑' F, pairWeight ρ F = 1 := by
    rw [𝓓                 ]
    simp_rw [pairWeight, 𝒶                    , norm, mul_one]
    exact norm
  have marked : (∑' F : SideForest × SideForest,
      if (1 : ℕ) ∈ F.2.1 then pairWeight ρ F else 0) = ρ := by
    rw [𝓓                 ]
    have he (A B : SideForest) : (if (1 : ℕ) ∈ B.1 then pairWeight ρ (A, B) else 0) =
        forestWeight ρ A * (if (1 : ℕ) ∈ B.1 then forestWeight ρ B else 0) := by
      by_cases h : (1 : ℕ) ∈ B.1 <;> simp [h, pairWeight]
    simp_rw [he, 𝒶                    , leaf_mass ρ norm, 𝓅                     , norm, one_mul]
  exact FiniteLeafConcentration.few_marked (pairWeight ρ) (fun F => (1 : ℕ) ∈ F.2.1) pairNorm
    (marked.symm ▸ hr) m

/-- The integral associated with a normalized tree code. -/
noncomputable def codeIntegral (k : ℕ) : ℝ := integral01 (fun x => (representative k).eval x)

/-- The diameter in integral value of any good paired-prefix family is bounded by the same
uniform rate as its pointwise diameter. -/
theorem prefix_integral_diameter {m : ℕ} (p : Fin m → SideForest × SideForest) {a b : ℕ}
    (ha : Valid a) (hb : Valid b) (good : m ≤ 6 * (univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card) :
    |codeIntegral (attachPrefix (pairedPrefix p) a) - codeIntegral (attachPrefix (pairedPrefix p) b)| ≤
      (6 * 𝒜        (-2)) ^ m := by
  let X := representative (attachPrefix (pairedPrefix p) a)
  let Y := representative (attachPrefix (pairedPrefix p) b)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hX : Integrable X.eval μ := OMA.S_mo_324203.tower_integrable X
  have hY : Integrable Y.eval μ := OMA.S_mo_324203.tower_integrable Y
  let r := (6 * 𝒜        (-2)) ^ m
  have hR : Integrable (fun _ : ℝ => r) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hp : ∀ᵐ x ∂μ, ‖(X.eval x - Y.eval x)‖ ≤ r := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
    exact paired_prefix_oscillation p ha hb good hx
  change |integral01 (fun x => X.eval x) - integral01 (fun x => Y.eval x)| ≤ r
  rw [OMA.S_mo_324203.integral_of_tower, OMA.S_mo_324203.integral_of_tower]
  change |(∫ x, X.eval x ∂μ) - (∫ x, Y.eval x ∂μ)| ≤ r
  rw [← 𝒱               , ← integral_sub hX hY]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ x, ‖X.eval x - Y.eval x‖ ∂μ) ≤ ∫ _ : ℝ, r ∂μ :=
      integral_mono_ae (hX.sub hY).norm hR hp
    _ = r := by simp [μ]

end PowerTowerRootCode

open Finset Set Filter
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

/-- The probability-event family, indexed by total size rather than continuation size. -/
noncomputable def prefixAtSize (P : List (Multiset ℕ)) (n : ℕ) : Finset ℕ := prefixFamily P (n - prefixSize P)

/-- Any present side component has size at most the total size consumed by the fixed prefix. -/
theorem side_size_le {P : List (Multiset ℕ)} {F : Multiset ℕ} (hF : F ∈ P) {i : ℕ} (hi : i ∈ F) :
    nodeSize i ≤ prefixSize P := by
  induction P with
  | nil => simp at hF
  | cons G P ih =>
    rw [prefixSize]
    rcases 𝔎.mp             hF with rfl | hF
    · have h : nodeSize i ∈ F.map nodeSize := 𝓦.mpr                ⟨i, hi, rfl⟩
      have lower := 𝔦                      (fun _ _ => 𝕝           _) (nodeSize i) h
      omega
    · have h := ih hF
      omega

private theorem weight_len {m : ℕ} (p : Fin m → SideForest × SideForest) : (pairedPrefix p).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairedPrefix, 𝔛               , 𝔛               , ih]
    omega

private theorem paired_inj (m : ℕ) : 𝓒                  (pairedPrefix (m := m)) := by
  induction m with
  | zero => intro p q _; funext i; exact i.elim0
  | succ m ih =>
    intro p q eq
    rw [pairedPrefix, pairedPrefix] at eq
    obtain ⟨first, second, tails⟩ := by simpa only [List.cons.injEq] using eq
    have head : p 0 = q 0 := Prod.ext (Subtype.ext first) (Subtype.ext second)
    have tail := ih tails
    funext i
    refine Fin.cases head (fun k => congrFun tail k) i

/-- Distinct sufficiently short prescribed prefixes of the same depth select disjoint families. -/
theorem prefix_at_size_disjoint {P Q : List (Multiset ℕ)} (hlen : P.length = Q.length)
    (hp : ValidPrefix P) (hq : ValidPrefix Q) (different : P ≠ Q) {n : ℕ}
    (large : 2 * max (prefixSize P) (prefixSize Q) + 1 ≤ n) :
    Disjoint (prefixAtSize P n) (prefixAtSize Q n) := by
  apply 𝓨.mpr                   
  intro t h₁ h₂
  obtain ⟨a, ha, e₁⟩ := 𝒯.mp                h₁
  obtain ⟨b, hb, e₂⟩ := 𝒯.mp                h₂
  have la : nodeSize a = n - prefixSize P := zz01 ha
  have lb : nodeSize b = n - prefixSize Q := zz01 hb
  obtain ⟨a', _, ha'⟩ := mem_codeFamily.mp ha
  obtain ⟨b', _, hb'⟩ := mem_codeFamily.mp hb
  let M := max (prefixSize P) (prefixSize Q) + 1
  have ba : M ≤ nodeSize a := by
    have hp := le_max_left (prefixSize P) (prefixSize Q)
    dsimp [M]
    omega
  have bb : M ≤ nodeSize b := by
    have hq := le_max_right (prefixSize P) (prefixSize Q)
    dsimp [M]
    omega
  have smallP (F : Multiset ℕ) (hF : F ∈ P) (i : ℕ) (hi : i ∈ F) : nodeSize i < M :=
    (side_size_le (P := P) hF hi).trans_lt ((le_max_left _ _).trans_lt (𝓩                _))
  have smallQ (F : Multiset ℕ) (hF : F ∈ Q) (i : ℕ) (hi : i ∈ F) : nodeSize i < M :=
    (side_size_le (P := Q) hF hi).trans_lt ((le_max_right _ _).trans_lt (𝓩                _))
  exact different (prefix_unique hlen hp hq ⟨a', ha'⟩ ⟨b', hb'⟩ ba bb smallP smallQ (e₁.trans e₂.symm)).1

/-- The limiting weight of a paired prefix is exactly the product of its pair weights. -/
theorem paired_weight_product {m : ℕ} (p : Fin m → SideForest × SideForest) (ρ : ℝ≥0∞) :
    ρ ^ prefixSize (pairedPrefix p) = ∏ i, pairWeight ρ (p i) := by
  induction m with
  | zero => simp [pairedPrefix, prefixSize]
  | succ m ih =>
    simp [pairedPrefix, prefixSize, pow_add, ih, Fin.prod_univ_succ, pairWeight,
      forestWeight, forestSize, mul_assoc]

/-- At fixed depth the actual empirical probability tends to the paired-prefix product law. -/
theorem paired_event_frequency {m : ℕ} (p : Fin m → SideForest × SideForest) {ρ : ℝ}
    (lim : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card) atTop (𝓝 ρ)) :
    Tendsto (fun n => ((prefixAtSize (pairedPrefix p) n).card : ℝ) / (codeFamily n).card)
      atTop (𝓝 (ρ ^ prefixSize (pairedPrefix p))) := by
  let P := pairedPrefix p
  let k := prefixSize P
  apply (tendsto_add_atTop_iff_nat k).mp
  simp only [prefixAtSize, show prefixSize (pairedPrefix p) = k from rfl, 𝕩                 ]
  exact prefix_frequency P (paired_valid p) lim

end PowerTowerRootCode


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CompactEmpiricalLaw

/-- On a compact metric space, Cauchy expectations of all bounded Lipschitz test functions
suffice for weak convergence. The limit is supplied by compactness, independently of any
explicit infinite stochastic construction. -/
theorem weak_of_cauchy_tests {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → ProbabilityMeasure X)
    (tests : ∀ f : X → ℝ, (∃ (C : ℝ), ∀ x y, dist (f x) (f y) ≤ C) → (∃ K, LipschitzWith K f) →
      CauchySeq (fun n => ∫ x, f x ∂(μ n : Measure X))) :
    ∃ ν : ProbabilityMeasure X, Tendsto μ atTop (𝓝 ν) := by
  obtain ⟨ν, cluster⟩ := exists_clusterPt_of_compactSpace (map μ atTop)
  refine ⟨ν, (tendsto_iff_forall_lipschitz_integral_tendsto).mpr ?_⟩
  intro f bounded lip
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete (tests f bounded lip)
  let g : BoundedContinuousFunction X ℝ := { toFun := f, continuous_toFun := lip.choose_spec.continuous, map_bounded' := bounded }
  let Φ (m : ProbabilityMeasure X) := ∫ x, f x ∂(m : Measure X)
  have continuous : Continuous Φ := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have mapped : Tendsto Φ (map μ atTop) (𝓝 r) := by
    change Tendsto (Φ ∘ μ) atTop (𝓝 r)
    exact hr
  have hCl : ClusterPt (Φ ν) (𝓝 r) := cluster.map continuous.continuousAt mapped
  have equal : Φ ν = r := by
    by_contra ne
    exact hCl.neBot.ne (le_bot_iff.mp ((disjoint_nhds_nhds.mpr ne) inf_le_left inf_le_right))
  rw [← equal] at hr
  exact hr

/-- A weak limit gives convergence of cutoff masses on a dense set of levels for every continuous
real-valued statistic. The exceptional set consists of the atoms of the statistic. -/
theorem dense_convergent_cuts {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (lim : Tendsto μ atTop (𝓝 ν)) {g : X → ℝ} (hg : Continuous g) :
    ∃ D : Set ℝ, Dense D ∧ ∃ cdf : ℝ → ℝ, ∀ u ∈ D,
      Tendsto (fun n => ((μ n : Measure X) (g ⁻¹' Iic u)).toReal) atTop (𝓝 (cdf u)) := by
  let atoms := {u : ℝ | 0 < (ν : Measure X) {x : X | g x = u}}
  have count : atoms.Countable := Measure.countable_meas_level_set_pos hg.measurable
  refine ⟨atomsᶜ, count.dense_compl ℝ, fun u => ((ν : Measure X) (g ⁻¹' Iic u)).toReal, fun u hu => ?_⟩
  have zero : (ν : Measure X) {x : X | g x = u} = 0 := by
    exact nonpos_iff_eq_zero.mp (not_lt.mp hu)
  have subset : frontier (g ⁻¹' Iic u) ⊆ {x : X | g x = u} := by
    intro x hx
    have he := hg.frontier_preimage_subset (Iic u) hx
    change g x = u
    simpa [frontier_Iic] using he
  have core := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim (measure_mono_null subset zero)
  exact (ā                      (measure_ne_top (ν : Measure X) (g ⁻¹' Iic u))).comp core

end CompactEmpiricalLaw


open Finset Set Filter
open scoped BigOperators Topology

namespace CompactEmpiricalLaw

/-- The error of replacing a finite sample by representatives of disjoint cells is bounded by the
within-cell error and the unused mass. -/
theorem finite_cell_error {X I : Type*} [DecidableEq X] (S : Finset X) (T : Finset I)
    (cell : I → Finset X) (w f : X → ℝ) (center : I → ℝ) (δ B : ℝ)
    (prob : ∑ x ∈ S, w x = 1) (nonneg : ∀ x ∈ S, 0 ≤ w x)
    (size : ∀ x ∈ S, |f x| ≤ B) (hδ : 0 ≤ δ)
    (contained : ∀ i ∈ T, cell i ⊆ S) (separate : (T : Set I).PairwiseDisjoint cell)
    (small : ∀ i ∈ T, ∀ x ∈ cell i, |f x - center i| ≤ δ) :
    |(∑ x ∈ S, w x * f x) - ∑ i ∈ T, ((∑ x ∈ cell i, w x) * center i)| ≤
      δ + B * (1 - ∑ i ∈ T, ∑ x ∈ cell i, w x) := by
  let covered := T.biUnion cell
  let missed := S \ covered
  let whole := fun x => w x * f x
  let err := fun i x => w x * (f x - center i)
  have sub : covered ⊆ S := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := 𝕙.mp                  hx
    exact contained i hi hxi
  have coverSum (g : X → ℝ) : ∑ x ∈ covered, g x = ∑ i ∈ T, ∑ x ∈ cell i, g x :=
    𝕘                  separate
  have leftovers (g : X → ℝ) : (∑ x ∈ missed, g x) + (∑ x ∈ covered, g x) = ∑ x ∈ S, g x :=
    Ń                sub
  have massC : (∑ x ∈ covered, w x) ≤ 1 := by
    rw [← prob]
    exact 𝔂                                     sub (fun x hx _ => nonneg x hx)
  have split : (∑ x ∈ S, w x * f x) - (∑ i ∈ T, (∑ x ∈ cell i, w x) * center i) =
      (∑ x ∈ missed, whole x) + (∑ i ∈ T, ∑ x ∈ cell i, err i x) := by
    rw [← leftovers whole, coverSum whole, add_sub_assoc, ← 𝓼                     ]
    congr 1
    apply 𝒾                rfl
    intro i _
    simp only [whole, err, mul_sub, 𝓼                     , 𝔣             ]
  rw [split]
  have boundMissed : |∑ x ∈ missed, whole x| ≤ B * (1 - ∑ i ∈ T, ∑ x ∈ cell i, w x) := by
    apply (𝓳                         _ _).trans
    calc
      (∑ x ∈ missed, |whole x|) ≤ ∑ x ∈ missed, w x * B := by
        apply 𝔑                
        intro x hx
        have hs := (Ŕ.mp                hx).1
        change |w x * f x| ≤ _
        rw [abs_mul, abs_of_nonneg (nonneg x hs)]
        exact mul_le_mul_of_nonneg_left (size x hs) (nonneg x hs)
      _ = _ := by
        rw [← 𝔣             , ← coverSum w]
        have masses := leftovers w
        rw [prob] at masses
        rw [show ∑ x ∈ missed, w x = 1 - ∑ x ∈ covered, w x by linarith, mul_comm]
  have boundCovered : |∑ i ∈ T, ∑ x ∈ cell i, err i x| ≤ δ := by
    apply (𝓳                         _ _).trans
    calc
      (∑ i ∈ T, |∑ x ∈ cell i, err i x|) ≤ ∑ i ∈ T, ∑ x ∈ cell i, w x * δ := by
        apply 𝔑                
        intro i hi
        apply (𝓳                         _ _).trans
        apply 𝔑                
        intro x hx
        change |w x * (f x - center i)| ≤ _
        rw [abs_mul, abs_of_nonneg (nonneg x (contained i hi hx))]
        exact mul_le_mul_of_nonneg_left (small i hi x hx) (nonneg x (contained i hi hx))
      _ = (∑ x ∈ covered, w x) * δ := by simp only [← coverSum, 𝔣             ]
      _ ≤ δ := mul_le_of_le_one_left hδ massC
  linarith [abs_add_le (∑ x ∈ missed, whole x) (∑ i ∈ T, ∑ x ∈ cell i, err i x)]

/-- Eventual approximations by convergent scalar sequences at every precision imply Cauchy. -/
theorem cauchy_of_convergent_approximants (a : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ b : ℕ → ℝ, ∃ z, Tendsto b atTop (𝓝 z) ∧ ∀ᶠ n in atTop, |a n - b n| ≤ ε) :
    CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro ε pos
  let e := ε / 4
  obtain ⟨b, z, lim, err⟩ := h e (by dsimp [e]; positivity)
  have near := Metric.tendsto_nhds.mp lim e (by dsimp [e]; positivity)
  have both : ∀ᶠ n in atTop, |a n - z| < 2 * e := by
    filter_upwards [err, near] with n he hn
    have hb : |b n - z| < e := by simpa [𝓯           ] using hn
    rw [show a n - z = (a n - b n) + (b n - z) by ring]
    linarith [abs_add_le (a n - b n) (b n - z)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp both
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [𝓯           , show a m - a n = (a m - z) + -(a n - z) by ring]
  have htri := abs_add_le (a m - z) (-(a n - z))
  rw [abs_neg] at htri
  have hm' := hN m hm
  have hn' := hN n hn
  dsimp [e] at hm' hn'
  linarith

end CompactEmpiricalLaw

open Finset Set Filter
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203 CompactEmpiricalLaw PowerTowerSpine

/-- The good paired prefixes have enough marked even vertices for the contraction estimate. -/
def GoodPrefix {m : ℕ} (p : Fin m → SideForest × SideForest) : Prop :=
  m ≤ 6 * (univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card

/-- A finite collection of good prefixes carries almost all the limiting mass at sufficient depth. -/
theorem finite_good_weight (ρ : ℝ) (hr : (1 / 4 : ℝ) ≤ ρ)
    (norm : ∑' F : SideForest, forestWeight (𝒥              ρ) F = 1)
    {m : ℕ} {η : ℝ} (hη : η < 1) (small : (99 / 100 : ℝ) ^ m < η) :
    ∃ T : Finset (Fin m → SideForest × SideForest),
      (∀ p ∈ T, GoodPrefix p) ∧
      1 - η < ∑ p ∈ T, ρ ^ prefixSize (pairedPrefix p) := by
  classical
  let r := 𝒥              ρ
  let weight (p : Fin m → SideForest × SideForest) := ∏ i, pairWeight r (p i)
  let goodWeight (p : Fin m → SideForest × SideForest) := if GoodPrefix p then weight p else 0
  let badWeight (p : Fin m → SideForest × SideForest) := if GoodPrefix p then 0 else weight p
  have ρ0 : 0 ≤ ρ := by linarith
  have ρquarter : (1 / 4 : ℝ≥0∞) ≤ r := by
    have h := 𝓐                        hr
    simpa [r] using h
  have nrm : ∑' F : SideForest, forestWeight r F = 1 := norm
  have pairNorm : ∑' f, pairWeight r f = 1 := by
    rw [𝓓                 ]
    change (∑' A : SideForest, ∑' B : SideForest, forestWeight r A * forestWeight r B) = 1
    simpa only [𝒶                    , nrm, mul_one]
  have weightNorm : ∑' p, weight p = 1 := by
    dsimp only [weight]
    rw [FiniteLeafConcentration.tsum_weights, pairNorm, one_pow]
  have split : (∑' p, goodWeight p) + ∑' p, badWeight p = 1 := by
    rw [← 𝔒               , ← weightNorm]
    exact tsum_congr fun p => by by_cases h : GoodPrefix p <;> simp [h, goodWeight, badWeight]
  have bound : ∑' p, badWeight p ≤ (99 / 100 : ℝ≥0∞) ^ m := by
    refine le_trans (le_of_eq ?_) (paired_concentration r ρquarter norm m)
    apply tsum_congr
    intro p
    by_cases h : GoodPrefix p
    · have hnot : ¬ 6 * (univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card < m := not_lt_of_ge h
      simp only [badWeight, if_pos h, if_neg hnot]
    · have hlt : 6 * (univ.filter fun i => (1 : ℕ) ∈ (p i).2.1).card < m := lt_of_not_ge h
      simp only [badWeight, weight, if_neg h, if_pos hlt]
  have finG : (∑' p, goodWeight p) ≠ ∞ := by
    apply ne_top_of_le_ne_top 𝓔                 
    rw [← split]
    exact le_self_add
  have finB : (∑' p, badWeight p) ≠ ∞ := by
    apply ne_top_of_le_ne_top 𝓔                 
    rw [← split]
    exact le_add_self
  have bs : (∑' p, badWeight p).toReal < η := by
    have h := 𝖝                   (by finiteness) bound
    have eq : ((99 / 100 : ℝ≥0∞) ^ m).toReal = (99 / 100 : ℝ) ^ m := by norm_num
    rw [eq] at h
    exact h.trans_lt small
  have gs : 1 - η < (∑' p, goodWeight p).toReal := by
    have h := congrArg 𝔞              split
    rw [𝔄                  finG finB, 𝕎                 ] at h
    linarith
  have hit : 𝒥              (1 - η) < ∑' p, goodWeight p := by
    have h' := (𝔁                                      (sub_nonneg.mpr hη.le)).mpr gs
    rwa [ą                     finG] at h'
  rw [𝓴                       , lt_iSup_iff] at hit
  obtain ⟨T, hT⟩ := hit
  let U := T.filter GoodPrefix
  have eqU : ∑ p ∈ T, goodWeight p = ∑ p ∈ U, weight p := by
    simp [U, 𝕤                , goodWeight]
  rw [eqU] at hT
  refine ⟨U, fun p hp => (𝒰.mp                 hp).2, ?_⟩
  have rew : ∑ p ∈ U, weight p = 𝒥              (∑ p ∈ U, ρ ^ prefixSize (pairedPrefix p)) := by
    rw [𝓪                            (fun _ _ => by positivity)]
    apply 𝒾                rfl
    intro p _
    rw [𝓖                  ρ0, paired_weight_product]
  rw [rew] at hT
  exact (𝔁                                      (sub_nonneg.mpr hη.le)).mp hT

/-- All canonical sample integrals lie in the same compact interval. -/
noncomputable def codeValue (k : ℕ) : Icc (1 / 2 : ℝ) 1 :=
  ⟨codeIntegral k, by
    rw [codeIntegral, OMA.S_mo_324203.integral_of_tower]
    exact OMA.S_mo_324203.tower_integral_bounds (representative k)⟩

/-- Uniform empirical test expectation over the distinct size-n normalized tower codes. -/
noncomputable def codeMean (f : Icc (1 / 2 : ℝ) 1 → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ codeFamily n, ((codeFamily n).card : ℝ)⁻¹ * f (codeValue k)

/-- Assuming the adjacent count ratio and the total mass of the limiting forest weights,
the empirical means of bounded Lipschitz tests are Cauchy. -/
theorem codeMean_cauchy {ρ : ℝ}
    (lim : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card) atTop (𝓝 ρ))
    (norm : ∑' F : SideForest, forestWeight (𝒥              ρ) F = 1)
    (f : Icc (1 / 2 : ℝ) 1 → ℝ) {K : NNReal} (lip : LipschitzWith K f) (B : ℝ) (B0 : 0 ≤ B)
    (bounded : ∀ x, |f x| ≤ B) : CauchySeq (codeMean f) := by
  classical
  have hr : (1 / 4 : ℝ) ≤ ρ := FixedSizeRatios.limit_ge_quarter
    (fun n => by rw [code_card]; exact_mod_cast PowerTowerCounting.zz0f n)
    (fun n => by rw [code_card]; exact_mod_cast PowerTowerCounting.zz0b n) lim
  apply cauchy_of_convergent_approximants
  intro ε pos
  let η := min (1 / 2) (ε / (4 * (B + 1)))
  have eta : 0 < η := lt_min (by norm_num) (by positivity)
  have eta1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have etaErr : B * η ≤ ε / 4 := by
    have he : η ≤ ε / (4 * (B + 1)) := min_le_right _ _
    have hb : 0 < 4 * (B + 1) := by positivity
    have hm := (le_div_iff₀ hb).mp he
    nlinarith [mul_nonneg eta.le B0]
  let rate := 6 * 𝒜        (-2)
  have rateLim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ rate by dsimp [rate]; positivity) contraction_rate_six
  have cellLim : Tendsto (fun m => (K : ℝ) * rate ^ m) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using rateLim.const_mul (K : ℝ)
  have badLim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
    (by norm_num : (99 / 100 : ℝ) < 1)
  obtain ⟨m, within, bad⟩ := ((cellLim.eventually_lt_const (show 0 < ε / 4 by positivity)).and
    (badLim.eventually_lt_const eta)).exists
  obtain ⟨T, goodT, massT⟩ := finite_good_weight ρ hr norm eta1 bad
  let mass : ℕ → (Fin m → SideForest × SideForest) → ℝ := fun n p =>
    ((prefixAtSize (pairedPrefix p) n).card : ℝ) / (codeFamily n).card
  let center : (Fin m → SideForest × SideForest) → ℝ := fun p => f (codeValue (attachPrefix (pairedPrefix p) 1))
  have law (p : Fin m → SideForest × SideForest) : Tendsto (fun n => mass n p) atTop
      (𝓝 (ρ ^ prefixSize (pairedPrefix p))) := paired_event_frequency p lim
  have limMass : Tendsto (fun n => ∑ p ∈ T, mass n p) atTop
      (𝓝 (∑ p ∈ T, ρ ^ prefixSize (pairedPrefix p))) := tendsto_finsetSum _ (fun p _ => law p)
  let b := fun n => ∑ p ∈ T, mass n p * center p
  have bLim : Tendsto b atTop (𝓝 (∑ p ∈ T, ρ ^ prefixSize (pairedPrefix p) * center p)) :=
    tendsto_finsetSum _ (fun p _ => (law p).mul_const (center p))
  refine ⟨b, _, bLim, ?_⟩
  let M := ∑ p ∈ T, prefixSize (pairedPrefix p)
  have level_bound (p : Fin m → SideForest × SideForest) (hp : p ∈ T) : prefixSize (pairedPrefix p) ≤ M :=
    ň                    (f := fun q => prefixSize (pairedPrefix q)) (fun _ _ => 𝕝           _) hp
  filter_upwards [limMass.eventually_const_lt massT, eventually_ge_atTop (2 * M + 1)] with n hmass hn
  let S := codeFamily n
  let cell := fun p : Fin m → SideForest × SideForest => prefixAtSize (pairedPrefix p) n
  let w := fun _ : ℕ => (S.card : ℝ)⁻¹
  have npos : n ≠ 0 := by omega
  obtain ⟨k, hk⟩ := 𝒪                             npos
  have cardpos : (0 : ℝ) < S.card := by
    dsimp only [S]
    rw [hk, code_card]
    exact_mod_cast PowerTowerCounting.zz0f k
  have contained (p : Fin m → SideForest × SideForest) (hp : p ∈ T) : cell p ⊆ S := by
    have bound := level_bound p hp
    have hsize : prefixSize (pairedPrefix p) + (n - prefixSize (pairedPrefix p)) = n := by omega
    simpa [cell, prefixAtSize, S, hsize] using zz0s (pairedPrefix p) (paired_valid p)
      (n - prefixSize (pairedPrefix p))
  have separate : (T : Set (Fin m → SideForest × SideForest)).PairwiseDisjoint cell := by
    intro p hp q hq neq
    apply prefix_at_size_disjoint ((weight_len p).trans (weight_len q).symm) (paired_valid p) (paired_valid q)
      (fun h => neq (paired_inj m h))
    have hb := max_le (level_bound p hp) (level_bound q hq)
    omega
  have withinCell (p : Fin m → SideForest × SideForest) (hp : p ∈ T) (x : ℕ) (hx : x ∈ cell p) :
      |f (codeValue x) - center p| ≤ (K : ℝ) * rate ^ m := by
    obtain ⟨u, hu, rfl⟩ := 𝒯.mp                hx
    obtain ⟨v, _, hcode⟩ := mem_codeFamily.mp hu
    have hdiam := prefix_integral_diameter p ⟨v, hcode⟩ leaf_valid (goodT p hp)
    have hLip := lip.dist_le_mul (codeValue (attachPrefix (pairedPrefix p) u))
      (codeValue (attachPrefix (pairedPrefix p) 1))
    simp only [𝓯           , Subtype.dist_eq] at hLip
    exact hLip.trans (mul_le_mul_of_nonneg_left hdiam K.coe_nonneg)
  have errorBound := finite_cell_error S T cell w (f ∘ codeValue) center ((K : ℝ) * rate ^ m) B
    (by simp [w, cardpos.ne']) (by intro x _; exact inv_nonneg.mpr cardpos.le)
    (fun x _ => bounded _) (by positivity) contained separate withinCell
  have cellMass (p : Fin m → SideForest × SideForest) : ∑ x ∈ cell p, w x = mass n p := by
    simp [w, mass, S, cell, 𝔖               , nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [cellMass] at errorBound
  refine errorBound.trans ?_
  have rem : 1 - ∑ p ∈ T, mass n p ≤ η := by linarith
  linarith [mul_le_mul_of_nonneg_left rem B0]

end PowerTowerRootCode

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.R_mo_324203_R1

open OMA.S_mo_324203

/-- The empirical cumulative probabilities converge on a dense set of cuts, and the number of
samples tends to infinity. -/
def H1 : Prop :=
  Tendsto (fun n => (sortedIntegrals n).length) atTop atTop ∧
  ∃ D : Set ℝ, Dense D ∧ ∃ cdf : ℝ → ℝ, ∀ u ∈ D,
    Tendsto (fun n => (((sortedIntegrals n).countP (fun x => decide (x ≤ u))) : ℝ) /
      (sortedIntegrals n).length) atTop (𝓝 (cdf u))

/-- Every nonempty open subinterval of the possible integral range retains positive empirical mass.
The difference of the two cumulative counts counts the interval open on the left. -/
def H2 : Prop :=
  ∀ a b : ℝ, 1/2 < a → a < b → b < 1 → ∃ δ > 0, ∀ᶠ n in atTop,
    δ ≤ (((sortedIntegrals n).countP (fun x => decide (x ≤ b))) : ℝ) / (sortedIntegrals n).length -
      (((sortedIntegrals n).countP (fun x => decide (x ≤ a))) : ℝ) / (sortedIntegrals n).length

theorem zz0v (n : ℕ) : (sortedIntegrals n).Pairwise (· ≤ ·) :=
  𝖉                      _ _

private theorem rank_le_cut {l : List ℝ} (ordered : l.Pairwise (· ≤ ·))
    {u : ℝ} {i : ℕ} (hi : i < l.length) :
    l[i] ≤ u ↔ i < l.countP (fun x => decide (x ≤ u)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨front, ordered⟩ := List.pairwise_cons.mp ordered
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      constructor
      · intro h
        exact List.countP_pos_iff.mpr ⟨a, 𝔐                 , decide_eq_true h⟩
      · contrapose!
        intro h
        rw [𝔴                       (by simp [not_le.mpr h]), 𝕢.mpr                  ]
        intro x hx
        simpa using not_le.mpr (h.trans_le (front x hx))
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hr := ih ordered hi'
      simp only [List.getElem_cons_succ]
      by_cases h : a ≤ u
      · rw [List.countP_cons_of_pos (p := fun x => decide (x ≤ u)) (decide_eq_true h)]
        exact hr.trans (by omega)
      · rw [𝔴                       (by simp [h])]
        have hnone : l.countP (fun x => decide (x ≤ u)) = 0 :=
          𝕢.mpr                   fun x hx => by
            simpa using not_le.mpr ((lt_of_not_ge h).trans_le (front x hx))
        rw [hnone] at hr ⊢
        simp_all

private theorem tower_value_bounds (t : Tower) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ≤ t.eval x ∧ t.eval x ≤ 1 := by
  induction t with
  | var => exact ⟨le_rfl, hx.2⟩
  | pow a b ha hb =>
    change x ≤ a.eval x ^ b.eval x ∧ a.eval x ^ b.eval x ≤ 1
    have apos := hx.1.trans_le ha.1
    have bpos := hx.1.trans_le hb.1
    constructor
    · apply ha.1.trans
      simpa only [𝔍            ] using 𝒳                                apos ha.2 hb.2
    · simpa only [𝓥             ] using 𝒳                                apos ha.2 bpos.le

private theorem eval_continuous (t : Tower) : ContinuousOn t.eval (Ioc (0 : ℝ) 1) := by
  induction t with
  | var => exact continuous_id.continuousOn
  | pow a b ha hb =>
    exact ha.rpow hb fun x hx => Or.inl (hx.1.trans_le (tower_value_bounds a hx).1).ne'

private theorem sample_bounds {n : ℕ} {u : ℝ} (hu : u ∈ sortedIntegrals n) :
    1/2 ≤ u ∧ u ≤ 1 := by
  classical
  simp only [sortedIntegrals, 𝖌                , 𝓦               , Œ             ] at hu
  obtain ⟨f, hf, rfl⟩ := hu
  have hf' : f ∈ S n := by
    unfold SFinset at hf
    split at hf
    · simpa only [𝓏                      ] using hf
    · simp at hf
  obtain ⟨t, _, rfl⟩ := hf'
  have heq : integral01 (fun x : Dom => t.eval x) = ∫ x in Ioc (0 : ℝ) 1, t.eval x := by
    unfold integral01
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [hx]
  rw [heq]
  have aeBounds : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ≤ t.eval x ∧ t.eval x ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
    exact tower_value_bounds t hx
  have hvar : IntegrableOn (fun x : ℝ => x) (Ioc 0 1) :=
    (continuous_id.intervalIntegrable (μ := volume) 0 1).1
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hint : IntegrableOn t.eval (Ioc (0 : ℝ) 1) := by
    apply hone.mono' ((eval_continuous t).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [aeBounds, ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
      with x hb hx
    simpa only [𝒱               , abs_of_nonneg (hx.1.le.trans hb.1)] using hb.2
  have hlow : (∫ x : ℝ in Ioc (0 : ℝ) 1, x) = 1/2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hupp : (∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  constructor
  · calc
      1/2 = (∫ x : ℝ in Ioc (0 : ℝ) 1, x) := hlow.symm
      _ ≤ _ := integral_mono_ae hvar hint (aeBounds.mono fun _ h => h.1)
  · calc
      _ ≤ (∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) :=
        integral_mono_ae hint hone (aeBounds.mono fun _ h => h.2)
      _ = 1 := hupp

private theorem graph_between_ranks {n : ℕ} {s : ℝ} (hn : 1 < (sortedIntegrals n).length)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    let L := sortedIntegrals n
    let i := ⌊s * ((L.length : ℝ) - 1)⌋₊
    i + 1 < L.length ∧ L.getD i 0 ≤ graph n s ∧ graph n s ≤ L.getD (i + 1) 0 := by
  dsimp only
  let L := sortedIntegrals n
  let p := s * ((L.length : ℝ) - 1)
  let i := ⌊p⌋₊
  have len : 1 < L.length := hn
  have lenR : 1 < (L.length : ℝ) := by exact_mod_cast len
  have hp0 : 0 ≤ p := mul_nonneg hs.1.le (sub_nonneg.mpr lenR.le)
  have hpos : p < (L.length : ℝ) - 1 := by
    exact mul_lt_of_lt_one_left (sub_pos.mpr lenR) hs.2
  have hcast : ((L.length - 1 : ℕ) : ℝ) = (L.length : ℝ) - 1 := by
    rw [𝕹            (by omega : 1 ≤ L.length), 𝕁           ]
  have hi : i < L.length - 1 := (Nat.floor_lt hp0).mpr (hcast ▸ hpos)
  have hi' : i + 1 < L.length := by omega
  have hi0 : i < L.length := by omega
  have ht0 : 0 ≤ p - (i : ℝ) := sub_nonneg.mpr (𝕸            hp0)
  have ht1 : p - (i : ℝ) ≤ 1 := by linarith [𝕠                    p]
  have hmono : L.getD i 0 ≤ L.getD (i + 1) 0 := by
    rw [𝒬                    _ _ hi0, 𝒬                    _ _ hi']
    exact List.pairwise_iff_getElem.mp (zz0v n) _ _ _ _ (by omega)
  have hg : graph n s =
      L.getD i 0 + (p - (i : ℝ)) * (L.getD (i + 1) 0 - L.getD i 0) := by
    unfold graph
    rw [if_neg (not_le_of_gt hn)]
    change L.getD i 0 + (p - (i : ℝ)) * (L.getD (i + 1) (L.getD i 0) - L.getD i 0) = _
    rw [𝒬                    _ _ hi', 𝒬                    _ 0 hi']
  change i + 1 < L.length ∧ L.getD i 0 ≤ graph n s ∧ graph n s ≤ L.getD (i + 1) 0
  rw [hg]
  refine ⟨hi', ?_, ?_⟩
  · linarith [mul_nonneg ht0 (sub_nonneg.mpr hmono)]
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hmono) ht1]

private theorem graph_brackets {n : ℕ} {s u δ : ℝ}
    (hn : 1 < (sortedIntegrals n).length) (hs : s ∈ Ioo (0 : ℝ) 1)
    (large : 2 ≤ δ * (sortedIntegrals n).length) :
    let L := sortedIntegrals n
    let fraction := (((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length)
    (fraction < s - δ → u < graph n s) ∧ (s + δ < fraction → graph n s ≤ u) := by
  dsimp only
  let L := sortedIntegrals n
  let p := s * ((L.length : ℝ) - 1)
  let i := ⌊p⌋₊
  let c := L.countP (fun x => decide (x ≤ u))
  have len : 1 < L.length := hn
  have lenR : 1 < (L.length : ℝ) := by exact_mod_cast len
  have hp0 : 0 ≤ p := mul_nonneg hs.1.le (sub_nonneg.mpr lenR.le)
  have lower : (i : ℝ) ≤ p := 𝕸            hp0
  have upper : p < (i : ℝ) + 1 := 𝕠                    p
  have ⟨hi', below, above⟩ := graph_between_ranks hn hs
  change i + 1 < L.length at hi'
  have hi : i < L.length := by omega
  change L.getD i 0 ≤ graph n s at below
  change graph n s ≤ L.getD (i + 1) 0 at above
  rw [𝒬                    _ _ hi] at below
  rw [𝒬                    _ _ hi'] at above
  change ((c : ℝ) / L.length < s - δ → u < graph n s) ∧
    (s + δ < (c : ℝ) / L.length → graph n s ≤ u)
  constructor
  · intro hm
    have hc := (div_lt_iff₀ (lt_trans zero_lt_one lenR)).mp hm
    have hci : c ≤ i := by
      have hreal : (c : ℝ) ≤ i := by
        dsimp [p] at upper
        change 2 ≤ δ * (L.length : ℝ) at large
        nlinarith [hs.2]
      exact_mod_cast hreal
    exact (lt_of_not_ge (fun h => (not_lt_of_ge hci) ((rank_le_cut (zz0v n) hi).mp h))).trans_le below
  · intro hm
    have hc := (lt_div_iff₀ (lt_trans zero_lt_one lenR)).mp hm
    have hci : i + 1 < c := by
      have hreal : (i : ℝ) + 1 < c := by
        dsimp [p] at lower
        change 2 ≤ δ * (L.length : ℝ) at large
        nlinarith [hs.1]
      exact_mod_cast hreal
    exact above.trans ((rank_le_cut (zz0v n) hi').mpr hci)

private theorem graph_edges (n : ℕ) :
    graph n 0 = (sortedIntegrals n).getD 0 0 ∧
      graph n 1 = (sortedIntegrals n).getD ((sortedIntegrals n).length - 1) 0 := by
  constructor
  · simp [graph]
  · unfold graph
    dsimp only
    split
    · have h : (sortedIntegrals n).length - 1 = 0 := by omega
      rw [h]
    · rename_i h
      have hl : 1 ≤ (sortedIntegrals n).length := by omega
      have hc : ((sortedIntegrals n).length - 1 : ℝ) = ((sortedIntegrals n).length - 1 : ℕ) := by
        rw [𝕹            hl, 𝕁           ]
      rw [one_mul, hc, Nat.floor_natCast, sub_self, zero_mul, add_zero]

private theorem rank_bounds {n i : ℕ} (hi : i < (sortedIntegrals n).length) :
    1/2 ≤ (sortedIntegrals n).getD i 0 ∧ (sortedIntegrals n).getD i 0 ≤ 1 := by
  rw [𝒬                    _ _ hi]
  exact sample_bounds (List.getElem_mem hi)

private theorem eventually_long (big : Tendsto (fun n => (sortedIntegrals n).length) atTop atTop) :
    ∀ᶠ n in atTop, 1 < (sortedIntegrals n).length :=
  big.eventually (eventually_gt_atTop 1)

private theorem endpoint_limits (big : Tendsto (fun n => (sortedIntegrals n).length) atTop atTop)
    (spread : H2) : Tendsto (fun n => graph n 0) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => graph n 1) atTop (𝓝 1) := by
  have long := eventually_long big
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [long] with n hn
      rw [(graph_edges n).1]
      exact ha.trans_le (rank_bounds (by omega : 0 < (sortedIntegrals n).length)).1
    · intro b hb
      obtain ⟨v, hv, vb⟩ := exists_between (lt_min hb (by norm_num : (1/2 : ℝ) < 1))
      obtain ⟨u, hu, uv⟩ := exists_between hv
      obtain ⟨δ, pos, mass⟩ := spread u v hu uv (vb.trans_le (min_le_right b 1))
      filter_upwards [long, mass] with n hn hm
      let L := sortedIntegrals n
      have hc : 0 < L.countP (fun x => decide (x ≤ v)) := by
        by_contra! h
        have hz : L.countP (fun x => decide (x ≤ v)) = 0 := by omega
        change δ ≤ ((L.countP (fun x => decide (x ≤ v))) : ℝ) / L.length -
          ((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length at hm
        rw [hz, Nat.cast_zero, zero_div] at hm
        have nonneg : 0 ≤ ((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length := by positivity
        linarith
      have h0 : 0 < L.length := by change 1 < L.length at hn; omega
      rw [(graph_edges n).1, 𝒬                    _ _ h0]
      exact ((rank_le_cut (zz0v n) h0).mpr hc).trans_lt (vb.trans_le (min_le_left b 1))
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨u, au, u1⟩ := exists_between (max_lt ha (by norm_num : (1/2 : ℝ) < 1))
      obtain ⟨v, uv, v1⟩ := exists_between u1
      obtain ⟨δ, pos, mass⟩ := spread u v ((le_max_right a _).trans_lt au) uv v1
      filter_upwards [long, mass] with n hn hm
      let L := sortedIntegrals n
      have last : L.length - 1 < L.length := by change 1 < L.length at hn; omega
      have len : 0 < (L.length : ℝ) := by exact_mod_cast (show 0 < L.length by omega)
      have hc : L.countP (fun x => decide (x ≤ u)) < L.length := by
        by_contra! h
        have hz : L.countP (fun x => decide (x ≤ u)) = L.length :=
          le_antisymm 𝕊                     h
        change δ ≤ ((L.countP (fun x => decide (x ≤ v))) : ℝ) / L.length -
          ((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length at hm
        rw [hz, div_self len.ne'] at hm
        have hle : ((L.countP (fun x => decide (x ≤ v))) : ℝ) / L.length ≤ 1 :=
          (div_le_one len).mpr (by exact_mod_cast (𝕊                     (l := L) (p := fun x => decide (x ≤ v))))
        linarith
      rw [(graph_edges n).2, 𝒬                    _ _ last]
      refine ((le_max_left a _).trans_lt au).trans (lt_of_not_ge ?_)
      intro h
      have contradicts := (rank_le_cut (zz0v n) last).mp h
      change L.length - 1 < L.countP (fun x => decide (x ≤ u)) at contradicts
      omega
    · intro b hb
      filter_upwards [long] with n hn
      rw [(graph_edges n).2]
      exact (rank_bounds (by omega : (sortedIntegrals n).length - 1 < (sortedIntegrals n).length)).2.trans_lt hb

private theorem interior_limits (convergence : H1) (spread : H2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ l : ℝ, Tendsto (fun n => graph n s) atTop (𝓝 l) := by
  obtain ⟨big, D, dense, cdf, hcdf⟩ := convergence
  let C := fun (n : ℕ) (u : ℝ) => (((sortedIntegrals n).countP (fun x => decide (x ≤ u))) : ℝ) /
    (sortedIntegrals n).length
  have law (u : ℝ) (hu : u ∈ D) : Tendsto (fun n => C n u) atTop (𝓝 (cdf u)) := hcdf u hu
  have long := eventually_long big
  have bounded : ∀ᶠ n in atTop, 1/2 ≤ graph n s ∧ graph n s ≤ 1 := by
    filter_upwards [long] with n hn
    obtain ⟨hi, hlow, hupp⟩ := graph_between_ranks hn hs
    exact ⟨(rank_bounds (by omega)).1.trans hlow, hupp.trans (rank_bounds hi).2⟩
  have bigR : Tendsto (fun n => ((sortedIntegrals n).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp big
  have enough (δ : ℝ) (pos : 0 < δ) : ∀ᶠ n in atTop, 2 ≤ δ * (sortedIntegrals n).length := by
    have hl := bigR.eventually (eventually_ge_atTop (2 / δ))
    filter_upwards [hl] with n hn
    simpa [mul_comm] using (div_le_iff₀ pos).mp hn
  refine tendsto_of_no_upcrossings dense ?_ ⟨1, bounded.mono fun _ h => h.2⟩
    ⟨1/2, bounded.mono fun _ h => h.1⟩
  intro u hu v hv uv both
  obtain ⟨someBelow, someAbove⟩ := both
  have uband : 1/2 < u := by
    obtain ⟨n, below, bound⟩ := (someBelow.and_eventually bounded).exists
    exact bound.1.trans_lt below
  have vband : v < 1 := by
    obtain ⟨n, above, bound⟩ := (someAbove.and_eventually bounded).exists
    exact above.trans_le bound.2
  have ulimit : s ≤ cdf u := by
    by_contra! h
    let δ := (s - cdf u) / 2
    have pos : 0 < δ := by dsimp [δ]; linarith
    have hcut : cdf u < s - δ := by dsimp [δ]; linarith
    have ev := (law u hu).eventually_lt_const hcut
    have after : ∀ᶠ n in atTop, u < graph n s := by
      filter_upwards [long, enough δ pos, ev] with n hn hlarge he
      exact (graph_brackets hn hs hlarge).1 he
    obtain ⟨_, a, b⟩ := (someBelow.and_eventually after).exists
    exact (lt_asymm a b)
  have vlimit : cdf v ≤ s := by
    by_contra! h
    let δ := (cdf v - s) / 2
    have pos : 0 < δ := by dsimp [δ]; linarith
    have hcut : s + δ < cdf v := by dsimp [δ]; linarith
    have ev := (law v hv).eventually_const_lt hcut
    have after : ∀ᶠ n in atTop, graph n s ≤ v := by
      filter_upwards [long, enough δ pos, ev] with n hn hlarge he
      exact (graph_brackets hn hs hlarge).2 he
    obtain ⟨_, a, b⟩ := (someAbove.and_eventually after).exists
    exact (not_lt_of_ge b a)
  obtain ⟨δ, pos, mass⟩ := spread u v uband uv vband
  have separated : δ ≤ cdf v - cdf u :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((law v hv).sub (law u hu)) mass
  linarith

/-- Weak limiting cut probabilities and positive mass in every interior interval force convergence
of the canonical polygonal graphs. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_324203.main := by
  intro convergence spread
  classical
  have ends := endpoint_limits convergence.1 spread
  have pointwise (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ l : ℝ, Tendsto (fun n => graph n s) atTop (𝓝 l) := by
    rcases eq_or_lt_of_le hs.1 with h₀ | h₀
    · subst s
      exact ⟨1/2, ends.1⟩
    rcases eq_or_lt_of_le hs.2 with h₁ | h₁
    · subst s
      exact ⟨1, ends.2⟩
    exact interior_limits convergence spread ⟨h₀, h₁⟩
  exact ⟨fun s => if hs : s ∈ Icc (0 : ℝ) 1 then (pointwise s hs).choose else 0,
    fun s hs => by simpa only [dif_pos hs] using (pointwise s hs).choose_spec⟩

end OMA.R_mo_324203_R1
open Finset Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203 CompactEmpiricalLaw

abbrev IntegralInterval := Icc (1 / 2 : ℝ) 1

private theorem family_nonempty {n : ℕ} (hn : n ≠ 0) : (codeFamily n).Nonempty := by
  obtain ⟨k, rfl⟩ := 𝒪                             hn
  apply 𝕫.mp              
  rw [code_card]
  exact PowerTowerCounting.zz0f k

private noncomputable def empiricalPMF (n : ℕ) : PMF IntegralInterval := by
  classical
  exact if h : (codeFamily n).Nonempty then (PMF.uniformOfFinset _ h).map codeValue
    else PMF.pure (codeValue 1)

/-- The probability law of the integral of a uniformly chosen distinct tower function. -/
noncomputable def empiricalMeasure (n : ℕ) : ProbabilityMeasure IntegralInterval :=
  ⟨(empiricalPMF n).toMeasure, inferInstance⟩

private theorem codeValue_measurable : Measurable codeValue := measurable_of_countable _

private theorem empiricalMeasure_map (n : ℕ) (hn : (codeFamily n).Nonempty) :
    (empiricalMeasure n : Measure IntegralInterval) =
      (PMF.uniformOfFinset (codeFamily n) hn).toMeasure.map codeValue := by
  classical
  change (empiricalPMF n).toMeasure = _
  rw [empiricalPMF, dif_pos hn]
  exact (PMF.toMeasure_map codeValue _ codeValue_measurable).symm

private theorem integral_empirical (n : ℕ) (hn : (codeFamily n).Nonempty)
    (f : IntegralInterval → ℝ) (hf : Continuous f) {B : ℝ} (bounded : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂(empiricalMeasure n : Measure IntegralInterval)) = codeMean f n := by
  let p := PMF.uniformOfFinset (codeFamily n) hn
  rw [empiricalMeasure_map n hn, integral_map codeValue_measurable.aemeasurable hf.aestronglyMeasurable]
  have integrable : Integrable (f ∘ codeValue) p.toMeasure :=
    Integrable.of_bound (measurable_of_countable (f ∘ codeValue)).aestronglyMeasurable B
      (Eventually.of_forall (fun k => by simpa [𝒱               ] using bounded (codeValue k)))
  change (∫ k, (f ∘ codeValue) k ∂p.toMeasure) = _
  rw [PMF.integral_eq_tsum p (f ∘ codeValue) integrable]
  rw [tsum_eq_sum (s := codeFamily n) (fun k hk => by
    change (PMF.uniformOfFinset (codeFamily n) hn k).toReal • f (codeValue k) = 0
    rw [PMF.uniformOfFinset_apply_of_notMem _ hk, 𝖜                  , zero_smul])]
  apply 𝒾                rfl
  intro k hk
  change (PMF.uniformOfFinset (codeFamily n) hn k).toReal • f (codeValue k) = _
  rw [PMF.uniformOfFinset_apply_of_mem _ hk, 𝖟                 , 𝓸                     , smul_eq_mul]

private theorem cutoff_card (n : ℕ) (u : ℝ) :
    ((codeFamily n).filter (fun k => codeIntegral k ≤ u)).card =
      (sortedIntegrals n).countP (fun x => decide (x ≤ u)) := by
  classical
  let eval (k : ℕ) (x : Dom) : ℝ := (representative k).eval x
  let sample := (codeFamily n).filter (fun k => codeIntegral k ≤ u)
  have injective : 𝕭         eval ↑sample := by
    intro a ha b hb eq
    obtain ⟨t, _, ht⟩ := mem_codeFamily.mp (𝒰.mp                 ha).1
    obtain ⟨s, _, hs⟩ := mem_codeFamily.mp (𝒰.mp                 hb).1
    have he := code_eq_of_eval_eq (fun x => congrFun eq x)
    rwa [zz00 ⟨t, ht⟩, zz00 ⟨s, hs⟩] at he
  have image : sample.image eval = (SFinset n).filter (fun f => integral01 f ≤ u) := by
    ext f
    rw [𝒯               , 𝒰                , mem_sample]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hk, hval⟩ := 𝒰.mp                 hk
      exact ⟨⟨representative k, zz01 hk, rfl⟩, hval⟩
    · rintro ⟨⟨t, ht, rfl⟩, hv⟩
      have same : eval (code t) = fun x : Dom => t.eval x := by
        funext x
        exact ((code_congr t _ (zz00 ⟨t, rfl⟩).symm).2 x.property.1).symm
      refine ⟨code t, 𝒰.mpr                 ⟨mem_codeFamily.mpr ⟨t, ht, rfl⟩, ?_⟩, same⟩
      change integral01 (eval (code t)) ≤ u
      rwa [same]
  rw [← 𝓀                          injective, image,
    ← 𝔳                   (p := fun x : ℝ => x ≤ u), sortedIntegrals, 𝕗               , 𝔱                  ]
  rfl

private theorem cutoff_empirical (n : ℕ) (hn : (codeFamily n).Nonempty) (u : ℝ) :
    ((empiricalMeasure n : Measure IntegralInterval) (Subtype.val ⁻¹' Iic u)).toReal =
      ((sortedIntegrals n).countP (fun x => decide (x ≤ u)) : ℝ) / (sortedIntegrals n).length := by
  classical
  have hI : MeasurableSet ((Subtype.val : IntegralInterval → ℝ) ⁻¹' Iic u) :=
    measurableSet_Iic.preimage continuous_subtype_val.measurable
  rw [empiricalMeasure_map n hn, Measure.map_apply codeValue_measurable hI,
    PMF.toMeasure_uniformOfFinset_apply hn _ (hI.preimage codeValue_measurable), Ā                 ]
  have hlen : (sortedIntegrals n).length = (codeFamily n).card := by
    rw [code_card]
    simp only [sortedIntegrals, 𝓾                   , 𝔊                ]
    rfl
  change ((((codeFamily n).filter (fun k => codeIntegral k ≤ u)).card : ℝ≥0∞)).toReal /
    (((codeFamily n).card : ℝ≥0∞)).toReal = _
  rw [𝓸                     , 𝓸                     , cutoff_card, hlen]

/-- The full empirical cutoff hypothesis follows from the adjacent tree-count ratio and the
value of the rooted-tree generating series at that ratio. -/
theorem empirical_hypothesis_of_counting {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card) atTop (𝓝 ρ))
    (series : ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              ρ ^ n = 1) :
    OMA.R_mo_324203_R1.H1 := by
  have norm : ∑' F : SideForest, forestWeight (𝒥              ρ) F = 1 :=
    (forest_weight_series _).trans series
  obtain ⟨ν, μlim⟩ := weak_of_cauchy_tests empiricalMeasure (fun f bounded lip => by
    obtain ⟨K, hK⟩ := lip
    obtain ⟨d, hd⟩ := bounded
    let B := max (d + |f (codeValue 1)|) 0
    have hb (x : IntegralInterval) : |f x| ≤ B := by
      have bound := hd x (codeValue 1)
      rw [𝓯           ] at bound
      have triangle := abs_add_le (f x - f (codeValue 1)) (f (codeValue 1))
      rw [sub_add_cancel] at triangle
      exact (triangle.trans (add_le_add_left bound _)).trans (le_max_left _ _)
    have equal : (fun n => ∫ x, f x ∂(empiricalMeasure n : Measure IntegralInterval)) =ᶠ[atTop]
        codeMean f := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact integral_empirical n (family_nonempty hn.ne') f hK.continuous hb
    unfold CauchySeq
    rw [Filter.map_congr equal]
    exact codeMean_cauchy ratio norm f hK B (le_max_right _ _) hb)
  obtain ⟨D, dense, cdf, hcdf⟩ := dense_convergent_cuts μlim continuous_subtype_val
  refine ⟨sample_count_tendsto, D, dense, cdf, fun u hu => (hcdf u hu).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact cutoff_empirical n (family_nonempty hn.ne') u

end PowerTowerRootCode


open Filter
open scoped Topology

namespace PowerTowerSpine

private noncomputable def count (r : ℝ) (n : ℕ) : ℕ := ⌈(r⁻¹) ^ n⌉₊

private theorem scaled_count_lower {x r : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x / r) ^ n ≤ (count r n : ℝ) * x ^ n := by
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil ((r⁻¹) ^ n)) (pow_nonneg hx n)
  simpa only [count, div_eq_mul_inv, mul_pow, mul_comm] using h

private theorem scaled_count_upper {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (n : ℕ) :
    (count r n : ℝ) * x ^ n ≤ (x / r) ^ n + x ^ n := by
  have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.mpr hr) n)).le
    (pow_nonneg hx n)
  calc
    (count r n : ℝ) * x ^ n ≤ ((r⁻¹) ^ n + 1) * x ^ n := h
    _ = (x / r) ^ n + x ^ n := by rw [div_eq_mul_inv, mul_pow]; ring

private theorem side_product_below {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hxr : x < r)
    (hx1 : x < 1) : Tendsto (fun n => x ^ ((count r n : ℝ) * x ^ n)) atTop (𝓝 1) := by
  have htop : Tendsto (fun n => (x / r) ^ n + x ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx.le hr.le) ((div_lt_one hr).mpr hxr)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1)
  have he : Tendsto (fun n => (count r n : ℝ) * x ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun _ => by positivity) (scaled_count_upper hx.le hr.le)
  simpa only [𝒩                , 𝓥             ] using
    (𝓉                            hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) 0).tendsto.comp he

private theorem side_product_above {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hrx : r < x)
    (hx1 : x < 1) : Tendsto (fun n => x ^ ((count r n : ℝ) * x ^ n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => (count r n : ℝ) * x ^ n) atTop atTop :=
    tendsto_atTop_mono (scaled_count_lower hx.le)
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hrx))
  have hlog : 𝒴        x < 0 := Real.log_neg hx hx1
  have hneg : Tendsto (fun n => 𝒴        x * ((count r n : ℝ) * x ^ n)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg hlog).mpr he
  simpa only [𝒩                , 𝓫                    hx] using 𝔷.comp                      hneg

/-- The two prescribed side forests create a step profile independently of the rest of the spine. -/
theorem threshold_limit {x r : ℝ} (hx : 0 < x) (hx1 : x < 1) (hr : 0 < r) (hne : x ≠ r)
    (tail : ℕ → ℝ) (htail : ∀ n, 0 ≤ tail n ∧ tail n ≤ 1) :
    Tendsto (fun n => x ^ ((x ^ ((count r n : ℝ) * x ^ n)) * (x ^ (x ^ n * tail n))))
      atTop (𝓝 (if x < r then x else 1)) := by
  have hexp : Tendsto (fun n => x ^ n * tail n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1)
      (fun n => mul_nonneg (pow_nonneg hx.le n) (htail n).1)
      (fun n => mul_le_of_le_one_right (pow_nonneg hx.le n) (htail n).2)
  have hchild : Tendsto (fun n => x ^ (x ^ n * tail n)) atTop (𝓝 1) := by
    simpa only [𝒩                , 𝓥             ] using
      (𝓉                            hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) 0).tendsto.comp hexp
  rcases lt_or_gt_of_ne hne with below | above
  · rw [if_pos below]
    simpa only [𝒩                , one_mul, 𝔍            ] using
      (𝓉                            hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) (1 * 1)).tendsto.comp
        ((side_product_below hx hr below hx1).mul hchild)
  · rw [if_neg above.not_gt]
    simpa only [𝒩                , zero_mul, 𝓥             ] using
      (𝓉                            hx.ne' : ContinuousAt (fun z : ℝ => x ^ z) (0 * 1)).tendsto.comp
        ((side_product_above hx hr above hx1).mul hchild)

end PowerTowerSpine

open MeasureTheory Set Filter
open scoped Topology

namespace PowerTowerPrefix

open OMA.S_mo_324203

private theorem eval_range (t : Tower) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ≤ t.eval x ∧ t.eval x ≤ 1 := by
  induction t with
  | var => exact ⟨le_rfl, hx.2⟩
  | pow a b ha hb =>
    change x ≤ a.eval x ^ b.eval x ∧ a.eval x ^ b.eval x ≤ 1
    have apos := hx.1.trans_le ha.1
    have bpos := hx.1.trans_le hb.1
    constructor
    · apply ha.1.trans
      simpa only [𝔍            ] using 𝒳                                apos ha.2 hb.2
    · simpa only [𝓥             ] using 𝒳                                apos ha.2 bpos.le

private theorem on_unit_continuous (t : Tower) : ContinuousOn t.eval (Ioc (0 : ℝ) 1) := by
  induction t with
  | var => exact continuous_id.continuousOn
  | pow a b ha hb =>
    exact ha.rpow hb fun x hx => Or.inl (hx.1.trans_le (eval_range a hx).1).ne'

private theorem prefix_integral_eq (t : Tower) :
    integral01 (fun x : Dom => t.eval x) = ∫ x in Ioc (0 : ℝ) 1, t.eval x := by
  unfold integral01
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [hx]

private theorem cut_integral {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ x in Ioc (0 : ℝ) 1, if x ≤ r then x else 1) = 1 - r + r ^ 2 / 2 := by
  let P := fun x : ℝ => if x ≤ r then x else 1
  have aeL : P =ᵐ[volume.restrict (Ioc 0 r)] fun x => x := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 r) measurableSet_Ioc] with x hx
    exact if_pos hx.2
  have aeR : P =ᵐ[volume.restrict (Ioc r 1)] fun _ => 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc r 1) measurableSet_Ioc] with x hx
    exact if_neg hx.1.not_ge
  have hL : IntegrableOn P (Ioc 0 r) :=
    (continuous_id.intervalIntegrable (μ := volume) 0 r).1.congr aeL.symm
  have hR : IntegrableOn P (Ioc r 1) := (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr aeR.symm
  calc
    (∫ x in Ioc (0 : ℝ) 1, P x) = (∫ x in Ioc (0 : ℝ) r, P x) + ∫ x in Ioc r 1, P x := by
      rw [← Ioc_union_Ioc_eq_Ioc hr.le hr1.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hL hR]
    _ = (∫ x in Ioc (0 : ℝ) r, x) + ∫ _ : ℝ in Ioc r 1, (1 : ℝ) :=
      congrArg₂ (· + ·) (integral_congr_ae aeL) (integral_congr_ae aeR)
    _ = 1 - r + r ^ 2 / 2 := by
      rw [← intervalIntegral.integral_of_le hr.le, integral_id,
        ← intervalIntegral.integral_of_le hr1.le, intervalIntegral.integral_const]
      simp
      ring

/-- The prefix integrals converge to the cut-profile area along every sequence of tails. -/
theorem prefix_integrals_tendsto {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (tails : ℕ → Tower) :
    Tendsto (fun j => integral01 (lift j (PowerTowerSpine.count r j) (fun x => (tails j).eval x)))
      atTop (𝓝 (1 - r + r ^ 2 / 2)) := by
  let towers := fun j => attach j (PowerTowerSpine.count r j) (tails j)
  have exact_form (j : ℕ) :
      lift j (PowerTowerSpine.count r j) (fun x => (tails j).eval x) = fun x : Dom => (towers j).eval x := by
    funext x
    exact (attach_eval j _ _ x.property.1.le).symm
  simp_rw [exact_form, prefix_integral_eq, ← cut_integral hr hr1]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun j => (on_unit_continuous (towers j)).aestronglyMeasurable measurableSet_Ioc
  · apply Eventually.of_forall
    intro j
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
    have hb := eval_range (towers j) hx
    simpa only [𝒱               , abs_of_nonneg (hx.1.le.trans hb.1)] using hb.2
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · have domain : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 := by
      simpa only [restrict_Ioo_eq_restrict_Ioc] using
        (ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo)
    filter_upwards [domain, (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne r] with x hx hne
    have h := PowerTowerSpine.threshold_limit hx.1 hx.2 hr hne (fun j => (tails j).eval x) (fun j =>
      let b := eval_range (tails j) (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx.2.le⟩)
      ⟨hx.1.le.trans b.1, b.2⟩)
    simp_rw [towers, attach_eval _ _ _ hx.1.le]
    simpa only [le_iff_lt_or_eq, hne, or_false] using h

/-- The convergence is uniform in the choice of finite tail. -/
theorem prefix_integrals_eventually {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ j in atTop, ∀ tail : Tower,
      |integral01 (lift j (PowerTowerSpine.count r j) (fun x => tail.eval x)) -
        (1 - r + r ^ 2 / 2)| < ε := by
  classical
  let P (j : ℕ) (t : Tower) : Prop :=
    |integral01 (lift j (PowerTowerSpine.count r j) (fun x => t.eval x)) -
      (1 - r + r ^ 2 / 2)| < ε
  change ∀ᶠ j in atTop, ∀ t, P j t
  by_contra h
  have bad : ∃ᶠ j in atTop, ∃ t : Tower, ¬ P j t :=
    (Filter.not_eventually.mp h).mono fun _ hj => not_forall.mp hj
  let tails (j : ℕ) : Tower := if hj : ∃ t : Tower, ¬ P j t then hj.choose else .var
  have contrary : ∃ᶠ j in atTop, ¬ P j (tails j) := by
    apply bad.mono
    intro j hj
    unfold tails
    rw [dif_pos hj]
    exact hj.choose_spec
  have ev := Metric.tendsto_nhds.mp (prefix_integrals_tendsto hr hr1 tails) ε pos
  obtain ⟨j, no, yes⟩ := (contrary.and_eventually ev).exists
  exact no (by simpa only [P, 𝓯           ] using yes)

/-- Every interior interval contains a fixed, injective prefix copy of every tower family. -/
theorem interval_prefix {a b : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b < 1) :
    ∃ j k : ℕ, ∀ n : ℕ,
      MapsTo (lift j k) (S n) {f ∈ S (n + ((k + 1) * (j + 1) + 1)) | integral01 f ∈ Ioo a b} ∧
      InjOn (lift j k) (S n) := by
  let mid := (a + b) / 2
  let e := (b - a) / 2
  let r := 1 - 𝓎         (2 * mid - 1)
  have he : 0 < e := by dsimp [e]; linarith
  have hmid0 : 0 < 2 * mid - 1 := by dsimp [mid]; linarith
  have hmid1 : 2 * mid - 1 < 1 := by dsimp [mid]; linarith
  have sq : (𝓎         (2 * mid - 1)) ^ 2 = 2 * mid - 1 := 𝔓            hmid0.le
  have r₀ : 0 < r := by
    dsimp [r]
    have hp := Real.sqrt_nonneg (2 * mid - 1)
    nlinarith
  have r₁ : r < 1 := by
    dsimp [r]
    linarith [Real.sqrt_pos.mpr hmid0]
  have area : 1 - r + r ^ 2 / 2 = mid := by
    dsimp [r]
    nlinarith
  obtain ⟨j, hj⟩ := (prefix_integrals_eventually r₀ r₁ e he).exists
  refine ⟨j, PowerTowerSpine.count r j, fun n => ⟨?_, lift_inj n j _⟩⟩
  intro f hf
  refine ⟨lift_maps n j _ hf, ?_⟩
  obtain ⟨t, _, rfl⟩ := hf
  have h := hj t
  rw [area, abs_lt] at h
  dsimp [mid, e] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end PowerTowerPrefix
open Set Filter
open scoped Topology

namespace PowerTowerPrefix

open OMA.S_mo_324203

private theorem finset_mem {n : ℕ} {f : Dom → ℝ} : f ∈ SFinset n ↔ f ∈ S n := by
  classical
  unfold SFinset
  rw [dif_pos (OMA.S_mo_324203.finite_S n), 𝓏                      ]

private theorem cut_count (m : ℕ) (u : ℝ) :
    (sortedIntegrals m).countP (fun x => decide (x ≤ u)) =
      ((SFinset m).filter (fun f => integral01 f ≤ u)).card := by
  rw [← 𝔳                   (p := fun x : ℝ => x ≤ u), sortedIntegrals, 𝕗               ,
    𝔱                  ]
  rfl

private theorem interval_count_add (m : ℕ) {a b : ℝ} (ab : a < b) :
    ((SFinset m).filter (fun f => integral01 f ≤ a)).card +
      ((SFinset m).filter (fun f => a < integral01 f ∧ integral01 f ≤ b)).card =
      ((SFinset m).filter (fun f => integral01 f ≤ b)).card := by
  classical
  let S₁ := (SFinset m).filter (fun f => integral01 f ≤ a)
  let S₂ := (SFinset m).filter (fun f => a < integral01 f ∧ integral01 f ≤ b)
  have disjoint : Disjoint S₁ S₂ := by
    apply 𝓨.mpr                   
    intro f h₁ h₂
    exact (not_lt_of_ge (𝒰.mp                 h₁).2) (𝒰.mp                 h₂).2.1
  have covers : S₁ ∪ S₂ = (SFinset m).filter (fun f => integral01 f ≤ b) := by
    ext f
    simp only [S₁, S₂, œ               , 𝒰                ]
    constructor
    · rintro (⟨hf, hu⟩ | ⟨hf, _, hu⟩)
      · exact ⟨hf, hu.trans ab.le⟩
      · exact ⟨hf, hu⟩
    · rintro ⟨hf, hu⟩
      by_cases hl : integral01 f ≤ a
      · exact Or.inl ⟨hf, hl⟩
      · exact Or.inr ⟨hf, lt_of_not_ge hl, hu⟩
  rw [← covers, 𝔚                             disjoint]

private theorem larger_family {a b : ℝ} (ha : 1/2 < a) (ab : a < b) (hb : b < 1) :
    ∃ k : ℕ, ∀ n : ℕ, (SFinset n).card ≤
      ((SFinset (n + k)).filter (fun f => a < integral01 f ∧ integral01 f ≤ b)).card := by
  classical
  obtain ⟨j, k, injects⟩ := interval_prefix ha ab hb
  refine ⟨(k + 1) * (j + 1) + 1, fun n => ?_⟩
  have inj := (injects n).2
  rw [← 𝓀                          (s := SFinset n) (f := lift j k)
    (show InjOn (lift j k) ↑(SFinset n) from fun _ hf _ hg he => inj (finset_mem.mp hf) (finset_mem.mp hg) he)]
  apply 𝓬                  
  intro f hf
  obtain ⟨g, hg, rfl⟩ := 𝒯.mp                hf
  obtain ⟨h, r₁, r₂⟩ := (injects n).1 (finset_mem.mp hg)
  exact 𝒰.mpr                 ⟨finset_mem.mpr h, r₁, r₂.le⟩

/-- The remaining counting input for positive interior mass is a positive, eventually uniform
lower bound on the ratio of tower counts at any fixed size difference. -/
theorem interval_mass_of_ratios
    (ratio : ∀ k : ℕ, ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ ((SFinset n).card : ℝ) / (SFinset (n + k)).card) : OMA.R_mo_324203_R1.H2 := by
  intro a b ha ab hb
  obtain ⟨k, embed⟩ := larger_family ha ab hb
  obtain ⟨δ, pos, mass⟩ := ratio k
  refine ⟨δ, pos, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp mass
  refine eventually_atTop.mpr ⟨N + k, fun m hm => ?_⟩
  have hk : (m - k) + k = m := by omega
  have ratioN := hN (m - k) (by omega)
  rw [hk] at ratioN
  have hcard := embed (m - k)
  rw [hk] at hcard
  have split := interval_count_add m ab
  have len : (sortedIntegrals m).length = (SFinset m).card := by
    simp only [sortedIntegrals, 𝓾                   , 𝔊                , 𝕳          ]
  rw [cut_count, cut_count, len, ← sub_div, ← split, 𝕂           , add_sub_cancel_left]
  exact ratioN.trans <| div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end PowerTowerPrefix
open Filter
open scoped ENNReal Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- Adjacent rooted-tree counts and the boundary value of their generating series
suffice for pointwise convergence of the canonical tower graphs. -/
theorem canonical_convergence_of_counting {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ))
    (series : ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              ρ ^ n = 1) :
    type_of% @OMA.S_mo_324203.main := by
  have r : Tendsto (fun n => ((SFinset n).card : ℝ) / (SFinset (n + 1)).card) atTop (𝓝 ρ) := by
    simpa only [code_card] using ratio
  have positive := FixedSizeRatios.positive_ratios
    (fun n => by exact_mod_cast PowerTowerCounting.zz0f n)
    (fun n => by exact_mod_cast PowerTowerCounting.zz0b n) r
  exact OMA.R_mo_324203_R1.main (empirical_hypothesis_of_counting ratio series)
    (PowerTowerPrefix.interval_mass_of_ratios positive)

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- Two distinct size-three extensions are possible once the continuation has at least three
vertices. They use either two leaves or a single two-vertex child beside the continuation. -/
theorem twice_count_le_count_add_three {n : ℕ} (hn : 3 ≤ n) :
    2 * (codeFamily n).card ≤ (codeFamily (n + 3)).card := by
  classical
  let t : Tower := .pow .var .var
  let P : List (Multiset ℕ) := [1 ::ₘ 1 ::ₘ 0]
  let Q : List (Multiset ℕ) := [code t ::ₘ 0]
  have vleaf : Valid 1 := ⟨.var, rfl⟩
  have vtwo : Valid (code t) := ⟨t, rfl⟩
  have sleaf : nodeSize 1 = 1 :=
    zz01 (mem_codeFamily.mpr ⟨.var, rfl, rfl⟩)
  have stwo : nodeSize (code t) = 2 :=
    zz01 (mem_codeFamily.mpr ⟨t, rfl, rfl⟩)
  have hp : ValidPrefix P := by simpa [ValidPrefix, P] using vleaf
  have hq : ValidPrefix Q := by simpa [ValidPrefix, Q] using vtwo
  have sp : prefixSize P = 3 := by simp [P, prefixSize, sleaf]
  have sq : prefixSize Q = 3 := by simp [Q, prefixSize, stwo]
  have smallP : ∀ F ∈ P, ∀ i ∈ F, nodeSize i < 3 := by simp [P, sleaf]
  have smallQ : ∀ F ∈ Q, ∀ i ∈ F, nodeSize i < 3 := by simp [Q, stwo]
  have distinct : P ≠ Q := by
    intro same
    have card := congrArg (List.map 𝕪            ) same
    simp [P, Q] at card
  have disjoint : Disjoint (prefixFamily P n) (prefixFamily Q n) := by
    refine 𝓨.mpr                    ?_
    intro r hr hr'
    obtain ⟨a, ha, rfl⟩ := 𝒯.mp                hr
    obtain ⟨b, hb, eq⟩ := 𝒯.mp                hr'
    obtain ⟨ta, _, hca⟩ := mem_codeFamily.mp ha
    obtain ⟨tb, _, hcb⟩ := mem_codeFamily.mp hb
    have sa : 3 ≤ nodeSize a := by simpa [nodeSize, zz01 ha] using hn
    have sb : 3 ≤ nodeSize b := by simpa [nodeSize, zz01 hb] using hn
    exact distinct (prefix_unique (P := P) (Q := Q) rfl hp hq ⟨ta, hca⟩ ⟨tb, hcb⟩
      sa sb smallP smallQ eq.symm).1
  have contained : prefixFamily P n ∪ prefixFamily Q n ⊆ codeFamily (n + 3) := by
    have hP := zz0s P hp n
    have hQ := zz0s Q hq n
    rw [sp, 𝕃           ] at hP
    rw [sq, 𝕃           ] at hQ
    exact Ł                   hP hQ
  have bound := 𝓬                   contained
  rwa [𝔚                             disjoint, prefix_card P hp, prefix_card Q hq, ← two_mul] at bound

theorem two_pow_le_count (k : ℕ) : 2 ^ k ≤ (codeFamily (3 + 3 * k)).card := by
  induction k with
  | zero =>
    simpa [code_card] using PowerTowerCounting.zz0f 2
  | succ k ih =>
    rw [pow_succ', Nat.mul_succ, ← 𝕶            ]
    exact (Nat.mul_le_mul_left 2 ih).trans (twice_count_le_count_add_three (by omega))

/-- Above the exponential bound from the two extensions, the tree series diverges. -/
theorem not_summable_counts {x : ℝ} (hx : 0 < x) (hlarge : 1 < 2 * x ^ 3) :
    ¬ Summable (fun n : ℕ => ((codeFamily n).card : ℝ) * x ^ n) := by
  intro sum
  have index_bound (k : ℕ) : k ≤ 3 + 3 * k := by omega
  have indices : Tendsto (fun k : ℕ => 3 + 3 * k) atTop atTop :=
    tendsto_atTop_mono index_bound tendsto_id
  have zero := sum.tendsto_atTop_zero.comp indices
  have growth : Tendsto (fun k : ℕ => x ^ 3 * (2 * x ^ 3) ^ k) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (pow_pos hx _)).mpr (tendsto_pow_atTop_atTop_of_one_lt hlarge)
  have lower (k : ℕ) :
      x ^ 3 * (2 * x ^ 3) ^ k ≤ ((codeFamily (3 + 3 * k)).card : ℝ) * x ^ (3 + 3 * k) := by
    rw [mul_pow, pow_add, pow_mul]
    have count : (2 : ℝ) ^ k ≤ ((codeFamily (3 + 3 * k)).card : ℝ) := by
      exact_mod_cast two_pow_le_count k
    calc
      x ^ 3 * (2 ^ k * (x ^ 3) ^ k) = 2 ^ k * (x ^ 3 * (x ^ 3) ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right count (by positivity)
  have unbounded := tendsto_atTop_mono lower growth
  exact not_tendsto_atTop_of_tendsto_nhds zero unbounded

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- Distinct one-step spine events give an upper bound on the boundary generating series. -/
theorem boundary_series_le_one {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) :
    ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              ρ ^ n ≤ 1 := by
  classical
  rw [← forest_weight_series, 𝓴                       ]
  refine iSup_le (fun T => ?_)
  let P (F : SideForest) := [F.1]
  have valid (F : SideForest) : ValidPrefix (P F) := by simpa [ValidPrefix, P] using F.property
  have ps (F : SideForest) : prefixSize (P F) = forestSize F := by simp [P, prefixSize, forestSize]
  let cell (n : ℕ) (F : SideForest) := prefixAtSize (P F) n
  let mass (n : ℕ) (F : SideForest) := ((cell n F).card : ℝ) / (codeFamily n).card
  have limits (F : SideForest) : Tendsto (fun n => mass n F) atTop (𝓝 (ρ ^ forestSize F)) := by
    let k := prefixSize (P F)
    apply (tendsto_add_atTop_iff_nat k).mp
    rw [← ps]
    simp only [mass, cell, prefixAtSize, show prefixSize (P F) = k from rfl, 𝕩                 ]
    exact prefix_frequency (P F) (valid F) ratio
  have sum_limit := tendsto_finsetSum T (fun F _ => limits F)
  have bound : ∀ᶠ n in atTop, ∑ F ∈ T, mass n F ≤ 1 := by
    filter_upwards [eventually_ge_atTop (2 * T.sup (fun F => prefixSize (P F)) + 1)] with n large
    have size_bound (F : SideForest) (hF : F ∈ T) : prefixSize (P F) ≤ T.sup (fun F => prefixSize (P F)) :=
      𝕯             (f := fun F => prefixSize (P F)) hF
    have contained (F : SideForest) (hF : F ∈ T) : cell n F ⊆ codeFamily n := by
      have h := size_bound F hF
      have eq : prefixSize (P F) + (n - prefixSize (P F)) = n := by omega
      simpa [cell, prefixAtSize, eq] using zz0s (P F) (valid F) (n - prefixSize (P F))
    have disjoint : (T : Set SideForest).PairwiseDisjoint (cell n) := by
      intro A hA B hB different
      change Disjoint (prefixAtSize (P A) n) (prefixAtSize (P B) n)
      apply prefix_at_size_disjoint (P := P A) (Q := P B) rfl (valid A) (valid B)
        (fun h => different (Subtype.ext (List.cons.inj h).1))
      have h := max_le (size_bound A hA) (size_bound B hB)
      omega
    have cards : ∑ F ∈ T, (cell n F).card ≤ (codeFamily n).card := by
      rw [← ŝ                   disjoint]
      exact 𝓬                   (Ş.mpr                     contained)
    have real_cards : ∑ F ∈ T, ((cell n F).card : ℝ) ≤ (codeFamily n).card := by exact_mod_cast cards
    dsimp only [mass]
    rw [← Ņ             ]
    exact div_le_one_of_le₀ real_cards (by positivity)
  have real_bound := le_of_tendsto sum_limit bound
  have ρ0 : 0 ≤ ρ := ge_of_tendsto ratio (Eventually.of_forall (fun n => by positivity))
  simp_rw [forestWeight, ← 𝓖                  ρ0]
  rw [← 𝓪                            (fun _ _ => by positivity), ← 𝓗                 ]
  exact 𝓐                        real_bound

end PowerTowerRootCode

open Filter Finset
open scoped Topology BigOperators

namespace TreeCriticality

/-- A nonnegative tree series with a subcritical boundary fixed point would converge beyond
its radius. It suffices to bound the finite size truncations by the exponential recursion. -/
theorem eq_one_of_truncations {r a : ℝ} {g : ℝ → ℝ} {term : ℝ → ℕ → ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hle : a ≤ 1) (hg : ContinuousAt g r)
    (fixed : r * 𝒜        (a + g r) = a)
    (nonneg : ∀ x > r, ∀ n, 0 ≤ term x n)
    (diverges : ∀ x > r, ¬ Summable (term x))
    (recurrence : ∀ᶠ x in 𝓝 r, ∀ N : ℕ,
      ∑ n ∈ 𝒢            (N + 1), term x n ≤
        x * 𝒜        ((∑ n ∈ 𝒢            N, term x n) + g x)) :
    a = 1 := by
  by_contra unequal
  have subcritical : a < 1 := lt_of_le_of_ne hle unequal
  let d := (1 - a) / 2
  have dpos : 0 < d := by dsimp [d]; linarith
  have gap : 0 < 1 - a - d := by dsimp [d]; linarith
  have Y : 0 < a + d := add_pos_of_nonneg_of_pos ha dpos
  have below : a < (a + d) * 𝒜        (-d) := by
    have low : 1 - d < 𝒜        (-d) := by
      convert Real.add_one_lt_exp (neg_ne_zero.mpr dpos.ne') using 1 <;> ring
    calc
      a < (a + d) * (1 - d) := by nlinarith [mul_pos dpos gap]
      _ < (a + d) * 𝒜        (-d) := mul_lt_mul_of_pos_left low Y
  have critical_bound : r * 𝒜        ((a + d) + g r) < a + d := by
    calc
      r * 𝒜        ((a + d) + g r) = a * 𝒜        d := by
        rw [show (a + d) + g r = (a + g r) + d by ring, 𝓣           , ← mul_assoc, fixed]
      _ < a + d := by
        have h := (div_lt_iff₀ (𝓆            (-d))).mpr below
        rwa [𝔵           , div_inv_eq_mul] at h
  have cg : ContinuousAt (fun x => a + d + g x) r := continuousAt_const.add hg
  have cb : ContinuousAt (fun x => x * 𝒜        ((a + d) + g x)) r :=
    continuousAt_id.mul (𝕟.continuousAt.comp                   cg)
  have neighborhood : ∀ᶠ x in 𝓝 r,
      x * 𝒜        ((a + d) + g x) < a + d ∧ ∀ N : ℕ,
      ∑ n ∈ 𝒢            (N + 1), term x n ≤
        x * 𝒜        ((∑ n ∈ 𝒢            N, term x n) + g x) :=
    (cb.eventually (gt_mem_nhds critical_bound)).and recurrence
  obtain ⟨x, hx, upper, recur⟩ := neighborhood.exists_gt
  have bounded (N : ℕ) : ∑ n ∈ 𝒢            N, term x n ≤ a + d := by
    induction N with
    | zero => simpa using Y.le
    | succ N ih =>
      exact (recur N).trans ((mul_le_mul_of_nonneg_left
        (𝓙.mpr               (add_le_add_left ih (g x))) (hr.trans hx.le)).trans upper.le)
  exact diverges x hx (summable_of_sum_range_le (nonneg x hx) bounded)

end TreeCriticality


open scoped ENNReal BigOperators

namespace MultisetGeneratingProduct

private theorem tsum_fin_functions (k : ℕ) (w : Fin k → ℕ → ℝ≥0∞) :
    (∑' p : Fin k → ℕ, ∏ i, w i (p i)) = ∏ i, ∑' n : ℕ, w i n := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    rw [← e.tsum_eq, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ]
    change (∑' p : ℕ × (Fin k → ℕ), w 0 (Fin.cons (α := fun _ => ℕ) p.1 p.2 0) *
      ∏ i : Fin k, w i.succ (Fin.cons (α := fun _ => ℕ) p.1 p.2 i.succ)) =
      (∑' n, w 0 n) * ∏ i : Fin k, ∑' n, w i.succ n
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [𝓓                  (f := fun p : ℕ × (Fin k → ℕ) =>
      w 0 p.1 * ∏ i : Fin k, w i.succ (p.2 i))]
    simp_rw [𝒶                    ]
    rw [𝓅                     , ih]

private theorem tsum_finite_functions {α : Type*} [Fintype α] (w : α → ℕ → ℝ≥0∞) :
    (∑' p : α → ℕ, ∏ i, w i (p i)) = ∏ i, ∑' n : ℕ, w i n := by
  classical
  let e := 𝖙                α
  let E : (α → ℕ) ≃ (Fin (𝔩            α) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  calc
    (∑' p : α → ℕ, ∏ i, w i (p i)) =
        ∑' p : Fin (𝔩            α) → ℕ, ∏ i, w (e.symm i) (p i) := by
      rw [← E.tsum_eq]
      congr 1
      funext p
      refine 𝕌                  e _ _ ?_
      intro i
      simp [E]
    _ = ∏ i : Fin (𝔩            α), ∑' n : ℕ, w (e.symm i) n := tsum_fin_functions _ _
    _ = ∏ i : α, ∑' n : ℕ, w i n := 𝕌                  e.symm _ _ fun _ => rfl

private theorem product_of_multiplicities {α M : Type*} [Fintype α] [DecidableEq α]
    [CommMonoid M] (w : α → M) (p : α →₀ ℕ) :
    (p.toMultiset.map w).prod = ∏ i : α, w i ^ p i := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index]
  · exact Finsupp.prod_fintype _ _ (by simp)
  · intro a
    exact pow_zero a
  · intro a b c
    exact pow_add a b c

/-- Summation over multisets on a finite alphabet factors into independent geometric sums. -/
theorem tsum_multiset_product {α : Type*} [Fintype α] (w : α → ℝ≥0∞) :
    (∑' m : Multiset α, (m.map w).prod) = ∏ i : α, (1 - w i)⁻¹ := by
  classical
  let E : (α → ℕ) ≃ Multiset α :=
    Finsupp.equivFunOnFinite.symm.trans 𝖄.symm.toEquiv                 
  rw [← E.tsum_eq]
  have weights (p : α → ℕ) : ((E p).map w).prod = ∏ i : α, w i ^ p i :=
    product_of_multiplicities w (Finsupp.equivFunOnFinite.symm p)
  simp_rw [weights, tsum_finite_functions, 𝖛                     ]

/-- View the multisets supported on a finset as multisets over its subtype. -/
def supportedEquiv {α : Type*} (s : Finset α) :
    Multiset s ≃ {m : Multiset α // ∀ x ∈ m, x ∈ s} where
  toFun m := ⟨m.map Subtype.val, fun x hx => by
    obtain ⟨y, _, rfl⟩ := 𝓦.mp                hx
    exact y.property⟩
  invFun m := m.1.pmap Subtype.mk m.property
  left_inv m := by
    apply 𝔨                      Subtype.val_injective
    rw [𝕆                , 𝔫                   ]
    exact 𝕡               _
  right_inv m := by
    apply Subtype.ext
    dsimp
    rw [𝕆                , 𝔫                   ]
    exact 𝕡               _

/-- The generating series for forests whose components lie in a fixed finset. -/
theorem tsum_supported_forest {α : Type*} (s : Finset α) (size : α → ℕ) (r : ℝ≥0∞) :
    (∑' m : {m : Multiset α // ∀ x ∈ m, x ∈ s}, r ^ (m.1.map size).sum) =
      ∏ i ∈ s, (1 - r ^ size i)⁻¹ := by
  classical
  rw [← (supportedEquiv s).tsum_eq, ← ŏ                 ]
  change (∑' m : Multiset s, r ^ ((m.map Subtype.val).map size).sum) =
    ∏ i : s, (1 - r ^ size i.val)⁻¹
  simp_rw [𝖏               ]
  have multiset_pow (m : Multiset s) :
      r ^ (m.map (size ∘ Subtype.val)).sum = (m.map (fun i => r ^ size i.val)).prod := by
    induction m using 𝓻                     with
    | empty => simp
    | cons i m ih =>
      simp only [𝓌                  ] at ih
      simp only [𝓁                , 𝓰                , 𝓮                 , 𝓌                  ,
        pow_add, ih]
  simp_rw [multiset_pow]
  exact tsum_multiset_product _

end MultisetGeneratingProduct

open Filter Finset Set
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- All allowable children of size strictly below the cutoff. -/
noncomputable def childTypes (N : ℕ) : Finset ℕ := (𝒢            N).biUnion codeFamily

theorem mem_childTypes {N k : ℕ} : k ∈ childTypes N ↔ Valid k ∧ nodeSize k < N := by
  classical
  rw [childTypes, 𝕙                 ]
  constructor
  · rintro ⟨n, hn, hk⟩
    obtain ⟨t, _, hcode⟩ := mem_codeFamily.mp hk
    exact ⟨⟨t, hcode⟩, (zz01 hk).trans_lt (𝔗.mp                hn)⟩
  · rintro ⟨valid, size⟩
    exact ⟨nodeSize k, 𝔗.mpr                size,
      mem_codeFamily.mpr ⟨representative k, rfl, zz00 valid⟩⟩

private theorem component_le_size {F : SideForest} {k : ℕ} (hk : k ∈ F.1) :
    nodeSize k < forestSize F := by
  have inside : nodeSize k ∈ F.1.map nodeSize := 𝓦.mpr                ⟨k, hk, rfl⟩
  have le := 𝔦                      (fun _ _ => 𝕝           _) (nodeSize k) inside
  unfold forestSize
  omega

/-- The generating series truncated at size N is bounded by the unrestricted multiset
construction on children of size less than N. -/
theorem truncated_tree_series_le_product (r : ℝ≥0∞) (N : ℕ) :
    (∑ n ∈ 𝒢            (N + 1), ((codeFamily n).card : ℝ≥0∞) * r ^ n) ≤
      r * ∏ k ∈ childTypes N, (1 - r ^ nodeSize k)⁻¹ := by
  classical
  let D := Σ n : ↑(𝒢            (N + 1)), ↑(codeFamily n)
  let forest (d : D) : SideForest := (forestFiberEquiv d.1 d.2).1
  have forest_size (d : D) : forestSize (forest d) = d.1 := (forestFiberEquiv d.1 d.2).2
  let image (d : D) : {m : Multiset ℕ // ∀ k ∈ m, k ∈ childTypes N} := ⟨(forest d).1, by
    intro k hk
    apply mem_childTypes.mpr
    have le := component_le_size hk
    have sn := 𝔗.mp                d.1.property
    rw [forest_size d] at le
    exact ⟨(forest d).property k hk, by omega⟩⟩
  have injective : 𝓒                  image := by
    intro a b eq
    have values := congrArg (fun m : {m : Multiset ℕ // ∀ k ∈ m, k ∈ childTypes N} => m.1) eq
    have heq : forest a = forest b := Subtype.ext values
    have hsize : a.1 = b.1 := Subtype.ext <| (forest_size a).symm.trans
      ((congrArg forestSize heq).trans (forest_size b))
    obtain ⟨i, t⟩ := a
    obtain ⟨j, u⟩ := b
    change i = j at hsize
    subst j
    have hu := (forestFiberEquiv i).injective (Subtype.ext heq)
    cases hu
    rfl
  have left_sum : (∑' d : D, r ^ (d.1 : ℕ)) =
      ∑ n ∈ 𝒢            (N + 1), ((codeFamily n).card : ℝ≥0∞) * r ^ n := by
    rw [𝔸                   (fun d : D => r ^ (d.1 : ℕ))]
    calc
      (∑' (a : ↑(𝒢            (N + 1))) (_b : ↑(codeFamily a)), r ^ (a : ℕ)) =
          ∑' a : ↑(𝒢            (N + 1)), ((codeFamily a).card : ℝ≥0∞) * r ^ (a : ℕ) := by
        apply tsum_congr
        intro a
        rw [tsum_fintype]
        simp [𝔖               , nsmul_eq_mul]
      _ = _ := 𝕍                   (𝒢            (N + 1))
        (fun n : ℕ => ((codeFamily n).card : ℝ≥0∞) * r ^ n)
  have equal (d : D) : r * r ^ ((image d).1.map nodeSize).sum = r ^ (d.1 : ℕ) := by
    rw [← pow_succ']
    have same := forest_size d
    unfold forestSize at same
    have eq : ((image d).1.map nodeSize).sum + 1 = (d.1 : ℕ) := by
      simpa only [image, 𝕃           ] using same
    rw [eq]
  rw [← MultisetGeneratingProduct.tsum_supported_forest, ← 𝒶                    , ← left_sum]
  simp_rw [← equal]
  exact 𝓊                                      injective _

end PowerTowerRootCode

open Filter
open scoped Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

/-- The nonnegative tree coefficient evaluated at a real argument. -/
noncomputable def treeTerm (x : ℝ) (n : ℕ) : ℝ := ((codeFamily n).card : ℝ) * x ^ n

private theorem zz06 (n : ℕ) : 0 < ((codeFamily (n + 1)).card : ℝ) := by
  rw [code_card]
  exact_mod_cast PowerTowerCounting.zz0f n

theorem ratio_limit_pos {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) : 0 < ρ :=
  FixedSizeRatios.limit_pos zz06
    (fun n => by rw [code_card]; exact_mod_cast PowerTowerCounting.zz0b n) ratio

private theorem normalized_terms_ratio {ρ x : ℝ} (hx : 0 < x)
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) :
    Tendsto (fun n => ‖treeTerm x (n + 1)‖ / ‖treeTerm x n‖) atTop (𝓝 (x / ρ)) := by
  have lim := (tendsto_const_nhds (x := x)).div ratio (ratio_limit_pos ratio).ne'
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨k, rfl⟩ := 𝒪                             hn.ne'
  have p := zz06 k
  have q := zz06 (k + 1)
  have nonneg (n : ℕ) : 0 ≤ treeTerm x n := by unfold treeTerm; positivity
  change x / (((codeFamily (k + 1)).card : ℝ) / (codeFamily (k + 1 + 1)).card) =
    ‖treeTerm x (k + 1 + 1)‖ / ‖treeTerm x (k + 1)‖
  rw [𝒱               , 𝒱               , abs_of_nonneg (nonneg _), abs_of_nonneg (nonneg _)]
  rw [treeTerm, treeTerm, pow_succ x (k + 1)]
  field_simp [hx.ne', p.ne', q.ne']

theorem tree_series_summable_below {ρ x : ℝ} (hx : 0 ≤ x) (hxr : x < ρ)
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) : Summable (treeTerm x) := by
  rcases hx.eq_or_lt with rfl | hx
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [treeTerm, zero_pow (show n ≠ 0 from by simpa using hn)]
  · apply summable_of_ratio_test_tendsto_lt_one
      ((div_lt_one (ratio_limit_pos ratio)).mpr hxr) ?_ (normalized_terms_ratio hx ratio)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨k, rfl⟩ := 𝒪                             hn.ne'
    exact (mul_pos (zz06 k) (pow_pos hx _)).ne'

theorem tree_series_not_summable_above {ρ x : ℝ} (hrx : ρ < x)
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) : ¬ Summable (treeTerm x) :=
  not_summable_of_ratio_test_tendsto_gt_one
    ((one_lt_div (ratio_limit_pos ratio)).mpr hrx)
    (normalized_terms_ratio ((ratio_limit_pos ratio).trans hrx) ratio)

theorem ratio_limit_lt_one {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) : ρ < 1 := by
  have bound : ρ ≤ 9 / 10 := by
    by_contra! h
    exact not_summable_counts (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)
      (tree_series_summable_below (by norm_num) h ratio)
  linarith

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

/-- Sums over the finite allowed children may be grouped by the size of the child. -/
theorem sum_childTypes_by_size {M : Type*} [AddCommMonoid M]
    (w : ℕ → M) (N : ℕ) :
    ∑ k ∈ childTypes N, w (nodeSize k) =
      ∑ n ∈ 𝒢            N, (codeFamily n).card • w n := by
  classical
  have separate : (↑(𝒢            N) : Set ℕ).PairwiseDisjoint codeFamily := by
    intro a _ b _ different
    refine 𝓨.mpr                    ?_
    intro k ha hb
    exact different ((zz01 ha).symm.trans (zz01 hb))
  rw [childTypes, 𝕘                  separate]
  apply 𝒾                rfl
  intro n _
  calc
    ∑ k ∈ codeFamily n, w (nodeSize k) = ∑ _k ∈ codeFamily n, w n :=
      𝒾                rfl (fun k hk => congrArg w (zz01 hk))
    _ = _ := 𝔖                _

/-- Allowing larger children exhausts every finite side forest. -/
theorem tree_series_eq_iSup_forest_products (r : ℝ≥0∞) :
    (∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * r ^ n) =
      ⨆ N : ℕ, r * ∏ k ∈ childTypes N, (1 - r ^ nodeSize k)⁻¹ := by
  classical
  rw [← forest_weight_series]
  let R (N : ℕ) := {m : Multiset ℕ // ∀ k ∈ m, k ∈ childTypes N}
  let toSide (N : ℕ) (F : R N) : SideForest :=
    ⟨F.1, fun k hk => (mem_childTypes.mp (F.2 k hk)).1⟩
  have product_eq (N : ℕ) : r * ∏ k ∈ childTypes N, (1 - r ^ nodeSize k)⁻¹ =
      ∑' F : R N, forestWeight r (toSide N F) := by
    rw [← MultisetGeneratingProduct.tsum_supported_forest, ← 𝒶                    ]
    apply tsum_congr
    intro F
    simp [forestWeight, forestSize, toSide, pow_add, mul_comm]
  simp_rw [product_eq]
  apply le_antisymm
  · rw [𝓴                       ]
    refine iSup_le (fun T => ?_)
    let N := T.sup forestSize
    let restrict (F : T) : R N := ⟨F.1.1, by
      intro k hk
      apply mem_childTypes.mpr
      refine ⟨F.1.2 k hk, (component_le_size hk).trans_le ?_⟩
      exact 𝕯             (f := forestSize) F.2⟩
    have comp (F : T) : toSide N (restrict F) = F := rfl
    have inj : 𝓒                  restrict := by
      intro F G same
      exact Subtype.ext ((comp F).symm.trans ((congrArg (toSide N) same).trans (comp G)))
    have bound := 𝓊                                      inj (forestWeight r ∘ toSide N)
    simp only [𝓌                  , comp, 𝕍                  ] at bound
    exact bound.trans (le_iSup (fun n => ∑' F : R n, forestWeight r (toSide n F)) N)
  · refine iSup_le (fun N => 𝓊                                      ?_ (forestWeight r))
    intro F G same
    have values := congrArg (fun S : SideForest => S.1) same
    exact Subtype.ext values

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

open OMA.S_mo_324203

private theorem zz09 : codeFamily 0 = ∅ := by
  apply ř.mpr                                
  intro k hk
  obtain ⟨t, hs, _⟩ := mem_codeFamily.mp hk
  exact (Nat.ne_of_gt (OMA.S_mo_324203.size_pos t)) hs

private theorem nodeSize_positive (k : ℕ) : 0 < nodeSize k := by
  exact OMA.S_mo_324203.size_pos (representative k)

/-- The terms of the logarithm of the forest product beyond the linear term in each child weight. -/
noncomputable def logTailTerm (x : ℝ) (n : ℕ) : ℝ :=
  ((codeFamily n).card : ℝ) * (-𝒴        (1 - x ^ n) - x ^ n)

noncomputable def treeLogTail (x : ℝ) : ℝ := ∑' n : ℕ, logTailTerm x n

private theorem log_remainder_bounds {t : ℝ} (h1 : t < 1) :
    0 ≤ -𝒴        (1 - t) - t ∧ -𝒴        (1 - t) - t ≤ t ^ 2 / (1 - t) := by
  have pos : 0 < 1 - t := sub_pos.mpr h1
  constructor
  · have low := 𝓲                          pos
    linarith
  · have up := 𝓲                          (inv_pos.mpr pos)
    rw [Real.log_inv] at up
    refine (sub_le_sub_right up t).trans_eq ?_
    field_simp [pos.ne']
    <;> ring

private theorem logTailTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    0 ≤ logTailTerm x n := by
  by_cases hn : n = 0
  · simp [hn, logTailTerm, zz09]
  · exact mul_nonneg (by positivity)
      (log_remainder_bounds (pow_lt_one₀ hx h1 hn)).1

private theorem tail_majorant {u x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u < 1) (n : ℕ) :
    ‖logTailTerm x n‖ ≤ (1 - u)⁻¹ * treeTerm (u ^ 2) n := by
  have hu0 := hx.trans hxu
  rw [𝒱               , abs_of_nonneg (logTailTerm_nonneg hx (hxu.trans_lt hu) n)]
  by_cases hn : n = 0
  · simp [hn, logTailTerm, zz09, treeTerm]
  have hx1 := hxu.trans_lt hu
  have power_small : x ^ n ≤ u := by
    obtain ⟨k, rfl⟩ := 𝒪                             hn
    rw [pow_succ]
    exact (mul_le_of_le_one_left hx (pow_le_one₀ hx hx1.le)).trans hxu
  have power_sq : (x ^ n) ^ 2 ≤ (u ^ 2) ^ n := by
    rw [← pow_mul, 𝕷           , pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg x) (pow_le_pow_left₀ hx hxu 2) n
  have upper := (log_remainder_bounds (pow_lt_one₀ hx hx1 hn)).2
  have strengthen : (x ^ n) ^ 2 / (1 - x ^ n) ≤ (u ^ 2) ^ n / (1 - u) :=
    div_le_div₀ (by positivity) power_sq (by linarith) (by linarith)
  unfold logTailTerm treeTerm
  calc
    _ ≤ ((codeFamily n).card : ℝ) * ((u ^ 2) ^ n / (1 - u)) :=
      mul_le_mul_of_nonneg_left (upper.trans strengthen) (by positivity)
    _ = _ := by ring

/-- The non-linear logarithm series converges uniformly on an interval up to u when the original
series converges at u squared. -/
theorem zz0g {u x : ℝ} (hu : u < 1) (hx : 0 ≤ x) (hxu : x ≤ u)
    (series : Summable (treeTerm (u ^ 2))) : Summable (logTailTerm x) :=
  (series.mul_left ((1 - u)⁻¹)).of_norm_bounded (fun n => tail_majorant hx hxu hu n)

theorem treeLogTail_continuousOn {u : ℝ} (hu : u < 1) (series : Summable (treeTerm (u ^ 2))) :
    ContinuousOn treeLogTail (Ioo 0 u) := by
  apply continuousOn_tsum (u := fun n => (1 - u)⁻¹ * treeTerm (u ^ 2) n)
    ?_ (series.mul_left _) (fun n x hx => tail_majorant hx.1.le hx.2.le hu n)
  intro n
  by_cases hn : n = 0
  · simp [hn, logTailTerm, zz09, continuousOn_const]
  have power : ContinuousOn (fun x : ℝ => x ^ n) (Ioo 0 u) := (continuous_id.pow n).continuousOn
  have den : ContinuousOn (fun x : ℝ => 1 - x ^ n) (Ioo 0 u) := continuousOn_const.sub power
  have logarithm := den.log (fun x hx =>
    (sub_pos.mpr (pow_lt_one₀ hx.1.le (hx.2.trans hu) hn)).ne')
  exact continuousOn_const.mul (logarithm.neg.sub power)

/-- Finite forest products are real exponentials of the truncated linear and logarithmic terms. -/
theorem forest_product_as_exp {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    𝒥              x * ∏ k ∈ childTypes N, (1 - 𝒥              x ^ nodeSize k)⁻¹ =
      𝒥              (x * 𝒜        (∑ n ∈ 𝒢            N, (treeTerm x n + logTailTerm x n))) := by
  classical
  have logs :
      (∑ k ∈ childTypes N, -𝒴        (1 - x ^ nodeSize k)) =
        ∑ n ∈ 𝒢            N, (treeTerm x n + logTailTerm x n) := by
    rw [sum_childTypes_by_size (fun n => -𝒴        (1 - x ^ n)) N]
    apply 𝒾                rfl
    intro n _
    rw [nsmul_eq_mul]
    unfold treeTerm logTailTerm
    ring
  rw [𝔅                  hx, ← logs, 𝕵           ,
    ć                             (fun _ _ => (𝓆            _).le)]
  congr 1
  refine Ŏ                 rfl (fun k _ => ?_)
  have hp := nodeSize_positive k
  have ht := sub_pos.mpr (pow_lt_one₀ hx h1 hp.ne')
  rw [𝔵           , 𝔶            ht, Č                         ht,
    Ć                  1 (pow_nonneg hx _), 𝓗                 , 𝓖                  hx]

/-- Every finite partial sum is bounded by the exponential recurrence with the full log tail. -/
theorem zz0x {u x : ℝ} (hu : u < 1) (hx : 0 ≤ x) (hxu : x ≤ u)
    (series : Summable (treeTerm (u ^ 2))) (N : ℕ) :
    ∑ n ∈ 𝒢            (N + 1), treeTerm x n ≤
      x * 𝒜        ((∑ n ∈ 𝒢            N, treeTerm x n) + treeLogTail x) := by
  have h1 := hxu.trans_lt hu
  have bound := truncated_tree_series_le_product (𝒥              x) N
  rw [forest_product_as_exp hx h1] at bound
  rw [← ċ                            (by positivity)]
  have convert_sum : 𝒥              (∑ n ∈ 𝒢            (N + 1), treeTerm x n) =
      ∑ n ∈ 𝒢            (N + 1), ((codeFamily n).card : ℝ≥0∞) * 𝒥              x ^ n := by
    rw [𝓪                            (fun n _ => by unfold treeTerm; positivity)]
    simp [treeTerm, 𝔅                  (𝕱               _), 𝓖                  hx]
  rw [convert_sum]
  refine bound.trans (𝓐                        (mul_le_mul_of_nonneg_left (𝓙.mpr               ?_) hx))
  rw [𝔬                     , treeLogTail]
  exact add_le_add_right ((zz0g hu hx hxu series).sum_le_tsum _
    (fun n _ => logTailTerm_nonneg hx h1 n)) _

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

private theorem zz03 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ treeTerm x n := by
  unfold treeTerm
  positivity

private theorem ofReal_treeTerm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    𝒥              (treeTerm x n) = ((codeFamily n).card : ℝ≥0∞) * 𝒥              x ^ n := by
  simp [treeTerm, 𝔅                  (𝕱               _), 𝓖                  hx]

private theorem zz0p {x : ℝ} (hx : 0 ≤ x) (s : Summable (treeTerm x)) :
    𝒥              (∑' n, treeTerm x n) =
      ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              x ^ n := by
  rw [Ą                             (zz03 hx) s]
  exact tsum_congr (ofReal_treeTerm hx)

private theorem zz04 {ρ : ℝ} (hρ : 0 ≤ ρ)
    (bound : ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              ρ ^ n ≤ 1) :
    Summable (treeTerm ρ) := by
  have finite : (∑' n, 𝒥              (treeTerm ρ n)) ≠ ∞ := by
    simp_rw [ofReal_treeTerm hρ]
    exact ne_top_of_le_ne_top 𝓔                  bound
  simpa only [𝓧                     (zz03 hρ _)] using Ă                       finite

private theorem zz0j {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1)
    (s : Summable (treeTerm x)) (t : Summable (logTailTerm x)) :
    x * 𝒜        ((∑' n, treeTerm x n) + treeLogTail x) = ∑' n, treeTerm x n := by
  let A := ∑' n, treeTerm x n
  let S (N : ℕ) := ∑ n ∈ 𝒢            N, (treeTerm x n + logTailTerm x n)
  have lim : Tendsto S atTop (𝓝 (A + treeLogTail x)) := by
    have a := s.hasSum.tendsto_sum_nat
    have b := t.hasSum.tendsto_sum_nat
    simpa [S, A, treeLogTail, 𝔬                     ] using a.add b
  have e := (𝕟.tendsto                   _).comp lim
  have e' : Tendsto (fun n => 𝒥              (x * 𝒜        (S n))) atTop
      (𝓝 (𝒥              (x * 𝒜        (A + treeLogTail x)))) :=
    (Ē.tendsto                         _).comp (tendsto_const_nhds.mul e)
  have mono : Monotone (fun n => 𝒥              (x * 𝒜        (S n))) := by
    intro m n h
    apply 𝓐                        (mul_le_mul_of_nonneg_left (𝓙.mpr               ?_) hx)
    exact 𝔂                                     (ŉ                 h) (fun k _ _ =>
      add_nonneg (zz03 hx k) (logTailTerm_nonneg hx h1 k))
  have eq := iSup_eq_of_tendsto mono e'
  dsimp only [S] at eq
  simp_rw [← forest_product_as_exp hx h1] at eq
  rw [← tree_series_eq_iSup_forest_products, ← zz0p hx s] at eq
  have real_eq := congrArg 𝔞              eq.symm
  simpa only [𝓧                     (mul_nonneg hx (𝓆            _).le),
    𝓧                     (tsum_nonneg (zz03 hx))] using real_eq

/-- The generating series equals one at the limiting ratio. Only the existence of the adjacent
count ratio remains as an enumeration input. -/
theorem tree_series_normalized_of_ratio {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) :
    ∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              ρ ^ n = 1 := by
  have hp := ratio_limit_pos ratio
  have hl := ratio_limit_lt_one ratio
  have bound := boundary_series_le_one ratio
  have s := zz04 hp.le bound
  let a := ∑' n, treeTerm ρ n
  have ha : 0 ≤ a := tsum_nonneg (zz03 hp.le)
  have hale : a ≤ 1 := Ċ.mp                     ((zz0p hp.le s).trans_le bound)
  have under : ρ < 𝓎         ρ := by
    apply (Real.lt_sqrt hp.le).mpr
    nlinarith [mul_pos hp (sub_pos.mpr hl)]
  obtain ⟨u, hlu, hur⟩ := exists_between under
  have hu0 := hp.trans hlu
  have square : u ^ 2 < ρ := by
    have enlarged := pow_lt_pow_left₀ hur hu0.le (by decide : (2 : ℕ) ≠ 0)
    rwa [𝔓            hp.le] at enlarged
  have hu : u < 1 := by nlinarith
  have t := tree_series_summable_below (sq_nonneg u) square ratio
  have tails := zz0g hu hp.le hlu.le t
  have fixed := zz0j hp.le hl s tails
  have neigh : Ioo (0 : ℝ) u ∈ 𝓝 ρ := isOpen_Ioo.mem_nhds ⟨hp, hlu⟩
  have cont := (treeLogTail_continuousOn hu t ρ ⟨hp, hlu⟩).continuousAt neigh
  have recurrence : ∀ᶠ x in 𝓝 ρ, ∀ N : ℕ,
      ∑ n ∈ 𝒢            (N + 1), treeTerm x n ≤
        x * 𝒜        ((∑ n ∈ 𝒢            N, treeTerm x n) + treeLogTail x) := by
    have near : ∀ᶠ x in 𝓝 ρ, x ∈ Ioo (0 : ℝ) u := neigh
    filter_upwards [near] with x hx N
    exact zz0x hu hx.1.le hx.2.le t N
  have state := TreeCriticality.eq_one_of_truncations hp.le ha hale cont fixed
    (fun x hx n => zz03 (hp.trans hx).le n)
    (fun x hx => tree_series_not_summable_above hx ratio) recurrence
  rw [← zz0p hp.le s, show ∑' n, treeTerm ρ n = 1 from state, 𝓗                 ]

theorem canonical_convergence_of_adjacent_ratio {ρ : ℝ}
    (ratio : Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card)
      atTop (𝓝 ρ)) : type_of% @OMA.S_mo_324203.main :=
  canonical_convergence_of_counting ratio (tree_series_normalized_of_ratio ratio)

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal BigOperators Topology

namespace PowerTowerRootCode

/-- The nonnegative real radius of summability of the rooted-tree counting series. -/
noncomputable def treeRadius : ℝ := sSup {x : ℝ | 0 ≤ x ∧ Summable (treeTerm x)}

private theorem eighth_summable : Summable (treeTerm (1 / 8)) := by
  apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
    (zz03 (by norm_num))
  intro n
  have bound : ((codeFamily n).card : ℝ) ≤ 4 ^ n := by
    rw [code_card]
    exact_mod_cast PowerTowerCounting.zz0b n
  calc
    treeTerm (1 / 8) n ≤ 4 ^ n * (1 / 8 : ℝ) ^ n := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem tree_radius_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ Summable (treeTerm x)} := by
  refine ⟨9/10, ?_⟩
  intro x hx
  by_contra! h
  have hx0 := (by norm_num : (0 : ℝ) < 9/10).trans h
  have p := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/10) h.le 3
  exact not_summable_counts hx0 (by nlinarith) hx.2

private theorem tree_radius_pos : 0 < treeRadius := by
  have b : (1 / 8 : ℝ) ≤ treeRadius :=
    le_csSup tree_radius_bdd ⟨by norm_num, eighth_summable⟩
  linarith

private theorem zz0o : treeRadius < 1 := by
  have b : treeRadius ≤ (9 / 10 : ℝ) := csSup_le
    ⟨1/8, by norm_num, eighth_summable⟩ (fun x hx => by
      by_contra! h
      have p := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/10) h.le 3
      exact not_summable_counts ((by norm_num : (0 : ℝ) < 9/10).trans h) (by nlinarith) hx.2)
  linarith

theorem zz02 {x : ℝ} (hx : 0 ≤ x) (hxr : x < treeRadius) :
    Summable (treeTerm x) := by
  have nonempty : {y : ℝ | 0 ≤ y ∧ Summable (treeTerm y)}.Nonempty :=
    ⟨1/8, by norm_num, eighth_summable⟩
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup nonempty hxr
  exact hy.2.of_nonneg_of_le (zz03 hx) (fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le n) (by positivity))

theorem zz0e {x : ℝ} (hxr : treeRadius < x) :
    ¬ Summable (treeTerm x) := fun hs =>
  not_lt_of_ge (le_csSup tree_radius_bdd ⟨(tree_radius_pos.trans hxr).le, hs⟩) hxr

private theorem log_remainder_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    -𝒴        (1 - a) - a ≤ -𝒴        (1 - b) - b := by
  have p := sub_pos.mpr (hab.trans_lt hb)
  have q := sub_pos.mpr hb
  have bound := 𝓲                          (div_pos q p)
  rw [𝕴            q.ne' p.ne'] at bound
  have frac : (1 - b) / (1 - a) - 1 ≤ a - b := by
    have le : (1 - b) / (1 - a) ≤ 1 + (a - b) := by
      apply (div_le_iff₀ p).mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]
    linarith
  linarith

private theorem treeLogTail_mono {u x y : ℝ} (hu : u < 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hyu : y ≤ u)
    (series : Summable (treeTerm (u ^ 2))) : treeLogTail x ≤ treeLogTail y := by
  apply (zz0g hu hx (hxy.trans hyu) series).tsum_le_tsum _
    (zz0g hu (hx.trans hxy) hyu series)
  intro n
  by_cases hn : n = 0
  · simp [hn, logTailTerm, zz09]
  · unfold logTailTerm
    exact mul_le_mul_of_nonneg_left
      (log_remainder_mono (pow_nonneg hx _) (pow_le_pow_left₀ hx hxy _)
        (pow_lt_one₀ (hx.trans hxy) (hyu.trans_lt hu) hn)) (by positivity)

private theorem exp_boundary_max {a : ℝ} : a * 𝒜        (-a) ≤ 𝒜        (-1) := by
  have h := Real.add_one_le_exp (a - 1)
  have upper : a ≤ 𝒜        (a - 1) := by linarith
  calc
    a * 𝒜        (-a) ≤ 𝒜        (a - 1) * 𝒜        (-a) :=
      mul_le_mul_of_nonneg_right upper (𝓆            _).le
    _ = _ := by rw [← 𝓣           , show a - 1 + -a = -1 by ring]

private theorem tree_truncation_le_one_below {u x : ℝ} (hru : treeRadius < u) (hu : u < 1)
    (hx : 0 ≤ x) (hxr : x < treeRadius) (series : Summable (treeTerm (u ^ 2))) (N : ℕ) :
    ∑ n ∈ 𝒢            N, treeTerm x n ≤ 1 := by
  obtain ⟨y, hxy, hyr⟩ := exists_between hxr
  have hy := hx.trans hxy.le
  let a := ∑' n, treeTerm y n
  have fixed : y * 𝒜        (a + treeLogTail y) = a :=
    zz0j hy (hyr.trans zz0o) (zz02 hy hyr)
      (zz0g hu hy (hyr.trans hru).le series)
  have hbound : y * 𝒜        (treeLogTail y) ≤ 𝒜        (-1) := calc
    y * 𝒜        (treeLogTail y) =
        y * (𝒜        (a + treeLogTail y) * 𝒜        (-a)) := by
      rw [← 𝓣           , show a + treeLogTail y + -a = treeLogTail y by ring]
    _ = a * 𝒜        (-a) := by rw [← mul_assoc, fixed]
    _ ≤ _ := exp_boundary_max
  have hxbound : x * 𝒜        (treeLogTail x) ≤ 𝒜        (-1) :=
    (mul_le_mul hxy.le (𝓙.mpr               (treeLogTail_mono hu hx hxy.le (hyr.trans hru).le series))
      (𝓆            _).le hy).trans hbound
  have barrier : x * 𝒜        (1 + treeLogTail x) ≤ 1 := by
    rw [add_comm, 𝓣           , ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hxbound (𝓆            _).le).trans_eq
      (by rw [← 𝓣           ]; norm_num)
  induction N with
  | zero => simp
  | succ N ih =>
    exact (zz0x hu hx (hxr.trans hru).le series N).trans
      ((mul_le_mul_of_nonneg_left (𝓙.mpr               (add_le_add_left ih _)) hx).trans barrier)

/-- The positive boundary value of the rooted-tree generating series is 1, independently of
the existence of the adjacent count ratio. -/
theorem tree_series_normalized_at_radius :
    (∑' n : ℕ, ((codeFamily n).card : ℝ≥0∞) * 𝒥              treeRadius ^ n) = 1 := by
  let r := treeRadius
  have rp : 0 < r := tree_radius_pos
  have r1 : r < 1 := zz0o
  have under : r < 𝓎         r := 𝕄.mpr                     ⟨rp.ne', r1⟩
  obtain ⟨u, hru, hus⟩ := exists_between under
  have up := rp.trans hru
  have square : u ^ 2 < r := by
    have h := pow_lt_pow_left₀ hus up.le (by decide : (2 : ℕ) ≠ 0)
    rwa [𝔓            rp.le] at h
  have u1 : u < 1 := by nlinarith
  have t := zz02 (sq_nonneg u) square
  have bounds (N : ℕ) : ∑ n ∈ 𝒢            N, treeTerm r n ≤ 1 := by
    have cf : ContinuousAt (fun x => ∑ n ∈ 𝒢            N, treeTerm x n) r := by
      unfold treeTerm
      fun_prop
    by_contra! bigger
    have nearby := cf.eventually (lt_mem_nhds bigger)
    obtain ⟨x, hxr, hx, bad⟩ := ((lt_mem_nhds rp).and nearby).exists_lt
    exact not_lt_of_ge (tree_truncation_le_one_below hru u1 hx.le hxr t N) bad
  have sum_r : Summable (treeTerm r) := summable_of_sum_range_le (zz03 rp.le) bounds
  let a := ∑' n, treeTerm r n
  have ha : 0 ≤ a := tsum_nonneg (zz03 rp.le)
  have a1 : a ≤ 1 := Real.tsum_le_of_sum_range_le (zz03 rp.le) bounds
  have log_r := zz0g u1 rp.le hru.le t
  have fixed := zz0j rp.le r1 sum_r log_r
  have neigh : ∀ᶠ x in 𝓝 r, x ∈ Ioo (0 : ℝ) u := isOpen_Ioo.mem_nhds ⟨rp, hru⟩
  have cont := (treeLogTail_continuousOn u1 t r ⟨rp, hru⟩).continuousAt neigh
  have recurrence : ∀ᶠ x in 𝓝 r, ∀ N : ℕ,
      ∑ n ∈ 𝒢            (N + 1), treeTerm x n ≤
        x * 𝒜        ((∑ n ∈ 𝒢            N, treeTerm x n) + treeLogTail x) := by
    filter_upwards [neigh] with x hx N
    exact zz0x u1 hx.1.le hx.2.le t N
  have state := TreeCriticality.eq_one_of_truncations rp.le ha a1 cont fixed
    (fun x hx n => zz03 (rp.trans hx).le n)
    (fun _ hx => zz0e hx) recurrence
  rw [← zz0p rp.le sum_r, show ∑' n, treeTerm r n = 1 from state, 𝓗                 ]

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

/-- The complex power series of the normalized rooted-tree counts. -/
noncomputable def complexTreePowerSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ((codeFamily n).card : ℂ))

noncomputable def complexTreeSeries : ℂ → ℂ := complexTreePowerSeries.sum

theorem zz0t (z : ℂ) :
    complexTreeSeries z = ∑' n : ℕ, ((codeFamily n).card : ℂ) * z ^ n := by
  exact FormalMultilinearSeries.ofScalars_sum_eq _ z

theorem zz0y : complexTreePowerSeries.radius = 𝒥              treeRadius := by
  have hp := tree_radius_pos
  have finite : Summable (treeTerm treeRadius) :=
    zz04 hp.le tree_series_normalized_at_radius.le
  have norm_term (n : ℕ) : ‖complexTreePowerSeries n‖ = ((codeFamily n).card : ℝ) := by
    rw [complexTreePowerSeries, FormalMultilinearSeries.ofScalars_norm, 𝔀                   ]
  apply le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨t, hrt, htp⟩ := Đ.mp                                 h
    have hrs : treeRadius < (t : ℝ) := by
      have hh := (𝖞                        ĉ                     ē                 ).mpr hrt
      simpa [𝓧                     hp.le] using hh
    apply zz0e hrs
    change Summable (fun n => ((codeFamily n).card : ℝ) * (t : ℝ) ^ n)
    simpa only [norm_term] using complexTreePowerSeries.summable_norm_mul_pow htp
  · have hs : Summable (fun n => ‖complexTreePowerSeries n‖ * treeRadius ^ n) := by
      simp_rw [norm_term]
      exact finite
    rw [Ď                            hp.le]
    exact complexTreePowerSeries.le_radius_of_summable_norm (r := ⟨treeRadius, hp.le⟩) hs

theorem complexTreeSeries_continuousOn : ContinuousOn complexTreeSeries (Metric.closedBall 0 treeRadius) := by
  have majorant : Summable (treeTerm treeRadius) :=
    zz04 tree_radius_pos.le tree_series_normalized_at_radius.le
  rw [show complexTreeSeries = (fun z : ℂ => ∑' n : ℕ, ((codeFamily n).card : ℂ) * z ^ n)
    from funext zz0t]
  refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
    majorant ?_
  intro n z hz
  have hnorm : ‖z‖ ≤ treeRadius := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [norm_mul, norm_pow, 𝔀                   ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm n) (by positivity)

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

/-- The non-linear part of the logarithm of the forest product. -/
noncomputable def complexLogTailTerm (z : ℂ) (n : ℕ) : ℂ :=
  ((codeFamily n).card : ℂ) * (-Ī           (1 - z ^ n) - z ^ n)

noncomputable def complexTreeLogTail (z : ℂ) : ℂ := ∑' n : ℕ, complexLogTailTerm z n

noncomputable def complexTreeArgument (z : ℂ) : ℂ := z * 𝒞           (complexTreeLogTail z)

private theorem childWeight_slitPlane {v : ℂ} (hv : ‖v‖ < 1) :
    1 - v ∈ 𝓂                 := by
  simpa only [sub_eq_add_neg, norm_neg] using
    (ħ                                    (z := -v) (by rwa [norm_neg]))

private theorem complexTail_bound {u : ℝ} {z : ℂ} (hu : u < 1) (hz : ‖z‖ ≤ u) (n : ℕ) :
    ‖complexLogTailTerm z n‖ ≤ (1 - u)⁻¹ * treeTerm (u ^ 2) n := by
  have hu0 := (norm_nonneg z).trans hz
  by_cases hn : n = 0
  · simp [hn, complexLogTailTerm, treeTerm, zz09]
  have hnorm : ‖z ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) (hz.trans_lt hu) hn
  have leu : ‖z ^ n‖ ≤ u := by
    obtain ⟨k, rfl⟩ := 𝒪                             hn
    rw [norm_pow, pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz.trans hu.le))).trans hz
  have power : ‖z ^ n‖ ^ 2 ≤ (u ^ 2) ^ n := by
    rw [norm_pow, ← pow_mul, 𝕷           , pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz 2) n
  have raw := Ģ                                        hnorm
  rw [ĩ               _ (ė                           (childWeight_slitPlane hnorm))] at raw
  have divbound : ‖z ^ n‖ ^ 2 / (1 - ‖z ^ n‖) ≤ (u ^ 2) ^ n / (1 - u) :=
    div_le_div₀ (by positivity) power (sub_pos.mpr hu) (by linarith)
  have simple : ‖z ^ n‖ ^ 2 * (1 - ‖z ^ n‖)⁻¹ / 2 ≤ ‖z ^ n‖ ^ 2 / (1 - ‖z ^ n‖) := by
    rw [div_eq_mul_inv (‖z ^ n‖ ^ 2) (1 - ‖z ^ n‖)]
    exact div_le_self (by positivity) (by norm_num)
  rw [complexLogTailTerm, norm_mul, 𝔀                   , treeTerm]
  calc
    _ ≤ ((codeFamily n).card : ℝ) * ((u ^ 2) ^ n / (1 - u)) :=
      mul_le_mul_of_nonneg_left (raw.trans (simple.trans divbound)) (by positivity)
    _ = _ := by ring

/-- The logarithmic remainder is analytic on any subunit disk whose squared radius is
inside the rooted-tree convergence disk. -/
theorem zz0m {u : ℝ} (hu : u < 1)
    (series : Summable (treeTerm (u ^ 2))) :
    AnalyticOnNhd ℂ complexTreeLogTail (Metric.ball 0 u) := by
  have bound : Summable (fun n => (1 - u)⁻¹ * treeTerm (u ^ 2) n) := series.mul_left _
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  apply Ĵ                                              bound ?_ Metric.isOpen_ball ?_
  · intro n
    by_cases hn : n = 0
    · simp [hn, complexLogTailTerm, zz09, differentiableOn_const]
    have power : DifferentiableOn ℂ (fun z : ℂ => z ^ n) (Metric.ball 0 u) :=
      (differentiable_id.pow n).differentiableOn
    have d := (differentiableOn_const (c := (1 : ℂ))).sub power
    have l := d.clog (fun z hz => by
      have norm : ‖z‖ < u := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact childWeight_slitPlane (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) (norm.trans hu) hn))
    exact (differentiableOn_const (c := ((codeFamily n).card : ℂ))).mul (l.neg.sub power)
  · intro n z hz
    exact complexTail_bound hu (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)) n

private theorem extended_tail_disk :
    ∃ u : ℝ, treeRadius < u ∧ u < 1 ∧ Summable (treeTerm (u ^ 2)) := by
  have smaller := 𝕄.mpr                     ⟨tree_radius_pos.ne', zz0o⟩
  obtain ⟨u, hru, hus⟩ := exists_between smaller
  have hu0 := tree_radius_pos.trans hru
  have square : u ^ 2 < treeRadius := by
    have h := pow_lt_pow_left₀ hus hu0.le (by decide : (2 : ℕ) ≠ 0)
    rwa [𝔓            tree_radius_pos.le] at h
  exact ⟨u, hru, by nlinarith [zz0o],
    zz02 (sq_nonneg u) square⟩

private theorem zz0q {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    complexTreeLogTail (x : ℂ) = (treeLogTail x : ℂ) := by
  rw [complexTreeLogTail, treeLogTail, 𝔾                  ]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, complexLogTailTerm, logTailTerm, zz09]
  have h := sub_nonneg.mpr (pow_lt_one₀ hx h1 hn).le
  simp only [complexLogTailTerm, logTailTerm, 𝕓                 , ě                 ,
    ĝ                 , Ğ                     , Ĝ                 , 𝕔                  h,
    𝕒                 ]

private theorem complexTreeSeries_ofReal (x : ℝ) :
    complexTreeSeries (x : ℂ) = 𝒿              (∑' n, treeTerm x n) := by
  rw [zz0t, 𝔾                  ]
  apply tsum_congr
  intro n
  simp [treeTerm]

theorem complexTreeSeries_analytic :
    AnalyticOnNhd ℂ complexTreeSeries (Metric.ball 0 treeRadius) := by
  have h := (complexTreePowerSeries.hasFPowerSeriesOnBall
    (by rw [zz0y]; exact Ĉ.mpr                  tree_radius_pos)).analyticOnNhd
  rwa [zz0y, Metric.eball_ofReal] at h

theorem zz0h :
    ∃ u > treeRadius, AnalyticOnNhd ℂ complexTreeArgument (Metric.ball 0 u) := by
  obtain ⟨u, hru, hu, s⟩ := extended_tail_disk
  exact ⟨u, hru, analyticOnNhd_id.mul ((zz0m hu s).cexp)⟩

private theorem complex_forest_eq_real {u x : ℝ} (hru : treeRadius < u) (hu : u < 1)
    (series : Summable (treeTerm (u ^ 2))) (hx : 0 ≤ x) (hr : x < treeRadius) :
    complexTreeSeries (x : ℂ) =
      (x : ℂ) * 𝒞           (complexTreeSeries (x : ℂ) + complexTreeLogTail (x : ℂ)) := by
  have h1 := (hr.trans hru).trans hu
  have fixed := zz0j hx h1 (zz02 hx hr)
    (zz0g hu hx (hr.trans hru).le series)
  rw [complexTreeSeries_ofReal, zz0q hx h1, ← 𝕕                 ,
    ← 𝔇                 , ← 𝕓                 , fixed]

/-- The rooted-tree generating function satisfies the exponential forest equation on the
complex disk of convergence, including the boundary. -/
theorem complex_forest_equation :
    EqOn complexTreeSeries (fun z => z * 𝒞           (complexTreeSeries z + complexTreeLogTail z))
      (Metric.closedBall 0 treeRadius) := by
  obtain ⟨u, hru, hu, series⟩ := extended_tail_disk
  let rhs (z : ℂ) := z * 𝒞           (complexTreeSeries z + complexTreeLogTail z)
  have tail : AnalyticOnNhd ℂ complexTreeLogTail (Metric.ball 0 u) := zz0m hu series
  have rhs_open : AnalyticOnNhd ℂ rhs (Metric.ball 0 treeRadius) :=
    analyticOnNhd_id.mul ((complexTreeSeries_analytic.add (tail.mono (Metric.ball_subset_ball hru.le))).cexp)
  have points : (0 : ℂ) ∈ closure ({z | complexTreeSeries z = rhs z} \ {0}) := by
    let x (n : ℕ) : ℝ := treeRadius * (1 / ((n : ℝ) + 2))
    have lim : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have k := (tendsto_const_nhds (x := treeRadius)).mul (h.comp (tendsto_add_atTop_nat 1))
      have l : Tendsto x atTop (𝓝 0) := by
        simpa [x, 𝕂           , add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using k
      simpa [𝒩                ] using Ĺ.continuousAt.tendsto.comp                         l
    apply mem_closure_of_tendsto lim
    filter_upwards with n
    have positive : 0 < x n := mul_pos tree_radius_pos (by positivity)
    have smaller : x n < treeRadius := by
      have hn : (0 : ℝ) ≤ n := by positivity
      have div : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      exact mul_lt_of_lt_one_right tree_radius_pos div
    exact ⟨complex_forest_eq_real hru hu series positive.le smaller,
      by simpa using positive.ne'⟩
  have open_eq : EqOn complexTreeSeries rhs (Metric.ball 0 treeRadius) :=
    complexTreeSeries_analytic.eqOn_of_preconnected_of_mem_closure rhs_open
      (convex_ball (0 : ℂ) _).isPreconnected (Metric.mem_ball_self tree_radius_pos) points
  have tail_cont : ContinuousOn complexTreeLogTail (Metric.closedBall 0 treeRadius) :=
    tail.continuousOn.mono (Metric.closedBall_subset_ball hru)
  have rhs_cont : ContinuousOn rhs (Metric.closedBall 0 treeRadius) :=
    continuousOn_id.mul ((complexTreeSeries_continuousOn.add tail_cont).cexp)
  exact open_eq.of_subset_closure complexTreeSeries_continuousOn rhs_cont
    (Metric.ball_subset_closedBall) (by rw [closure_ball _ tree_radius_pos.ne'])

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private theorem normalized_real_series : (∑' n, treeTerm treeRadius n) = 1 := by
  have s := zz04 tree_radius_pos.le tree_series_normalized_at_radius.le
  have h := (zz0p tree_radius_pos.le s).trans tree_series_normalized_at_radius
  exact (č                    ).mp h

/-- At every other point of the convergence circle, the first two positive coefficients
give a strict triangle inequality. -/
theorem complexTreeSeries_norm_lt_one {z : ℂ} (on_circle : ‖z‖ = treeRadius)
    (different : z ≠ (treeRadius : ℂ)) : ‖complexTreeSeries z‖ < 1 := by
  let r := treeRadius
  have hr : 0 < r := tree_radius_pos
  have nz : z ≠ 0 := norm_pos_iff.mp (by simpa only [on_circle] using hr)
  have different_arg : z.arg ≠ 0 := by
    intro hz
    obtain ⟨hre, him⟩ := Ľ.mp                       hz
    have same : (z.re : ℂ) = z := 𝔰           (by simp) (by simpa using him.symm)
    have value : z.re = r := by
      rwa [← same, 𝒲                , 𝒦                   hre] at on_circle
    exact different (same.symm.trans (congrArg 𝒿              value))
  let a : ℝ := ((codeFamily 1).card : ℝ)
  let b : ℝ := ((codeFamily 2).card : ℝ)
  have apos : 0 < a := zz06 0
  have bpos : 0 < b := zz06 1
  have sum_norm : ‖(a : ℂ)‖ + ‖(b : ℂ) * z‖ = a + b * r := by
    rw [norm_mul, 𝒲                , 𝒲                , 𝒦                   apos.le,
      𝒦                   bpos.le, on_circle]
  have strict : ‖(a : ℂ) + (b : ℂ) * z‖ < a + b * r := by
    rw [← sum_norm]
    refine lt_of_le_of_ne (norm_add_le _ _) (fun same => ?_)
    rcases ģ.mp                       same with az | bz | arg
    · exact apos.ne' (ğ.mp                      az)
    · exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr bpos.ne') nz) bz
    · rw [ļ                            apos.le, Ļ                    z bpos] at arg
      exact different_arg arg.symm
  let term (n : ℕ) := ((codeFamily n).card : ℂ) * z ^ n
  have norms (n : ℕ) : ‖term n‖ = treeTerm r n := by
    simp [term, treeTerm, norm_mul, norm_pow, on_circle, r]
  have sReal : Summable (treeTerm r) :=
    zz04 hr.le tree_series_normalized_at_radius.le
  have snorm : Summable (fun n => ‖term n‖) := by simpa only [norms] using sReal
  have sumZ : complexTreeSeries z =
      ((a : ℂ) * z + (b : ℂ) * z ^ 2) + ∑' n : ℕ, term (n + 3) := by
    rw [zz0t]
    change (∑' n, term n) = _
    rw [← snorm.of_norm.sum_add_tsum_nat_add 3]
    simp [𝓈                    , term, zz09, a, b]
  have sumR : a * r + b * r ^ 2 + ∑' n : ℕ, treeTerm r (n + 3) = 1 := by
    rw [← normalized_real_series, ← sReal.sum_add_tsum_nat_add 3]
    simp [𝓈                    , treeTerm, zz09, a, b]
  have lead : ‖(a : ℂ) * z + (b : ℂ) * z ^ 2‖ < a * r + b * r ^ 2 := by
    rw [show (a : ℂ) * z + (b : ℂ) * z ^ 2 = z * ((a : ℂ) + (b : ℂ) * z) by ring,
      norm_mul, on_circle]
    exact (mul_lt_mul_of_pos_left strict hr).trans_eq (by ring)
  have tail : ‖∑' n : ℕ, term (n + 3)‖ ≤ ∑' n : ℕ, treeTerm r (n + 3) := by
    have tail_summable := (summable_nat_add_iff 3).mpr snorm
    simpa only [norms] using norm_tsum_le_tsum_norm tail_summable
  rw [sumZ, ← sumR]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le lead tail)

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

/-- Inverting this function gives the local branches of the rooted-tree generating series. -/
noncomputable def forestExponentialMap (w : ℂ) : ℂ := w * 𝒞           (-w)

private theorem zz0d (w : ℂ) : AnalyticAt ℂ forestExponentialMap w :=
  analyticAt_id.mul (analyticAt_id.neg.cexp)

private theorem forestExponentialMap_deriv (w : ℂ) :
    deriv forestExponentialMap w = 𝒞           (-w) * (1 - w) := by
  have d := (hasDerivAt_id w).mul ((hasDerivAt_id w).neg.cexp)
  change HasDerivAt forestExponentialMap _ w at d
  rw [d.deriv]
  simp only [Pi.neg_apply, id_eq]
  ring

theorem zz0c :
    EqOn (forestExponentialMap ∘ complexTreeSeries) complexTreeArgument
      (Metric.closedBall 0 treeRadius) := by
  intro z hz
  change complexTreeSeries z * 𝒞           (-complexTreeSeries z) =
    z * 𝒞           (complexTreeLogTail z)
  have equation := complex_forest_equation hz
  calc
    _ = (z * 𝒞           (complexTreeSeries z + complexTreeLogTail z)) *
          𝒞           (-complexTreeSeries z) := congrArg (fun w => w * 𝒞           (-complexTreeSeries z)) equation
    _ = _ := by
      rw [mul_assoc, ← 𝓺              , show complexTreeSeries z + complexTreeLogTail z +
        -complexTreeSeries z = complexTreeLogTail z by ring]

/-- Every point of the convergence circle other than its positive real point admits
a local analytic continuation. -/
theorem analytic_continuation_off_positive_radius {z : ℂ}
    (on_circle : ‖z‖ = treeRadius) (different : z ≠ (treeRadius : ℂ)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧
      f =ᶠ[𝓝[Metric.closedBall 0 treeRadius] z] complexTreeSeries := by
  have hz : z ∈ Metric.closedBall 0 treeRadius := by
    simpa [Metric.mem_closedBall, dist_zero_right, on_circle]
  obtain ⟨u, hru, ba⟩ := zz0h
  have zu : z ∈ Metric.ball 0 u := by simpa [Metric.mem_ball, dist_zero_right, on_circle] using hru
  let w := complexTreeSeries z
  have hd : deriv forestExponentialMap w ≠ 0 := by
    rw [forestExponentialMap_deriv]
    refine mul_ne_zero (ı                   _) (sub_ne_zero.mpr ?_)
    intro same
    have h := complexTreeSeries_norm_lt_one on_circle different
    change ‖w‖ < 1 at h
    rw [← same, norm_one] at h
    exact (lt_irrefl _ h)
  let A := zz0d w
  let inv := A.hasStrictDerivAt.localInverse forestExponentialMap (deriv forestExponentialMap w) w hd
  refine ⟨inv ∘ complexTreeArgument, ?_, ?_⟩
  · have inv_an : AnalyticAt ℂ inv (forestExponentialMap w) := A.analyticAt_localInverse hd
    have center : forestExponentialMap w = complexTreeArgument z := zz0c hz
    rw [center] at inv_an
    exact inv_an.comp (ba z zu)
  · have left : ∀ᶠ x in 𝓝 w, inv (forestExponentialMap x) = x :=
      A.hasStrictDerivAt.eventually_left_inverse hd
    have tend : Tendsto complexTreeSeries (𝓝[Metric.closedBall 0 treeRadius] z) (𝓝 w) :=
      (complexTreeSeries_continuousOn z hz).tendsto
    filter_upwards [tend.eventually left, self_mem_nhdsWithin] with q hq hmem
    change inv (complexTreeArgument q) = complexTreeSeries q
    rw [← zz0c hmem]
    exact hq

theorem zz0i : complexTreeSeries (treeRadius : ℂ) = 1 := by
  rw [complexTreeSeries_ofReal, normalized_real_series, 𝕒                 ]

theorem complexTreeArgument_at_positive_radius :
    complexTreeArgument (treeRadius : ℂ) = 𝒞           (-1) := by
  have hz : (treeRadius : ℂ) ∈ Metric.closedBall 0 treeRadius := by
    simp [Metric.mem_closedBall, dist_zero_right, 𝒲                , 𝒦                   tree_radius_pos.le]
  have h := zz0c hz
  simpa [𝒩                , forestExponentialMap, zz0i] using h.symm

/-- The parameter crossing the value exp(-1) has a strictly positive real derivative
at the positive radius. -/
theorem complexTreeArgument_deriv_pos :
    0 < (deriv complexTreeArgument (treeRadius : ℂ)).re := by
  obtain ⟨u, hru, hu, s⟩ := extended_tail_disk
  have rmem : (treeRadius : ℂ) ∈ Metric.ball 0 u := by
    simpa [Metric.mem_ball, dist_zero_right, 𝒲                , 𝒦                   tree_radius_pos.le] using hru
  have analytic := zz0m hu s _ rmem
  let g := deriv complexTreeLogTail (treeRadius : ℂ)
  have hr : treeRadius ∈ Ioo (0 : ℝ) u := ⟨tree_radius_pos, hru⟩
  have near : ∀ᶠ x in 𝓝 treeRadius, x ∈ Ioo (0 : ℝ) u := isOpen_Ioo.mem_nhds hr
  have heq : (fun x : ℝ => (complexTreeLogTail (x : ℂ)).re) =ᶠ[𝓝 treeRadius] treeLogTail := by
    filter_upwards [near] with x hx
    rw [zz0q hx.1.le (hx.2.trans hu), 𝒷                ]
  have d : HasDerivAt treeLogTail g.re treeRadius :=
    analytic.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq heq.symm
  have mono : MonotoneOn treeLogTail (Ioo (0 : ℝ) u) := fun _ hx _ hy h =>
    treeLogTail_mono hu hx.1.le h hy.2.le s
  have nn := mono.derivWithin_nonneg (x := treeRadius)
  have within : HasDerivWithinAt treeLogTail g.re (Ioo 0 u) treeRadius := d.hasDerivWithinAt
  have unique : UniqueDiffWithinAt ℝ (Ioo 0 u) treeRadius := uniqueDiffWithinAt_of_mem_nhds near
  rw [within.derivWithin unique] at nn
  have c := (hasDerivAt_id (treeRadius : ℂ)).mul (analytic.differentiableAt.hasDerivAt.cexp)
  change HasDerivAt complexTreeArgument _ (treeRadius : ℂ) at c
  rw [c.deriv, zz0q tree_radius_pos.le zz0o, ← 𝔇                 ]
  simp only [id_eq, one_mul, ľ             , 𝓜             , 𝒷                , 𝓠                ,
    zero_mul, mul_zero, sub_zero]
  change 0 < 𝒜        (treeLogTail treeRadius) +
    treeRadius * (𝒜        (treeLogTail treeRadius) * g.re)
  exact add_pos_of_pos_of_nonneg (𝓆            _) (mul_nonneg tree_radius_pos.le (mul_nonneg (𝓆            _).le nn))

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

/-- The defect in the forest equation in coordinates centered at 1. -/
noncomputable def criticalForestDefect (s : ℂ) : ℂ :=
  𝒞           (-1) - forestExponentialMap (1 + s)

/-- The defect in the analytic argument in coordinates directed inwards from the radius. -/
noncomputable def criticalTreeDefect (t : ℂ) : ℂ :=
  𝒞           (-1) - complexTreeArgument ((treeRadius : ℂ) - t)

private theorem criticalForestDefect_analytic : AnalyticAt ℂ criticalForestDefect 0 := by
  apply analyticAt_const.sub
  exact (zz0d ((1 : ℂ) + 0)).comp (analyticAt_const.add analyticAt_id)

private theorem criticalForestDefect_deriv (s : ℂ) :
    deriv criticalForestDefect s = s * 𝒞           (-(1 + s)) := by
  have shift : HasDerivAt (fun z : ℂ => 1 + z) 1 s := (hasDerivAt_id s).const_add 1
  have d := (((zz0d ((1 : ℂ) + s)).differentiableAt.hasDerivAt).comp s shift)
  have e := (hasDerivAt_const s (𝒞           (-1))).sub d
  change HasDerivAt criticalForestDefect _ s at e
  rw [e.deriv, forestExponentialMap_deriv]
  ring

private theorem criticalForestDefect_second :
    iteratedDeriv 2 criticalForestDefect 0 = 𝒞           (-1) := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
    funext criticalForestDefect_deriv]
  have shift : HasDerivAt (fun z : ℂ => 1 + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
  have h := (hasDerivAt_id (0 : ℂ)).mul (shift.neg.cexp)
  change HasDerivAt (fun x : ℂ => x * 𝒞           (-(1 + x))) _ 0 at h
  rw [h.deriv]
  simp [Pi.neg_apply]

/-- At the critical point the exponential inverse equation has a quadratic zero and a
positive quadratic coefficient. -/
theorem criticalForestDefect_quadratic :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 𝒞           (-1) / 2 ∧
      ∀ᶠ s in 𝓝 0, criticalForestDefect s = s ^ 2 * H s := by
  obtain ⟨F, fa, he⟩ := criticalForestDefect_analytic.exists_eventuallyEq_sum_add_pow_mul 3
  have d0 : criticalForestDefect 0 = 0 := by simp [criticalForestDefect, forestExponentialMap]
  have d1 : deriv criticalForestDefect 0 = 0 := by rw [criticalForestDefect_deriv, zero_mul]
  let H (s : ℂ) := 𝒞           (-1) / 2 + s * F s
  refine ⟨H, analyticAt_const.add (analyticAt_id.mul fa), by simp [H], ?_⟩
  filter_upwards [he] with s hs
  rw [hs]
  simp [𝓈                    , iteratedDeriv_zero, iteratedDeriv_one, d0, d1,
    criticalForestDefect_second, 𝔯            , H, smul_eq_mul]
  <;> ring

private theorem criticalTreeDefect_analytic : AnalyticAt ℂ criticalTreeDefect 0 := by
  obtain ⟨u, hru, ba⟩ := zz0h
  have hr : (treeRadius : ℂ) ∈ Metric.ball 0 u := by
    simpa [Metric.mem_ball, dist_zero_right, 𝒲                , 𝒦                   tree_radius_pos.le] using hru
  have h : AnalyticAt ℂ complexTreeArgument ((treeRadius : ℂ) - 0) := by simpa using ba _ hr
  exact analyticAt_const.sub (h.comp (analyticAt_const.sub analyticAt_id))

private theorem criticalTreeDefect_deriv_zero :
    deriv criticalTreeDefect 0 = deriv complexTreeArgument (treeRadius : ℂ) := by
  obtain ⟨u, hru, ba⟩ := zz0h
  have hr : (treeRadius : ℂ) ∈ Metric.ball 0 u := by
    simpa [Metric.mem_ball, dist_zero_right, 𝒲                , 𝒦                   tree_radius_pos.le] using hru
  have h : HasDerivAt complexTreeArgument (deriv complexTreeArgument (treeRadius : ℂ))
      ((treeRadius : ℂ) - 0) := by simpa using (ba _ hr).differentiableAt.hasDerivAt
  have shift : HasDerivAt (fun t : ℂ => (treeRadius : ℂ) - t) (-1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_sub _
  have d := (hasDerivAt_const (0 : ℂ) (𝒞           (-1))).sub (h.comp 0 shift)
  change HasDerivAt criticalTreeDefect _ 0 at d
  simpa using d.deriv

/-- In contrast, the analytic argument has a simple zero in its inward coordinate. -/
theorem criticalTreeDefect_linear :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = deriv complexTreeArgument (treeRadius : ℂ) ∧
      0 < (J 0).re ∧ ∀ᶠ t in 𝓝 0, criticalTreeDefect t = t * J t := by
  obtain ⟨F, fa, he⟩ := criticalTreeDefect_analytic.exists_eventuallyEq_sum_add_pow_mul 2
  have d0 : criticalTreeDefect 0 = 0 := by
    simp [criticalTreeDefect, complexTreeArgument_at_positive_radius]
  let J (t : ℂ) := deriv complexTreeArgument (treeRadius : ℂ) + t * F t
  have at0 : J 0 = deriv complexTreeArgument (treeRadius : ℂ) := by simp [J]
  refine ⟨J, analyticAt_const.add (analyticAt_id.mul fa), at0, ?_, ?_⟩
  · rw [at0]
    exact complexTreeArgument_deriv_pos
  · filter_upwards [he] with t ht
    rw [ht]
    simp [𝓈                    , iteratedDeriv_zero, iteratedDeriv_one, d0,
      criticalTreeDefect_deriv_zero, 𝔯            , J, smul_eq_mul]
    <;> ring

private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [← Ķ                   , show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num, 𝕦               ]

/-- The critical forest defect is exactly the square of a locally invertible analytic
coordinate. -/
theorem criticalForestDefect_analytic_square :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, criticalForestDefect s = (φ s) ^ 2 := by
  obtain ⟨H, ah, h0, hh⟩ := criticalForestDefect_quadratic
  have hpos : 0 < (H 0).re := by
    rw [h0, show (-1 : ℂ) = 𝒿              (-1) by norm_num, ← 𝔇                 ]
    have eq : 𝒿              (𝒜        (-1)) / (2 : ℂ) = 𝒿              (𝒜        (-1) / 2) := by
      push_cast
      rfl
    rw [eq, 𝒷                ]
    positivity
  have sq_a : AnalyticAt ℂ (fun s => H s ^ (1 / 2 : ℂ)) 0 :=
    ah.cpow analyticAt_const (𝓍.mpr                         (Or.inl hpos))
  let φ (s : ℂ) := s * H s ^ (1 / 2 : ℂ)
  have fa : AnalyticAt ℂ φ 0 := analyticAt_id.mul sq_a
  have deriv : deriv φ 0 = H 0 ^ (1 / 2 : ℂ) := by
    have d := (hasDerivAt_id (0 : ℂ)).mul sq_a.differentiableAt.hasDerivAt
    change HasDerivAt φ _ 0 at d
    simpa using d.deriv
  refine ⟨φ, fa, by simp [φ], ?_, ?_⟩
  · rw [deriv, 𝓃                                            (by norm_num)]
    exact fun h => hpos.ne' (by simp [h])
  · filter_upwards [hh] with s hs
    rw [hs, show φ s = s * H s ^ (1 / 2 : ℂ) from rfl, mul_pow, cpow_half_sq]

end PowerTowerRootCode

open Filter Finset Set
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private theorem fixed_sign {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsPreconnected D) (cf : ContinuousOn f D) (values : ∀ x ∈ D, f x = 1 ∨ f x = -1) :
    ∃ σ : ℂ, σ ^ 2 = 1 ∧ EqOn f (fun _ => σ) D := by
  by_cases empty : D.Nonempty
  · obtain ⟨x, hx⟩ := empty
    have himage := hD.image f cf
    have small : ({1, -1} : Set ℂ).Finite := Set.finite_insert.mpr (Set.finite_singleton _)
    have finite : (f '' D).Finite := small.subset (by
      rintro _ ⟨z, hz, rfl⟩
      simpa using values z hz)
    have single : (f '' D).Subsingleton :=
      Set.not_nontrivial_iff.mp (fun h => (himage.infinite_of_nontrivial h).not_finite finite)
    refine ⟨f x, ?_, fun y hy => single (mem_image_of_mem f hy) (mem_image_of_mem f hx)⟩
    rcases values x hx with h | h <;> simp [h]
  · exact ⟨1, by simp, fun x hx => (empty ⟨x, hx⟩).elim⟩

private theorem inward_point_pos {t : ℂ} (ht : t ∈ Metric.ball (treeRadius : ℂ) treeRadius) :
    0 < t.re := by
  have b : ‖t - (treeRadius : ℂ)‖ < treeRadius := by simpa [Metric.mem_ball, dist_eq_norm] using ht
  have a : |t.re - treeRadius| < treeRadius := by
    simpa [𝓿             , 𝒷                ] using (𝓹                      (t - (treeRadius : ℂ))).trans_lt b
  linarith [(abs_lt.mp a).1]

/-- On the inward disk the generating function is analytic as a function of the square-root
parameter. Its constant term is 1 and its linear term is nonzero. -/
theorem complexTreeSeries_squareRoot_sheet :
    ∃ δ > 0, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧ deriv F 0 ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) δ ∩ Metric.ball (treeRadius : ℂ) treeRadius,
        complexTreeSeries ((treeRadius : ℂ) - t) = F (t ^ (1 / 2 : ℂ)) := by
  obtain ⟨φ, aφ, φ0, φ', square⟩ := criticalForestDefect_analytic_square
  obtain ⟨J, aJ, _, jpos, linear⟩ := criticalTreeDefect_linear
  let jr (t : ℂ) := J t ^ (1 / 2 : ℂ)
  have jr_a : AnalyticAt ℂ jr 0 :=
    aJ.cpow analyticAt_const (𝓍.mpr                         (Or.inl jpos))
  have jr0 : jr 0 ≠ 0 := by
    apply (𝓃                                            (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
    intro h
    exact jpos.ne' (by simp [h])
  let inv := aφ.hasStrictDerivAt.localInverse φ (deriv φ 0) 0 φ'
  have inverse : ∀ᶠ s in 𝓝 0, inv (φ s) = s := aφ.hasStrictDerivAt.eventually_left_inverse φ'
  have inv0 : inv 0 = 0 := by simpa only [φ0] using inverse.self_of_nhds
  have inv_a : AnalyticAt ℂ inv 0 := by simpa only [φ0] using aφ.analyticAt_localInverse φ'
  have inv_d : HasDerivAt inv (deriv φ 0)⁻¹ 0 := by
    simpa only [φ0] using (aφ.hasStrictDerivAt.to_localInverse φ').hasDerivAt
  let C := Metric.closedBall (treeRadius : ℂ) treeRadius
  let sh (t : ℂ) := (treeRadius : ℂ) - t
  let s (t : ℂ) := complexTreeSeries (sh t) - 1
  have hr := tree_radius_pos
  have zero_mem : (0 : ℂ) ∈ C := by
    simp [C, Metric.mem_closedBall, dist_eq_norm, 𝒲                , 𝒦                   hr.le]
  have maps : MapsTo sh C (Metric.closedBall 0 treeRadius) := by
    intro t ht
    simpa [sh, C, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using ht
  have sc : ContinuousOn s C :=
    (complexTreeSeries_continuousOn.comp (continuousOn_const.sub continuousOn_id) maps).sub continuousOn_const
  have s0 : s 0 = 0 := by simp [s, sh, zz0i]
  have sl : Tendsto s (𝓝[C] 0) (𝓝 0) := by simpa [s0] using (sc 0 zero_mem).tendsto
  have jr_nonzero : ∀ᶠ t in 𝓝 0, jr t ≠ 0 :=
    jr_a.continuousAt.eventually (isOpen_compl_singleton.mem_nhds jr0)
  have facts : ∀ᶠ t in 𝓝[C] 0,
      criticalForestDefect (s t) = (φ (s t)) ^ 2 ∧ inv (φ (s t)) = s t ∧
      AnalyticAt ℂ φ (s t) ∧ criticalTreeDefect t = t * J t ∧
      AnalyticAt ℂ jr t ∧ jr t ≠ 0 := by
    filter_upwards [sl.eventually square, sl.eventually inverse, sl.eventually aφ.eventually_analyticAt,
      linear.filter_mono nhdsWithin_le_nhds, jr_a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      jr_nonzero.filter_mono nhdsWithin_le_nhds] with t a b c d e g
    exact ⟨a, b, c, d, e, g⟩
  let P (t : ℂ) : Prop :=
      criticalForestDefect (s t) = (φ (s t)) ^ 2 ∧ inv (φ (s t)) = s t ∧
      AnalyticAt ℂ φ (s t) ∧ criticalTreeDefect t = t * J t ∧
      AnalyticAt ℂ jr t ∧ jr t ≠ 0
  have pn : {t | P t} ∈ 𝓝[C] (0 : ℂ) := facts
  obtain ⟨δ, δpos, hn⟩ := Metric.mem_nhdsWithin_iff.mp pn
  let D := Metric.ball (0 : ℂ) δ ∩ Metric.ball (treeRadius : ℂ) treeRadius
  have dsmall : D ⊆ Metric.ball 0 δ ∩ C :=
    inter_subset_inter_right _ Metric.ball_subset_closedBall
  have atD (t : ℂ) (ht : t ∈ D) : P t := hn (dsmall ht)
  let root (t : ℂ) := t ^ (1 / 2 : ℂ) * jr t
  have root_ne (t : ℂ) (ht : t ∈ D) : root t ≠ 0 := by
    have tne : t ≠ 0 := fun h => (inward_point_pos ht.2).ne' (by simp [h])
    exact mul_ne_zero ((𝓃                                            (by norm_num)).mpr tne) (atD t ht).2.2.2.2.2
  have root_a (t : ℂ) (ht : t ∈ D) : AnalyticAt ℂ root t :=
    (analyticAt_id.cpow analyticAt_const (𝓍.mpr                         (Or.inl (inward_point_pos ht.2)))).mul
      (atD t ht).2.2.2.2.1
  let q (t : ℂ) := φ (s t) / root t
  have qcont : ContinuousOn q D := by
    have cs := sc.mono (fun x hx => (dsmall hx).2)
    have a : ContinuousOn (fun t => φ (s t)) D := fun t ht =>
      (atD t ht).2.2.1.continuousAt.comp_continuousWithinAt (cs t ht)
    exact a.div (fun t ht => (root_a t ht).continuousAt.continuousWithinAt) root_ne
  have value (t : ℂ) (ht : t ∈ D) : q t = 1 ∨ q t = -1 := by
    have eq1 : criticalForestDefect (s t) = criticalTreeDefect t := by
      unfold criticalForestDefect criticalTreeDefect
      have inside := maps (dsmall ht).2
      have h := zz0c inside
      change forestExponentialMap (complexTreeSeries (sh t)) = complexTreeArgument (sh t) at h
      rw [show (1 + s t) = complexTreeSeries (sh t) by unfold s; ring, h]
    have eq2 : (root t) ^ 2 = t * J t := by
      simp only [root, mul_pow, cpow_half_sq, jr]
    have squares : (φ (s t)) ^ 2 = (root t) ^ 2 :=
      (atD t ht).1.symm.trans (eq1.trans ((atD t ht).2.2.2.1.trans eq2.symm))
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [one_pow, show q t = φ (s t) / root t from rfl, div_pow, squares,
      div_self (pow_ne_zero _ (root_ne t ht))]
  obtain ⟨σ, σsq, sign⟩ := fixed_sign ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected qcont value
  have σ0 : σ ≠ 0 := by
    intro h
    simp [h] at σsq
  let param (v : ℂ) := σ * v * jr (v ^ 2)
  have par0 : param 0 = 0 := by simp [param]
  let sq (v : ℂ) := v ^ 2
  have square_a : AnalyticAt ℂ sq 0 := analyticAt_id.pow _
  have jra : AnalyticAt ℂ (fun v : ℂ => jr (v ^ 2)) 0 := by
    have right : AnalyticAt ℂ jr (sq 0) := by simpa [sq] using jr_a
    exact AnalyticAt.comp (f := sq) (x := (0 : ℂ)) right square_a
  have pa : AnalyticAt ℂ param 0 := (analyticAt_const.mul analyticAt_id).mul jra
  let F (v : ℂ) := 1 + inv (param v)
  have fa : AnalyticAt ℂ F 0 :=
    analyticAt_const.add ((show AnalyticAt ℂ inv (param 0) by simpa [par0] using inv_a).comp pa)
  have dparam : HasDerivAt param (σ * jr 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul σ).mul jra.differentiableAt.hasDerivAt
    change HasDerivAt param _ 0 at h
    simpa using h
  have Fderiv : HasDerivAt F ((deriv φ 0)⁻¹ * (σ * jr 0)) 0 := by
    have d : HasDerivAt inv (deriv φ 0)⁻¹ (param 0) := by simpa [par0] using inv_d
    exact (d.comp 0 dparam).const_add 1
  refine ⟨δ, δpos, F, fa, by simp [F, par0, inv0], ?_, ?_⟩
  · rw [Fderiv.deriv]
    exact mul_ne_zero (inv_ne_zero φ') (mul_ne_zero σ0 jr0)
  · intro t ht
    have sg : φ (s t) = σ * root t := (div_eq_iff (root_ne t ht)).mp (sign ht)
    have eq : param (t ^ (1 / 2 : ℂ)) = φ (s t) := by
      change σ * t ^ (1 / 2 : ℂ) * jr ((t ^ (1 / 2 : ℂ)) ^ 2) = φ (s t)
      rw [cpow_half_sq, sg]
      exact mul_assoc _ _ _
    rw [show F (t ^ (1 / 2 : ℂ)) = 1 + inv (param (t ^ (1 / 2 : ℂ))) from rfl,
      eq, (atD t ht).2.1]
    unfold s sh
    ring

end PowerTowerRootCode

open Filter
open scoped Topology

namespace PowerTowerRootCode

/-- A nonzero power-law asymptotic for the tilted counts supplies the adjacent ratio
required by the convergence proof. -/
theorem adjacent_ratio_of_tilted_counts {r p c : ℝ} (hr : 0 < r) (hc : c ≠ 0)
    (asymptotic : Tendsto (fun n : ℕ => treeTerm r n * (n : ℝ) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n => ((codeFamily n).card : ℝ) / (codeFamily (n + 1)).card) atTop (𝓝 r) := by
  let b (n : ℕ) := treeTerm r n * (n : ℝ) ^ p
  have b_lim : Tendsto b atTop (𝓝 c) := asymptotic
  have b_shift : Tendsto (fun n => b (n + 1)) atTop (𝓝 c) := b_lim.comp (tendsto_add_atTop_nat 1)
  have normalized : Tendsto (fun n => b n / b (n + 1)) atTop (𝓝 1) := by
    have t := b_lim.div b_shift hc
    rw [div_self hc] at t
    exact t
  have simple : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)
    apply (show Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) by simpa using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [nz]
  have power : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / n) ^ p) atTop (𝓝 1) := by
    have c := Real.continuousAt_rpow_const (1 : ℝ) p (Or.inl one_ne_zero)
    simpa [𝒩                ] using c.tendsto.comp simple
  have product := ((tendsto_const_nhds (x := r)).mul normalized).mul power
  apply (show Tendsto (fun n : ℕ => r * (b n / b (n + 1)) * (((n : ℝ) + 1) / n) ^ p)
      atTop (𝓝 r) by simpa only [one_mul, mul_one, Pi.mul_apply] using product).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have count := zz06 n
  have ep : 0 < ((n : ℝ) + 1) ^ p := 𝓋                    (by positivity) _
  have em : 0 < (n : ℝ) ^ p := 𝓋                    hnR _
  simp only [b, treeTerm, 𝕂           , 𝕁           , pow_succ r n,
    Real.div_rpow (by positivity : 0 ≤ (n : ℝ) + 1) hnR.le]
  field_simp [hr.ne', count.ne', ep.ne', em.ne']
  <;> ring

end PowerTowerRootCode


open Complex MeasureTheory Set
open scoped Interval

namespace BoundaryFourierDecay

private theorem positive_period : (0 : ℝ) < 2 * Real.pi := by positivity

private theorem coeff_bound (g : ℝ → ℂ) (n : ℤ) :
    ‖fourierCoeffOn positive_period g n‖ ≤ (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖g x‖ := by
  rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, 𝒦                   (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := intervalIntegral.norm_integral_le_integral_norm (μ := volume) positive_period.le
    (f := fun x => fourier (-n) (x : AddCircle (2 * Real.pi)) • g x)
  have unit (x : ℝ) : ‖fourier (-n) (x : AddCircle (2 * Real.pi))‖ = 1 := Circle.norm_coe _
  simpa only [norm_smul, unit, one_mul] using this

private theorem coeff_derivative {f g : ℝ → ℂ}
    (c : ContinuousOn f [[0, 2 * Real.pi]])
    (d : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt f (g x) x)
    (periodic : f (2 * Real.pi) = f 0)
    (ig : IntervalIntegrable g volume 0 (2 * Real.pi)) (n : ℕ) (hn : n ≠ 0) :
    fourierCoeffOn positive_period f n =
      ((n : ℂ) * I)⁻¹ * fourierCoeffOn positive_period g n := by
  have eq := fourierCoeffOn_of_hasDerivAt_Ioo positive_period (n := (n : ℤ)) (by exact_mod_cast hn)
    c (fun x hx => d x (by simpa [min_eq_left positive_period.le, max_eq_right positive_period.le] using hx)) ig
  simp only [periodic, sub_self, mul_zero, zero_sub, 𝔹                  , sub_zero] at eq
  rw [eq]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, 𝕮.mpr                hn]

/-- Two integrations by parts on a period, with an integrable second derivative and
matching endpoint values, give an inverse-square bound on the Fourier coefficients.
The derivatives are required only on the open interval. -/
theorem twice_differentiable_coeff_bound {f f' f'' : ℝ → ℂ}
    (cf : ContinuousOn f [[0, 2 * Real.pi]])
    (cf' : ContinuousOn f' [[0, 2 * Real.pi]])
    (df : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt f (f' x) x)
    (df' : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt f' (f'' x) x)
    (periodic : f (2 * Real.pi) = f 0)
    (periodic' : f' (2 * Real.pi) = f' 0)
    (integrable : IntervalIntegrable f'' volume 0 (2 * Real.pi)) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) ^ 2 * ‖fourierCoeffOn positive_period f n‖ ≤
      (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f'' x‖ := by
  have n0 : (n : ℝ) ≠ 0 := 𝕮.mpr                hn
  have if' : IntervalIntegrable f' volume 0 (2 * Real.pi) := cf'.intervalIntegrable
  have e1 := coeff_derivative cf df periodic if' n hn
  have e2 := coeff_derivative cf' df' periodic' integrable n hn
  calc
    _ = ‖fourierCoeffOn positive_period f'' n‖ := by
      rw [e1, e2]
      simp only [norm_mul, norm_inv, norm_natCast, norm_I, mul_one]
      field_simp [n0]
    _ ≤ _ := coeff_bound f'' n

end BoundaryFourierDecay


open Complex MeasureTheory Set
open scoped Interval Topology

namespace BoundaryFourierDecay

private theorem unit_period_fourier (t : ℝ) (k : ℤ) :
    fourier k (t : AddCircle (2 * Real.pi - 0)) = 𝒞           ((k : ℂ) * I * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

private theorem integral_fourier_mode (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), 𝒞           ((k : ℂ) * I * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  rw [if_neg hk, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
  have he : 𝒞           ((k : ℂ) * I * (↑(2 * Real.pi) : ℂ)) = 1 := by
    convert 𝔏                                k using 1
    push_cast
    ring
  simp only [𝔹                  , mul_zero, İ               , he, sub_self, zero_div]

/-- The nonnegative Fourier coefficient of an absolutely convergent exponential series
is its coefficient at that index. -/
theorem zz0r {c : ℕ → ℂ} (s : Summable (fun k => ‖c k‖)) (n : ℕ) :
    fourierCoeffOn positive_period
      (fun t => ∑' k : ℕ, c k * 𝒞           ((k : ℂ) * I * (t : ℂ))) n = c n := by
  classical
  let F (k : ℕ) (t : ℝ) := c k * 𝒞           ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * (t : ℂ))
  have normF (k : ℕ) (t : ℝ) : ‖F k t‖ = ‖c k‖ := by
    simp [F, norm_mul, 𝓵               , 𝓜             , 𝔟             ,
      𝒷                , 𝓠                , ī                 , Ĭ                 ]
  have summation t : HasSum (fun k => F k t)
      (fourier (-(n : ℤ)) (t : AddCircle (2 * Real.pi - 0)) *
        ∑' k : ℕ, c k * 𝒞           ((k : ℂ) * I * (t : ℂ))) := by
    have sn : Summable (fun k : ℕ => c k * 𝒞           ((k : ℂ) * I * (t : ℂ))) := by
      apply Summable.of_norm
      simpa [norm_mul, 𝓵               , 𝓜             , 𝔟             ,
        𝒷                , 𝓠                , ĥ                 , Ħ                 ] using s
    apply (sn.hasSum.mul_left (fourier (-(n : ℤ)) (t : AddCircle (2 * Real.pi - 0)))).congr_fun
    intro k
    rw [unit_period_fourier]
    unfold F
    rw [mul_left_comm, ← 𝓺              ]
    congr 2
    push_cast
    ring
  have int_sum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * Real.pi) (F := F)
    (fun k _ => ‖c k‖) (fun k => by fun_prop)
    (fun k => 𝓢                           (fun t _ => (normF k t).le))
    (𝓢                           (fun _ _ => s)) intervalIntegrable_const
    (𝓢                           (fun t _ => summation t))
  have mode (k : ℕ) : (∫ t in (0 : ℝ)..(2 * Real.pi), F k t) =
       if k = n then ((2 * Real.pi : ℝ) : ℂ) * c n else 0 := by
    change (∫ t in (0 : ℝ)..(2 * Real.pi),
      c k * 𝒞           ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * (t : ℂ))) = _
    rw [intervalIntegral.integral_const_mul, integral_fourier_mode]
    by_cases h : k = n
    · subst k
      simp [mul_comm]
    · have h' : (k : ℤ) - (n : ℤ) ≠ 0 := by
        intro he
        exact h (by exact_mod_cast sub_eq_zero.mp he)
      simp [h, h']
  rw [fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul]
  rw [← int_sum.tsum_eq]
  simp_rw [mode]
  rw [tsum_ite_eq n]
  simp
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end BoundaryFourierDecay

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

/-- On the convergence circle, the Fourier coefficient is the tree coefficient
tilted by the radius. Absolute convergence at the radius justifies integration. -/
theorem complexTreeSeries_fourier_coeff (n : ℕ) :
    fourierCoeffOn BoundaryFourierDecay.positive_period
      (fun t : ℝ => complexTreeSeries ((treeRadius : ℂ) * 𝒞           (I * (t : ℂ)))) n =
        ((codeFamily n).card : ℂ) * (treeRadius : ℂ) ^ n := by
  let c (k : ℕ) := ((codeFamily k).card : ℂ) * (treeRadius : ℂ) ^ k
  have real : Summable (treeTerm treeRadius) :=
    zz04 tree_radius_pos.le tree_series_normalized_at_radius.le
  have sn : Summable (fun k => ‖c k‖) := by
    have same (k : ℕ) : ‖c k‖ = treeTerm treeRadius k := by
      simp [c, treeTerm, norm_pow, 𝒲                , 𝒦                   tree_radius_pos.le]
    simpa only [same] using real
  have eq (t : ℝ) :
      complexTreeSeries ((treeRadius : ℂ) * 𝒞           (I * (t : ℂ))) =
        ∑' k : ℕ, c k * 𝒞           ((k : ℂ) * I * (t : ℂ)) := by
    rw [zz0t]
    apply tsum_congr
    intro k
    simp only [c, mul_pow, ← mul_assoc, ← 𝕀                  ]
  rw [funext eq]
  exact BoundaryFourierDecay.zz0r sn n

end PowerTowerRootCode

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private noncomputable def criticalRoot (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

private theorem criticalRoot_sq (z : ℂ) : (criticalRoot z) ^ 2 = z := cpow_half_sq z

private theorem zz0w : criticalRoot 0 = 0 := by
  exact 𝕚                 (by norm_num)

private theorem criticalRoot_continuousAt_zero : ContinuousAt criticalRoot 0 := by
  exact 𝒸                                         (Or.inl (by simp)) (by norm_num)

private theorem criticalRoot_norm (z : ℂ) : ‖criticalRoot z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, criticalRoot_sq]

private theorem inward_closed_re {z : ℂ} (hz : z ∈ Metric.closedBall (treeRadius : ℂ) treeRadius) :
    0 ≤ z.re := by
  have hn : ‖z - (treeRadius : ℂ)‖ ≤ treeRadius := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have h := (𝓹                      (z - (treeRadius : ℂ))).trans hn
  simp only [𝓿             , 𝒷                , abs_le] at h
  linarith [h.1]

private theorem inward_closed_re_pos {z : ℂ}
    (hz : z ∈ Metric.closedBall (treeRadius : ℂ) treeRadius) (hne : z ≠ 0) : 0 < z.re := by
  have h := inward_closed_re hz
  by_contra! hnr
  have zr : z.re = 0 := le_antisymm hnr h
  have hn : ‖z - (treeRadius : ℂ)‖ ≤ treeRadius := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Ė              , Ĥ                   ] at hp
  simp only [𝓿             , ĕ             , 𝒷                , 𝓠                , zr, sub_zero, zero_sub] at hp
  have zi : z.im = 0 := by
    nlinarith [sq_nonneg z.im]
  exact hne (𝔰           (by simpa using zr) (by simpa using zi))

/-- The analytic square-root form remains valid on the closed convergence disk near the
critical point, by continuity from its interior. -/
theorem zz0z :
    ∃ δ > 0, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧ deriv F 0 ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) δ ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
        complexTreeSeries ((treeRadius : ℂ) - t) = F (criticalRoot t) := by
  obtain ⟨d, dp, F, aF, F0, Fn, inside⟩ := complexTreeSeries_squareRoot_sheet
  have hFc : ∀ᶠ y in 𝓝 0, ContinuousAt F y := aF.eventually_continuousAt
  have key : ∀ᶠ t in 𝓝 0, ContinuousAt F (criticalRoot t) := by
    have hc : Tendsto criticalRoot (𝓝 0) (𝓝 0) := by
      simpa only [zz0w] using criticalRoot_continuousAt_zero.tendsto
    exact hc.eventually hFc
  have near : {t : ℂ | ContinuousAt F (criticalRoot t)} ∈ 𝓝 0 := key
  obtain ⟨ε, εp, fe⟩ := Metric.mem_nhds_iff.mp near
  let δ := min d ε
  have δp : 0 < δ := lt_min dp εp
  refine ⟨δ, δp, F, aF, F0, Fn, ?_⟩
  let C := Metric.ball (0 : ℂ) δ ∩ Metric.closedBall (treeRadius : ℂ) treeRadius
  let O := Metric.ball (0 : ℂ) δ ∩ Metric.ball (treeRadius : ℂ) treeRadius
  let sh (t : ℂ) := (treeRadius : ℂ) - t
  have sub : O ⊆ C := inter_subset_inter_right _ Metric.ball_subset_closedBall
  have clos : C ⊆ closure O := by
    dsimp [C, O]
    rw [← closure_ball _ tree_radius_pos.ne']
    exact Metric.isOpen_ball.inter_closure
  have eq : EqOn (complexTreeSeries ∘ sh) (F ∘ criticalRoot) O := fun t ht =>
    inside t ⟨Metric.ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩
  have map : MapsTo sh C (Metric.closedBall 0 treeRadius) := by
    intro t ht
    simpa [sh, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using ht.2
  have lhs : ContinuousOn (complexTreeSeries ∘ sh) C :=
    complexTreeSeries_continuousOn.comp (continuousOn_const.sub continuousOn_id) map
  have rhs : ContinuousOn (F ∘ criticalRoot) C := by
    intro t ht
    have c := fe (Metric.ball_subset_ball (min_le_right _ _) ht.1)
    have root : ContinuousAt criticalRoot t :=
      𝒸                                         (Or.inl (inward_closed_re ht.2)) (by norm_num)
    exact (c.comp root).continuousWithinAt
  exact eq.of_subset_closure lhs rhs sub clos

/-- After removal of the square-root term, the first nonanalytic term at the boundary
is cubic in the square-root coordinate. -/
theorem complexTreeSeries_boundary_remainder :
    ∃ δ > 0, ∃ c a : ℂ, c ≠ 0 ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) δ ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
        complexTreeSeries ((treeRadius : ℂ) - t) =
          1 + c * criticalRoot t + a * t + (criticalRoot t) ^ 3 * G (criticalRoot t) := by
  obtain ⟨d, dp, F, aF, F0, Fn, sheet⟩ := zz0z
  obtain ⟨G, Ga, tay⟩ := aF.exists_eventuallyEq_sum_add_pow_mul 3
  have at0 : Tendsto criticalRoot (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [zz0w] using criticalRoot_continuousAt_zero.tendsto
  have nice := at0.eventually tay
  have near : {t : ℂ | F (criticalRoot t) =
      (∑ i ∈ 𝒢            3, ((criticalRoot t) ^ i / (i.factorial : ℂ)) • iteratedDeriv i F 0) +
        (criticalRoot t) ^ 3 • G (criticalRoot t)} ∈ 𝓝 0 := nice
  obtain ⟨ε, ep, he⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min d ε, lt_min dp ep, deriv F 0, iteratedDeriv 2 F 0 / 2, Fn, G, Ga, ?_⟩
  intro t ht
  rw [sheet t ⟨Metric.ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩,
    he (Metric.ball_subset_ball (min_le_right _ _) ht.1)]
  simp [𝓈                    , F0, iteratedDeriv_zero, iteratedDeriv_one, criticalRoot_sq,
    𝔯            , smul_eq_mul]
  <;> ring

end PowerTowerRootCode

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private theorem criticalRoot_ne {z : ℂ} (hz : z ≠ 0) : criticalRoot z ≠ 0 := by
  intro h
  exact hz ((criticalRoot_sq z).symm.trans (by simp [h]))

private theorem criticalRoot_hasDerivAt {z : ℂ} (hz : z ∈ 𝓂                ) :
    HasDerivAt criticalRoot (1 / (2 * criticalRoot z)) z := by
  have raw := (Į                                   (c := (1/2 : ℂ)) hz).hasDerivAt
  change HasDerivAt criticalRoot _ z at raw
  convert raw using 1
  rw [show (1/2 : ℂ) - 1 = -(1/2) by ring, 𝕧               ]
  change 1 / (2 * criticalRoot z) = (1/2) * (criticalRoot z)⁻¹
  rw [one_div, mul_inv, one_div]

private noncomputable def criticalRemainder (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (criticalRoot z) ^ 3 * G (criticalRoot z)

private noncomputable def criticalRemainderFirst (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (3/2 : ℂ) * criticalRoot z * G (criticalRoot z) +
    (1/2 : ℂ) * (criticalRoot z) ^ 2 * deriv G (criticalRoot z)

private noncomputable def criticalRemainderSecond (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (3/4 : ℂ) * (criticalRoot z)⁻¹ * G (criticalRoot z) +
    (5/4 : ℂ) * deriv G (criticalRoot z) +
    (1/4 : ℂ) * criticalRoot z * deriv (deriv G) (criticalRoot z)

private theorem criticalRemainder_hasDerivAt {G : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ 𝓂                ) (a : AnalyticAt ℂ G (criticalRoot z)) :
    HasDerivAt (criticalRemainder G) (criticalRemainderFirst G z) z := by
  have h := criticalRoot_hasDerivAt hz
  have d := (h.pow 3).mul (a.differentiableAt.hasDerivAt.comp z h)
  change HasDerivAt (criticalRemainder G) _ z at d
  convert d using 1
  unfold criticalRemainderFirst
  simp only [𝓌                  , Pi.pow_apply]
  field_simp [criticalRoot_ne (𝓱                         hz)]
  <;> ring

private theorem criticalRemainderFirst_hasDerivAt {G : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ 𝓂                ) (a : AnalyticAt ℂ G (criticalRoot z)) :
    HasDerivAt (criticalRemainderFirst G) (criticalRemainderSecond G z) z := by
  have h := criticalRoot_hasDerivAt hz
  have f := a.differentiableAt.hasDerivAt.comp z h
  have g := a.deriv.differentiableAt.hasDerivAt.comp z h
  have d := ((h.const_mul (3/2 : ℂ)).mul f).add (((h.pow 2).const_mul (1/2 : ℂ)).mul g)
  change HasDerivAt (criticalRemainderFirst G) _ z at d
  convert d using 1
  unfold criticalRemainderSecond
  simp only [𝓌                  , Pi.pow_apply]
  field_simp [criticalRoot_ne (𝓱                         hz)]
  <;> ring

private theorem criticalRemainderSecond_norm_le {G : ℂ → ℂ} {z : ℂ} {M : ℝ} (hz : z ≠ 0)
    (small : ‖criticalRoot z‖ ≤ 1) (g0 : ‖G (criticalRoot z)‖ ≤ M)
    (g1 : ‖deriv G (criticalRoot z)‖ ≤ M) (g2 : ‖deriv (deriv G) (criticalRoot z)‖ ≤ M) :
    ‖criticalRemainderSecond G z‖ ≤ (9 / 4) * M / ‖criticalRoot z‖ := by
  have M0 := (norm_nonneg _).trans g0
  have rootpos : 0 < ‖criticalRoot z‖ := norm_pos_iff.mpr (criticalRoot_ne hz)
  have inv1 : 1 ≤ ‖criticalRoot z‖⁻¹ := (one_le_inv₀ rootpos).mpr small
  have small_inv : ‖criticalRoot z‖ ≤ ‖criticalRoot z‖⁻¹ := small.trans inv1
  have norms : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) ∧ ‖(5/4 : ℂ)‖ = (5/4 : ℝ) ∧
      ‖(1/4 : ℂ)‖ = (1/4 : ℝ) := by norm_num [norm_div]
  let a := (3/4 : ℂ) * (criticalRoot z)⁻¹ * G (criticalRoot z)
  let b := (5/4 : ℂ) * deriv G (criticalRoot z)
  let c := (1/4 : ℂ) * criticalRoot z * deriv (deriv G) (criticalRoot z)
  change ‖a + b + c‖ ≤ _
  calc
    _ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := add_le_add_left (norm_add_le a b) _
    _ ≤ (3/4 : ℝ) * ‖criticalRoot z‖⁻¹ * M +
        (5/4 : ℝ) * (‖criticalRoot z‖⁻¹ * M) +
        (1/4 : ℝ) * ‖criticalRoot z‖⁻¹ * M := by
      simp only [a, b, c, norm_mul, norm_inv, norms.1, norms.2.1, norms.2.2]
      have g1' := g1.trans (le_mul_of_one_le_left M0 inv1)
      gcongr
    _ = _ := by ring

/-- The nonanalytic cubic remainder has two complex derivatives on the slit disk.
The second derivative grows by at most the inverse of the square-root coordinate. -/
theorem criticalRemainder_local_bounds {G : ℂ → ℂ} (a : AnalyticAt ℂ G 0) :
    ∃ η > 0, ∃ M > 0, ∀ z ∈ Metric.ball (0 : ℂ) η, z ∈ 𝓂                 →
      HasDerivAt (criticalRemainder G) (criticalRemainderFirst G z) z ∧
      HasDerivAt (criticalRemainderFirst G) (criticalRemainderSecond G z) z ∧
      ‖criticalRemainder G z‖ ≤ M * ‖criticalRoot z‖ ^ 3 ∧
      ‖criticalRemainderFirst G z‖ ≤ 2 * M * ‖criticalRoot z‖ ∧
      ‖criticalRemainderSecond G z‖ ≤ (9 / 4) * M / ‖criticalRoot z‖ := by
  let M := ‖G 0‖ + ‖deriv G 0‖ + ‖deriv (deriv G) 0‖ + 1
  have M0 : 0 < M := by unfold M; positivity
  have lim : Tendsto criticalRoot (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [zz0w] using criticalRoot_continuousAt_zero.tendsto
  have nl : Tendsto (fun z => ‖criticalRoot z‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa [𝒩                ] using continuous_norm.continuousAt.tendsto.comp lim
  have ng0 := (a.continuousAt.norm.tendsto.eventually_le_const (show ‖G 0‖ < M by
    dsimp [M]; linarith [norm_nonneg (deriv G 0), norm_nonneg (deriv (deriv G) 0)]))
  have ng1 := (a.deriv.continuousAt.norm.tendsto.eventually_le_const (show ‖deriv G 0‖ < M by
    dsimp [M]; linarith [norm_nonneg (G 0), norm_nonneg (deriv (deriv G) 0)]))
  have ng2 := (a.deriv.deriv.continuousAt.norm.tendsto.eventually_le_const
    (show ‖deriv (deriv G) 0‖ < M by
      dsimp [M]; linarith [norm_nonneg (G 0), norm_nonneg (deriv G 0)]))
  have facts : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ G (criticalRoot z) ∧ ‖criticalRoot z‖ ≤ 1 ∧
      ‖G (criticalRoot z)‖ ≤ M ∧ ‖deriv G (criticalRoot z)‖ ≤ M ∧
      ‖deriv (deriv G) (criticalRoot z)‖ ≤ M := by
    filter_upwards [lim.eventually a.eventually_analyticAt, nl.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
      lim.eventually ng0, lim.eventually ng1, lim.eventually ng2] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  let P (z : ℂ) := AnalyticAt ℂ G (criticalRoot z) ∧ ‖criticalRoot z‖ ≤ 1 ∧
      ‖G (criticalRoot z)‖ ≤ M ∧ ‖deriv G (criticalRoot z)‖ ≤ M ∧
      ‖deriv (deriv G) (criticalRoot z)‖ ≤ M
  have nhds : {z | P z} ∈ 𝓝 (0 : ℂ) := facts
  obtain ⟨η, ηpos, hη⟩ := Metric.mem_nhds_iff.mp nhds
  refine ⟨η, ηpos, M, M0, ?_⟩
  intro z hz hslit
  obtain ⟨anal, small, g0, g1, g2⟩ := hη hz
  refine ⟨criticalRemainder_hasDerivAt hslit anal, criticalRemainderFirst_hasDerivAt hslit anal,
    ?_, ?_, criticalRemainderSecond_norm_le (𝓱                         hslit) small g0 g1 g2⟩
  · rw [criticalRemainder, norm_mul, norm_pow, mul_comm]
    gcongr
  · unfold criticalRemainderFirst
    refine (norm_add_le _ _).trans ?_
    have dec : ‖criticalRoot z‖ ^ 2 ≤ ‖criticalRoot z‖ := by
      rw [pow_two]
      exact mul_le_of_le_one_left (norm_nonneg _) small
    have norms : ‖(3/2 : ℂ)‖ = (3/2 : ℝ) ∧ ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
    simp only [norm_mul, norm_pow, norms.1, norms.2]
    calc
      _ ≤ (3/2 : ℝ) * ‖criticalRoot z‖ * M + (1/2 : ℝ) * ‖criticalRoot z‖ * M := by gcongr
      _ = _ := by ring

end PowerTowerRootCode


/-!
The four GammaSeq helper lemmas below are adapted from AnalyticCombinatorics,
chapter 4, SingularityGeneral.lean, by xiangyazi24 and contributors at commit
7a1157d76b30c95d646f2e908762702859fb83b8. The four lemmas were modified for
the platform toolchain. The Apache-2.0 license is included below.
-/

open Filter Finset Polynomial Asymptotics Complex
open scoped ENNReal NNReal BigOperators Topology

namespace BoundarySqrtModel

lemma ascPochhammer_eval_eq_prod_range_complex (n : ℕ) (r : ℂ) :
    𝖀               r (ascPochhammer ℂ n) = ∏ j ∈ 𝒢            n, (r + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ascPochhammer_succ_right, 𝕽                  , 𝕾                  , 𝕿                ,
        𝕼                      , ih, 𝔭                     ]

lemma choose_eq_prod_range_complex (α : ℂ) (n : ℕ) :
    𝔜           (α + n - 1) n = (∏ j ∈ 𝒢            n, (α + j)) / (n.factorial : ℂ) := by
  have hmul := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (R := ℂ) α n
  have hfac : (n.factorial : ℂ) * 𝔜           (α + n - 1) n =
      ∏ j ∈ 𝒢            n, (α + j) := by
    rw [← š                   α n]
    simpa [nsmul_eq_mul, 𝖁                                      ,
      ascPochhammer_eval_eq_prod_range_complex] using hmul
  have hne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast 𝕖                     n
  field_simp [hne]
  simpa [mul_comm] using hfac

lemma choose_eq_cpow_div_gammaSeq_complex {α : ℂ} (hα : ∀ m : ℕ, α ≠ -m)
    {n : ℕ} (hn : n ≠ 0) :
    𝔜           (α + n - 1) n =
      (n : ℂ)^α / ((α + n) * 𝒹                α n) := by
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast 𝕖                     n
  have hncast : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnpow : (n : ℂ)^α ≠ 0 := by
    rw [ĵ                       ]
    exact Or.inl hncast
  have hαn : α + n ≠ 0 := by
    intro h
    exact hα n (eq_neg_of_add_eq_zero_left h)
  have hprod : (∏ j ∈ 𝒢            n, (α + j)) ≠ 0 := by
    rw [Ŋ                      ]
    intro j hj hzero
    exact hα j (eq_neg_of_add_eq_zero_left hzero)
  have hGs : 𝒹                α n =
      (n : ℂ)^α * (n.factorial : ℂ) /
        ((∏ j ∈ 𝒢            n, (α + j)) * (α + n)) := by
    simp [𝒹               , 𝔭                     ]
  rw [choose_eq_prod_range_complex, hGs]
  field_simp [hfact, hprod, hαn, hnpow]

/-- Coefficients of the principal square root of one minus the variable. -/
noncomputable def sqrtModelCoeff (n : ℕ) : ℂ := 𝔜           ((-1 / 2 : ℂ) + n - 1) n

private theorem alpha_ne_neg_nat (m : ℕ) : (-1/2 : ℂ) ≠ -(m : ℂ) := by
  intro h
  have re : (-1/2 : ℝ) = -(m : ℝ) := by
    simpa [ĳ             ] using congrArg Ę          h
  have two : 2 * m = 1 := by exact_mod_cast (show (2 : ℝ) * m = 1 by linarith)
  omega

theorem sqrtModelCoeff_tilted :
    Tendsto (fun n : ℕ => sqrtModelCoeff n * 𝒿              ((n : ℝ) ^ (3/2 : ℝ)))
      atTop (𝓝 ((𝓇             (-1/2 : ℂ))⁻¹)) := by
  let α : ℂ := -1/2
  have hg : 𝓇             α ≠ 0 := 𝔮                     alpha_ne_neg_nat
  have div_l : Tendsto (fun n : ℕ => (n : ℂ) / (n + α)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop α
  have gamma_l : Tendsto (fun n => (𝒹                α n)⁻¹) atTop (𝓝 ((𝓇             α)⁻¹)) :=
    (Ŀ                              α).inv₀ hg
  have lim : Tendsto (fun n : ℕ => (n : ℂ) / (n + α) * (𝒹                α n)⁻¹)
      atTop (𝓝 ((𝓇             α)⁻¹)) := by simpa only [one_mul, Pi.mul_apply] using div_l.mul gamma_l
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sqrtModelCoeff, choose_eq_cpow_div_gammaSeq_complex alpha_ne_neg_nat hn.ne']
  have nc : 𝒿              ((n : ℝ) ^ (3/2 : ℝ)) = (n : ℂ) ^ (3/2 : ℂ) := by
    rw [Ġ                   (by positivity)]
    push_cast
    rfl
  rw [nc]
  change ((n : ℂ) / (n + α)) * (𝒹                α n)⁻¹ =
    (n : ℂ) ^ α / ((α + n) * 𝒹                α n) * (n : ℂ) ^ (3/2 : ℂ)
  symm
  calc
    _ = ((n : ℂ) ^ α * (n : ℂ) ^ (3/2 : ℂ)) / ((α + n) * 𝒹                α n) := by ring
    _ = (n : ℂ) / (((n : ℂ) + α) * 𝒹                α n) := by
      rw [← ķ                _ _ hnC, show α + 3/2 = 1 by ring, 𝕦               ,
        add_comm α (n : ℂ)]
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

theorem sqrtModelCoeff_summable_norm : Summable (fun n => ‖sqrtModelCoeff n‖) := by
  let M := ‖(𝓇             (-1/2 : ℂ))⁻¹‖ + 1
  have major : Summable (fun n : ℕ => M * (n : ℝ) ^ (-3/2 : ℝ)) :=
    ((Real.summable_nat_rpow).mpr (by norm_num)).mul_left M
  refine major.of_norm_bounded_eventually_nat ?_
  have bounded := sqrtModelCoeff_tilted.norm.eventually_le_const
    (show ‖(𝓇             (-1/2 : ℂ))⁻¹‖ < M by unfold M; linarith)
  filter_upwards [bounded, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
  have he : 0 < (n : ℝ) ^ (3/2 : ℝ) := 𝓋                    hnr _
  rw [norm_mul, 𝒲                , 𝒦                   he.le] at hn
  rw [show (-3/2 : ℝ) = -(3/2) by ring, 𝕲             (by positivity : 0 ≤ (n : ℝ))]
  simpa only [𝒱               , abs_of_nonneg (norm_nonneg _), ← div_eq_mul_inv] using (le_div_iff₀ he).mpr hn

private noncomputable def sqrtModel (z : ℂ) : ℂ := (1 - z) ^ (1 / 2 : ℂ)

theorem sqrtModel_series_on_closed_disk :
    EqOn sqrtModel (fun z : ℂ => ∑' n : ℕ, sqrtModelCoeff n * z ^ n)
      (Metric.closedBall 0 1) := by
  have raw := Ě                                                       (-1/2 : ℂ)
  have open_eq : EqOn sqrtModel (fun z : ℂ => ∑' n : ℕ, sqrtModelCoeff n * z ^ n)
      (Metric.ball 0 1) := by
    intro z hz
    have hh : z ∈ Metric.eball (0 : ℂ) 1 := by
      convert hz using 1
      rw [← Metric.eball_ofReal, 𝓗                 ]
    have h := raw.hasSum hh
    simp only [zero_add] at h
    have pow : 1 / (1 - z) ^ (-1/2 : ℂ) = sqrtModel z := by
      unfold sqrtModel
      rw [show (-1/2 : ℂ) = -(1/2) by ring, 𝕧               , one_div, inv_inv]
    rw [← pow, ← h.tsum_eq]
    exact tsum_congr fun n => by
      simp only [sqrtModelCoeff, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have c1 : ContinuousOn sqrtModel (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h : 0 ≤ (1 - z).re := by
      simp only [𝓿             , ę             ]
      linarith [(𝓹                      z).trans hn, le_abs_self z.re]
    have c := 𝒸                                         (Or.inl h)
      (show 0 < ((1/2 : ℂ)).re by norm_num)
    exact c.comp_continuousWithinAt ((continuousAt_const.sub continuousAt_id).continuousWithinAt)
  have c2 : ContinuousOn (fun z : ℂ => ∑' n : ℕ, sqrtModelCoeff n * z ^ n)
      (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
      sqrtModelCoeff_summable_norm ?_
    intro n z hz
    have hn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hn) (norm_nonneg (sqrtModelCoeff n))
  exact open_eq.of_subset_closure c1 c2 Metric.ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])

end BoundarySqrtModel

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private noncomputable def boundaryPoint (θ : ℝ) : ℂ :=
  (treeRadius : ℂ) * 𝒞           (I * (θ : ℂ))

private noncomputable def boundaryInward (θ : ℝ) : ℂ :=
  (treeRadius : ℂ) - boundaryPoint θ

private theorem zz08 (θ : ℝ) : ‖boundaryPoint θ‖ = treeRadius := by
  simp [boundaryPoint, 𝓵               , 𝓜             , 𝒦                   tree_radius_pos.le]

private theorem boundaryPoint_closed (θ : ℝ) :
    boundaryPoint θ ∈ Metric.closedBall (0 : ℂ) treeRadius := by
  simp [Metric.mem_closedBall, dist_zero_right, zz08]

private theorem boundaryInward_closed (θ : ℝ) :
    boundaryInward θ ∈ Metric.closedBall (treeRadius : ℂ) treeRadius := by
  simp [Metric.mem_closedBall, dist_eq_norm, boundaryInward, zz08]

private theorem zz0u (θ : ℝ) :
    HasDerivAt boundaryPoint (boundaryPoint θ * I) θ := by
  have h := (į                      (I * (θ : ℂ))).comp (θ : ℂ)
    ((hasDerivAt_id (θ : ℂ)).const_mul I)
  have f := h.comp_ofReal.const_mul (treeRadius : ℂ)
  change HasDerivAt boundaryPoint _ θ at f
  simpa [boundaryPoint, mul_assoc] using f

private theorem zz05 (θ : ℝ) :
    HasDerivAt boundaryInward (-(boundaryPoint θ * I)) θ :=
  (zz0u θ).const_sub _

private theorem boundaryInward_hasDerivAt_twice (θ : ℝ) :
    HasDerivAt (fun x => -(boundaryPoint x * I)) (boundaryPoint θ) θ := by
  have f := ((zz0u θ).mul_const I).neg
  have val : -((boundaryPoint θ * I) * I) = boundaryPoint θ := by simp [mul_assoc, I_mul_I]
  change HasDerivAt (fun x => -(boundaryPoint x * I)) (-((boundaryPoint θ * I) * I)) θ at f
  rwa [val] at f

private theorem zz0a : boundaryInward 0 = 0 := by
  simp [boundaryInward, boundaryPoint]

private theorem boundaryPoint_periodic : 𝒻                 boundaryPoint (2 * Real.pi) := by
  intro θ
  have he : 𝒞           (I * (↑(2 * Real.pi) : ℂ)) = 1 := by
    convert 𝔏                                1 using 1
    push_cast
    ring
  unfold boundaryPoint
  rw [𝕕                 , mul_add, 𝓺              , he, mul_one]

private theorem boundaryInward_periodic : 𝒻                 boundaryInward (2 * Real.pi) := by
  intro θ
  simp [boundaryInward, boundaryPoint_periodic θ]

private theorem boundaryPoint_ne_positive {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    boundaryPoint θ ≠ (treeRadius : ℂ) := by
  intro eq
  have h := Complex.ofReal_ne_zero.mpr tree_radius_pos.ne'
  have e : 𝒞           (I * (θ : ℂ)) = 1 :=
    mul_left_cancel₀ h (by simpa [boundaryPoint] using eq)
  obtain ⟨k, hk⟩ := Ĳ.mp                      e
  have eθ : θ = (k : ℝ) * (2 * Real.pi) := by
    simpa [𝔟             , 𝓜             ] using congrArg ĭ          hk
  have p := BoundaryFourierDecay.positive_period
  have prodpos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := eθ ▸ hθ.1
  have hl : (0 : ℝ) < k := pos_of_mul_pos_left prodpos p.le
  have hr : (k : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ p.le
    simpa only [one_mul, ← eθ] using hθ.2
  have hkl : 0 < k := by exact_mod_cast hl
  have hkr : k < 1 := by exact_mod_cast hr
  omega

private theorem boundaryInward_slit {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    boundaryInward θ ∈ 𝓂                 := by
  have ne : boundaryInward θ ≠ 0 := fun h =>
    boundaryPoint_ne_positive hθ (sub_eq_zero.mp h).symm
  exact 𝓍.mpr                         (Or.inl (inward_closed_re_pos (boundaryInward_closed θ) ne))

/-- The angular coordinate is comparable to the angle near zero. This also supplies the
corresponding estimate near one period by translation. -/
theorem boundaryInward_linear_norm :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      treeRadius / 2 * |θ| ≤ ‖boundaryInward θ‖ ∧ ‖boundaryInward θ‖ ≤ 2 * treeRadius * |θ| := by
  have h := (hasDerivAt_iff_tendsto_slope.mp (zz05 0)).norm
  have hn : ‖-(boundaryPoint 0 * I)‖ = treeRadius := by simp [norm_mul, zz08]
  rw [hn] at h
  have hp := tree_radius_pos
  filter_upwards [h.eventually_const_le (show treeRadius / 2 < treeRadius by linarith),
    h.eventually_le_const (show treeRadius < 2 * treeRadius by linarith), self_mem_nhdsWithin] with θ lo hi hn
  have hz : θ ≠ 0 := by simpa using hn
  have ha := abs_pos.mpr hz
  have slope_norm : ‖slope boundaryInward 0 θ‖ = ‖boundaryInward θ‖ / |θ| := by
    simp [slope_def_module, zz0a, norm_smul, norm_inv, 𝒱               , div_eq_mul_inv, mul_comm]
  rw [slope_norm] at lo hi
  exact ⟨(le_div_iff₀ ha).mp lo, (div_le_iff₀ ha).mp hi⟩

end PowerTowerRootCode

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private noncomputable def tiltedTreeCoeff (n : ℕ) : ℂ :=
  ((codeFamily n).card : ℂ) * (treeRadius : ℂ) ^ n

/-- An inverse-square error against the leading square-root model suffices for the
asymptotic count, the adjacent ratio, and the canonical tower graph conclusion. -/
theorem zz0n {K : ℂ} {M : ℝ} (hK : K ≠ 0)
    (error : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 *
      ‖tiltedTreeCoeff n - K * BoundarySqrtModel.sqrtModelCoeff n‖ ≤ M) :
    type_of% @OMA.S_mo_324203.main := by
  let L : ℂ := K * (𝓇             (-1/2 : ℂ))⁻¹
  have gn : 𝓇             (-1/2 : ℂ) ≠ 0 :=
    𝔮                     BoundarySqrtModel.alpha_ne_neg_nat
  have Ln : L ≠ 0 := mul_ne_zero hK (inv_ne_zero gn)
  let scale (n : ℕ) := 𝒿              ((n : ℝ) ^ (3/2 : ℝ))
  have model : Tendsto (fun n => (K * BoundarySqrtModel.sqrtModelCoeff n) * scale n) atTop (𝓝 L) := by
    simpa [L, scale, mul_assoc] using BoundarySqrtModel.sqrtModelCoeff_tilted.const_mul K
  let difference (n : ℕ) := (tiltedTreeCoeff n - K * BoundarySqrtModel.sqrtModelCoeff n) * scale n
  have scale_lim : Tendsto (fun n : ℕ => M * (n : ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    have tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
    simpa using tend.const_mul M
  have upper : ∀ᶠ n in atTop, ‖difference n‖ ≤ M * (n : ℝ) ^ (-(1/2) : ℝ) := by
    filter_upwards [error, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    have h : (0 : ℝ) < n := by exact_mod_cast hnpos
    have exponent : (n : ℝ) ^ (3/2 : ℝ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(1/2) : ℝ) := by
      rw [← 𝕨                , ← Real.rpow_add h]
      congr 1
      norm_num
    simp only [difference, scale, norm_mul, 𝒲                ,
      𝒦                   (𝕬                h.le _)]
    rw [exponent, ← mul_assoc, mul_comm ‖tiltedTreeCoeff n - K * BoundarySqrtModel.sqrtModelCoeff n‖]
    exact mul_le_mul_of_nonneg_right hn (𝕬                h.le _)
  have diff0 : Tendsto difference atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) upper scale_lim
  have scaled : Tendsto (fun n => tiltedTreeCoeff n * scale n) atTop (𝓝 L) := by
    have h := model.add diff0
    rw [add_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by
      change (K * BoundarySqrtModel.sqrtModelCoeff n) * scale n + difference n = _
      unfold difference
      ring
  have real_values (n : ℕ) : tiltedTreeCoeff n * scale n =
      𝒿              (treeTerm treeRadius n * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    simp [tiltedTreeCoeff, scale, treeTerm]
  have imaginary : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L.im) := by
    simpa only [𝒩                , real_values, 𝓠                ] using
      (ĺ.tendsto                     L).comp scaled
  have imaginary_zero : L.im = 0 := tendsto_nhds_unique imaginary tendsto_const_nhds
  have re_ne : L.re ≠ 0 := fun h => Ln (𝔰           (by simpa using h) (by simpa using imaginary_zero))
  have scaled_real : Tendsto (fun n => treeTerm treeRadius n * (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 L.re) := by
    simpa only [𝒩                , real_values, 𝒷                ] using
      (ĸ.tendsto                     L).comp scaled
  exact canonical_convergence_of_adjacent_ratio
    (adjacent_ratio_of_tilted_counts tree_radius_pos re_ne scaled_real)

end PowerTowerRootCode

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private noncomputable def boundaryResidual (c : ℂ) (θ : ℝ) : ℂ :=
  complexTreeSeries (boundaryPoint θ) - c * criticalRoot (boundaryInward θ)

private theorem boundaryPoint_continuous : Continuous boundaryPoint :=
  continuous_iff_continuousAt.mpr (fun x => (zz0u x).continuousAt)

private theorem boundaryInward_continuous : Continuous boundaryInward :=
  continuous_const.sub boundaryPoint_continuous

private theorem boundaryResidual_periodic (c : ℂ) : 𝒻                 (boundaryResidual c) (2 * Real.pi) := by
  intro θ
  simp only [boundaryResidual, boundaryPoint_periodic θ, boundaryInward_periodic θ]

private theorem boundaryResidual_eq_near {d : ℝ} (dp : 0 < d) {c a : ℂ} {G : ℂ → ℂ}
    (expansion : ∀ t ∈ Metric.ball (0 : ℂ) d ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
      complexTreeSeries ((treeRadius : ℂ) - t) =
        1 + c * criticalRoot t + a * t + (criticalRoot t) ^ 3 * G (criticalRoot t)) :
    boundaryResidual c =ᶠ[𝓝 0] fun θ => 1 + a * boundaryInward θ + criticalRemainder G (boundaryInward θ) := by
  have lim : Tendsto boundaryInward (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have b : ContinuousAt boundaryInward (0 : ℝ) := boundaryInward_continuous.continuousAt
    simpa only [zz0a] using b.tendsto
  filter_upwards [lim.eventually (Metric.ball_mem_nhds (0 : ℂ) dp)] with θ hθ
  have eq := expansion (boundaryInward θ) ⟨hθ, boundaryInward_closed θ⟩
  rw [show (treeRadius : ℂ) - boundaryInward θ = boundaryPoint θ by unfold boundaryInward; ring] at eq
  unfold boundaryResidual criticalRemainder
  rw [eq]
  ring

private theorem boundaryInward_slit_near_zero :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), boundaryInward θ ∈ 𝓂                 := by
  have p := BoundaryFourierDecay.positive_period
  have mem : ∀ᶠ θ in 𝓝 (0 : ℝ), θ ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr p, p⟩
  filter_upwards [mem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ hs hn
  have ne : θ ≠ 0 := by simpa using hn
  rcases ne.lt_or_gt with neg | pos
  · rw [← boundaryInward_periodic θ]
    exact boundaryInward_slit ⟨by linarith [hs.1], by linarith⟩
  · exact boundaryInward_slit ⟨pos, hs.2⟩

private theorem boundaryResidual_contDiffAt {c : ℂ} {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) : ContDiffAt ℝ 2 (boundaryResidual c) θ := by
  obtain ⟨f, fa, he⟩ := analytic_continuation_off_positive_radius
    (zz08 θ) (boundaryPoint_ne_positive hθ)
  have fcd : ContDiffAt ℝ 2 f (boundaryPoint θ) := (fa.contDiffAt (n := 2)).restrict_scalars ℝ
  have bcd : ContDiffAt ℝ 2 boundaryPoint θ := by
    have a : AnalyticAt ℂ (fun z : ℂ => (treeRadius : ℂ) * 𝒞           (I * z)) (θ : ℂ) :=
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
    have c : ContDiffAt ℝ 2 (fun z : ℂ => (treeRadius : ℂ) * 𝒞           (I * z)) (θ : ℂ) :=
      (a.contDiffAt (n := 2)).restrict_scalars ℝ
    exact c.comp θ ġ.contDiff.contDiffAt                
  have inward_cd : ContDiffAt ℝ 2 boundaryInward θ := contDiffAt_const.sub bcd
  have root_a : AnalyticAt ℂ criticalRoot (boundaryInward θ) :=
    analyticAt_id.cpow analyticAt_const (boundaryInward_slit hθ)
  have root_cd : ContDiffAt ℝ 2 criticalRoot (boundaryInward θ) :=
    (root_a.contDiffAt (n := 2)).restrict_scalars ℝ
  have lim : Tendsto boundaryPoint (𝓝 θ)
      (𝓝[Metric.closedBall (0 : ℂ) treeRadius] boundaryPoint θ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ boundaryPoint_continuous.continuousAt
      (Eventually.of_forall boundaryPoint_closed)
  have hmodel : ContDiffAt ℝ 2 (fun x => f (boundaryPoint x) - c * criticalRoot (boundaryInward x)) θ :=
    (fcd.comp θ bcd).sub (contDiffAt_const.mul (root_cd.comp θ inward_cd))
  refine hmodel.congr_of_eventuallyEq ?_
  filter_upwards [lim.eventually he] with x hx
  simp [boundaryResidual, hx]

private theorem zz0k {G : ℂ → ℂ} (Ga : AnalyticAt ℂ G 0) :
    ∃ M > 0, ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ‖criticalRemainder G (boundaryInward θ)‖ ≤ M * ‖criticalRoot (boundaryInward θ)‖ ^ 3 ∧
      HasDerivAt (fun x => criticalRemainder G (boundaryInward x))
        (criticalRemainderFirst G (boundaryInward θ) * (-(boundaryPoint θ * I))) θ ∧
      HasDerivAt (fun x => criticalRemainderFirst G (boundaryInward x))
        (criticalRemainderSecond G (boundaryInward θ) * (-(boundaryPoint θ * I))) θ ∧
      ‖criticalRemainderFirst G (boundaryInward θ)‖ ≤ 2 * M * ‖criticalRoot (boundaryInward θ)‖ ∧
      ‖criticalRemainderSecond G (boundaryInward θ)‖ ≤ (9 / 4) * M / ‖criticalRoot (boundaryInward θ)‖ := by
  obtain ⟨η, ηpos, M, M0, main⟩ := criticalRemainder_local_bounds Ga
  refine ⟨M, M0, ?_⟩
  have lim : Tendsto boundaryInward (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have b : ContinuousAt boundaryInward (0 : ℝ) := boundaryInward_continuous.continuousAt
    simpa only [zz0a] using b.tendsto
  have near : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), boundaryInward θ ∈ Metric.ball (0 : ℂ) η :=
    (lim.eventually (Metric.ball_mem_nhds (0 : ℂ) ηpos)).filter_mono nhdsWithin_le_nhds
  filter_upwards [near, boundaryInward_slit_near_zero] with θ ht hs
  obtain ⟨d1, d2, e0, e1, e2⟩ := main (boundaryInward θ) ht hs
  have t := zz05 θ
  refine ⟨e0, ?_, ?_, e1, e2⟩
  · simpa [𝒩                , smul_eq_mul] using
      HasFDerivAt.comp_hasDerivAt θ d1.complexToReal_fderiv t
  · simpa [𝒩                , smul_eq_mul] using
      HasFDerivAt.comp_hasDerivAt θ d2.complexToReal_fderiv t

end PowerTowerRootCode

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private noncomputable def inwardDerivative (θ : ℝ) : ℂ := -(boundaryPoint θ * I)

private theorem inwardDerivative_norm (θ : ℝ) : ‖inwardDerivative θ‖ = treeRadius := by
  simp [inwardDerivative, zz08]

private theorem inwardDerivative_continuous : Continuous inwardDerivative :=
  (boundaryPoint_continuous.mul continuous_const).neg

private theorem angularRoot_lim :
    Tendsto (fun θ : ℝ => ‖criticalRoot (boundaryInward θ)‖) (𝓝 0) (𝓝 0) := by
  have root : ContinuousAt (fun θ : ℝ => criticalRoot (boundaryInward θ)) 0 :=
    (show ContinuousAt criticalRoot (boundaryInward 0) by rw [zz0a]; exact
      criticalRoot_continuousAt_zero).comp boundaryInward_continuous.continuousAt
  simpa only [zz0a, zz0w, norm_zero] using root.norm.tendsto

private theorem angularCubic_regular_at_zero {G : ℂ → ℂ} (Ga : AnalyticAt ℂ G 0) :
    HasDerivAt (fun θ => criticalRemainder G (boundaryInward θ)) 0 0 ∧
    ContinuousAt (deriv (fun θ => criticalRemainder G (boundaryInward θ))) 0 := by
  let w (θ : ℝ) := criticalRemainder G (boundaryInward θ)
  have w0 : w 0 = 0 := by simp [w, criticalRemainder, zz0a, zz0w]
  let r := treeRadius
  have r0 : 0 < r := tree_radius_pos
  obtain ⟨M, M0, hM⟩ := zz0k Ga
  have slopeBound : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ‖slope w 0 θ‖ ≤ (M * (2 * r)) * ‖criticalRoot (boundaryInward θ)‖ := by
    filter_upwards [hM, boundaryInward_linear_norm, self_mem_nhdsWithin] with θ a b hθ
    have nonzero : θ ≠ 0 := by simpa using hθ
    have hpos := abs_pos.mpr nonzero
    have h0 : ‖slope w 0 θ‖ = ‖w θ‖ / |θ| := by
      simp [slope_def_module, w0, norm_inv, 𝒱               , div_eq_mul_inv, mul_comm]
    have mass : ‖w θ‖ ≤ ((M * (2 * r)) * ‖criticalRoot (boundaryInward θ)‖) * |θ| := by
      calc
        ‖w θ‖ ≤ M * ‖criticalRoot (boundaryInward θ)‖ ^ 3 := a.1
        _ = M * ‖boundaryInward θ‖ * ‖criticalRoot (boundaryInward θ)‖ := by
          rw [← criticalRoot_norm (boundaryInward θ)]
          ring
        _ ≤ _ := by
          calc
            _ ≤ M * (2 * r * |θ|) * ‖criticalRoot (boundaryInward θ)‖ := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b.2 M0.le) (norm_nonneg _)
            _ = _ := by ring
    rw [h0]
    exact (div_le_iff₀ hpos).mpr mass
  have lim_v : Tendsto (fun θ : ℝ => ‖criticalRoot (boundaryInward θ)‖) (𝓝[≠] 0) (𝓝 0) :=
    angularRoot_lim.mono_left nhdsWithin_le_nhds
  have hD : HasDerivAt w 0 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) slopeBound
      (by simpa using lim_v.const_mul (M * (2*r)))
  refine ⟨hD, continuousAt_iff_punctured_nhds.mpr ?_⟩
  rw [hD.deriv, tendsto_zero_iff_norm_tendsto_zero]
  have drop : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ‖deriv w θ‖ ≤ (2 * M * r) * ‖criticalRoot (boundaryInward θ)‖ := by
    filter_upwards [hM] with θ h
    have eq := h.2.1.deriv
    change deriv w θ = _ at eq
    rw [eq, norm_mul, norm_neg, norm_mul, zz08, norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_right h.2.2.2.1 r0.le).trans_eq (by ring)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) drop
    (by simpa using lim_v.const_mul (2*M*r))

/-- The angular remainder after subtraction of the square-root term has a first derivative
continuous at the endpoint of the period. -/
theorem boundaryResidual_regular_at_zero {d : ℝ} (dp : 0 < d) {c a : ℂ} {G : ℂ → ℂ}
    (Ga : AnalyticAt ℂ G 0)
    (expansion : ∀ t ∈ Metric.ball (0 : ℂ) d ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
      complexTreeSeries ((treeRadius : ℂ) - t) =
        1 + c * criticalRoot t + a * t + (criticalRoot t) ^ 3 * G (criticalRoot t)) :
    HasDerivAt (boundaryResidual c) (a * inwardDerivative 0) 0 ∧
      ContinuousAt (deriv (boundaryResidual c)) 0 := by
  let w (θ : ℝ) := criticalRemainder G (boundaryInward θ)
  have e := boundaryResidual_eq_near dp expansion
  obtain ⟨hd, hc⟩ := angularCubic_regular_at_zero Ga
  have d0 := (((zz05 0).const_mul a).const_add 1).add hd
  have residual0 : HasDerivAt (boundaryResidual c) (a * inwardDerivative 0) 0 := by
    simpa [inwardDerivative] using d0.congr_of_eventuallyEq e
  refine ⟨residual0, continuousAt_iff_punctured_nhds.mpr ?_⟩
  rw [residual0.deriv]
  obtain ⟨M, M0, hw⟩ := zz0k Ga
  have eq : deriv (boundaryResidual c) =ᶠ[𝓝[≠] 0]
      fun θ => a * inwardDerivative θ + deriv w θ := by
    filter_upwards [e.deriv.filter_mono nhdsWithin_le_nhds, hw] with θ he hw
    have dθ := (((zz05 θ).const_mul a).const_add 1).add hw.2.1
    have d := dθ.deriv
    change deriv (fun θ => 1 + a * boundaryInward θ + criticalRemainder G (boundaryInward θ)) θ = _ at d
    rw [he, d]
    change _ = a * inwardDerivative θ + deriv (fun θ => criticalRemainder G (boundaryInward θ)) θ
    rw [hw.2.1.deriv]
    rfl
  have cont : ContinuousAt (fun θ => a * inwardDerivative θ + deriv w θ) 0 :=
    (inwardDerivative_continuous.continuousAt.const_mul a).add hc
  have l := cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have at0 : a * inwardDerivative 0 + deriv w 0 = a * inwardDerivative 0 := by
    rw [hd.deriv, add_zero]
  rw [at0] at l
  exact l.congr' eq.symm

end PowerTowerRootCode

open Filter Finset Set Complex
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private theorem boundaryResidual_second_eq {d : ℝ} (dp : 0 < d) {c a : ℂ} {G : ℂ → ℂ}
    (Ga : AnalyticAt ℂ G 0)
    (expansion : ∀ t ∈ Metric.ball (0 : ℂ) d ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
      complexTreeSeries ((treeRadius : ℂ) - t) =
        1 + c * criticalRoot t + a * t + (criticalRoot t) ^ 3 * G (criticalRoot t)) :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), deriv (deriv (boundaryResidual c)) θ =
      a * boundaryPoint θ +
        (criticalRemainderSecond G (boundaryInward θ) * (inwardDerivative θ) ^ 2 +
          criticalRemainderFirst G (boundaryInward θ) * boundaryPoint θ) := by
  let w (θ : ℝ) := criticalRemainder G (boundaryInward θ)
  have e := boundaryResidual_eq_near dp expansion
  obtain ⟨M, M0, hM⟩ := zz0k Ga
  have eq : deriv (boundaryResidual c) =ᶠ[𝓝[≠] 0] fun θ => a * inwardDerivative θ + deriv w θ := by
    filter_upwards [e.deriv.filter_mono nhdsWithin_le_nhds, hM] with θ he hm
    have d := (((zz05 θ).const_mul a).const_add 1).add hm.2.1
    have de := d.deriv
    change deriv (fun θ => 1 + a * boundaryInward θ + criticalRemainder G (boundaryInward θ)) θ = _ at de
    rw [he, de]
    change _ = _ + deriv (fun θ => criticalRemainder G (boundaryInward θ)) θ
    rw [hm.2.1.deriv]
    rfl
  have first : deriv w =ᶠ[𝓝[≠] 0] fun θ => criticalRemainderFirst G (boundaryInward θ) * inwardDerivative θ := by
    filter_upwards [hM] with θ hm using hm.2.1.deriv
  have rhs : deriv (boundaryResidual c) =ᶠ[𝓝[≠] 0]
      fun θ => a * inwardDerivative θ + criticalRemainderFirst G (boundaryInward θ) * inwardDerivative θ := by
    filter_upwards [eq, first] with θ e1 e2
    rw [e1, e2]
  filter_upwards [rhs.nhdsNE_deriv, hM] with θ hθ hm
  rw [hθ]
  have t := boundaryInward_hasDerivAt_twice θ
  have h := (t.const_mul a).add (hm.2.2.1.mul t)
  have he := h.deriv
  change deriv (fun θ => a * inwardDerivative θ +
    criticalRemainderFirst G (boundaryInward θ) * inwardDerivative θ) θ = _ at he
  rw [he]
  unfold inwardDerivative
  ring

/-- The angular second derivative of the analytic remainder is bounded near the endpoint
by a constant plus an inverse square root, which is integrable. -/
theorem boundaryResidual_second_bound_at_zero {d : ℝ} (dp : 0 < d) {c a : ℂ} {G : ℂ → ℂ}
    (Ga : AnalyticAt ℂ G 0)
    (expansion : ∀ t ∈ Metric.ball (0 : ℂ) d ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
      complexTreeSeries ((treeRadius : ℂ) - t) =
        1 + c * criticalRoot t + a * t + (criticalRoot t) ^ 3 * G (criticalRoot t)) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ‖deriv (deriv (boundaryResidual c)) θ‖ ≤ B + C * |θ| ^ (-(1/2) : ℝ) := by
  obtain ⟨M, M0, hM⟩ := zz0k Ga
  let r := treeRadius
  have r0 : 0 < r := tree_radius_pos
  let B := ‖a‖ * r + 2 * M * r
  let K := (9/4 : ℝ) * M * r ^ 2
  let C := K / 𝓎         (r / 2)
  have K0 : 0 ≤ K := by unfold K; positivity
  have C0 : 0 ≤ C := by unfold C; positivity
  refine ⟨B, C, by unfold B; positivity, C0, ?_⟩
  have small := (angularRoot_lim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  filter_upwards [hM, boundaryResidual_second_eq dp Ga expansion, boundaryInward_linear_norm,
    small, self_mem_nhdsWithin] with θ hm eq hlin small hne
  let v := ‖criticalRoot (boundaryInward θ)‖
  have θne : θ ≠ 0 := by simpa using hne
  have θp := abs_pos.mpr θne
  have low : 𝓎         (r / 2) * 𝓎         |θ| ≤ v := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ r / 2)]
    have h := Real.sqrt_le_sqrt hlin.1
    rw [← criticalRoot_norm (boundaryInward θ), Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have denom : 0 < 𝓎         (r / 2) * 𝓎         |θ| := by positivity
  have inv : K / v ≤ C * |θ| ^ (-(1/2) : ℝ) := by
    calc
      _ ≤ K / (𝓎         (r / 2) * 𝓎         |θ|) := div_le_div_of_nonneg_left K0 denom low
      _ = _ := by
        unfold C
        rw [𝕲             (abs_nonneg _), ← Real.sqrt_eq_rpow, div_mul_eq_div_div, div_eq_mul_inv]
  rw [eq]
  calc
    _ ≤ ‖a * boundaryPoint θ‖ +
      (‖criticalRemainderSecond G (boundaryInward θ) * (inwardDerivative θ) ^ 2‖ +
       ‖criticalRemainderFirst G (boundaryInward θ) * boundaryPoint θ‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ‖a‖ * r + (((9/4 : ℝ) * M / v) * r ^ 2 + (2*M*v) * r) := by
      simp only [norm_mul, norm_pow, zz08, inwardDerivative_norm]
      exact add_le_add_right (add_le_add
        (mul_le_mul_of_nonneg_right hm.2.2.2.2 (sq_nonneg r))
        (mul_le_mul_of_nonneg_right hm.2.2.2.1 r0.le)) _
    _ ≤ B + K / v := by
      unfold B K
      calc
        _ ≤ ‖a‖ * r + (((9/4 : ℝ) * M / v) * r ^ 2 + (2*M*1) * r) := by gcongr
        _ = _ := by ring
    _ ≤ _ := add_le_add_right inv _

end PowerTowerRootCode

open Filter Finset Set Complex MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace PowerTowerRootCode

private theorem angular_deriv_periodic {f : ℝ → ℂ} {T : ℝ} (h : 𝒻                 f T) :
    𝒻                 (deriv f) T := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → ℂ => deriv g x) (funext h)

private theorem angular_continuousAt_period {f : ℝ → ℂ} {T : ℝ} (p : 𝒻                 f T)
    (h : ContinuousAt f 0) : ContinuousAt f T := by
  have eq (x : ℝ) : f (x - T) = f x := by
    simpa only [sub_add_cancel] using (p (x - T)).symm
  have hs : ContinuousAt (fun x : ℝ => x - T) T := (continuous_id.sub continuous_const).continuousAt
  have hc : ContinuousAt f ((fun x : ℝ => x - T) T) := by simpa using h
  have hcomp := ContinuousAt.comp (f := fun x : ℝ => x - T) hc hs
  simpa only [𝒩                , eq] using hcomp

private theorem zz0l {f : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ}
    (ab : a ≤ b) (cf : ContinuousOn f (Ioo a b)) (ig : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Ioo a b, ‖f x‖ ≤ g x) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ab] at ig ⊢
  exact ig.mono' (cf.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono h)

private theorem residual_integrable_second {f : ℝ → ℂ} {T B C : ℝ} (Tp : 0 < T)
    (p : 𝒻                 f T) (cf : ContinuousOn (deriv (deriv f)) (Ioo 0 T))
    (bounds : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ‖deriv (deriv f) θ‖ ≤ B + C * |θ| ^ (-(1/2) : ℝ)) :
    IntervalIntegrable (deriv (deriv f)) volume 0 T := by
  let g := deriv (deriv f)
  let m (x : ℝ) := B + C * x ^ (-(1/2) : ℝ)
  obtain ⟨δ, δp, hδ⟩ := Metric.mem_nhdsWithin_iff.mp bounds
  let ε := min (δ/2) (T/4)
  have εp : 0 < ε := lt_min (by positivity) (by positivity)
  have εδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have εT : ε ≤ T/4 := min_le_right _ _
  have mid : ε < T - ε := by linarith
  have right : T - ε < T := by linarith
  have model : IntervalIntegrable m volume 0 ε := by
    exact intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2))).const_mul C)
  have near (x : ℝ) (hne : x ≠ 0) (hx : |x| < δ) :
      ‖g x‖ ≤ B + C * |x| ^ (-(1/2) : ℝ) :=
    hδ ⟨by simpa [Metric.mem_ball, 𝓯           ] using hx, by simpa using hne⟩
  have leftInt : IntervalIntegrable g volume 0 ε := by
    apply zz0l εp.le (cf.mono ?_) model
    · intro x hx
      rw [show m x = B + C * |x| ^ (-(1/2) : ℝ) by rw [abs_of_pos hx.1] ]
      exact near x (ne_of_gt hx.1) (by rw [abs_of_pos hx.1]; exact hx.2.trans εδ)
    · intro x hx
      exact ⟨hx.1, by linarith [hx.2]⟩
  have midInt : IntervalIntegrable g volume ε (T - ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le mid.le]
    exact cf.mono (fun x hx => ⟨εp.trans_le hx.1, hx.2.trans_lt right⟩)
  have rightInt : IntervalIntegrable g volume (T - ε) T := by
    have reflected : IntervalIntegrable (fun x => m (T - x)) volume (T - ε) T := by
      simpa only [sub_zero] using (model.comp_sub_left T).symm
    apply zz0l right.le (cf.mono ?_) reflected
    · intro x hx
      have per := angular_deriv_periodic (angular_deriv_periodic p) (x - T)
      change g (x - T + T) = g (x - T) at per
      rw [sub_add_cancel] at per
      have abs_eq : |x - T| = T - x := by rw [abs_of_neg (sub_neg.mpr hx.2)]; ring
      change ‖g x‖ ≤ m (T - x)
      rw [per]
      have h := near (x - T) (sub_ne_zero.mpr hx.2.ne) (by rw [abs_eq]; linarith [hx.1])
      simpa only [m, abs_eq] using h
    · intro x hx
      exact ⟨by linarith [hx.1], hx.2⟩
  exact (leftInt.trans midInt).trans rightInt

private theorem boundaryTree_continuous : Continuous (fun x => complexTreeSeries (boundaryPoint x)) :=
  complexTreeSeries_continuousOn.comp_continuous boundaryPoint_continuous boundaryPoint_closed

private theorem boundaryRoot_continuous : Continuous (fun x => criticalRoot (boundaryInward x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : ContinuousAt criticalRoot (boundaryInward x) :=
    𝒸                                         (Or.inl (inward_closed_re (boundaryInward_closed x)))
      (by norm_num : 0 < (1/2 : ℂ).re)
  exact h.comp boundaryInward_continuous.continuousAt

/-- After subtracting the leading square root, the Fourier error is inverse-square. -/
theorem boundaryResidual_fourier_decay {d : ℝ} (dp : 0 < d) {c a : ℂ} {G : ℂ → ℂ}
    (Ga : AnalyticAt ℂ G 0)
    (expansion : ∀ t ∈ Metric.ball (0 : ℂ) d ∩ Metric.closedBall (treeRadius : ℂ) treeRadius,
      complexTreeSeries ((treeRadius : ℂ) - t) =
        1 + c * criticalRoot t + a * t + (criticalRoot t) ^ 3 * G (criticalRoot t)) :
    ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 →
      (n : ℝ) ^ 2 * ‖fourierCoeffOn BoundaryFourierDecay.positive_period
        (boundaryResidual c) n‖ ≤ M := by
  let T := 2 * Real.pi
  let f := boundaryResidual c
  have Tp : 0 < T := BoundaryFourierDecay.positive_period
  have p : 𝒻                 f T := boundaryResidual_periodic c
  have pd := angular_deriv_periodic p
  have cf : Continuous f := boundaryTree_continuous.sub (continuous_const.mul boundaryRoot_continuous)
  have smooth : ContDiffOn ℝ 2 f (Ioo 0 T) :=
    fun x hx => (boundaryResidual_contDiffAt hx).contDiffWithinAt
  have smooth' : ContDiffOn ℝ 1 (deriv f) (Ioo 0 T) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp smooth |>.2.2
  have smooth'' : ContDiffOn ℝ 0 (deriv (deriv f)) (Ioo 0 T) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp smooth' |>.2.2
  have d0 := (boundaryResidual_regular_at_zero dp Ga expansion).2
  have dT := angular_continuousAt_period pd d0
  have cf' : ContinuousOn (deriv f) [[0, T]] := by
    rw [uIcc_of_le Tp.le]
    intro x hx
    by_cases h0 : x = 0
    · subst x
      exact d0.continuousWithinAt
    by_cases hT : x = T
    · subst x
      exact dT.continuousWithinAt
    have inter : x ∈ Ioo 0 T := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 hT⟩
    exact ((smooth' x inter).contDiffAt (isOpen_Ioo.mem_nhds inter)).continuousAt.continuousWithinAt
  have df : ∀ x ∈ Ioo 0 T, HasDerivAt f (deriv f x) x := by
    intro x hx
    exact ((boundaryResidual_contDiffAt hx).differentiableAt (by decide)).hasDerivAt
  have df' : ∀ x ∈ Ioo 0 T, HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    intro x hx
    exact (((smooth' x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
  obtain ⟨B, C, _, _, h⟩ := boundaryResidual_second_bound_at_zero dp Ga expansion
  have int := residual_integrable_second Tp p smooth''.continuousOn h
  refine ⟨(1 / T) * ∫ x in (0 : ℝ)..T, ‖deriv (deriv f) x‖, fun n hn => ?_⟩
  exact BoundaryFourierDecay.twice_differentiable_coeff_bound cf.continuousOn cf' df df'
    (by simpa only [zero_add] using p 0) (by simpa only [zero_add] using pd 0) int hn

end PowerTowerRootCode

open Filter Finset Set Complex MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace BoundarySqrtModel

theorem sqrtModel_fourier_coeff (n : ℕ) :
    fourierCoeffOn BoundaryFourierDecay.positive_period
      (fun t : ℝ => sqrtModel (𝒞           (I * (t : ℂ)))) n = sqrtModelCoeff n := by
  have eq (t : ℝ) :
      sqrtModel (𝒞           (I * (t : ℂ))) =
        ∑' k : ℕ, sqrtModelCoeff k * 𝒞           ((k : ℂ) * I * (t : ℂ)) := by
    have mem : 𝒞           (I * (t : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, 𝓵               , 𝓜             ]
    rw [sqrtModel_series_on_closed_disk mem]
    apply tsum_congr
    intro k
    simp only [← 𝕀                  , mul_assoc]
  rw [funext eq]
  exact BoundaryFourierDecay.zz0r sqrtModelCoeff_summable_norm n

end BoundarySqrtModel

namespace PowerTowerRootCode

private theorem angular_root_model (t : ℝ) :
    criticalRoot (boundaryInward t) = criticalRoot (treeRadius : ℂ) *
      BoundarySqrtModel.sqrtModel (𝒞           (I * (t : ℂ))) := by
  let z : ℂ := 1 - 𝒞           (I * (t : ℂ))
  have inward : boundaryInward t = (treeRadius : ℂ) * z := by
    unfold boundaryInward boundaryPoint z
    ring
  have rn : (treeRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tree_radius_pos.ne'
  rw [inward]
  change ((treeRadius : ℂ) * z) ^ (1/2 : ℂ) =
    (treeRadius : ℂ) ^ (1/2 : ℂ) * z ^ (1/2 : ℂ)
  by_cases hn : z = 0
  · rw [hn, mul_zero, 𝕚                 (by norm_num : (1/2 : ℂ) ≠ 0), mul_zero]
  · rw [𝓭                           (mul_ne_zero rn hn), Ĩ                      tree_radius_pos hn,
      add_mul, 𝓺              , 𝕔                  tree_radius_pos.le,
      ← 𝓭                           rn, ← 𝓭                           hn]

private theorem continuous_sub_fourierCoeffOn {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (n : ℤ) :
    fourierCoeffOn BoundaryFourierDecay.positive_period (fun x => f x - g x) n =
      fourierCoeffOn BoundaryFourierDecay.positive_period f n -
        fourierCoeffOn BoundaryFourierDecay.positive_period g n := by
  let w : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (2 * Real.pi - 0))
  have co : Continuous w :=
    (fourier (-n)).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi - 0))
  have fi : IntervalIntegrable (fun x => w x • f x) volume 0 (2 * Real.pi) :=
    (co.smul cf).intervalIntegrable _ _
  have gi : IntervalIntegrable (fun x => w x • g x) volume 0 (2 * Real.pi) :=
    (co.smul cg).intervalIntegrable _ _
  simp only [fourierCoeffOn_eq_integral, smul_sub]
  change (1 / (2 * Real.pi - 0)) •
      (∫ x in (0 : ℝ)..(2 * Real.pi), (w x • f x - w x • g x)) =
    (1 / (2 * Real.pi - 0)) • (∫ x in (0 : ℝ)..(2 * Real.pi), w x • f x) -
    (1 / (2 * Real.pi - 0)) • (∫ x in (0 : ℝ)..(2 * Real.pi), w x • g x)
  rw [intervalIntegral.integral_sub fi gi, smul_sub]

private theorem boundaryResidual_fourier_coeff (c : ℂ) (n : ℕ) :
    fourierCoeffOn BoundaryFourierDecay.positive_period (boundaryResidual c) n =
      tiltedTreeCoeff n - (c * criticalRoot (treeRadius : ℂ)) * BoundarySqrtModel.sqrtModelCoeff n := by
  unfold boundaryResidual
  have split := continuous_sub_fourierCoeffOn
    (f := fun x => complexTreeSeries (boundaryPoint x))
    (g := fun x => c * criticalRoot (boundaryInward x))
    boundaryTree_continuous (continuous_const.mul boundaryRoot_continuous) n
  rw [split]
  have series : fourierCoeffOn BoundaryFourierDecay.positive_period
      (fun x => complexTreeSeries (boundaryPoint x)) n = tiltedTreeCoeff n :=
    complexTreeSeries_fourier_coeff n
  have model : (fun x => c * criticalRoot (boundaryInward x)) =
      (fun x : ℝ => (c * criticalRoot (treeRadius : ℂ)) *
        BoundarySqrtModel.sqrtModel (𝒞           (I * (x : ℂ)))) := by
    funext x
    rw [angular_root_model, mul_assoc]
  rw [series, model, fourierCoeffOn.const_mul, BoundarySqrtModel.sqrtModel_fourier_coeff]

/-- The rescaled graphs of the integrals of distinct power towers converge pointwise
on the entire unit interval. -/
theorem convergence : type_of% @OMA.S_mo_324203.main := by
  obtain ⟨d, dp, c, a, cn, G, Ga, expansion⟩ := complexTreeSeries_boundary_remainder
  obtain ⟨M, hM⟩ := boundaryResidual_fourier_decay dp Ga expansion
  have rn : (treeRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tree_radius_pos.ne'
  apply zz0n
    (mul_ne_zero cn (criticalRoot_ne rn)) (M := M)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← boundaryResidual_fourier_coeff c n]
  exact hM n hn.ne'

end PowerTowerRootCode

theorem OMA.solution : type_of% @OMA.S_mo_324203.main :=
  PowerTowerRootCode.convergence


/-
                                 Apache License
                           Version 2.0, January 2004
                        https://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Xiang Huang

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       https://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
