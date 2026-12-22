-- Credit: @MBimrose
import OMAStatements.S_mo_373240
import Mathlib
open Bool renaming false_eq_true → 𝕑
open ENNReal renaming ofReal → 𝒜,measurable_ofReal → 𝒱,ofReal_mul → 𝒶,ofReal_natCast → 𝓊,natCast_ne_top → 𝓐,ofReal_le_ofReal → 𝓒,ofReal_sum_of_nonneg → 𝓜,ofReal_div_of_pos → 𝓾,mul_inv → 𝔈,mul_inv_cancel → 𝔖,div_eq_inv_mul → 𝔗,ofReal_add → 𝔦,ofReal_prod_of_nonneg → 𝔬,pow_ne_top → 𝕰,ofReal_sub → 𝕱,ofReal_pow → 𝕲,ofReal_pos → 𝕳,ofReal_one → 𝕴,ofReal_ne_top → 𝕵,ofReal_le_ofReal_iff → 𝕶,ofReal_inv_of_pos → 𝕷,le_div_iff_mul_le → 𝕸,inv_pow → 𝕹,inv_mul_cancel → 𝕺
open Finite renaming injective_iff_surjective → 𝓅
open Finset renaming univ → 𝒡,mem_filter → 𝒢,mem_univ → 𝒣,sum_congr → 𝒬,sum_const → 𝒭,sum_le_sum → 𝒰,card_univ → 𝒳,mul_sum → 𝒴,sum_add_distrib → 𝒵,sum_sub_distrib → 𝒷,sum_nonneg → 𝒸,sum_div → 𝒹,range → 𝒼,mem_range → 𝒽,card_image_of_injective → 𝒾,measurable_sum → 𝒿,card_le_card → 𝓀,mem_image → 𝓃,sum_comm → 𝓇,card_union_of_disjoint → 𝓈,card_range → 𝓋,sum_mul → 𝓗,subset_univ → 𝓘,add_sum_erase → 𝓣,disjoint_filter → 𝓦,mem_Ico → 𝓨,Ico → 𝓪,card_bij → 𝓫,ne_of_mem_erase → 𝓯,sum_const_zero → 𝓱,sum_subset → 𝓲,disjoint_left → 𝓳,mem_biUnion → 𝓶,sum_lt_sum → 𝓺,mem_insert → 𝔂,sum_neg_distrib → 𝔃,card_image_le → 𝔅,card_biUnion → 𝔉,sum_ite → 𝔎,sum_ite_eq → 𝔒,sum_insert → 𝔓,mem_union → 𝔕,mem_union_right → 𝔚,mem_union_left → 𝔜,sum_bij → 𝔟,sum_eq_single → 𝔢,card_union_le → 𝔣,sum_le_sum_of_subset_of_nonneg → 𝔤,card_product → 𝔥,sum_eq_zero → 𝔨,ssubset_iff_subset_ne → 𝔰,card_insert_of_notMem → 𝔱,card_erase_of_mem → 𝔵,measurable_prod → 𝔸,eq_univ_of_card → 𝔹,card_biUnion_le → 𝔺,sum_range_succ → 𝔿,sum_range_sub' → 𝕀,sum_ite_irrel → 𝕄,prod_le_prod → 𝕅,card_lt_card → 𝕆,card_eq_zero → 𝕇,sum_biUnion → 𝕊,mem_product → 𝕌,mem_erase → 𝕐,min'_mem → 𝕕,card_pos → 𝕖,sum_pos → 𝕙,min' → 𝕞,sum_union → 𝕻,sum_mul_sq_le_sq_mul_sq → 𝕼,sum_ite_eq' → 𝕽,sum_fiberwise_of_maps_to → 𝕾,sum_empty → 𝕿,prod_subtype → 𝖀,prod_const → 𝖁,mem_singleton → 𝖂,induction_on → 𝖃,card_pair → 𝖄
open Fintype renaming card → 𝒩,card_fin → 𝒯,sum_prod_type → 𝓂,card_prod → 𝓉,card_pos → 𝓏,sum_prod_type_right → 𝔊,card_perm → 𝔐,sum_equiv → 𝔩,sum_bool → 𝕫,prod_prod_type → 𝕬,card_pi → 𝕭,card_congr → 𝕮,card_bool → 𝕯
open Function renaming update_of_ne → 𝒠,update → 𝒦,update_self → 𝒧,iterate_succ_apply' → 𝓄,iterate_succ_apply → 𝓌,Injective → 𝓠,iterate_add_apply → 𝔌,update_idem → 𝔛,comp_apply → 𝔡,Surjective → 𝔾,Bijective → 𝕃
open List renaming length_singleton → 𝓖,getElem_mem → 𝓙,getElem_of_mem → 𝓛,getElem_append_left → 𝓡,length_append → 𝓢,mem_singleton → 𝓸,mem_toFinset → 𝓻,toFinset_card_of_nodup → 𝓼,nodup_nil → 𝔏,mem_append → 𝔞,nodup_singleton → 𝕉,nodup_append → 𝕔
open Nat renaming factorial → 𝒪,cast_nonneg → 𝒲,cast_ne_zero → 𝓚,sqrt → 𝓧,cast_mul → 𝓩,floor_le → 𝓵,cast_le → 𝓷,zero_le → 𝔁,factorial_ne_zero → 𝔄,factorial_succ → 𝔑,le_floor → 𝔝,cast_sub → 𝔭,lt_of_succ_lt → 𝔮,ceil → 𝕍,lt_floor_add_one → 𝕏,lt_succ_of_le → 𝕗,factorial_pos → 𝕘,succ_ne_zero → 𝕚,lt_succ_iff → 𝕜,cast_zero → 𝕢,cast_sum → 𝕤,cast_pos → 𝕥,cast_one → 𝕦,cast_add → 𝕧,sub_le → 𝕨,cast → 𝕩
open Option.some renaming injEq → 𝓎,inj → 𝓰
open Real renaming log → 𝒝,exp → 𝒞,sqrt → 𝒨,log_le_sub_one_of_pos → 𝒺,exp_nonneg → 𝓁,measurable_exp → 𝓆,log_nonneg → 𝓓,rpow_pos_of_pos → 𝓥,sqrt_eq_rpow → 𝓬,exp_le_exp → 𝓭,log_pos → 𝓴,tendsto_log_atTop → 𝓹,add_one_le_exp → 𝓿,mul_self_sqrt → 𝔀,sqrt_pos → 𝔆,rpow_add → 𝔇,volume_Ioo → 𝔋,continuous_exp → 𝔍,rpow_natCast → 𝔔,sqrt_nonneg → 𝔘,exp_nat_mul → 𝔙,exp_le_one_iff → 𝔧,exp_pos → 𝔪,exp_add → 𝔫,rpow_nonneg → 𝔯,pow_div_factorial_le_exp → 𝔳,log_sqrt → 𝔶,log_rpow → 𝔷,exp_sum → 𝕁,exp_neg → 𝕂,rpow_def_of_pos → 𝕈,sqrt_le_left → 𝕓,rpow_one → 𝕝,log_div → 𝕟,le_sqrt → 𝕠,exp_log → 𝕡,volume_singleton → 𝖅,volume_Ioc → 𝖆,tendsto_exp_atBot → 𝖇,rpow_mul → 𝖈,rpow_le_rpow_of_exponent_le → 𝖉,log_pow → 𝖊,log_neg → 𝖋,log_inv → 𝖌,exp_zero → 𝖍,add_one_lt_exp → 𝖎,Gamma_nat_eq_factorial → 𝖏,Gamma_eq_integral → 𝖐,GammaIntegral_convergent → 𝖑
open Set renaming indicator_of_mem → 𝒤,indicator_of_notMem → 𝒥,univ → 𝒻,mem_univ → 𝓑,mem_iUnion → 𝓔,mem_ofPred_eq → 𝓮,disjoint_left → 𝓽,mem_preimage → 𝔲,mem_Ici → 𝔴,mem_Ioi → 𝕎,Ici_subset_Ici → 𝕒,mem_univ_pi → 𝕛,mem_prod → 𝕣


/-!
# `mo-373240`: stable matchings are (noise-)stable

Assembly of the whole target `OMA.S_mo_373240.main` (Vilhelm Agdur's
MathOverflow question 373240) from the merged reduction
`OMAReductions/R_mo_373240_R1.lean`

  `main : H1 -> H2 -> H3 -> H4 -> type_of% @OMA.S_mo_373240.main`

and the four step proofs, inlined here verbatim (their own `OMA.solution`
declarations are renamed to `OMA.Assembly.h1..h4` so that the four files can
share one environment; this project's lakefile is a shim with no library, so
`proofs/*` modules cannot be imported).

  H1  Cauchy-Schwarz / eigenvalue lower bound at even times
  H2  reversibility, homogeneity, and the two-rank eigenfunction
  H3  triangle-witness signal (3/16 exp(-2c)) via Gale-Shapley + Pittel ranks
  H4  parity, the exp(-c) upper bound, and late decorrelation

Credit: the H1/H2/H3/H4 proofs are the work of the agents that submitted them
(see the per-block headers below); this file only wires them together.
-/

-- ======== from OMAReductions/R_mo_373240_R1.lean (merged reduction) ========

/-! Isolate the reversible-walk argument, the two tagged ranks, Pittel's
rank estimates, and the upper estimate obtained by following one old partner. -/
namespace OMA.R_mo_373240_R1

open OMA.S_mo_373240 Filter
open scoped Topology

/-- A probe on a finite reversible chain gives a lower bound for the
unmodified correlation at each even time, including periodic chains. -/
def H1 : Prop := ∀ (k s : ℕ) (P : (TaggedState (k+2) → ℝ) → (TaggedState (k+2) → ℝ)),
  (∀ f g, moment (P f) g = moment f (P g)) →
  (∀ (a : ℝ) f, P (fun x => a * f x) = fun x => a * P f x) →
  P (witness k) = (fun x => eigen k * witness k x) →
  eigen k ^ (2*s) * mass k ^ 2 ≤
    (((k+2 : ℕ) : ℝ) * moment (tagged k) ((P^[2*s]) (tagged k))) * energy k

/-- Reversibility, the two-rank eigenvalue, and the uniformly tagged couple. -/
def H2 : Prop := ∀ k : ℕ,
  (∀ f g : TaggedState (k+2) → ℝ, moment (tagStep f) g = moment f (tagStep g)) ∧
  (∀ (a : ℝ) (f : TaggedState (k+2) → ℝ), tagStep (fun x => a * f x) = fun x => a * tagStep f x) ∧
  tagStep (witness k) = (fun x => eigen k * witness k x)

/-- The matched-rank and uniform-rank estimates give the triangle witness a
positive signal. These quantities are all computed at a single time. -/
def H3 : Prop := ∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
  0 < energy k ∧ (3 / 16 * 𝒞 (-(2*c)) - δ) * energy k ≤
    eigen k ^ (2*(ticks (k+2) c / 2)) * mass k ^ 2

/-- An old matched label evolves as a single tagged rank. The probability
of changing the original proposal transcript in one step tends to zero. -/
def H4 : Prop :=
  (∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ t, overlap (k+2) (2*(t/2)) - δ ≤ overlap (k+2) t) ∧
  (∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    overlap (k+2) (ticks (k+2) c) ≤ 𝒞 (-c) + δ) ∧
  (∀ t : ℕ → ℕ, Tendsto (fun k => (t k : ℝ) / relaxation (k+2)) atTop atTop →
    Tendsto (fun k => overlap (k+2) (t k)) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_373240.main := by
  rintro middle tags triangleBound ⟨parity, upper, late⟩
  refine ⟨?_,late⟩
  intro c hc ε hε
  have pos : 0 < ε / 2 := by linarith
  filter_upwards [triangleBound c hc (ε/2) pos, parity (ε/2) pos, upper c hc ε hε]
    with k hg hp hu
  obtain ⟨symm,scale,mode⟩ := tags k
  let t := ticks (k+2) c
  have hm := middle k (t/2) tagStep symm scale mode
  change eigen k ^ (2*(t/2)) * mass k ^ 2 ≤ overlap (k+2) (2*(t/2)) * energy k at hm
  have hl : 3/16*𝒞 (-(2*c)) - ε/2 ≤ overlap (k+2) (2*(t/2)) :=
    le_of_mul_le_mul_right (hg.2.trans hm) hg.1
  have nearest := hp t
  exact ⟨by dsimp [t] at hl nearest; linarith,hu⟩

end OMA.R_mo_373240_R1

namespace OMA.Assembly

-- ======== from mo-373240.R1.H1.lean ========

/-! A finite, real Cauchy–Schwarz bound for any even time in a reversible
walk. Negativity at other eigenvalues causes no issue. -/
namespace StableNoiseMidpoint
open OMA.S_mo_373240

lemma moment_scale_right {α : Type*} [Fintype α] (a : ℝ) (f g : α → ℝ) :
    moment f (fun x => a*g x) = a * moment f g := by
  unfold moment avg
  simp only [← mul_div_assoc, 𝒴]
  congr 1
  apply 𝒬 rfl
  intro x _
  ring

lemma moment_square {α : Type*} [Fintype α] (f g : α → ℝ) :
    (moment f g)^2 ≤ moment f f * moment g g := by
  unfold moment avg
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [pow_two] using 𝕼 𝒡 f g

lemma iter_reversible {α : Type*} [Fintype α] (P : (α → ℝ) → (α → ℝ))
    (h : ∀ f g, moment (P f) g = moment f (P g)) (s : ℕ) (f g : α → ℝ) :
    moment ((P^[s]) f) g = moment f ((P^[s]) g) := by
  induction s generalizing f g with
  | zero => rfl
  | succ s ih =>
    rw [𝓄,h,ih,𝓌]

lemma iter_mode {α : Type*} (P : (α → ℝ) → (α → ℝ)) (a : ℝ) (g : α → ℝ)
    (scale : ∀ (b : ℝ) f, P (fun x => b*f x) = fun x => b * P f x)
    (mode : P g = fun x => a*g x) (s : ℕ) :
    (P^[s]) g = fun x => a^s * g x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [𝓄,ih,scale,mode]
    funext x
    simp only [pow_succ, mul_assoc]

lemma midpoint {α : Type*} [Fintype α] (P : (α → ℝ) → (α → ℝ))
    (symm : ∀ f g, moment (P f) g = moment f (P g))
    (scale : ∀ (b : ℝ) f, P (fun x => b*f x) = fun x => b*P f x)
    (a : ℝ) (g f : α → ℝ) (mode : P g = fun x => a*g x) (s : ℕ) :
    a^(2*s) * (moment f g)^2 ≤ moment f ((P^[2*s]) f) * moment g g := by
  have diag : moment f ((P^[2*s]) f) = moment ((P^[s]) f) ((P^[s]) f) := by
    rw [two_mul, 𝔌, iter_reversible P symm]
  have signal : moment ((P^[s]) f) g = a^s * moment f g := by
    rw [iter_reversible P symm,iter_mode P a g scale mode,moment_scale_right]
  have bound := moment_square ((P^[s]) f) g
  rw [signal,mul_pow] at bound
  rw [diag, Nat.mul_comm 2 s, pow_mul]
  exact bound

end StableNoiseMidpoint

open OMA.S_mo_373240

theorem h1 : OMA.R_mo_373240_R1.H1 := by
  intro k s P symm scale mode
  have bound := StableNoiseMidpoint.midpoint P symm scale (eigen k) (witness k) (tagged k) mode s
  have scaled := mul_le_mul_of_nonneg_left bound (sq_nonneg ((k+2 : ℕ) : ℝ))
  unfold mass energy
  let N : ℝ := ((k+2 : ℕ) : ℝ)
  calc
    _ = N^2 * (eigen k ^ (2*s) * moment (tagged k) (witness k)^2) := by dsimp [N]; ring
    _ ≤ N^2 * (moment (tagged k) ((P^[2*s]) (tagged k)) * moment (witness k) (witness k)) := scaled
    _ = _ := by dsimp [N]; ring

-- ======== from mo-373240.R1.H2.lean ========

/-! Finite reversibility and the two-rank eigenfunction for the exact
non-lazy random transposition chain. -/
namespace StableNoiseChain
open OMA.S_mo_373240

lemma twice_swap {n : ℕ} (p : Profile n) (m : Move n) : swapAt (swapAt p m) m = p := by
  rcases m with ⟨⟨side,i⟩,a,b⟩
  rcases p with ⟨w,h⟩
  cases side <;> simp [swapAt,𝔛,Equiv.trans_assoc]

def moved {n : ℕ} (m : Move n) (x : TaggedState n) : TaggedState n := (x.1,swapAt x.2 m)

lemma twice_moved {n : ℕ} (m : Move n) (x : TaggedState n) : moved m (moved m x) = x := by
  rcases x with ⟨tag,p⟩
  simp [moved,twice_swap]

lemma flip_sum {n : ℕ} (m : Move n) (f g : TaggedState n → ℝ) :
    (∑ x, f (moved m x) * g x) = ∑ x, f x * g (moved m x) := by
  let e : TaggedState n ≃ TaggedState n := ⟨moved m,moved m,twice_moved m,twice_moved m⟩
  have h := e.sum_comp (fun x => f x * g (moved m x))
  simpa [e,twice_moved] using h

lemma reversible {n : ℕ} (f g : TaggedState n → ℝ) :
    moment (tagStep f) g = moment f (tagStep g) := by
  unfold moment avg
  congr 1
  change (∑ x, (f x + (∑ m, (f (moved m x)-f x)) / moveCount n) * g x) =
    ∑ x, f x * (g x + (∑ m, (g (moved m x)-g x)) / moveCount n)
  simp only [add_mul,mul_add,𝒵,add_right_inj]
  simp only [div_mul_eq_mul_div,← mul_div_assoc,𝓗,𝒴,
    sub_mul,mul_sub,𝒷,← 𝒹]
  congr 1
  rw [𝓇 (f := fun x m => f (moved m x)*g x), 𝓇 (f := fun x m => f x*g (moved m x))]
  simp only [flip_sum]

lemma homogeneous {n : ℕ} (c : ℝ) (f : TaggedState n → ℝ) :
    tagStep (fun x => c * f x) = fun x => c * tagStep f x := by
  funext x
  change c*f x + (∑ m, (c*f (moved m x)-c*f x))/moveCount n =
    c*(f x + (∑ m, (f (moved m x)-f x))/moveCount n)
  simp only [← mul_sub,← 𝒴,mul_add,mul_div_assoc]

lemma sum_swap_delta {n : ℕ} (r : Fin n) (v : Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, (v (Equiv.swap a b r)-v r)) =
      2 * (∑ b : Fin n, (v b-v r)) := by
  classical
  have single (a b : Fin n) : v (Equiv.swap a b r)-v r =
      (if a=r then v b-v r else 0) + (if b=r then v a-v r else 0) := by
    by_cases A : a=r <;> by_cases B : b=r
    · subst a; subst b; simp
    · subst a; simp [B]
    · subst b; simp [A]
    · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm A) (Ne.symm B),A,B]
  simp only [single,𝒵]
  simp [𝕄,two_mul]

lemma sum_const_avg {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : (n : ℝ)*avg f = ∑ i, f i := by
  have pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [avg,𝒯]
  field_simp

lemma sum_rows (n : ℕ) (hn : 0 < n) (h : Fin n → Fin n → ℝ) (s : Fin n) :
    (∑ r, (h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i)))) = 0 := by
  simp only [𝒵,𝒷,𝒭, 𝒳,𝒯,nsmul_eq_mul,sum_const_avg hn]
  ring

lemma sum_cols (n : ℕ) (hn : 0 < n) (h : Fin n → Fin n → ℝ) (r : Fin n) :
    (∑ s, (h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i)))) = 0 := by
  have interchange : (∑ s, avg (fun i => h i s)) = ∑ i, avg (h i) := by
    simp only [avg,𝒯,← 𝒹]
    rw [𝓇]
  simp only [𝒵,𝒷,𝒭, 𝒳,𝒯,nsmul_eq_mul,sum_const_avg hn,interchange]
  ring


noncomputable def centered {n : ℕ} (h : Fin n → Fin n → ℝ) (r s : Fin n) : ℝ :=
  h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i))

def rankValue {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) : ℝ :=
  h (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1)

lemma delta_proposer {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) (i a b : Fin n) :
    rankValue h (moved ((true,i),(a,b)) x) - rankValue h x =
    if i=x.1.1 then h (Equiv.swap a b (x.2.1 x.1.1 x.1.2)) (x.2.2 x.1.2 x.1.1) - rankValue h x else 0 := by
  by_cases e : i=x.1.1
  · subst i; simp [rankValue,moved,swapAt]
  · simp [rankValue,moved,swapAt,e,Ne.symm e,𝒠]

lemma delta_recipient {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) (i a b : Fin n) :
    rankValue h (moved ((false,i),(a,b)) x) - rankValue h x =
    if i=x.1.2 then h (x.2.1 x.1.1 x.1.2) (Equiv.swap a b (x.2.2 x.1.2 x.1.1)) - rankValue h x else 0 := by
  by_cases e : i=x.1.2
  · subst i; simp [rankValue,moved,swapAt]
  · simp [rankValue,moved,swapAt,e,Ne.symm e,𝒠]

lemma total_delta {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) :
    (∑ m : Move n, (rankValue h (moved m x) - rankValue h x)) =
      2*(∑ b, (h (x.2.1 x.1.1 x.1.2) b - rankValue h x)) +
      2*(∑ a, (h a (x.2.2 x.1.2 x.1.1) - rankValue h x)) := by
  simp only [𝓂,𝕫,delta_proposer,delta_recipient]
  simp only [𝕄,𝓱,𝕽,𝒣,if_true]
  have hr := sum_swap_delta (x.2.2 x.1.2 x.1.1) (h (x.2.1 x.1.1 x.1.2))
  have hc := sum_swap_delta (x.2.1 x.1.1 x.1.2) (fun r => h r (x.2.2 x.1.2 x.1.1))
  simp only [rankValue]
  rw [hr,hc,add_comm]

lemma mode (k : ℕ) : tagStep (witness k) = fun x => eigen k * witness k x := by
  funext x
  let n := k+2
  let h := centered (triangle n)
  have pos : 0 < n := by dsimp [n]; omega
  have nonzero : (n : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have gap : (n : ℝ)-1 ≠ 0 := by dsimp [n]; push_cast; linarith
  have rows : ∀ s, ∑ r, h r s = 0 := sum_rows n pos (triangle n)
  have cols : ∀ r, ∑ s, h r s = 0 := sum_cols n pos (triangle n)
  change rankValue h x + (∑ m, (rankValue h (moved m x)-rankValue h x))/moveCount n =
    (1 - 2 / relaxation n) * rankValue h x
  rw [total_delta]
  simp only [𝒷,rows,cols,𝒭,𝒳,𝒯,nsmul_eq_mul]
  unfold moveCount relaxation
  field_simp [nonzero,gap]
  ring

end StableNoiseChain

theorem h2 : OMA.R_mo_373240_R1.H2 := by
  intro k
  exact ⟨StableNoiseChain.reversible,StableNoiseChain.homogeneous,StableNoiseChain.mode k⟩

-- ======== from H3.lean ========

/-!
Proof of `OMA.R_mo_373240_R1.H3` for `mo-373240` (Vilhelm Agdur, noise in the
proposer-optimal stable matching).

The proof establishes the triangle-witness lower bound at a single time slice:
1. Deterministic McVitie-Wilson Gale-Shapley shows `partner p` is proposer-optimal
   (hence stable) and bounds the expected total proposer rank `avg totalProposals`
   by `n * (1 + log n)` via the deferred-decision coupon collector recursion.
2. Continuous i.i.d. uniform coupling on `(Fin n × Fin n) → (ℝ × ℝ)` identifies
   `avg totalProposals / (n + 1)` and `avg totalManRanks / (n + 1)` with the
   expected matched sums `E[X]` and `E[Y]`.
3. Pittel stability integration over all `n!` matchings (using `Measure.pi_pi`
   on off-diagonal blocking pairs and exact simplex-sum / Gamma-tail bounds)
   shows `P(X ≤ (1 - ε) log n) → 0` and
   `P((1 - ε) log n ≤ X ≤ √n ∧ Y ≥ (1 + 2ε) n / log n) → 0`, yielding
   `limsup (log n / n^2) * avg totalManRanks ≤ 1 + 3ε` for every `ε ∈ (0, 1/4)`.
4. Exact uniform-rank decomposition of `energy k` (upper bound `≤ 4/3 + o(1)` and
   positive lower bound `≥ 1/8` eventually), the pointwise bound `max 0 t ≥ t`
   on `mass k` giving `mass k ≥ 1/2 - o(1)`, and the spectral limit
   `eigen k ^ (2 * (ticks (k + 2) c / 2)) → exp (-2c)` close `H3`.
-/

namespace OMA.Proof_mo_373240_R1_H3

open OMA.S_mo_373240 OMA.R_mo_373240_R1 Filter MeasureTheory
open scoped Topology BigOperators ENNReal

private noncomputable def totalProposals {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, (((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ)

private noncomputable def totalManRanks {n : ℕ} (p : Profile n) : ℝ :=
  ∑ j : Fin n, (((p.2 j ((partner p).symm j)).1 + 1 : ℕ) : ℝ)

-- Section 1: Gale-Shapley proposer-optimality and coupon collector bound

private def isMatched {n : ℕ} (engaged : Fin n → Option (Fin n)) (i : Fin n) : Prop :=
  ∃ j : Fin n, engaged j = some i

private structure GSState (n : ℕ) where
  hist : Fin n → List (Fin n)
  engaged : Fin n → Option (Fin n)

private def compatOne {n : ℕ} (L : List (Fin n)) (π : Matching n) : Prop :=
  ∀ (r : ℕ) (hr : r < L.length) (hrn : r < n), π.symm ⟨r, hrn⟩ = L[r]'hr

private noncomputable def compat {n : ℕ} (hist : Fin n → List (Fin n)) : Finset (Fin n → Matching n) := by
  classical
  exact 𝒡.filter fun W => ∀ i : Fin n, compatOne (hist i) (W i)

private def validGS {n : ℕ} (M : Fin n → Matching n) (st : GSState n) : Prop :=
  (∀ i, (st.hist i).Nodup) ∧
  (∀ i, (st.hist i).length ≤ n) ∧
  (∀ j i, st.engaged j = some i →
    ∃ hpos : 0 < (st.hist i).length, (st.hist i)[(st.hist i).length - 1]'(by omega) = j) ∧
  (∀ j₁ j₂ i, st.engaged j₁ = some i → st.engaged j₂ = some i → j₁ = j₂) ∧
  (∀ i j, j ∈ st.hist i → ∃ i', st.engaged j = some i' ∧ M j i' ≤ M j i)

private lemma validGS_unmatched_lt {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i : Fin n} (hi : ¬ isMatched st.engaged i) :
    (st.hist i).length < n := by
  rcases hv with ⟨hnodup, hlen, -, hinj, hprop⟩
  by_contra hge
  have heq : (st.hist i).length = n := le_antisymm (hlen i) (by omega)
  have hall_mem : ∀ j : Fin n, j ∈ st.hist i := by
    have hcard : (st.hist i).toFinset.card = n := by
      rw [𝓼 (hnodup i), heq]
    have htop : (st.hist i).toFinset = 𝒡 := 𝔹 _ (by rwa [𝒯])
    intro j
    exact 𝓻.mp (htop ▸ 𝒣 j)
  have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j =>
    let ⟨i', h1, _⟩ := hprop i j (hall_mem j); ⟨i', h1⟩
  let f : Fin n → Fin n := fun j => (hall_eng j).choose
  have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
  have hf_inj : 𝓠 f := fun j₁ j₂ h => hinj j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
  have hf_surj : 𝔾 f := 𝓅.mp hf_inj
  obtain ⟨j, hj⟩ := hf_surj i
  exact hi ⟨j, by rw [hf_eq j, hj]⟩

private noncomputable def firstUnmatched {n : ℕ} (engaged : Fin n → Option (Fin n)) : Option (Fin n) := by
  classical
  let U : Finset (Fin n) := 𝒡.filter fun i => ¬ isMatched engaged i
  exact if h : U.Nonempty then some (U.min' h) else none

private lemma firstUnmatched_none_iff {n : ℕ} (engaged : Fin n → Option (Fin n)) :
    firstUnmatched engaged = none ↔ ∀ i : Fin n, isMatched engaged i := by
  classical
  unfold firstUnmatched
  dsimp only
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨i, hi⟩
    push Not
    exact ⟨i, (𝒢.mp hi).2⟩
  · simp only [true_iff]
    intro i
    by_contra hnot
    exact h ⟨i, 𝒢.mpr ⟨𝒣 i, hnot⟩⟩

private lemma firstUnmatched_some_not_matched {n : ℕ} {engaged : Fin n → Option (Fin n)} {i : Fin n}
    (h : firstUnmatched engaged = some i) : ¬ isMatched engaged i := by
  classical
  unfold firstUnmatched at h
  dsimp only at h
  split_ifs at h with hne
  have heq : 𝕞 _ hne = i := 𝓰 h
  have hmem := 𝕕 _ hne
  rw [heq] at hmem
  exact (𝒢.mp hmem).2

private def gsNextState {n : ℕ} (M : Fin n → Matching n) (st : GSState n) (i j : Fin n) : GSState n :=
  let hist' := 𝒦 st.hist i (st.hist i ++ [j])
  let engaged' := match st.engaged j with
    | none => 𝒦 st.engaged j (some i)
    | some i' => if M j i < M j i' then 𝒦 st.engaged j (some i) else st.engaged
  ⟨hist', engaged'⟩

private lemma validGS_next {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i j : Fin n} (hi : ¬ isMatched st.engaged i) (hj : j ∉ st.hist i) :
    validGS M (gsNextState M st i j) := by
  have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
  rcases hv with ⟨hnodup, hlen, hlast, hinj, hprop⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui
      rw [𝒧, 𝕔]
      exact ⟨hnodup u, 𝕉 j, fun a ha b hb => by
        simp only [𝓸] at hb; subst hb; exact fun h => hj (h ▸ ha)⟩
    · simp [𝒠 hui, hnodup u]
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui; simp; omega
    · simp [𝒠 hui, hlen u]
  · intro m u hmu
    dsimp only [gsNextState] at hmu ⊢
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hmj : m = j
      · subst hmj
        simp only [𝒧, 𝓎] at hmu
        subst hmu
        refine ⟨by simp, ?_⟩
        simp
      · rw [𝒠 hmj] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [𝒠 hui] using hpos,
          by simpa [𝒠 hui] using hl⟩
    | some i' =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hmu
        by_cases hmj : m = j
        · subst hmj
          simp only [𝒧, 𝓎] at hmu
          subst hmu
          refine ⟨by simp, ?_⟩
          simp
        · rw [𝒠 hmj] at hmu
          have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
          obtain ⟨hpos, hl⟩ := hlast m u hmu
          exact ⟨by simpa [𝒠 hui] using hpos,
            by simpa [𝒠 hui] using hl⟩
      · rw [if_neg hpref] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [𝒠 hui] using hpos,
          by simpa [𝒠 hui] using hl⟩
  · intro m₁ m₂ u hm₁ hm₂
    dsimp only [gsNextState] at hm₁ hm₂
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
      · exact h1.trans h2.symm
      · subst h1; simp only [𝒧, 𝓎] at hm₁
        rw [𝒠 h2] at hm₂
        exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
      · subst h2; simp only [𝒧, 𝓎] at hm₂
        rw [𝒠 h1] at hm₁
        exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
      · rw [𝒠 h1] at hm₁
        rw [𝒠 h2] at hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
    | some i' =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hm₁ hm₂
        by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
        · exact h1.trans h2.symm
        · subst h1; simp only [𝒧, 𝓎] at hm₁
          rw [𝒠 h2] at hm₂
          exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
        · subst h2; simp only [𝒧, 𝓎] at hm₂
          rw [𝒠 h1] at hm₁
          exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
        · rw [𝒠 h1] at hm₁
          rw [𝒠 h2] at hm₂
          exact hinj m₁ m₂ u hm₁ hm₂
      · rw [if_neg hpref] at hm₁ hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
  · intro u m hum
    dsimp only [gsNextState] at hum ⊢
    by_cases hmj : m = j
    · subst hmj
      cases hcur : st.engaged m with
      | none =>
        have hui : u = i := by
          by_contra hne
          rw [𝒠 hne] at hum
          obtain ⟨i', hi', -⟩ := hprop u m hum
          rw [hcur] at hi'; simp at hi'
        subst hui
        exact ⟨u, by simp, le_rfl⟩
      | some i' =>
        dsimp only
        by_cases hpref : M m i < M m i'
        · rw [if_pos hpref]
          refine ⟨i, by simp, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_rfl
          · rw [𝒠 hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact le_trans hpref.le hle
        · rw [if_neg hpref]
          refine ⟨i', hcur, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_of_not_gt hpref
          · rw [𝒠 hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact hle
    · have hum' : m ∈ st.hist u := by
        by_cases hui : u = i
        · subst hui
          simp only [𝒧, 𝔞, 𝓸] at hum
          exact hum.resolve_right hmj
        · rwa [𝒠 hui] at hum
      obtain ⟨i', hi', hle⟩ := hprop u m hum'
      refine ⟨i', ?_, hle⟩
      cases hcur : st.engaged j with
      | none => simp [𝒠 hmj, hi']
      | some i'' =>
        by_cases hpref : M j i < M j i''
        · simp [hpref, 𝒠 hmj, hi']
        · simp [hpref, hi']

private def noStableReject {n : ℕ} (W M : Fin n → Matching n) (st : GSState n) : Prop :=
  ∀ m' : Matching n, stable (W, M) m' → ∀ i j : Fin n,
    j ∈ st.hist i → st.engaged j ≠ some i → m' i ≠ j

private lemma noStableReject_next {n : ℕ} {W M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) (hcomp : ∀ u, compatOne (st.hist u) (W u))
    (hnr : noStableReject W M st) {i : Fin n} (hi : ¬ isMatched st.engaged i)
    (hlt : (st.hist i).length < n) :
    let j := (W i).symm ⟨(st.hist i).length, hlt⟩
    noStableReject W M (gsNextState M st i j) := by
  intro j m' hm' u m hum hnot_eng hm'_eq
  have hj_not : j ∉ st.hist i := by
    intro hmem
    obtain ⟨r, hr, heq⟩ := 𝓛 hmem
    have h1 := hcomp i r hr (lt_trans hr hlt)
    have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
      h1.trans heq
    have h3 := congrArg Fin.val ((W i).symm.injective h2)
    dsimp only at h3
    omega
  -- Helper: if u' is engaged to j, then u' prefers j over any later proposals, and every j' better than j for u' was already proposed
  have hprefer_better : ∀ (v : Fin n) (a : Fin n),
      W v a < W v j → v = i → a ∈ st.hist i := by
    intro v a hwa hvi
    subst hvi
    have hrank : (W v a).1 < (st.hist v).length := by
      have : W v j = ⟨(st.hist v).length, hlt⟩ := (W v).apply_symm_apply _
      rw [this] at hwa
      exact hwa
    have h1 := hcomp v (W v a).1 hrank (W v a).2
    have h2 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h2] at h1
    rw [h1]
    exact 𝓙 hrank
  have hprefer_eng : ∀ (v : Fin n) (a : Fin n), st.engaged j = some v →
      W v a < W v j → a ∈ st.hist v := by
    intro v a hv_eng hwa
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 j v hv_eng
    have hlen_v := hv.2.1 v
    have h1 := hcomp v ((st.hist v).length - 1) (by omega) (by omega)
    rw [hlast] at h1
    have hrank_j : (W v j).1 = (st.hist v).length - 1 := by
      have := congrArg (W v) h1
      rw [(W v).apply_symm_apply] at this
      exact congrArg Fin.val this.symm
    have hrank_a : (W v a).1 < (st.hist v).length := by
      have : (W v a).1 < (W v j).1 := hwa
      omega
    have h2 := hcomp v (W v a).1 hrank_a (W v a).2
    have h3 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h3] at h2
    rw [h2]
    exact 𝓙 hrank_a
  -- Check if (u, m) is newly rejected at this step
  dsimp only [gsNextState] at hum hnot_eng
  by_cases hmj : m = j
  · subst hmj
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      have hui : u ≠ i := fun h => hnot_eng (by simp [h])
      rw [𝒠 hui] at hum
      obtain ⟨i', hi', -⟩ := hv.2.2.2.2 u j hum
      rw [hcur] at hi'; simp at hi'
    | some i' =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hnot_eng
        have hui : u ≠ i := fun h => hnot_eng (by simp [h])
        rw [𝒠 hui] at hum
        by_cases hui' : u = i'
        · subst hui'
          have hm'_i_gt : W i j < W i (m' i) → False := by
            intro hlt_wi
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i j ⟨hlt_wi, by rw [hsym]; exact hpref⟩
          have hm'_i_ne : m' i ≠ j := fun h => hui (m'.injective (h.trans hm'_eq.symm)).symm
          have hlt_im : W i (m' i) < W i j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i_gt) (fun h => hm'_i_ne ((W i).injective h))
          have hmem_hi : m' i ∈ st.hist i := hprefer_better i (m' i) hlt_im rfl
          have hnot_i_eng : st.engaged (m' i) ≠ some i := fun h => hi ⟨m' i, h⟩
          exact hnr m' hm' i (m' i) hmem_hi hnot_i_eng rfl
        · exact hnr m' hm' u j hum (by rw [hcur]; intro h; exact hui' (𝓰 h).symm) hm'_eq
      · rw [if_neg hpref] at hnot_eng
        by_cases hui : u = i
        · subst hui
          have hi'_ne : i' ≠ u := fun h => hi ⟨j, h ▸ hcur⟩
          have hpref' : M j i' < M j u :=
            lt_of_le_of_ne (le_of_not_gt hpref) (fun h => hi'_ne ((M j).injective h))
          have hm'_i'_gt : W i' j < W i' (m' i') → False := by
            intro hlt_wi'
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i' j ⟨hlt_wi', by rw [hsym]; exact hpref'⟩
          have hm'_i'_ne : m' i' ≠ j := fun h => hi'_ne (m'.injective (h.trans hm'_eq.symm))
          have hlt_i'm : W i' (m' i') < W i' j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i'_gt) (fun h => hm'_i'_ne ((W i').injective h))
          have hmem_hi' : m' i' ∈ st.hist i' := hprefer_eng i' (m' i') hcur hlt_i'm
          have hnot_i'_eng : st.engaged (m' i') ≠ some i' := fun h =>
            hm'_i'_ne (hv.2.2.2.1 (m' i') j i' h hcur)
          exact hnr m' hm' i' (m' i') hmem_hi' hnot_i'_eng rfl
        · rw [𝒠 hui] at hum
          exact hnr m' hm' u j hum hnot_eng hm'_eq
  · have hum' : m ∈ st.hist u := by
      by_cases hui : u = i
      · subst hui
        simp only [𝒧, 𝔞, 𝓸] at hum
        exact hum.resolve_right hmj
      · rwa [𝒠 hui] at hum
    have hnot_eng' : st.engaged m ≠ some u := by
      cases hcur : st.engaged j with
      | none => simpa [hcur, 𝒠 hmj] using hnot_eng
      | some i' =>
        by_cases hpref : M j i < M j i'
        · simpa [hcur, hpref, 𝒠 hmj] using hnot_eng
        · simpa [hcur, hpref] using hnot_eng
    exact hnr m' hm' u m hum' hnot_eng' hm'_eq

private noncomputable def gsRunAux {n : ℕ} (W M : Fin n → Matching n) :
    ℕ → GSState n → GSState n
  | 0, st => st
  | fuel + 1, st =>
    match firstUnmatched st.engaged with
    | none => st
    | some i =>
      if hlt : (st.hist i).length < n then
        gsRunAux W M fuel (gsNextState M st i ((W i).symm ⟨(st.hist i).length, hlt⟩))
      else st

private def initGS (n : ℕ) : GSState n := ⟨fun _ => [], fun _ => none⟩

private noncomputable def gsRun {n : ℕ} (p : Profile n) : GSState n :=
  gsRunAux p.1 p.2 (n * n) (initGS n)

private lemma gsRunAux_spec {n : ℕ} (W M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      (∀ u, compatOne (st.hist u) (W u)) →
      noStableReject W M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      let fin := gsRunAux W M fuel st
      validGS M fin ∧
      (∀ u, compatOne (fin.hist u) (W u)) ∧
      noStableReject W M fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    refine ⟨hv, hcomp, hnr, fun u => ?_⟩
    by_contra hu
    have hlt := validGS_unmatched_lt hv hu
    have hsum_lt : ∑ v : Fin n, (st.hist v).length < n * n := by
      calc ∑ v : Fin n, (st.hist v).length
          < ∑ _v : Fin n, n := 𝓺 (fun v _ => hv.2.1 v) ⟨u, 𝒣 u, hlt⟩
        _ = n * n := by simp
    omega
  | succ fuel ih =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    cases hfu : firstUnmatched st.engaged with
    | none =>
      exact ⟨hv, hcomp, hnr, (firstUnmatched_none_iff st.engaged).mp hfu⟩
    | some i =>
      dsimp only
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      rw [dif_pos hlt]
      let j := (W i).symm ⟨(st.hist i).length, hlt⟩
      have hj_not : j ∉ st.hist i := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := 𝓛 hmem
        have h1 := hcomp i r hr (lt_trans hr hlt)
        have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
          h1.trans heq
        have h3 := congrArg Fin.val ((W i).symm.injective h2)
        dsimp only at h3
        omega
      have hv' : validGS M (gsNextState M st i j) := validGS_next hv hi hj_not
      have hcomp' : ∀ u, compatOne ((gsNextState M st i j).hist u) (W u) := by
        intro u
        dsimp only [gsNextState]
        by_cases hui : u = i
        · subst hui
          rw [𝒧]
          intro r hr hrn
          simp only [𝓢, 𝓖] at hr
          by_cases hrl : r < (st.hist u).length
          · rw [𝓡 hrl]
            exact hcomp u r hrl hrn
          · have hreq : r = (st.hist u).length := by omega
            subst hreq
            simp [j]
        · rw [𝒠 hui]
          exact hcomp u
      have hnr' : noStableReject W M (gsNextState M st i j) :=
        noStableReject_next hv hcomp hnr hi hlt
      have hsum_inc : ∑ u : Fin n, ((gsNextState M st i j).hist u).length =
          (∑ u : Fin n, (st.hist u).length) + 1 := by
        dsimp only [gsNextState]
        rw [← 𝓣 _ _ (𝒣 i),
            ← 𝓣 _ (fun u => (st.hist u).length) (𝒣 i)]
        simp only [𝒧, 𝓢, 𝓖]
        have hrest : ∑ u ∈ 𝒡.erase i, (𝒦 st.hist i (st.hist i ++ [j]) u).length =
            ∑ u ∈ 𝒡.erase i, (st.hist u).length := 𝒬 rfl fun u hu => by rw [𝒠 (𝓯 hu)]
        rw [hrest]
        omega
      have hsum_le : ∑ u : Fin n, (st.hist u).length < n * n := by
        calc ∑ u : Fin n, (st.hist u).length
            < ∑ _u : Fin n, n := 𝓺 (fun u _ => hv.2.1 u) ⟨i, 𝒣 i, hlt⟩
          _ = n * n := by simp
      exact ih (gsNextState M st i j) hv' hcomp' hnr' (by omega)

private lemma gsRun_proposerOptimal {n : ℕ} (p : Profile n) :
    let fin := gsRun p
    proposerOptimal p (partner p) ∧
    (∀ i : Fin n, fin.engaged (partner p i) = some i) ∧
    (∀ i : Fin n, (fin.hist i).length = (p.1 i (partner p i)).1 + 1) ∧
    (∀ i j : Fin n, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (partner p i)).1) := by
  have hv0 : validGS p.2 (initGS n) := by
    refine ⟨fun _ => 𝔏, fun _ => 𝔁 n, ?_, ?_, ?_⟩ <;> simp [initGS]
  have hcomp0 : ∀ u, compatOne ((initGS n).hist u) (p.1 u) := fun u r hr _ => by simp [initGS] at hr
  have hnr0 : noStableReject p.1 p.2 (initGS n) := fun _ _ _ _ hm _ _ => by simp [initGS] at hm
  let fin := gsRun p
  obtain ⟨hv, hcomp, hnr, hall⟩ :
      validGS p.2 fin ∧
      (∀ u, compatOne (fin.hist u) (p.1 u)) ∧
      noStableReject p.1 p.2 fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) :=
    gsRunAux_spec p.1 p.2 (n * n) (initGS n) hv0 hcomp0 hnr0 (by simp [initGS])
  let f : Fin n → Fin n := fun i => (hall i).choose
  have hf_eng : ∀ i, fin.engaged (f i) = some i := fun i => (hall i).choose_spec
  have hf_inj : 𝓠 f := by
    intro i₁ i₂ h
    have h1 := hf_eng i₁
    rw [h, hf_eng i₂] at h1
    exact (𝓰 h1).symm
  have hf_bij : 𝕃 f := ⟨hf_inj, 𝓅.mp hf_inj⟩
  let m : Matching n := Equiv.ofBijective f hf_bij
  have hm_eng : ∀ i, fin.engaged (m i) = some i := fun i => hf_eng i
  have hm_len : ∀ i, (fin.hist i).length = (p.1 i (m i)).1 + 1 := by
    intro i
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 (m i) i (hm_eng i)
    have h1 := hcomp i ((fin.hist i).length - 1) (by omega) (by have := hv.2.1 i; omega)
    rw [hlast] at h1
    have h2 := congrArg (p.1 i) h1
    rw [(p.1 i).apply_symm_apply] at h2
    have h3 := congrArg Fin.val h2
    dsimp only at h3
    omega
  have hm_hist : ∀ i j, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (m i)).1 := by
    intro i j
    constructor
    · intro hj
      obtain ⟨r, hr, heq⟩ := 𝓛 hj
      have h1 := hcomp i r hr (lt_of_lt_of_le hr (hv.2.1 i))
      rw [heq] at h1
      have h2 := congrArg (p.1 i) h1
      rw [(p.1 i).apply_symm_apply] at h2
      have h3 := congrArg Fin.val h2
      dsimp only at h3
      have := hm_len i
      omega
    · intro hle
      have hlt : (p.1 i j).1 < (fin.hist i).length := by rw [hm_len i]; omega
      have h1 := hcomp i (p.1 i j).1 hlt (p.1 i j).2
      have h2 : (p.1 i).symm ⟨(p.1 i j).1, (p.1 i j).2⟩ = j := by simp
      rw [h2] at h1
      rw [h1]
      exact 𝓙 hlt
  have hm_opt : proposerOptimal p m := by
    refine ⟨?_, ?_⟩
    · intro i j ⟨h1, h2⟩
      have hmem : j ∈ fin.hist i := (hm_hist i j).mpr (le_of_lt h1)
      obtain ⟨i', hi', hle⟩ := hv.2.2.2.2 i j hmem
      have hi'_eq : i' = m.symm j := by
        have h3 := hm_eng (m.symm j)
        rw [m.apply_symm_apply, hi'] at h3
        exact 𝓰 h3
      subst hi'_eq
      exact not_le_of_gt h2 hle
    · intro m' hm' i
      by_contra hlt
      push Not at hlt
      have hmem : m' i ∈ fin.hist i := (hm_hist i (m' i)).mpr (le_of_lt hlt)
      have hne : m' i ≠ m i := fun h => ne_of_lt hlt (congrArg (p.1 i) h)
      have hnot_eng : fin.engaged (m' i) ≠ some i := fun h => hne (hv.2.2.2.1 (m' i) (m i) i h (hm_eng i))
      exact hnr m' hm' i (m' i) hmem hnot_eng rfl
  have hpartner_eq : partner p = m := by
    unfold partner
    rw [dif_pos ⟨m, hm_opt⟩]
    have hopt' := (⟨m, hm_opt⟩ : ∃ m, proposerOptimal p m).choose_spec
    refine Equiv.ext fun i => ?_
    apply (p.1 i).injective
    exact le_antisymm (hopt'.2 m hm_opt.1 i) (hm_opt.2 _ hopt'.1 i)
  rw [hpartner_eq]
  exact ⟨hm_opt, hm_eng, hm_len, hm_hist⟩

private lemma compatOne_append_iff {n : ℕ} {L : List (Fin n)} {j : Fin n} (hlt : L.length < n)
    (π : Matching n) :
    compatOne (L ++ [j]) π ↔ compatOne L π ∧ π.symm ⟨L.length, hlt⟩ = j := by
  constructor
  · intro h
    refine ⟨fun r hr hrn => ?_, ?_⟩
    · have h1 := h r (by simp; omega) hrn
      rwa [𝓡 hr] at h1
    · have h1 := h L.length (by simp) hlt
      simpa using h1
  · rintro ⟨hL, hj⟩ r hr hrn
    simp only [𝓢, 𝓖] at hr
    by_cases hrl : r < L.length
    · rw [𝓡 hrl]
      exact hL r hrl hrn
    · have hreq : r = L.length := by omega
      subst hreq
      simpa using hj

private lemma compat_partition_equal {n : ℕ} (hist : Fin n → List (Fin n)) (i₀ : Fin n)
    (hnodup : (hist i₀).Nodup) (hlt : (hist i₀).length < n) :
    let avail : Finset (Fin n) := 𝒡.filter fun j => j ∉ hist i₀
    avail.card = n - (hist i₀).length ∧
    compat hist = avail.biUnion (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) ∧
    (avail : Set (Fin n)).PairwiseDisjoint (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) ∧
    ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (𝒦 hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (𝒦 hist i₀ (hist i₀ ++ [j₂]))).card := by
  classical
  intro avail
  have havail_card : avail.card = n - (hist i₀).length := by
    have hdisj : Disjoint avail (hist i₀).toFinset := by
      refine 𝓳.mpr fun j hj1 hj2 => (𝒢.mp hj1).2 (𝓻.mp hj2)
    have hun : avail ∪ (hist i₀).toFinset = 𝒡 := by
      ext j
      simp only [𝔕, avail, 𝒢, 𝒣, true_and, 𝓻, iff_true]
      exact (Classical.em (j ∈ hist i₀)).symm
    have hsum := 𝓈 hdisj
    rw [hun, 𝒳, 𝒯, 𝓼 hnodup] at hsum
    omega
  have hpart : compat hist = avail.biUnion (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) := by
    ext W
    simp only [compat, 𝒢, 𝒣, true_and, 𝓶, avail]
    constructor
    · intro hW
      let j := (W i₀).symm ⟨(hist i₀).length, hlt⟩
      have hj_not : j ∉ hist i₀ := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := 𝓛 hmem
        have h1 := hW i₀ r hr (lt_trans hr hlt)
        have h2 : (W i₀).symm ⟨r, lt_trans hr hlt⟩ = (W i₀).symm ⟨(hist i₀).length, hlt⟩ := h1.trans heq
        have h3 := congrArg Fin.val ((W i₀).symm.injective h2)
        dsimp only at h3
        omega
      refine ⟨j, hj_not, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        rw [𝒧, compatOne_append_iff hlt]
        exact ⟨hW u, rfl⟩
      · rw [𝒠 hui]; exact hW u
    · rintro ⟨j, -, hW⟩ u
      by_cases hui : u = i₀
      · subst hui
        have h1 := hW u
        rw [𝒧, compatOne_append_iff hlt] at h1
        exact h1.1
      · have h1 := hW u; rwa [𝒠 hui] at h1
  have hdisj_bi : (avail : Set (Fin n)).PairwiseDisjoint
      (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) := by
    intro j₁ _ j₂ _ hne
    refine 𝓳.mpr fun W hW1 hW2 => hne ?_
    have h1 := (𝒢.mp hW1).2 i₀
    have h2 := (𝒢.mp hW2).2 i₀
    rw [𝒧, compatOne_append_iff hlt] at h1 h2
    exact h1.2.symm.trans h2.2
  have heq_card : ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (𝒦 hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (𝒦 hist i₀ (hist i₀ ++ [j₂]))).card := by
    intro j₁ hj₁ j₂ hj₂
    have hj₁_not : j₁ ∉ hist i₀ := (𝒢.mp hj₁).2
    have hj₂_not : j₂ ∉ hist i₀ := (𝒢.mp hj₂).2
    let τ : Matching n := Equiv.swap j₁ j₂
    let f : (Fin n → Matching n) → (Fin n → Matching n) :=
      fun W => 𝒦 W i₀ (τ.trans (W i₀))
    refine 𝓫 (fun W _ => f W) ?_ ?_ ?_
    · intro W hW
      refine 𝒢.mpr ⟨𝒣 _, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        have h1 := (𝒢.mp hW).2 u
        rw [𝒧, compatOne_append_iff hlt] at h1 ⊢
        simp only [f, 𝒧]
        refine ⟨fun r hr hrn => ?_, ?_⟩
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
          have hmem : (hist u)[r]'hr ∈ hist u := 𝓙 hr
          have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
          have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_left]
      · have h1 := (𝒢.mp hW).2 u
        rw [𝒠 hui] at h1 ⊢
        simpa [f, 𝒠 hui] using h1
    · intro W₁ _ W₂ _ h
      funext u
      refine Equiv.ext fun a => ?_
      by_cases hui : u = i₀
      · subst hui
        have h1 := Equiv.congr_fun (congrFun h u) (τ a)
        simp only [f, 𝒧, Equiv.trans_apply] at h1
        simpa [τ] using h1
      · have h1 := Equiv.congr_fun (congrFun h u) a
        simpa [f, 𝒠 hui] using h1
    · intro W hW
      refine ⟨f W, 𝒢.mpr ⟨𝒣 _, fun u => ?_⟩, ?_⟩
      · by_cases hui : u = i₀
        · subst hui
          have h1 := (𝒢.mp hW).2 u
          rw [𝒧, compatOne_append_iff hlt] at h1 ⊢
          simp only [f, 𝒧]
          refine ⟨fun r hr hrn => ?_, ?_⟩
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
            have hmem : (hist u)[r]'hr ∈ hist u := 𝓙 hr
            have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
            have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_right]
        · have h1 := (𝒢.mp hW).2 u
          rw [𝒠 hui] at h1 ⊢
          simpa [f, 𝒠 hui] using h1
      · ext u a
        by_cases hui : u = i₀
        · subst hui; simp [f, τ]
        · simp [f, 𝒠 hui]
  exact ⟨havail_card, hpart, hdisj_bi, heq_card⟩

private def matchedMenCount {n : ℕ} (engaged : Fin n → Option (Fin n)) : ℕ :=
  (𝒡.filter fun j : Fin n => (engaged j).isSome).card

private noncomputable def couponBound (n m : ℕ) : ℝ :=
  ∑ k ∈ 𝓪 m n, (n : ℝ) / ((n - k : ℕ) : ℝ)

private lemma couponBound_succ {n m : ℕ} (hm : m < n) :
    couponBound n m = (n : ℝ) / ((n - m : ℕ) : ℝ) + couponBound n (m + 1) := by
  unfold couponBound
  have hIco : 𝓪 m n = insert m (𝓪 (m + 1) n) := by
    ext k; simp only [𝓨, 𝔂]; omega
  rw [hIco, 𝔓 (by simp)]

private lemma couponCollector_aux {n : ℕ} (M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      0 < (compat st.hist).card →
      (∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M fuel st).hist u).length : ℕ) : ℝ) -
          ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) ≤
        couponBound n (matchedMenCount st.engaged) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st _ _ _
    simp only [gsRunAux, sub_self, 𝓱, zero_div]
    unfold couponBound
    exact 𝒸 fun _ _ => by positivity
  | succ fuel ih =>
    intro st hv hfuel hcard_pos
    cases hfu : firstUnmatched st.engaged with
    | none =>
      have hconst : ∀ W ∈ compat st.hist, gsRunAux W M (fuel + 1) st = st := fun W _ => by
        simp [gsRunAux, hfu]
      have hzero : ∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) = 0 := by
        refine 𝔨 fun W hW => by rw [hconst W hW, sub_self]
      rw [hzero, zero_div]
      unfold couponBound
      exact 𝒸 fun _ _ => by positivity
    | some i =>
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      obtain ⟨havail_card, hpart, hdisj_bi, heq_card⟩ :=
        compat_partition_equal st.hist i (hv.1 i) hlt
      let avail : Finset (Fin n) := 𝒡.filter fun j => j ∉ st.hist i
      have havail_pos : 0 < avail.card := by rw [havail_card]; omega
      obtain ⟨j₀, hj₀⟩ := 𝕖.mp havail_pos
      have hcard_split : (compat st.hist).card =
          avail.card * (compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card := by
        rw [hpart, 𝔉 hdisj_bi]
        have hconst : ∑ j ∈ avail, (compat (𝒦 st.hist i (st.hist i ++ [j]))).card =
            ∑ _j ∈ avail, (compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card := 𝒬 rfl fun j hj => heq_card j hj j₀ hj₀
        rw [hconst, 𝒭, smul_eq_mul]
      have hblock_pos : ∀ j ∈ avail, 0 < (compat (𝒦 st.hist i (st.hist i ++ [j]))).card := by
        intro j hj
        rw [heq_card j hj j₀ hj₀]
        by_contra h0
        have heq0 : (compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card = 0 := by omega
        rw [heq0, mul_zero] at hcard_split
        omega
      -- Every unmatched man is in avail!
      let unmMen : Finset (Fin n) := 𝒡.filter fun j => st.engaged j = none
      have hunm_sub : unmMen ⊆ avail := by
        intro j hj
        have hnone : st.engaged j = none := (𝒢.mp hj).2
        refine 𝒢.mpr ⟨𝒣 j, fun hmem => ?_⟩
        obtain ⟨i', hi', -⟩ := hv.2.2.2.2 i j hmem
        rw [hnone] at hi'; simp at hi'
      let m := matchedMenCount st.engaged
      have hunm_card : unmMen.card = n - m := by
        have hdisj : Disjoint unmMen (𝒡.filter fun j : Fin n => (st.engaged j).isSome) := by
          refine 𝓦.mpr fun j _ h1 h2 => ?_
          rw [h1] at h2; simp at h2
        have hun : unmMen ∪ (𝒡.filter fun j : Fin n => (st.engaged j).isSome) = 𝒡 := by
          ext j
          simp only [𝔕, unmMen, 𝒢, 𝒣, true_and, iff_true]
          cases st.engaged j <;> simp
        have hsum := 𝓈 hdisj
        rw [hun, 𝒳, 𝒯] at hsum
        change n = unmMen.card + m at hsum
        omega
      have hm_lt_n : m < n := by
        have hpos_unm : 0 < unmMen.card := by
          by_contra h0
          have hempty : unmMen = ∅ := 𝕇.mp (by omega)
          have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j => by
            cases h : st.engaged j with
            | none =>
              have : j ∈ unmMen := 𝒢.mpr ⟨𝒣 j, h⟩
              rw [hempty] at this; simp at this
            | some i' => exact ⟨i', rfl⟩
          let f : Fin n → Fin n := fun j => (hall_eng j).choose
          have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
          have hf_inj : 𝓠 f := fun j₁ j₂ h =>
            hv.2.2.2.1 j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
          obtain ⟨j, hj⟩ := (𝓅.mp hf_inj) i
          exact hi ⟨j, by rw [hf_eq j, hj]⟩
        omega
      -- Average over blocks j ∈ avail
      have havg_step : ∀ j ∈ avail,
          (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ) ≤
          1 + (if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) := by
        intro j hj
        let st' := gsNextState M st i j
        have hj_not : j ∉ st.hist i := (𝒢.mp hj).2
        have hv' : validGS M st' := validGS_next hv hi hj_not
        have hsum_inc : ∑ u : Fin n, (st'.hist u).length = (∑ u : Fin n, (st.hist u).length) + 1 := by
          dsimp only [st', gsNextState]
          rw [← 𝓣 _ _ (𝒣 i),
              ← 𝓣 _ (fun u => (st.hist u).length) (𝒣 i)]
          simp only [𝒧, 𝓢, 𝓖]
          have hrest : ∑ u ∈ 𝒡.erase i, (𝒦 st.hist i (st.hist i ++ [j]) u).length =
              ∑ u ∈ 𝒡.erase i, (st.hist u).length := 𝒬 rfl fun u hu => by rw [𝒠 (𝓯 hu)]
          rw [hrest]; omega
        have hsum_lt : ∑ u : Fin n, (st.hist u).length < n * n := by
          calc ∑ u : Fin n, (st.hist u).length
              < ∑ _u : Fin n, n := 𝓺 (fun u _ => hv.2.1 u) ⟨i, 𝒣 i, hlt⟩
            _ = n * n := by simp
        have hrun_eq : ∀ W ∈ compat st'.hist, gsRunAux W M (fuel + 1) st = gsRunAux W M fuel st' := by
          intro W hW
          have hW_i := (𝒢.mp hW).2 i
          dsimp only [st', gsNextState] at hW_i
          rw [𝒧, compatOne_append_iff hlt] at hW_i
          simp only [gsRunAux, hfu, dif_pos hlt, hW_i.2]
          rfl
        have hih := ih st' hv' (by omega) (hblock_pos j hj)
        have hrewrite :
            (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) =
            1 + (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) := by
          have hterm : ∀ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) =
              1 + (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ)) := by
            intro W hW
            rw [hrun_eq W hW, hsum_inc]
            push_cast
            ring
          rw [𝒬 rfl hterm, 𝒵, 𝒭, nsmul_eq_mul,
            mul_one, add_div, div_self (𝓚.mpr (hblock_pos j hj).ne')]
        have hm'_eq : matchedMenCount st'.engaged = if j ∈ unmMen then m + 1 else m := by
          by_cases hju : j ∈ unmMen
          · rw [if_pos hju]
            have hnone : st.engaged j = none := (𝒢.mp hju).2
            have hfilt : (𝒡.filter fun b : Fin n => (st'.engaged b).isSome) =
                insert j (𝒡.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [𝒢, 𝒣, true_and, 𝔂]
              dsimp only [st', gsNextState]
              rw [hnone]
              dsimp only
              by_cases hbj : b = j
              · subst hbj; simp
              · simp [hbj]
            have hj_not_in : j ∉ 𝒡.filter fun b : Fin n => (st.engaged b).isSome := by
              simp [hnone]
            unfold matchedMenCount
            rw [hfilt, 𝔱 hj_not_in]
            rfl
          · rw [if_neg hju]
            have hsome : ∃ i', st.engaged j = some i' := by
              cases h : st.engaged j with
              | none => exact absurd (𝒢.mpr ⟨𝒣 j, h⟩) hju
              | some i' => exact ⟨i', rfl⟩
            rcases hsome with ⟨i', hi'⟩
            have hfilt : (𝒡.filter fun b : Fin n => (st'.engaged b).isSome) =
                (𝒡.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [𝒢, 𝒣, true_and]
              dsimp only [st', gsNextState]
              rw [hi']
              dsimp only
              by_cases hpref : M j i < M j i'
              · rw [if_pos hpref]
                by_cases hbj : b = j
                · subst hbj; simp [hi']
                · simp [hbj]
              · rw [if_neg hpref]
            unfold matchedMenCount
            rw [hfilt]
            rfl
        have hst'_hist : st'.hist = 𝒦 st.hist i (st.hist i ++ [j]) := rfl
        rw [← hst'_hist, hrewrite]
        rw [hm'_eq] at hih
        split_ifs at hih ⊢ <;> linarith
      -- Combine averages over avail
      have htotal_avg :
          (∑ W ∈ compat st.hist,
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) =
          (∑ j ∈ avail,
            (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) := by
        have heq_r : ∀ j ∈ avail,
            ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ) =
              ((compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card : ℝ) := fun j hj =>
          congrArg 𝕩 (heq_card j hj j₀ hj₀)
        have hrhs : (∑ j ∈ avail,
            (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) =
            (∑ j ∈ avail,
              ∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
                (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                  ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((avail.card : ℝ) * ((compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card : ℝ)) := by
          rw [𝒬 rfl fun j hj => by rw [heq_r j hj], ← 𝒹, div_div, mul_comm]
        rw [hrhs]
        rw [hpart, 𝕊 hdisj_bi, ← hpart, hcard_split, 𝓩]
      rw [htotal_avg]
      have hsum_le : (∑ j ∈ avail,
          (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ)) ≤
          (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
            ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
        calc _ ≤ ∑ j ∈ avail, (1 + if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) := 𝒰 havg_step
          _ = (avail.card : ℝ) +
              (∑ j ∈ avail.filter (· ∈ unmMen), couponBound n (m + 1)) +
              (∑ j ∈ avail.filter (· ∉ unmMen), couponBound n m) := by
              rw [𝒵, 𝒭, nsmul_eq_mul, mul_one, 𝔎, add_assoc]
          _ = (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
              ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
              have hf1 : avail.filter (· ∈ unmMen) = unmMen := by
                ext j; simp only [𝒢]; exact ⟨fun h => h.2, fun h => ⟨hunm_sub h, h⟩⟩
              have hf2 : (avail.filter (· ∉ unmMen)).card = avail.card - unmMen.card := by
                have hdisj : Disjoint (avail.filter (· ∈ unmMen)) (avail.filter (· ∉ unmMen)) :=
                  𝓦.mpr fun _ _ h1 h2 => h2 h1
                have hun : avail.filter (· ∈ unmMen) ∪ avail.filter (· ∉ unmMen) = avail := by
                  ext j; by_cases h : j ∈ unmMen <;> simp [h]
                have hc := 𝓈 hdisj
                rw [hun, hf1] at hc
                omega
              rw [hf1, 𝒭, 𝒭, nsmul_eq_mul, nsmul_eq_mul, hf2, 𝔭 (𝓀 hunm_sub)]
      have hdiv_le : ((avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
          ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m) / (avail.card : ℝ) ≤
          couponBound n m := by
        have hav_rpos : (0 : ℝ) < (avail.card : ℝ) := 𝕥.mpr havail_pos
        have hav_le_n : (avail.card : ℝ) ≤ (n : ℝ) := by
          rw [havail_card]; exact_mod_cast 𝕨 n (st.hist i).length
        have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
        have hcb := couponBound_succ hm_lt_n
        have hunm_r : (unmMen.card : ℝ) = ((n - m : ℕ) : ℝ) := by exact_mod_cast hunm_card
        rw [div_le_iff₀ hav_rpos, hunm_r]
        have hdiff : ((n - m : ℕ) : ℝ) * (couponBound n m - couponBound n (m + 1)) = (n : ℝ) := by
          rw [hcb, add_sub_cancel_right, mul_div_cancel₀ _ hnm_pos.ne']
        nlinarith
      exact (div_le_div_of_nonneg_right hsum_le (𝒲 _)).trans hdiv_le

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ 𝓪 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) ≤ 1 + 𝒝 (n : ℝ) := by
  have hrev : (∑ k ∈ 𝓪 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) =
      ∑ j ∈ 𝒼 n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    refine 𝔟 (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝓨] at hk; exact 𝒽.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [𝓨] at hk₁ hk₂; omega
    · intro j hj
      have hlt : j < n := 𝒽.mp hj
      exact ⟨n - 1 - j, 𝓨.mpr ⟨𝔁 _, by omega⟩, by omega⟩
    · intro k hk
      simp only [𝓨] at hk
      congr 2; omega
  rw [hrev]
  clear hrev
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [𝔿]
      have ihm := ih (by omega)
      have hstep : (1 : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) ≤ 𝒝 ((m' + 1 + 1 : ℕ) : ℝ) - 𝒝 ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 1 + 1 : ℕ) : ℝ) := by positivity
        have hlog := 𝒺 (div_pos hpos1 hpos2)
        rw [𝕟 hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((m' + 1 : ℕ) : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) - 1 =
            -(1 / ((m' + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos2.ne']
          ring
        linarith
      linarith

private lemma avg_totalProposals_le {n : ℕ} (hn : 1 ≤ n) :
    avg (totalProposals (n := n)) ≤ (n : ℝ) * (1 + 𝒝 (n : ℝ)) := by
  have hfixed_M : ∀ M : Fin n → Matching n,
      (∑ W : Fin n → Matching n, totalProposals (W, M)) / (𝒩 (Fin n → Matching n) : ℝ) ≤
        (n : ℝ) * (1 + 𝒝 (n : ℝ)) := by
    intro M
    have hv0 : validGS M (initGS n) := by
      refine ⟨fun _ => 𝔏, fun _ => 𝔁 n, ?_, ?_, ?_⟩ <;> simp [initGS]
    have hcomp_univ : compat (initGS n).hist = 𝒡 := by
      ext W
      simp only [compat, 𝒢, 𝒣, true_and, iff_true]
      intro i r hr _; simp [initGS] at hr
    have hcard_pos : 0 < (compat (initGS n).hist).card := by
      rw [hcomp_univ, 𝒳]; exact 𝓏
    have hcc := couponCollector_aux M (n * n) (initGS n) hv0 (by simp [initGS]) hcard_pos
    have hmatched0 : matchedMenCount (initGS n).engaged = 0 := by
      unfold matchedMenCount initGS; simp
    rw [hcomp_univ, 𝒳, hmatched0] at hcc
    have hsum_eq : ∑ W : Fin n → Matching n, totalProposals (W, M) =
        ∑ W ∈ (𝒡 : Finset (Fin n → Matching n)),
          (((∑ u : Fin n, ((gsRunAux W M (n * n) (initGS n)).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, ((initGS n).hist u).length : ℕ) : ℝ)) := by
      refine 𝒬 rfl fun W _ => ?_
      obtain ⟨-, -, hlen, -⟩ := gsRun_proposerOptimal (W, M)
      have h0 : ∑ u : Fin n, ((initGS n).hist u).length = 0 := by simp [initGS]
      rw [h0, 𝕢, sub_zero, 𝕤]
      unfold totalProposals
      refine 𝒬 rfl fun u _ => ?_
      change _ = (((gsRun (W, M)).hist u).length : ℝ)
      rw [hlen u]
    rw [hsum_eq]
    refine hcc.trans ?_
    unfold couponBound
    have hpull : ∑ k ∈ 𝓪 0 n, (n : ℝ) / ((n - k : ℕ) : ℝ) =
        (n : ℝ) * ∑ k ∈ 𝓪 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
      rw [𝒴]
      refine 𝒬 rfl fun k _ => by ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n hn) (𝒲 n)
  unfold avg
  have hcard : (𝒩 (Profile n) : ℝ) =
      (𝒩 (Fin n → Matching n) : ℝ) * (𝒩 (Fin n → Matching n) : ℝ) := by
    simp [Profile, 𝓉]
  rw [𝓂, 𝓇, hcard, ← div_div, 𝒹]
  have hpos : (0 : ℝ) < (𝒩 (Fin n → Matching n) : ℝ) := by
    exact_mod_cast 𝓏 (α := Fin n → Matching n)
  calc (∑ M : Fin n → Matching n,
          (∑ W : Fin n → Matching n, totalProposals (W, M)) / (𝒩 (Fin n → Matching n) : ℝ)) /
        (𝒩 (Fin n → Matching n) : ℝ)
      ≤ (∑ _M : Fin n → Matching n, ((n : ℝ) * (1 + 𝒝 (n : ℝ)))) /
          (𝒩 (Fin n → Matching n) : ℝ) :=
        div_le_div_of_nonneg_right (𝒰 fun M _ => hfixed_M M) hpos.le
    _ = (n : ℝ) * (1 + 𝒝 (n : ℝ)) := by
        rw [𝒭, 𝒳, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

-- Section 4: Asymptotic limits closing all three clauses of H4

-- Section 2: Uniform-rank identities and triangle-witness bounds

private lemma avg_perm_eval {n : ℕ} (j : Fin n) (f : Fin n → ℝ) :
    (∑ π : Matching n, f (π j)) / (𝒩 (Matching n) : ℝ) =
      (∑ r : Fin n, f r) / (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Fin.elim0 j
  have hfiber : ∀ r : Fin n,
      (𝒡.filter fun π : Matching n => π j = r).card * n = 𝒩 (Matching n) := by
    intro r
    have heq : ∀ r₁ r₂ : Fin n,
        (𝒡.filter fun π : Matching n => π j = r₁).card =
          (𝒡.filter fun π : Matching n => π j = r₂).card := by
      intro r₁ r₂
      refine 𝓫 (fun π _ => π.trans (Equiv.swap r₁ r₂)) ?_ ?_ ?_
      · intro π hπ
        simp only [𝒢, 𝒣, true_and] at hπ ⊢
        simp [hπ]
      · intro π₁ _ π₂ _ h
        refine Equiv.ext fun a => ?_
        have h1 := Equiv.congr_fun h a
        simp only [Equiv.trans_apply] at h1
        exact (Equiv.swap r₁ r₂).injective h1
      · intro π hπ
        refine ⟨π.trans (Equiv.swap r₁ r₂), ?_, ?_⟩
        · simp only [𝒢, 𝒣, true_and] at hπ ⊢
          simp [hπ]
        · ext a; simp
    have hsum : ∑ r' : Fin n, (𝒡.filter fun π : Matching n => π j = r').card = 𝒩 (Matching n) := by
      rw [← 𝔉]
      · have hun : 𝒡.biUnion (fun r' : Fin n => 𝒡.filter fun π : Matching n => π j = r') = 𝒡 := by
          ext π; simp
        rw [hun, 𝒳]
      · intro r₁ _ r₂ _ hne
        refine 𝓳.mpr fun π h1 h2 => hne ?_
        exact ((𝒢.mp h1).2).symm.trans (𝒢.mp h2).2
    have hconst : ∑ r' : Fin n, (𝒡.filter fun π : Matching n => π j = r').card =
        ∑ _r' : Fin n, (𝒡.filter fun π : Matching n => π j = r).card := 𝒬 rfl fun r' _ => heq r' r
    rw [hconst, 𝒭, 𝒳, 𝒯, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hsum_split : ∑ π : Matching n, f (π j) =
      ∑ r : Fin n, ((𝒡.filter fun π : Matching n => π j = r).card : ℝ) * f r := by
    rw [← 𝕾 (g := fun π : Matching n => π j)
      (t := 𝒡) (fun _ _ => 𝒣 _)]
    refine 𝒬 rfl fun r _ => ?_
    have hcongr : ∑ π ∈ 𝒡.filter (fun π : Matching n => π j = r), f (π j) =
        ∑ _π ∈ 𝒡.filter (fun π : Matching n => π j = r), f r := 𝒬 rfl fun π hπ => by rw [(𝒢.mp hπ).2]
    rw [hcongr, 𝒭, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hcard_pos : (0 : ℝ) < (𝒩 (Matching n) : ℝ) := by
    exact_mod_cast (𝓏 (α := Matching n))
  rw [hsum_split]
  have hcoef : ∀ r : Fin n,
      ((𝒡.filter fun π : Matching n => π j = r).card : ℝ) =
        (𝒩 (Matching n) : ℝ) / (n : ℝ) := by
    intro r
    have h1 : ((𝒡.filter fun π : Matching n => π j = r).card : ℝ) * (n : ℝ) =
        (𝒩 (Matching n) : ℝ) := by exact_mod_cast hfiber r
    exact eq_div_of_mul_eq hn_pos.ne' h1
  simp_rw [hcoef]
  rw [← 𝒴]
  field_simp [hn_pos.ne', hcard_pos.ne']

private lemma avg_coord_eval {n : ℕ} (i j : Fin n) (f : Fin n → ℝ) :
    (∑ W : Fin n → Matching n, f (W i j)) / (𝒩 (Fin n → Matching n) : ℝ) =
      (∑ r : Fin n, f r) / (n : ℝ) := by
  classical
  let e : (Fin n → Matching n) ≃ Matching n × ({u : Fin n // u ≠ i} → Matching n) :=
    (Equiv.piEquivPiSubtypeProd (fun u : Fin n => u = i) (fun _ => Matching n)).trans
      (Equiv.prodCongr (Equiv.funUnique {u : Fin n // u = i} (Matching n)) (Equiv.refl _))
  have hsum : ∑ W : Fin n → Matching n, f (W i j) =
      (𝒩 ({u : Fin n // u ≠ i} → Matching n) : ℝ) * ∑ π : Matching n, f (π j) := by
    rw [← Equiv.sum_comp e.symm]
    rw [𝓂]
    have hval : ∀ (π : Matching n) (rest : {u : Fin n // u ≠ i} → Matching n),
        e.symm (π, rest) i = π := by
      intro π rest
      simp [e]
    simp_rw [hval]
    rw [𝓇]
    simp only [𝒭, 𝒳, nsmul_eq_mul]
  have hcard : (𝒩 (Fin n → Matching n) : ℝ) =
      (𝒩 (Matching n) : ℝ) * (𝒩 ({u : Fin n // u ≠ i} → Matching n) : ℝ) := by
    exact_mod_cast (𝕮 e).trans (𝓉 _ _)
  have hrest_pos : (0 : ℝ) < (𝒩 ({u : Fin n // u ≠ i} → Matching n) : ℝ) := by
    exact_mod_cast (𝓏 (α := {u : Fin n // u ≠ i} → Matching n))
  rw [hsum, hcard, mul_comm (𝒩 (Matching n) : ℝ), mul_div_mul_left _ _ hrest_pos.ne']
  exact avg_perm_eval j f

private lemma avg_tagged_ranks {n : ℕ} (hn : 1 ≤ n) (F : Fin n → Fin n → ℝ) :
    avg (fun x : TaggedState n => F (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1)) =
      (∑ r : Fin n, ∑ s : Fin n, F r s) / ((n : ℝ) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfixed_ij : ∀ (i j : Fin n),
      (∑ p : Profile n, F (p.1 i j) (p.2 j i)) / (𝒩 (Profile n) : ℝ) =
        (∑ r : Fin n, ∑ s : Fin n, F r s) / ((n : ℝ) * (n : ℝ)) := by
    intro i j
    have hcard : (𝒩 (Profile n) : ℝ) =
        (𝒩 (Fin n → Matching n) : ℝ) * (𝒩 (Fin n → Matching n) : ℝ) := by
      simp [Profile, 𝓉]
    rw [𝓂, hcard, ← div_div, 𝒹]
    have hinner : ∀ W : Fin n → Matching n,
        (∑ M : Fin n → Matching n, F (W i j) (M j i)) / (𝒩 (Fin n → Matching n) : ℝ) =
          (∑ s : Fin n, F (W i j) s) / (n : ℝ) :=
      fun W => avg_coord_eval j i (fun s => F (W i j) s)
    simp_rw [hinner]
    rw [← 𝒹, div_right_comm]
    rw [avg_coord_eval i j (fun r => ∑ s : Fin n, F r s), div_div]
  unfold avg
  have hcard_tag : (𝒩 (TaggedState n) : ℝ) =
      (𝒩 (Profile n) : ℝ) * ((n : ℝ) * (n : ℝ)) := by
    simp [TaggedState, 𝓉, 𝒯, mul_comm]
  rw [𝓂, hcard_tag, ← div_div, 𝒹]
  have hinner : ∀ ij : Fin n × Fin n,
      (∑ p : Profile n, F (p.1 ij.1 ij.2) (p.2 ij.2 ij.1)) / (𝒩 (Profile n) : ℝ) =
        (∑ r : Fin n, ∑ s : Fin n, F r s) / ((n : ℝ) * (n : ℝ)) :=
    fun ij => hfixed_ij ij.1 ij.2
  simp_rw [hinner]
  rw [𝒭, 𝒳, 𝓉, 𝒯, nsmul_eq_mul, 𝓩]
  field_simp [hn_pos.ne']

private noncomputable def hbar1 (n : ℕ) (r : Fin n) : ℝ := avg (triangle n r)
private noncomputable def hbar2 (n : ℕ) (s : Fin n) : ℝ := avg (fun r : Fin n => triangle n r s)
private noncomputable def hbar0 (n : ℕ) : ℝ := avg (fun r : Fin n => avg (triangle n r))

private lemma triangle_nonneg (n : ℕ) (r s : Fin n) : 0 ≤ triangle n r s := le_max_left _ _
private lemma triangle_le_one {n : ℕ} (hn : 2 ≤ n) (r s : Fin n) : triangle n r s ≤ 1 := by
  unfold triangle
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hterm : 0 ≤ (((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) +
      ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ)) / 4 := by positivity
  exact max_le (by norm_num) (by linarith)

private lemma hbar1_le {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    hbar1 n r ≤ 4 / 𝒝 (n : ℝ) := by
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold hbar1 avg
  rw [𝒯]
  let S : Finset (Fin n) := 𝒡.filter fun s : Fin n =>
    ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) ≤ 4
  have hzero : ∀ s : Fin n, s ∉ S → triangle n r s = 0 := by
    intro s hs
    have hgt : 4 < ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) := by
      simpa [S] using hs
    have hr_nn : 0 ≤ ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) := by positivity
    unfold triangle
    exact max_eq_left (by linarith)
  have hsum_le : ∑ s : Fin n, triangle n r s ≤ (S.card : ℝ) := by
    calc ∑ s : Fin n, triangle n r s
        = ∑ s ∈ S, triangle n r s := by
          symm
          exact 𝓲 (𝓘 S) fun s _ hs => hzero s hs
      _ ≤ ∑ _s ∈ S, (1 : ℝ) := 𝒰 fun s _ => triangle_le_one hn r s
      _ = (S.card : ℝ) := by simp
  have hcard_le : (S.card : ℝ) ≤ 4 * (n : ℝ) / 𝒝 (n : ℝ) := by
    let M : ℕ := ⌊4 * (n : ℝ) / 𝒝 (n : ℝ)⌋₊
    have hsub : S.image Fin.val ⊆ 𝒼 M := by
      intro x hx
      rcases 𝓃.mp hx with ⟨s, hs, rfl⟩
      have hle : ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) ≤ 4 := (𝒢.mp hs).2
      have hle2 : ((s.val + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) / 𝒝 (n : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        rw [div_le_iff₀ hn_pos] at hle
        linarith
      have hnat : s.val + 1 ≤ M := 𝔝 hle2
      exact 𝒽.mpr (by omega)
    have h1 : S.card ≤ M := by
      calc S.card = (S.image Fin.val).card := (𝒾 _ Fin.val_injective).symm
        _ ≤ (𝒼 M).card := 𝓀 hsub
        _ = M := 𝓋 M
    calc (S.card : ℝ) ≤ (M : ℝ) := 𝓷.mpr h1
      _ ≤ 4 * (n : ℝ) / 𝒝 (n : ℝ) := 𝓵 (by positivity)
  calc (∑ s : Fin n, triangle n r s) / (n : ℝ)
      ≤ (S.card : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ ≤ (4 * (n : ℝ) / 𝒝 (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hcard_le hn_pos.le
    _ = 4 / 𝒝 (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']

private lemma hbar2_le {n : ℕ} (hn : 2 ≤ n) (s : Fin n) :
    hbar2 n s ≤ 4 * 𝒝 (n : ℝ) / (n : ℝ) := by
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold hbar2 avg
  rw [𝒯]
  let R : Finset (Fin n) := 𝒡.filter fun r : Fin n =>
    ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 4
  have hzero : ∀ r : Fin n, r ∉ R → triangle n r s = 0 := by
    intro r hr
    have hgt : 4 < ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) := by simpa [R] using hr
    have hs_nn : 0 ≤ ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) := by positivity
    unfold triangle
    exact max_eq_left (by linarith)
  have hsum_le : ∑ r : Fin n, triangle n r s ≤ (R.card : ℝ) := by
    calc ∑ r : Fin n, triangle n r s
        = ∑ r ∈ R, triangle n r s := by
          symm
          exact 𝓲 (𝓘 R) fun r _ hr => hzero r hr
      _ ≤ ∑ _r ∈ R, (1 : ℝ) := 𝒰 fun r _ => triangle_le_one hn r s
      _ = (R.card : ℝ) := by simp
  have hcard_le : (R.card : ℝ) ≤ 4 * 𝒝 (n : ℝ) := by
    let M : ℕ := ⌊4 * 𝒝 (n : ℝ)⌋₊
    have hsub : R.image Fin.val ⊆ 𝒼 M := by
      intro x hx
      rcases 𝓃.mp hx with ⟨r, hr, rfl⟩
      have hle : ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 4 := (𝒢.mp hr).2
      have hle2 : ((r.val + 1 : ℕ) : ℝ) ≤ 4 * 𝒝 (n : ℝ) := (div_le_iff₀ hlog_pos).mp hle
      have hnat : r.val + 1 ≤ M := 𝔝 hle2
      exact 𝒽.mpr (by omega)
    have h1 : R.card ≤ M := by
      calc R.card = (R.image Fin.val).card := (𝒾 _ Fin.val_injective).symm
        _ ≤ (𝒼 M).card := 𝓀 hsub
        _ = M := 𝓋 M
    calc (R.card : ℝ) ≤ (M : ℝ) := 𝓷.mpr h1
      _ ≤ 4 * 𝒝 (n : ℝ) := 𝓵 (by positivity)
  exact div_le_div_of_nonneg_right (hsum_le.trans hcard_le) hn_pos.le

private lemma hbar0_le {n : ℕ} (hn : 2 ≤ n) : hbar0 n ≤ 16 / (n : ℝ) := by
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold hbar0
  rw [avg, 𝒯]
  let R : Finset (Fin n) := 𝒡.filter fun r : Fin n =>
    ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 4
  have hzero : ∀ r : Fin n, r ∉ R → hbar1 n r = 0 := by
    intro r hr
    have hgt : 4 < ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) := by simpa [R] using hr
    unfold hbar1 avg
    have h0 : ∀ s : Fin n, triangle n r s = 0 := fun s => by
      have hs_nn : 0 ≤ ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) := by positivity
      unfold triangle
      exact max_eq_left (by linarith)
    simp [h0]
  have hcard_le : (R.card : ℝ) ≤ 4 * 𝒝 (n : ℝ) := by
    let M : ℕ := ⌊4 * 𝒝 (n : ℝ)⌋₊
    have hsub : R.image Fin.val ⊆ 𝒼 M := by
      intro x hx
      rcases 𝓃.mp hx with ⟨r, hr, rfl⟩
      have hle : ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 4 := (𝒢.mp hr).2
      have hle2 : ((r.val + 1 : ℕ) : ℝ) ≤ 4 * 𝒝 (n : ℝ) := (div_le_iff₀ hlog_pos).mp hle
      have hnat : r.val + 1 ≤ M := 𝔝 hle2
      exact 𝒽.mpr (by omega)
    have h1 : R.card ≤ M := by
      calc R.card = (R.image Fin.val).card := (𝒾 _ Fin.val_injective).symm
        _ ≤ (𝒼 M).card := 𝓀 hsub
        _ = M := 𝓋 M
    calc (R.card : ℝ) ≤ (M : ℝ) := 𝓷.mpr h1
      _ ≤ 4 * 𝒝 (n : ℝ) := 𝓵 (by positivity)
  have hsum_le : ∑ r : Fin n, avg (triangle n r) ≤ (R.card : ℝ) * (4 / 𝒝 (n : ℝ)) := by
    calc ∑ r : Fin n, avg (triangle n r)
        = ∑ r ∈ R, hbar1 n r := by
          symm
          exact 𝓲 (𝓘 R) fun r _ hr => hzero r hr
      _ ≤ ∑ _r ∈ R, (4 / 𝒝 (n : ℝ)) := 𝒰 fun r _ => hbar1_le hn r
      _ = (R.card : ℝ) * (4 / 𝒝 (n : ℝ)) := by rw [𝒭, nsmul_eq_mul]
  calc (∑ r : Fin n, avg (triangle n r)) / (n : ℝ)
      ≤ ((R.card : ℝ) * (4 / 𝒝 (n : ℝ))) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ ≤ ((4 * 𝒝 (n : ℝ)) * (4 / 𝒝 (n : ℝ))) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (by positivity)) hn_pos.le
    _ = 16 / (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']; ring

private lemma sum_hbar1_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r : Fin n, hbar1 n r ^ 2 ≤ 64 / 𝒝 (n : ℝ) := by
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  let R : Finset (Fin n) := 𝒡.filter fun r : Fin n =>
    ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 4
  have hzero : ∀ r : Fin n, r ∉ R → hbar1 n r ^ 2 = 0 := by
    intro r hr
    have hgt : 4 < ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) := by simpa [R] using hr
    have h0 : hbar1 n r = 0 := by
      unfold hbar1 avg
      have ht : ∀ s : Fin n, triangle n r s = 0 := fun s => by
        have hs_nn : 0 ≤ ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) := by positivity
        unfold triangle; exact max_eq_left (by linarith)
      simp [ht]
    simp [h0]
  have hcard_le : (R.card : ℝ) ≤ 4 * 𝒝 (n : ℝ) := by
    let M : ℕ := ⌊4 * 𝒝 (n : ℝ)⌋₊
    have hsub : R.image Fin.val ⊆ 𝒼 M := by
      intro x hx
      rcases 𝓃.mp hx with ⟨r, hr, rfl⟩
      have hle : ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 4 := (𝒢.mp hr).2
      have hle2 : ((r.val + 1 : ℕ) : ℝ) ≤ 4 * 𝒝 (n : ℝ) := (div_le_iff₀ hlog_pos).mp hle
      exact 𝒽.mpr (by have := 𝔝 hle2; omega)
    have h1 : R.card ≤ M := by
      calc R.card = (R.image Fin.val).card := (𝒾 _ Fin.val_injective).symm
        _ ≤ (𝒼 M).card := 𝓀 hsub
        _ = M := 𝓋 M
    exact (𝓷.mpr h1).trans (𝓵 (by positivity))
  have hnn : ∀ r : Fin n, 0 ≤ hbar1 n r := fun r =>
    div_nonneg (𝒸 fun s _ => triangle_nonneg n r s) (𝒲 _)
  calc ∑ r : Fin n, hbar1 n r ^ 2
      = ∑ r ∈ R, hbar1 n r ^ 2 := by
        symm; exact 𝓲 (𝓘 R) fun r _ hr => hzero r hr
    _ ≤ ∑ _r ∈ R, (4 / 𝒝 (n : ℝ)) ^ 2 := 𝒰 fun r _ => sq_le_sq' (by linarith [hnn r, hbar1_le hn r]) (hbar1_le hn r)
    _ = (R.card : ℝ) * (4 / 𝒝 (n : ℝ)) ^ 2 := by rw [𝒭, nsmul_eq_mul]
    _ ≤ (4 * 𝒝 (n        : ℝ)) * (4 / 𝒝 (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    _ = 64 / 𝒝 (n : ℝ) := by field_simp [hlog_pos.ne']; ring

private lemma sum_hbar2_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ s : Fin n, hbar2 n s ^ 2 ≤ 64 * 𝒝 (n : ℝ) / (n : ℝ) := by
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let S : Finset (Fin n) := 𝒡.filter fun s : Fin n =>
    ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) ≤ 4
  have hzero : ∀ s : Fin n, s ∉ S → hbar2 n s ^ 2 = 0 := by
    intro s hs
    have hgt : 4 < ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) := by simpa [S] using hs
    have h0 : hbar2 n s = 0 := by
      unfold hbar2 avg
      have ht : ∀ r : Fin n, triangle n r s = 0 := fun r => by
        have hr_nn : 0 ≤ ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) := by positivity
        unfold triangle; exact max_eq_left (by linarith)
      simp [ht]
    simp [h0]
  have hcard_le : (S.card : ℝ) ≤ 4 * (n : ℝ) / 𝒝 (n : ℝ) := by
    let M : ℕ := ⌊4 * (n : ℝ) / 𝒝 (n : ℝ)⌋₊
    have hsub : S.image Fin.val ⊆ 𝒼 M := by
      intro x hx
      rcases 𝓃.mp hx with ⟨s, hs, rfl⟩
      have hle : ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) ≤ 4 := (𝒢.mp hs).2
      have hle2 : ((s.val + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) / 𝒝 (n : ℝ) := by
        rw [le_div_iff₀ hlog_pos]; rw [div_le_iff₀ hn_pos] at hle; linarith
      exact 𝒽.mpr (by have := 𝔝 hle2; omega)
    have h1 : S.card ≤ M := by
      calc S.card = (S.image Fin.val).card := (𝒾 _ Fin.val_injective).symm
        _ ≤ (𝒼 M).card := 𝓀 hsub
        _ = M := 𝓋 M
    exact (𝓷.mpr h1).trans (𝓵 (by positivity))
  have hnn : ∀ s : Fin n, 0 ≤ hbar2 n s := fun s =>
    div_nonneg (𝒸 fun r _ => triangle_nonneg n r s) (𝒲 _)
  calc ∑ s : Fin n, hbar2 n s ^ 2
      = ∑ s ∈ S, hbar2 n s ^ 2 := by
        symm; exact 𝓲 (𝓘 S) fun s _ hs => hzero s hs
    _ ≤ ∑ _s ∈ S, (4 * 𝒝 (n : ℝ) / (n : ℝ)) ^ 2 := 𝒰 fun s _ => sq_le_sq' (by linarith [hnn s, hbar2_le hn s]) (hbar2_le hn s)
    _ = (S.card : ℝ) * (4 * 𝒝 (n : ℝ) / (n : ℝ)) ^ 2 := by rw [𝒭, nsmul_eq_mul]
    _ ≤ (4 * (n : ℝ) / 𝒝 (n : ℝ)) * (4 * 𝒝 (n : ℝ) / (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    _ = 64 * 𝒝 (n : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']; ring

private lemma triangle_sq_sum_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ) ≤ 4 / 3 := by
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let dx : ℝ := 1 / (4 * 𝒝 (n : ℝ))
  let dy : ℝ := 𝒝 (n : ℝ) / (4 * (n : ℝ))
  have hdx_pos : 0 < dx := by positivity
  have hdy_pos : 0 < dy := by positivity
  have hcube_step : ∀ (u h : ℝ), 0 ≤ h →
      3 * h * max 0 (u - h) ^ 2 ≤ max 0 u ^ 3 - max 0 (u - h) ^ 3 := by
    intro u h hh
    by_cases hu : h ≤ u
    · have h1 : max 0 u = u := max_eq_right (by linarith)
      have h2 : max 0 (u - h) = u - h := max_eq_right (by linarith)
      rw [h1, h2]
      nlinarith [sq_nonneg (u - h), sq_nonneg h]
    · have h2 : max 0 (u - h) = 0 := max_eq_left (by linarith)
      rw [h2]
      have h1 : 0 ≤ max 0 u := le_max_left _ _
      nlinarith [sq_nonneg (max 0 u)]
  have hquart_step : ∀ (u h : ℝ), 0 ≤ h →
      4 * h * max 0 (u - h) ^ 3 ≤ max 0 u ^ 4 - max 0 (u - h) ^ 4 := by
    intro u h hh
    by_cases hu : h ≤ u
    · have h1 : max 0 u = u := max_eq_right (by linarith)
      have h2 : max 0 (u - h) = u - h := max_eq_right (by linarith)
      rw [h1, h2]
      have hb : 0 ≤ u - h := by linarith
      have hdiff : u ^ 4 - (u - h) ^ 4 - 4 * h * (u - h) ^ 3 =
          h ^ 2 * (6 * (u - h) ^ 2 + 4 * h * (u - h) + h ^ 2) := by ring
      nlinarith [sq_nonneg h, sq_nonneg (u - h), mul_nonneg hh hb]
    · have h2 : max 0 (u - h) = 0 := max_eq_left (by linarith)
      rw [h2]
      have h1 : 0 ≤ max 0 u := le_max_left _ _
      have hsq : 0 ≤ max 0 u ^ 2 := sq_nonneg _
      nlinarith
  have hinner : ∀ r : Fin n,
      3 * dy * (∑ s : Fin n, triangle n r s ^ 2) ≤ max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 := by
    intro r
    rw [𝒴]
    have hrew : ∑ s : Fin n, 3 * dy * triangle n r s ^ 2 =
        ∑ s ∈ 𝒼 n, 3 * dy * max 0 ((1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) - dy) ^ 2 := by
      unfold triangle
      rw [Fin.sum_univ_eq_sum_range (fun s => 3 * dy * max 0 (1 - (((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) +
          ((s + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ)) / 4) ^ 2)]
      refine 𝒬 rfl fun s _ => ?_
      congr 2
      simp only [dx, dy, 𝕧, 𝕦]
      ring
    rw [hrew]
    have htele : ∑ s ∈ 𝒼 n,
        (max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) ^ 3 -
         max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - ((s + 1 : ℕ) : ℝ) * dy) ^ 3) =
        max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (0 : ℝ) * dy) ^ 3 -
        max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (n : ℝ) * dy) ^ 3 := by
      simpa using 𝕀 (fun s => max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) ^ 3) n
    have hle : ∑ s ∈ 𝒼 n,
          3 * dy * max 0 ((1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) - dy) ^ 2 ≤
        ∑ s ∈ 𝒼 n,
          (max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) ^ 3 -
           max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - ((s + 1 : ℕ) : ℝ) * dy) ^ 3) := by
      refine 𝒰 fun s _ => ?_
      have h1 := hcube_step (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy) dy hdy_pos.le
      have heq : 1 - ((r.val + 1 : ℕ) : ℝ) * dx - (s : ℝ) * dy - dy =
          1 - ((r.val + 1 : ℕ) : ℝ) * dx - ((s + 1 : ℕ) : ℝ) * dy := by
        push_cast; ring
      rwa [← heq]
    have hnn3 : 0 ≤ max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx - (n : ℝ) * dy) ^ 3 :=
      pow_nonneg (le_max_left _ _) 3
    calc _ ≤ _ := hle
      _ = _ := htele
      _ ≤ max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 := by simp only [zero_mul, sub_zero]; linarith
  have houter : 4 * dx * ∑ r : Fin n, max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 ≤ 1 := by
    rw [𝒴, Fin.sum_univ_eq_sum_range (fun r => 4 * dx * max 0 (1 - ((r + 1              : ℕ) : ℝ) * dx) ^ 3)]
    have hle : ∑ r ∈ 𝒼 n, 4 * dx * max 0 (1 - ((r + 1 : ℕ) : ℝ) * dx) ^ 3 ≤
        ∑ r ∈ 𝒼 n, (max 0 (1 - (r : ℝ) * dx) ^ 4 - max 0 (1 - ((r + 1 : ℕ) : ℝ) * dx) ^ 4) := by
      refine 𝒰 fun r _ => ?_
      have h1 := hquart_step (1 - (r : ℝ) * dx) dx hdx_pos.le
      have heq : 1 - (r : ℝ) * dx - dx = 1 - ((r + 1 : ℕ) : ℝ) * dx := by push_cast; ring
      rwa [heq] at h1
    have htele := 𝕀 (fun r => max 0 (1 - (r                     : ℝ) * dx) ^ 4) n
    have hnn4 : 0 ≤ max 0 (1 - (n : ℝ) * dx) ^ 4 := pow_nonneg (le_max_left _ _) 4
    have h0 : max 0 (1 - ((0 : ℕ) : ℝ) * dx) ^ 4 = 1 := by simp
    calc _ ≤ _ := hle
      _ = max 0 (1 - ((0 : ℕ) : ℝ) * dx) ^ 4 - max 0 (1 - (n : ℝ) * dx) ^ 4 := htele
      _ ≤ 1 := by rw [h0]; linarith
  have hprod : 4 * dx * (3 * dy) * (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) ≤ 1 := by
    calc 4 * dx * (3 * dy) * (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2)
        = 4 * dx * ∑ r : Fin n, (3 * dy * ∑ s : Fin n, triangle n r s ^ 2) := by
          rw [mul_assoc, 𝒴]
      _ ≤ 4 * dx * ∑ r : Fin n, max 0 (1 - ((r.val + 1 : ℕ) : ℝ) * dx) ^ 3 :=
          mul_le_mul_of_nonneg_left (𝒰 fun r _ => hinner r) (by positivity)
      _ ≤ 1 := houter
  have hcoef : 4 * dx * (3 * dy) = (3 / 4 : ℝ) / (n : ℝ) := by
    simp only [dx, dy]
    field_simp [hn_pos.ne', hlog_pos.ne']
  rw [hcoef] at hprod
  have hprod2 : (3 / 4 : ℝ) * ((∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ)) =
      (3 / 4 : ℝ) / (n : ℝ) * (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) := by ring
  linarith

private lemma energy_eq_decomp (k : ℕ) :
    let n := k + 2
    energy k = (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ) -
      ∑ r : Fin n, hbar1 n r ^ 2 - ∑ s : Fin n, hbar2 n s ^ 2 + (n : ℝ) * hbar0 n ^ 2 := by
  intro n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold energy moment
  have havg := avg_tagged_ranks (n := n) (by omega)
    (fun r s => (triangle n r s - hbar1 n r - hbar2 n s + hbar0 n) ^ 2)
  have hcongr : avg (fun x : TaggedState n => witness k x * witness k x) =
      avg (fun x : TaggedState n =>
        (triangle n (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1) -
         hbar1 n (x.2.1 x.1.1 x.1.2) -
         hbar2 n (x.2.2 x.1.2 x.1.1) + hbar0 n) ^ 2) := by
    congr 1; ext x; unfold witness hbar1 hbar2 hbar0; ring
  rw [hcongr, havg]
  have hsum1 : ∀ r : Fin n, ∑ s : Fin n, triangle n r s = (n : ℝ) * hbar1 n r := by
    intro r; unfold hbar1 avg; rw [𝒯, mul_div_cancel₀ _ hn_pos.ne']
  have hsum2 : ∀ s : Fin n, ∑ r : Fin n, triangle n r s = (n : ℝ) * hbar2 n s := by
    intro s; unfold hbar2 avg; rw [𝒯, mul_div_cancel₀ _ hn_pos.ne']
  have hsum_h1 : ∑ r : Fin n, hbar1 n r = (n : ℝ) * hbar0 n := by
    unfold hbar0 hbar1 avg; rw [𝒯, mul_div_cancel₀ _ hn_pos.ne']
  have hsum_h2 : ∑ s : Fin n, hbar2 n s = (n : ℝ) * hbar0 n := by
    have htot : ∑ r : Fin n, ∑ s : Fin n, triangle n r s = (n : ℝ) * ((n : ℝ) * hbar0 n) := by
      simp_rw [hsum1]; rw [← 𝒴, hsum_h1]
    have htot2 : ∑ r : Fin n, ∑ s : Fin n, triangle n r s = (n : ℝ) * ∑ s : Fin n, hbar2 n s := by
      rw [𝓇]; simp_rw [hsum2]; rw [← 𝒴]
    exact mul_left_cancel₀ hn_pos.ne' (htot2.symm.trans htot)
  have hexpand : ∑ r : Fin n, ∑ s : Fin n, (triangle n r s - hbar1 n r - hbar2 n s + hbar0 n) ^ 2 =
      (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) -
      (n : ℝ) * (∑ r : Fin n, hbar1 n r ^ 2) -
      (n : ℝ) * (∑ s : Fin n, hbar2 n s ^ 2) +
      (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
    have hterm : ∀ r s : Fin n,
        (triangle n r s - hbar1 n r - hbar2 n s + hbar0 n) ^ 2 =
        triangle n r s ^ 2 + hbar1 n r ^ 2 + hbar2 n s ^ 2 + hbar0 n ^ 2
        - 2 * triangle n r s * hbar1 n r - 2 * triangle n r s * hbar2 n s
        + 2 * triangle n r s * hbar0 n + 2 * hbar1 n r * hbar2 n s
        - 2 * hbar1 n r * hbar0 n - 2 * hbar2 n s * hbar0 n := by intros; ring
    simp_rw [hterm]
    simp only [𝒵, 𝒷, 𝒭, 𝒳, 𝒯, nsmul_eq_mul]
    have hc1 : ∑ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar1 n r =
        2 * (n : ℝ) * ∑ r : Fin n, hbar1 n r ^ 2 := by
      have : ∀ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar1 n r = 2 * (n : ℝ) * hbar1 n r ^ 2 := by
        intro r
        have h1 : ∀ s : Fin n, 2 * triangle n r s * hbar1 n r = (2 * hbar1 n r) * triangle n r s := fun _ => by ring
        simp_rw [h1]; rw [← 𝒴, hsum1]; ring
      simp_rw [this]; rw [← 𝒴]
    have hc2 : ∑ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar2 n s =
        2 * (n : ℝ) * ∑ s : Fin n, hbar2 n s ^ 2 := by
      rw [𝓇]
      have : ∀ s : Fin n, ∑ r : Fin n, 2 * triangle n r s * hbar2 n s = 2 * (n : ℝ) * hbar2 n s ^ 2 := by
        intro s
        have h1 : ∀ r : Fin n, 2 * triangle n r s * hbar2 n s = (2 * hbar2 n s) * triangle n r s := fun _ => by ring
        simp_rw [h1]; rw [← 𝒴, hsum2]; ring
      simp_rw [this]; rw [← 𝒴]
    have hc3 : ∑ r : Fin n, ∑ s : Fin n, 2 * triangle n r s * hbar0 n =
        2 * (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ r s : Fin n, 2 * triangle n r s * hbar0 n = (2 * hbar0 n) * triangle n r s := fun _ _ => by ring
      simp_rw [h1, ← 𝒴, hsum1, ← 𝒴, hsum_h1]; ring
    have hc4 : ∑ r : Fin n, ∑ s : Fin n, 2 * hbar1 n r * hbar2 n s =
        2 * (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ r : Fin n, ∑ s : Fin n, 2 * hbar1 n r * hbar2 n s = (2 * hbar1 n r) * ∑ s : Fin n, hbar2 n s :=
        fun r => by rw [𝒴]
      simp_rw [h1, hsum_h2]
      have h2 : ∀ r : Fin n, 2 * hbar1 n r * ((n : ℝ) * hbar0 n) = (2 * (n : ℝ) * hbar0 n) * hbar1 n r := fun _ => by ring
      simp_rw [h2]; rw [← 𝒴, hsum_h1]; ring
    have hc5 : ∑ r : Fin n, (n : ℝ) * (2 * hbar1 n r * hbar0 n) =
        2 * (n : ℝ) * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ r : Fin n, (n : ℝ) * (2 * hbar1 n r * hbar0 n) = (2 * (n : ℝ) * hbar0 n) * hbar1 n r := fun _ => by ring
      simp_rw [h1]; rw [← 𝒴, hsum_h1]; ring
    have hc6 : ∑ s : Fin n, 2 * hbar2 n s * hbar0 n =
        2 * (n : ℝ) * hbar0 n ^ 2 := by
      have h1 : ∀ s : Fin n, 2 * hbar2 n s * hbar0 n = (2 * hbar0 n) * hbar2 n s := fun _ => by ring
      simp_rw [h1]; rw [← 𝒴, hsum_h2]; ring
    have hs1 : ∑ r : Fin n, (n : ℝ) * hbar1 n r ^ 2 = (n : ℝ) * ∑ r : Fin n, hbar1 n r ^ 2 := by
      rw [← 𝒴]
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hs1]
    ring
  rw [hexpand]
  field_simp [hn_pos.ne']
  ring

private lemma energy_upper (k : ℕ) :
    energy k ≤ 4 / 3 + 256 / ((k + 2 : ℕ) : ℝ) := by
  have hn : 2 ≤ k + 2 := by omega
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  rw [energy_eq_decomp k]
  have h1 := triangle_sq_sum_le hn
  have h2 : 0 ≤ ∑ r : Fin (k + 2), hbar1 (k + 2) r ^ 2 := 𝒸 fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ s : Fin (k + 2), hbar2 (k + 2) s ^ 2 := 𝒸 fun _ _ => sq_nonneg _
  have h0_nn : 0 ≤ hbar0 (k + 2) := by
    unfold hbar0 avg
    exact div_nonneg (𝒸 fun r _ =>
      div_nonneg (𝒸 fun s _ => triangle_nonneg _ r s) (𝒲 _)) (𝒲 _)
  have h0_le := hbar0_le hn
  have h4 : ((k + 2 : ℕ) : ℝ) * hbar0 (k + 2) ^ 2 ≤ 256 / ((k + 2 : ℕ) : ℝ) := by
    have hsq : hbar0 (k + 2) ^ 2 ≤ (16 / ((k + 2 : ℕ) : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) h0_le
    calc ((k + 2 : ℕ) : ℝ) * hbar0 (k + 2) ^ 2
        ≤ ((k + 2 : ℕ) : ℝ) * (16 / ((k + 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hn_pos.le
      _ = 256 / ((k + 2 : ℕ) : ℝ) := by field_simp [hn_pos.ne']; ring
  linarith

private lemma energy_pos_eventually : ∀ᶠ k : ℕ in atTop, 0 < energy k := by
  have hlog_inf : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    𝓹.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hlog_div_n : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => (2 : ℝ) / 𝒨 ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hsr : Tendsto 𝒨 atTop atTop := by
        have : 𝒨 = fun x => x ^ (1 / 2 : ℝ) := funext 𝓬
        rw [this]; exact tendsto_rpow_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop
        (hsr.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hsq
    · have : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
      positivity
    · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsr_pos : (0 : ℝ) < 𝒨 ((k + 2 : ℕ) : ℝ) := 𝔆.mpr hn_pos
      have hlog_le : 𝒝 ((k + 2 : ℕ) : ℝ) ≤ 2 * 𝒨 ((k + 2 : ℕ) : ℝ) := by
        have h := 𝒺 hsr_pos
        rw [𝔶 hn_pos.le] at h; linarith
      have hsq2 : 𝒨 ((k + 2 : ℕ) : ℝ) * 𝒨 ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := 𝔀 hn_pos.le
      calc 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
          ≤ (2 * 𝒨 ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = 2 / 𝒨 ((k + 2 : ℕ) : ℝ) := by field_simp [hn_pos.ne', hsr_pos.ne']; linarith
  filter_upwards [hlog_inf.eventually_gt_atTop (4000 : ℝ),
      hlog_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000))] with k hk1 hk2
  have hn : 2 ≤ k + 2 := by omega
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hlog_pos : 0 < 𝒝 ((k + 2 : ℕ) : ℝ) := by linarith
  rw [energy_eq_decomp k]
  let n := k + 2
  let M1 : ℕ := ⌊𝒝 (n : ℝ)⌋₊
  let M2 : ℕ := ⌊(n : ℝ) / 𝒝 (n : ℝ)⌋₊
  have hM1_ge : (𝒝 (n : ℝ)) / 2 ≤ (M1 : ℝ) := by
    have hlt := 𝕏 (𝒝 (n : ℝ))
    linarith
  have hM2_ge : ((n : ℝ) / 𝒝 (n : ℝ)) / 2 ≤ (M2 : ℝ) := by
    have hdiv_gt : (4000 : ℝ) < (n : ℝ) / 𝒝 (n : ℝ) := by
      rw [lt_div_iff₀ hlog_pos]
      have h1 : 𝒝 (n : ℝ) < (n : ℝ) / 4000 := by
        have := (div_lt_iff₀ hn_pos).mp hk2
        linarith
      linarith
    have hlt := 𝕏 ((n : ℝ) / 𝒝 (n : ℝ))
    linarith
  have hM1_le_n : M1 ≤ n := by
    have h1 : (M1 : ℝ) ≤ 𝒝 (n : ℝ) := 𝓵 hlog_pos.le
    have h2 : 𝒝 (n : ℝ) ≤ (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hk2; linarith
    exact_mod_cast (h1.trans h2)
  have hM2_le_n : M2 ≤ n := by
    have h1 : (M2 : ℝ) ≤ (n : ℝ) / 𝒝 (n : ℝ) := 𝓵 (by positivity)
    have h2 : (n : ℝ) / 𝒝 (n : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hlog_pos]; nlinarith
    exact_mod_cast (h1.trans h2)
  let R1 : Finset (Fin n) := 𝒡.filter fun r : Fin n => r.val < M1
  let S1 : Finset (Fin n) := 𝒡.filter fun s : Fin n => s.val < M2
  have hR1_card : R1.card = M1 := by
    have hbij : R1.card = (𝒼 M1).card := by
      refine 𝓫 (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; exact 𝒽.mpr (𝒢.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro x hx
        have hx' : x < M1 := 𝒽.mp hx
        exact ⟨⟨x, lt_of_lt_of_le hx' hM1_le_n⟩, 𝒢.mpr ⟨𝒣 _, hx'⟩, rfl⟩
    rw [hbij, 𝓋]
  have hS1_card : S1.card = M2 := by
    have hbij : S1.card = (𝒼 M2).card := by
      refine 𝓫 (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs; exact 𝒽.mpr (𝒢.mp hs).2
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro x hx
        have hx' : x < M2 := 𝒽.mp hx
        exact ⟨⟨x, lt_of_lt_of_le hx' hM2_le_n⟩, 𝒢.mpr ⟨𝒣 _, hx'⟩, rfl⟩
    rw [hbij, 𝓋]
  have htri_ge : ∀ r ∈ R1, ∀ s ∈ S1, (1 / 2 : ℝ) ≤ triangle n r s := by
    intro r hr s hs
    have hr' : r.val + 1 ≤ M1 := 𝒢.mp hr |>.2
    have hs' : s.val + 1 ≤ M2 := 𝒢.mp hs |>.2
    have hr_le : ((r.val + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) ≤ 1 := by
      rw [div_le_one hlog_pos]
      exact (𝓷.mpr hr').trans (𝓵 hlog_pos.le)
    have hs_le : ((s.val + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have h1 : ((s.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 𝒝 (n : ℝ) :=
        (𝓷.mpr hs').trans (𝓵 (by positivity))
      exact (mul_le_mul_of_nonneg_right h1 hlog_pos.le).trans_eq (div_mul_cancel₀ _ hlog_pos.ne')
    unfold triangle
    exact le_trans (by linarith) (le_max_right _ _)
  have hmain_ge : (1 / 16 : ℝ) ≤ (∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2) / (n : ℝ) := by
    have hsum_ge : (1 / 4 : ℝ) * (M1 : ℝ) * (M2 : ℝ) ≤ ∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2 := by
      calc (1 / 4 : ℝ) * (M1 : ℝ) * (M2 : ℝ)
          = ∑ _r ∈ R1, ∑ _s ∈ S1, (1 / 4 : ℝ) := by
            simp only [𝒭, nsmul_eq_mul, hR1_card, hS1_card]; ring
        _ ≤ ∑ r ∈ R1, ∑ s ∈ S1, triangle n r s ^ 2 := by
            refine 𝒰 fun r hr => 𝒰 fun s hs => ?_
            have := htri_ge r hr s hs
            nlinarith
        _ ≤ ∑ r ∈ R1, ∑ s : Fin n, triangle n r s ^ 2 := 𝒰 fun r _ => 𝔤 (𝓘 S1)
              fun s _ _ => sq_nonneg _
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, triangle n r s ^ 2 := 𝔤 (𝓘 R1)
              fun r _ _ => 𝒸 fun s _ => sq_nonneg _
    have hMprod : (n : ℝ) / 4 ≤ (M1 : ℝ) * (M2 : ℝ) := by
      have hlog_ne : 𝒝 (n : ℝ) ≠ 0 := hlog_pos.ne'
      calc (n : ℝ) / 4 = (𝒝 (n : ℝ) / 2) * (((n : ℝ) / 𝒝 (n : ℝ)) / 2) := by
            field_simp [hlog_ne]; ring
        _ ≤ (M1 : ℝ) * (M2 : ℝ) := mul_le_mul hM1_ge hM2_ge (by positivity) (by positivity)
    rw [le_div_iff₀ hn_pos]
    linarith
  have he1 : ∑ r : Fin n, hbar1 n r ^ 2 ≤ 64 / 4000 := by
    refine (sum_hbar1_sq_le hn).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk1.le
  have he2 : ∑ s : Fin n, hbar2 n s ^ 2 ≤ 64 / 4000 := by
    refine (sum_hbar2_sq_le hn).trans ?_
    have : 64 * 𝒝 (n : ℝ) / (n : ℝ) = 64 * (𝒝 (n : ℝ) / (n : ℝ)) := by ring
    rw [this]; linarith
  have he0 : 0 ≤ (n : ℝ) * hbar0 n ^ 2 := by positivity
  linarith

private lemma mass_lower_bound (k : ℕ) :
    let n := k + 2
    1 - (avg (totalProposals (n := n)) / ((n : ℝ) * 𝒝 (n : ℝ)) + 𝒝 (n : ℝ) * avg (totalManRanks (n := n)) / ((n : ℝ) * (n : ℝ))) / 4 -
        4 / 𝒝 (n : ℝ) - 4 * 𝒝 (n : ℝ) / (n : ℝ) ≤ mass k := by
  intro n
  have hn : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by exact_mod_cast (by omega : 1 < n))
  have hmass_eq : mass k =
      avg (fun p : Profile n =>
        (∑ i : Fin n, (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
          hbar1 n (p.1 i (partner p i)) -
          hbar2 n (p.2 (partner p i) i) + hbar0 n)) / (n : ℝ)) := by
    unfold mass moment tagged matched witness hbar1 hbar2 hbar0
    dsimp only
    conv_lhs => rw [avg]
    conv_rhs => rw [avg]
    have hcard_tag : (𝒩 (TaggedState n) : ℝ) =
        ((n : ℝ) * (n : ℝ)) * (𝒩 (Profile n) : ℝ) := by
      simp [TaggedState, 𝓉, 𝒯]
    rw [hcard_tag, 𝔊]
    have hinner : ∀ p : Profile n,
        ∑ ij : Fin n × Fin n,
          (if partner p ij.1 = ij.2 then (1 : ℝ) else 0) *
            (triangle n (p.1 ij.1 ij.2) (p.2 ij.2 ij.1) - avg (triangle n (p.1 ij.1 ij.2)) -
              avg (fun r => triangle n r (p.2 ij.2 ij.1)) + avg (fun r => avg (triangle n r))) =
        ∑ i : Fin n,
          (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) - avg (triangle n (p.1 i (partner p i))) -
            avg (fun r => triangle n r (p.2 (partner p i) i)) + avg (fun r => avg (triangle n r))) := by
      intro p
      rw [𝓂]
      refine 𝒬 rfl fun i _ => ?_
      simp only [ite_mul, one_mul, zero_mul, 𝔒, 𝒣, ↓reduceIte]
    have hsum_eq : (∑ p : Profile n, ∑ ij : Fin n × Fin n,
          (if partner p ij.1 = ij.2 then (1 : ℝ) else 0) *
            (triangle n (p.1 ij.1 ij.2) (p.2 ij.2 ij.1) - avg (triangle n (p.1 ij.1 ij.2)) -
              avg (fun r => triangle n r (p.2 ij.2 ij.1)) + avg (fun r => avg (triangle n r)))) =
        ∑ p : Profile n, ∑ i : Fin n,
          (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) - avg (triangle n (p.1 i (partner p i))) -
            avg (fun r => triangle n r (p.2 (partner p i) i)) + avg (fun r => avg (triangle n r))) := 𝒬 rfl fun p _ => hinner p
    change (n : ℝ) * ((∑ p : Profile n, ∑ ij : Fin n × Fin n, _) / _) = _
    rw [hsum_eq, ← 𝒹]
    field_simp [hn_pos.ne']
  rw [hmass_eq]
  have hbar0_nn : 0 ≤ hbar0 n := by
    unfold hbar0 avg
    exact div_nonneg (𝒸 fun r _ =>
      div_nonneg (𝒸 fun s _ => triangle_nonneg _ r s) (𝒲 _)) (𝒲 _)
  have hpt : ∀ p : Profile n,
      1 - (totalProposals p / ((n : ℝ) * 𝒝 (n : ℝ)) + 𝒝 (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 -
          4 / 𝒝 (n : ℝ) - 4 * 𝒝 (n : ℝ) / (n : ℝ) ≤
      (∑ i : Fin n, (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
        hbar1 n (p.1 i (partner p i)) - hbar2 n (p.2 (partner p i) i) + hbar0 n)) / (n : ℝ) := by
    intro p
    have hterm : ∀ i : Fin n,
        1 - ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) +
             (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ)) / 4 -
          4 / 𝒝 (n : ℝ) - 4 * 𝒝 (n : ℝ) / (n : ℝ) ≤
        triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
          hbar1 n (p.1 i (partner p i)) - hbar2 n (p.2 (partner p i) i) + hbar0 n := by
      intro i
      have ht : 1 - ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) +
          (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ)) / 4 ≤
          triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) := le_max_right _ _
      have h1 := hbar1_le hn (p.1 i (partner p i))
      have h2 := hbar2_le hn (p.2 (partner p i) i)
      linarith
    have hsum_man : ∑ i : Fin n, (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) = totalManRanks p := by
      unfold totalManRanks
      rw [← Equiv.sum_comp (partner p) (fun j => (((p.2 j ((partner p).symm j)).1 + 1 : ℕ) : ℝ))]
      refine 𝒬 rfl fun i _ => ?_
      simp
    have hsum_le := 𝒰 fun i (_ : i ∈ 𝒡) => hterm i
    have hlhs : (∑ i : Fin n, (1 - ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) +
          (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ)) / 4 -
          4 / 𝒝 (n : ℝ) - 4 * 𝒝 (n : ℝ) / (n : ℝ))) / (n : ℝ) =
        1 - (totalProposals p / ((n : ℝ) * 𝒝 (n : ℝ)) + 𝒝 (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 -
          4 / 𝒝 (n : ℝ) - 4 * 𝒝 (n : ℝ) / (n : ℝ) := by
      have hconst1 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
      have hconst2 : ∑ _i : Fin n, (4 / 𝒝 (n : ℝ)) = (n : ℝ) * (4 / 𝒝 (n : ℝ)) := by simp
      have hconst3 : ∑ _i : Fin n, (4 * 𝒝 (n : ℝ) / (n : ℝ)) = (n : ℝ) * (4 * 𝒝 (n : ℝ) / (n : ℝ)) := by simp
      have hsum_w : ∑ i : Fin n, (((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) =
          totalProposals p / 𝒝 (n        : ℝ) := by
        rw [← 𝒹]; rfl
      have hsum_m : ∑ i : Fin n, (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ) =
          totalManRanks p * 𝒝 (n : ℝ) / (n : ℝ) := by
        rw [← 𝒹, ← 𝓗, hsum_man]
      have hsum_mid : ∑ i : Fin n, ((((p.1 i (partner p i)).1 + 1 : ℕ) : ℝ) / 𝒝 (n : ℝ) +
            (((p.2 (partner p i) i).1 + 1 : ℕ) : ℝ) * 𝒝 (n : ℝ) / (n : ℝ)) / 4 =
          (totalProposals p / 𝒝 (n : ℝ) + totalManRanks p * 𝒝 (n : ℝ) / (n : ℝ)) / 4 := by
        rw [← 𝒹, 𝒵, hsum_w, hsum_m]
      rw [𝒷, 𝒷, 𝒷,
        hconst1, hconst2, hconst3, hsum_mid]
      field_simp [hn_pos.ne', hlog_pos.ne']
    rw [← hlhs]
    exact div_le_div_of_nonneg_right hsum_le hn_pos.le
  have hp_pos : (0 : ℝ) < (𝒩 (Profile n) : ℝ) := by
    exact_mod_cast (𝓏 (α := Profile n))
  have havg_le : avg (fun p : Profile n =>
        1 - (totalProposals p / ((n : ℝ) * 𝒝 (n : ℝ)) + 𝒝 (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 -
          4 / 𝒝 (n : ℝ) - 4 * 𝒝 (n : ℝ) / (n : ℝ)) ≤
      avg (fun p : Profile n =>
        (∑ i : Fin n, (triangle n (p.1 i (partner p i)) (p.2 (partner p i) i) -
          hbar1 n (p.1 i (partner p i)) - hbar2 n (p.2 (partner p i) i) + hbar0 n)) / (n : ℝ)) := by
    unfold avg
    exact div_le_div_of_nonneg_right (𝒰 fun p _ => hpt p) hp_pos.le
  refine le_trans (le_of_eq ?_) havg_le
  unfold avg
  have hc1 : ∑ _p : Profile n, (1 : ℝ) = (𝒩 (Profile n) : ℝ) := by simp
  have hc2 : ∑ _p : Profile n, (4 / 𝒝 (n : ℝ)) = (𝒩 (Profile n) : ℝ) * (4 / 𝒝 (n : ℝ)) := by simp
  have hc3 : ∑ _p : Profile n, (4 * 𝒝 (n : ℝ) / (n : ℝ)) = (𝒩 (Profile n) : ℝ) * (4 * 𝒝 (n : ℝ) / (n : ℝ)) := by simp
  have hm1 : ∑ p : Profile n, (totalProposals p / ((n : ℝ) * 𝒝 (n : ℝ)) + 𝒝 (n : ℝ) * totalManRanks p / ((n : ℝ) * (n : ℝ))) / 4 =
      ((∑ p : Profile n, totalProposals p) / ((n : ℝ) * 𝒝 (n : ℝ)) + 𝒝 (n : ℝ) * (∑ p : Profile n, totalManRanks p) / ((n : ℝ) * (n : ℝ))) / 4 := by
    rw [← 𝒹, 𝒵, ← 𝒹, ← 𝒹, ← 𝒴]
  rw [𝒷, 𝒷, 𝒷, hc1, hc2, hc3, hm1]
  field_simp [hp_pos.ne', hn_pos.ne', hlog_pos.ne']

private lemma eigen_pow_tendsto (c : ℝ) (hc : 0 < c) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, 𝒞 (-(2 * c)) - η ≤ eigen k ^ (2 * (ticks (k + 2) c / 2)) := by
  intro η hη
  have hrel_inf : Tendsto (fun k : ℕ => relaxation (k + 2)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    refine tendsto_atTop_mono (fun k => ?_) h1
    unfold relaxation
    have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    nlinarith
  have hlim : Tendsto (fun k : ℕ => 𝒞 (-(2 * c * relaxation (k + 2) / (relaxation (k + 2) - 2))))
      atTop (𝓝 (𝒞 (-(2 * c)))) := by
    have hratio : Tendsto (fun k : ℕ => -(2 * c / (1 - 2 / relaxation (k + 2)))) atTop (𝓝 (-(2 * c))) := by
      have hinv : Tendsto (fun k : ℕ => 2 / relaxation (k + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hrel_inf
      have hsub : Tendsto (fun k : ℕ => 1 - 2 / relaxation (k + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simp only [sub_zero] at hsub
      have hdiv := (tendsto_const_nhds (x := 2 * c)).div hsub one_ne_zero
      simp only [div_one] at hdiv
      exact hdiv.neg
    have hexp := (𝔍.tendsto (-(2 * c))).comp hratio
    refine hexp.congr' ?_
    filter_upwards [hrel_inf.eventually_gt_atTop (4 : ℝ)] with k hk
    have hR_ne : relaxation (k + 2) ≠ 0 := by linarith
    have hRm2_ne : relaxation (k + 2) - 2 ≠ 0 := by linarith
    simp only [𝔡]
    congr 1
    field_simp [hR_ne, hRm2_ne]
  filter_upwards [hrel_inf.eventually_gt_atTop (4 : ℝ),
      hlim.eventually (lt_mem_nhds (by linarith : 𝒞 (-(2 * c)) - η < 𝒞 (-(2 * c))))] with k hkR hklim
  have heig_pos : 0 < eigen k := by
    unfold eigen
    have : 2 / relaxation (k + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hlog_ge : -(2 / (relaxation (k + 2) - 2)) ≤ 𝒝 (eigen k) := by
    have h1 := 𝒺 (inv_pos.mpr heig_pos)
    rw [𝖌] at h1
    have hinv_sub : (eigen k)⁻¹ - 1 = 2 / (relaxation (k + 2) - 2) := by
      unfold eigen
      have hR_ne : relaxation (k + 2) ≠ 0 := by linarith
      have hRm2_ne : relaxation (k + 2) - 2 ≠ 0 := by linarith
      field_simp [hR_ne, hRm2_ne]
      ring
    linarith
  have ht_le : ((2 * (ticks (k + 2) c / 2) : ℕ) : ℝ) ≤ c * relaxation (k + 2) := by
    have h1 : 2 * (ticks (k + 2) c / 2) ≤ ticks (k + 2) c := Nat.mul_div_le _ 2
    have h2 : (ticks (k + 2) c : ℝ) ≤ c * relaxation (k + 2) := 𝓵 (by nlinarith)
    exact (𝓷.mpr h1).trans h2
  have hexp_le : 𝒞 (-(2 * c * relaxation (k + 2) / (relaxation (k + 2) - 2))) ≤
      eigen k ^ (2 * (ticks (k + 2) c / 2)) := by
    rw [← 𝕡 (pow_pos heig_pos _), 𝖊]
    apply 𝓭.mpr
    have hRm2_pos : 0 < relaxation (k + 2) - 2 := by linarith
    calc -(2 * c * relaxation (k + 2) / (relaxation (k + 2) - 2))
        = (c * relaxation (k + 2)) * (-(2 / (relaxation (k + 2) - 2))) := by ring
      _ ≤ ((2 * (ticks (k + 2) c / 2) : ℕ) : ℝ) * (-(2 / (relaxation (k + 2) - 2))) := by
          have hneg : -(2 / (relaxation (k + 2) - 2)) ≤ 0 := by
            have : 0 ≤ 2 / (relaxation (k + 2) - 2) := by positivity
            linarith
          exact mul_le_mul_of_nonpos_right ht_le hneg
      _ ≤ ((2 * (ticks (k + 2) c / 2) : ℕ) : ℝ) * 𝒝 (eigen k) :=
          mul_le_mul_of_nonneg_left hlog_ge (𝒲 _)
  linarith

-- Section 3: Continuous i.i.d. uniform coupling and exact order-statistic means

private noncomputable def unitMeas : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma unitMeas_univ : unitMeas 𝒻 = 1 := by
  simp [unitMeas, 𝔋]

private lemma unitMeas_isProb : IsProbabilityMeasure unitMeas :=
  ⟨unitMeas_univ⟩

private lemma unitMeas_lt {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitMeas {x : ℝ | x < a} = 𝒜 a := by
  unfold unitMeas
  have hm : MeasurableSet {x : ℝ | x < a} := measurableSet_Iio
  rw [Measure.restrict_apply hm]
  have hinter : {x : ℝ | x < a} ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) a := by
    ext x
    simp only [Set.mem_inter_iff, 𝓮, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 ha1⟩
  rw [hinter, 𝔋, sub_zero]

private lemma pairMeas_not_block {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (unitMeas.prod unitMeas) {z : ℝ × ℝ | ¬ (z.1 < x ∧ z.2 < y)} = 𝒜 (1 - x * y) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have hcomp : {z : ℝ × ℝ | ¬ (z.1 < x ∧ z.2 < y)} = ({a : ℝ | a < x} ×ˢ {b : ℝ | b < y})ᶜ := by
    ext ⟨a, b⟩; simp
  have hmeas : MeasurableSet ({a : ℝ | a < x} ×ˢ {b : ℝ | b < y}) :=
    measurableSet_Iio.prod measurableSet_Iio
  rw [hcomp, measure_compl hmeas (measure_ne_top _ _), measure_univ, Measure.prod_prod,
    unitMeas_lt hx0 hx1, unitMeas_lt hy0 hy1, ← 𝒶 hx0]
  rw [← 𝕴, ← 𝕱 _ (mul_nonneg hx0 hy0)]

private noncomputable def cubeMeas (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => unitMeas)

private lemma cubeMeas_isProb (n : ℕ) : IsProbabilityMeasure (cubeMeas n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  unfold cubeMeas
  infer_instance

private def simplexCell {n : ℕ} (π : Matching n) : Set (Fin n → ℝ) :=
  {u | (∀ j, u j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ j₁ j₂, π j₁ < π j₂ → u j₁ < u j₂}

private lemma simplexCell_measurable {n : ℕ} (π : Matching n) :
    MeasurableSet (simplexCell π) := by
  have h1 : MeasurableSet {u : Fin n → ℝ | ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1} := by
    have : {u : Fin n → ℝ | ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1} = ⋂ j : Fin n, {u | u j ∈ Set.Ioo (0 : ℝ) 1} := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_Ioo.preimage (measurable_pi_apply j)
  have h2 : MeasurableSet {u : Fin n → ℝ | ∀ j₁ j₂, π j₁ < π j₂ → u j₁ < u j₂} := by
    have : {u : Fin n → ℝ | ∀ j₁ j₂, π j₁ < π j₂ → u j₁ < u j₂} =
        ⋂ j₁ : Fin n, ⋂ j₂ : Fin n, ⋂ (_ : π j₁ < π j₂), {u | u j₁ < u j₂} := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j₁) (measurable_pi_apply j₂)
  exact h1.inter h2

private lemma strictMono_perm_eq_refl {n : ℕ} (σ : Matching n)
    (hmono : ∀ a b : Fin n, a < b → σ a < σ b) : σ = Equiv.refl _ := by
  have hval : ∀ k : ℕ, ∀ (hk : k < n), (σ ⟨k, hk⟩).1 = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hge : k ≤ (σ ⟨k, hk⟩).1 := by
        cases k with
        | zero => exact 𝔁 _
        | succ k' =>
          have hprev := ih k' (Nat.lt_succ_self k') (𝔮 hk)
          have hlt : σ ⟨k', 𝔮 hk⟩ < σ ⟨k' + 1, hk⟩ := hmono _ _ (by simp [Fin.lt_def])
          have hlt' : (σ ⟨k', 𝔮 hk⟩).1 < (σ ⟨k' + 1, hk⟩).1 := hlt
          omega
      by_contra hne
      have hgt : k < (σ ⟨k, hk⟩).1 := lt_of_le_of_ne hge (Ne.symm hne)
      let j := σ.symm ⟨k, hk⟩
      have hjk : (σ j).1 = k := by simp [j]
      by_cases hjlt : j.1 < k
      · have := ih j.1 hjlt j.2
        have heq : σ ⟨j.1, j.2⟩ = σ j := rfl
        rw [heq] at this
        omega
      · have hjgt : k < j.1 := by
          by_contra hle
          have hjeq : j = ⟨k, hk⟩ := Fin.ext (show j.1 = k by omega)
          rw [hjeq] at hjk
          omega
        have hlt : σ ⟨k, hk⟩ < σ j := hmono _ _ (Fin.lt_def.mpr hjgt)
        have hlt' : (σ ⟨k, hk⟩).1 < (σ j).1 := hlt
        omega
  refine Equiv.ext fun a => Fin.ext (hval a.1 a.2)

private lemma simplexCell_disjoint {n : ℕ} {π₁ π₂ : Matching n} (hne : π₁ ≠ π₂) :
    Disjoint (simplexCell π₁) (simplexCell π₂) := by
  refine 𝓽.mpr fun u hu1 hu2 => hne ?_
  have hmono : ∀ a b : Fin n, a < b → (π₁.symm.trans π₂) a < (π₁.symm.trans π₂) b := by
    intro a b hab
    have h1 : π₁ (π₁.symm a) < π₁ (π₁.symm b) := by simpa using hab
    have hu : u (π₁.symm a) < u (π₁.symm b) := hu1.2 _ _ h1
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hab' : b = a := π₁.symm.injective (π₂.injective heq)
      exact ne_of_lt hab hab'.symm
    · have hu' : u (π₁.symm b) < u (π₁.symm a) := hu2.2 _ _ hlt
      exact lt_asymm hu hu'
  have heq := strictMono_perm_eq_refl (π₁.symm.trans π₂) hmono
  refine Equiv.ext fun j => ?_
  have h := Equiv.congr_fun heq (π₁ j)
  simpa using h.symm

private lemma cubeMeas_eq_diag_zero {n : ℕ} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    cubeMeas n {u : Fin n → ℝ | u j₁ = u j₂} = 0 := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  cases n with
  | zero => exact Fin.elim0 j₁
  | succ m =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) j₁
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    have hpre : {u : Fin (m + 1) → ℝ | u j₁ = u (j₁.succAbove k)} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j₁) ⁻¹'
          {z : ℝ × (Fin m → ℝ) | z.1 = z.2 k} := by
      ext u; rfl
    have hms : MeasurableSet {z : ℝ × (Fin m → ℝ) | z.1 = z.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    unfold cubeMeas
    rw [hpre, hmp.measure_preimage hms.nullMeasurableSet]
    rw [Measure.prod_apply_symm hms]
    have hinner2 : ∀ v : Fin m → ℝ, unitMeas {v k} = 0 := by
      intro v
      simp only [unitMeas, Measure.restrict_apply (measurableSet_singleton (v k))]
      exact measure_mono_null Set.inter_subset_left 𝖅
    simp [hinner2]

private lemma cubeMeas_iUnion_simplexCell (n : ℕ) :
    cubeMeas n (⋃ π : Matching n, simplexCell π) = 1 := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  let box : Set (Fin n → ℝ) := 𝒻.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hbox : cubeMeas n box = 1 := by
    unfold cubeMeas box
    rw [Measure.pi_pi]
    have h1 : unitMeas (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp [unitMeas, Measure.restrict_apply measurableSet_Ioo, 𝔋]
    simp [h1]
  let bad : Set (Fin n → ℝ) := ⋃ j₁ : Fin n, ⋃ j₂ : Fin n, ⋃ (_ : j₁ ≠ j₂), {u | u j₁ = u j₂}
  have hbad : cubeMeas n bad = 0 :=
    measure_iUnion_null fun j₁ => measure_iUnion_null fun j₂ => measure_iUnion_null fun hne =>
      cubeMeas_eq_diag_zero hne
  have hsub : box \ bad ⊆ ⋃ π : Matching n, simplexCell π := by
    intro u ⟨hubox, hunotbad⟩
    have hdist : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → u j₁ ≠ u j₂ := by
      intro j₁ j₂ hne heq
      apply hunotbad
      exact 𝓔.mpr ⟨j₁, 𝓔.mpr ⟨j₂, 𝓔.mpr ⟨hne, heq⟩⟩⟩
    let rankFn : Fin n → Fin n := fun j =>
      ⟨(𝒡.filter fun j' : Fin n => u j' < u j).card, by
        have hlt : (𝒡.filter fun j' : Fin n => u j' < u j) ⊂ 𝒡 := by
          refine 𝔰.mpr ⟨𝓘 _, fun h => ?_⟩
          have hj : j ∈ 𝒡.filter fun j' : Fin n => u j' < u j := by
            rw [h]; exact 𝒣 j
          exact lt_irrefl _ (𝒢.mp hj).2
        simpa using 𝕆 hlt⟩
    have hstrict : ∀ j₁ j₂ : Fin n, u j₁ < u j₂ → rankFn j₁ < rankFn j₂ := by
      intro j₁ j₂ hlt
      change (𝒡.filter fun j' : Fin n => u j' < u j₁).card <
        (𝒡.filter fun j' : Fin n => u j' < u j₂).card
      refine 𝕆 (𝔰.mpr ⟨?_, ?_⟩)
      · intro j' hj'
        exact 𝒢.mpr ⟨𝒣 _, lt_trans (𝒢.mp hj').2 hlt⟩
      · intro heq
        have hj1 : j₁ ∈ 𝒡.filter fun j' : Fin n => u j' < u j₁ :=
          heq ▸ 𝒢.mpr ⟨𝒣 _, hlt⟩
        exact lt_irrefl _ (𝒢.mp hj1).2
    have hinj : 𝓠 rankFn := by
      intro j₁ j₂ h
      by_contra hne
      rcases lt_or_gt_of_ne (hdist j₁ j₂ hne) with hlt | hgt
      · exact ne_of_lt (hstrict j₁ j₂ hlt) h
      · exact ne_of_gt (hstrict j₂ j₁ hgt) h
    let π : Matching n := Equiv.ofBijective rankFn ⟨hinj, 𝓅.mp hinj⟩
    refine 𝓔.mpr ⟨π, fun j => hubox j (𝓑 j), fun j₁ j₂ hπ => ?_⟩
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hjeq : j₁ = j₂ := by
        by_contra hne; exact hdist j₁ j₂ hne heq.symm
      subst hjeq; exact lt_irrefl _ hπ
    · exact lt_asymm hπ (hstrict j₂ j₁ hlt)
  have hle1 : cubeMeas n (⋃ π : Matching n, simplexCell π) ≤ 1 := by
    rw [← measure_univ (μ := cubeMeas n)]; exact measure_mono (Set.subset_univ _)
  have hge1 : 1 ≤ cubeMeas n (⋃ π : Matching n, simplexCell π) := by
    calc (1 : ℝ≥0∞) = cubeMeas n box := hbox.symm
      _ ≤ cubeMeas n (box \ bad) + cubeMeas n bad := by
          have : box ⊆ (box \ bad) ∪ bad := fun x hx => by by_cases h : x ∈ bad <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
          exact (measure_mono this).trans (measure_union_le _ _)
      _ = cubeMeas n (box \ bad) := by rw [hbad, add_zero]
      _ ≤ cubeMeas n (⋃ π : Matching n, simplexCell π) := measure_mono hsub
  exact le_antisymm hle1 hge1

private lemma piCongrLeft_const_apply {ι ι' α : Type*} [MeasurableSpace α]
    (f : ι' ≃ ι) (u : ι' → α) (i : ι) :
    MeasurableEquiv.piCongrLeft (fun _ : ι => α) f u i = u (f.symm i) := by
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private lemma cubeMeas_simplexCell_eq {n : ℕ} (π : Matching n) :
    cubeMeas n (simplexCell π) = cubeMeas n (simplexCell (Equiv.refl (Fin n))) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => unitMeas) π
  have hpre : simplexCell π =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π) ⁻¹' simplexCell (Equiv.refl (Fin n)) := by
    ext u
    simp only [𝔲, simplexCell, 𝓮, piCongrLeft_const_apply, Equiv.refl_apply]
    constructor
    · rintro ⟨hbox, hord⟩
      exact ⟨fun j => hbox (π.symm j), fun j₁ j₂ hlt => hord (π.symm j₁) (π.symm j₂) (by simpa using hlt)⟩
    · rintro ⟨hbox, hord⟩
      refine ⟨fun j => by simpa using hbox (π j), fun j₁ j₂ hlt => ?_⟩
      simpa using hord (π j₁) (π j₂) hlt
  rw [hpre]
  exact hmp.measure_preimage (simplexCell_measurable (Equiv.refl (Fin n))).nullMeasurableSet

private lemma cubeMeas_simplexCell {n : ℕ} (π : Matching n) :
    cubeMeas n (simplexCell π) = (𝒪 n : ℝ≥0∞)⁻¹ := by
  have hun := cubeMeas_iUnion_simplexCell n
  have hsum : cubeMeas n (⋃ π' : Matching n, simplexCell π') =
      ∑ π' : Matching n, cubeMeas n (simplexCell π') := by
    rw [measure_iUnion (fun _ _ hne => simplexCell_disjoint hne) simplexCell_measurable,
      tsum_fintype]
  rw [hsum] at hun
  have hconst : ∑ π' : Matching n, cubeMeas n (simplexCell π') =
      (𝒪 n : ℝ≥0∞) * cubeMeas n (simplexCell π) := by
    have h1 : ∀ π' : Matching n, cubeMeas n (simplexCell π') = cubeMeas n (simplexCell π) := fun π' =>
      (cubeMeas_simplexCell_eq π').trans (cubeMeas_simplexCell_eq π).symm
    simp_rw [h1]
    rw [𝒭, 𝒳, 𝔐, 𝒯, nsmul_eq_mul]
  rw [hconst] at hun
  have hfac_ne : (𝒪 n : ℝ≥0∞) ≠ 0 := 𝓚.mpr (𝔄 n)
  have hfac_top : (𝒪 n : ℝ≥0∞) ≠ ⊤ := 𝓐 _
  calc cubeMeas n (simplexCell π)
      = (𝒪 n : ℝ≥0∞)⁻¹ * ((𝒪 n : ℝ≥0∞) * cubeMeas n (simplexCell π)) := by
        rw [← mul_assoc, 𝕺 hfac_ne hfac_top, one_mul]
    _ = (𝒪 n : ℝ≥0∞)⁻¹ := by rw [hun, mul_one]

private lemma lintegral_simplexCell_coord_refl {n : ℕ} (r : Fin n) :
    ∫⁻ u in simplexCell (Equiv.refl (Fin n)), 𝒜 (u r) ∂(cubeMeas n) =
      ((r.val + 1 : ℕ) : ℝ≥0∞) * (𝒪 (n + 1) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have hval : ∀ u ∈ simplexCell (Equiv.refl (Fin n)), 𝒜 (u r) = ∫⁻ t : ℝ, ({t : ℝ | t < u r}).indicator (fun _ => 1) t ∂unitMeas := by
    intro u hu
    change 𝒜 (u r) = ∫⁻ t : ℝ, (Set.Iio (u r)).indicator (fun _ => 1) t ∂unitMeas
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_one]
    exact (unitMeas_lt (hu.1 r).1.le (hu.1 r).2.le).symm
  rw [setLIntegral_congr_fun (simplexCell_measurable _) hval]
  let S : Set (ℝ × (Fin n → ℝ)) := {z | z.2 ∈ simplexCell (Equiv.refl (Fin n)) ∧ z.1 < z.2 r}
  have hS_meas : MeasurableSet S :=
    ((simplexCell_measurable _).preimage measurable_snd).inter
      (measurableSet_lt measurable_fst ((measurable_pi_apply r).comp measurable_snd))
  have htonelli : ∫⁻ u in simplexCell (Equiv.refl (Fin n)),
        (∫⁻ t : ℝ, ({t : ℝ | t < u r}).indicator (fun _ => 1) t ∂unitMeas) ∂(cubeMeas n) =
      (unitMeas.prod (cubeMeas n)) S := by
    rw [← lintegral_indicator (simplexCell_measurable _)]
    have heq : ∀ u : Fin n → ℝ,
        (simplexCell (Equiv.refl (Fin n))).indicator
          (fun u => ∫⁻ t : ℝ, ({t : ℝ | t < u r}).indicator (fun _ => 1) t ∂unitMeas) u =
        ∫⁻ t : ℝ, S.indicator (fun _ => 1) (t, u) ∂unitMeas := by
      intro u
      by_cases hu : u ∈ simplexCell (Equiv.refl (Fin n))
      · rw [𝒤 hu]
        refine lintegral_congr fun t => ?_
        by_cases hlt : t < u r <;> simp [S, hu, hlt]
      · rw [𝒥 hu]
        symm
        refine lintegral_eq_zero_iff (measurable_const.indicator (hS_meas.preimage (measurable_id.prodMk measurable_const))) |>.mpr ?_
        filter_upwards with t
        simp [S, hu]
    simp_rw [heq]
    rw [← lintegral_prod_symm (S.indicator (fun _ => 1)) (measurable_const.indicator hS_meas).aemeasurable,
      lintegral_indicator hS_meas, setLIntegral_one]
  rw [htonelli]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitMeas) (0 : Fin (n + 1))
  let T : Set (Fin (n + 1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' S
  have hST : (unitMeas.prod (cubeMeas n)) S = cubeMeas (n + 1) T :=
    (hmp.measure_preimage hS_meas.nullMeasurableSet).symm
  rw [hST]
  let insertFn : Fin (r.val + 1) → Fin (n + 1) → Fin (n + 1) := fun k =>
    Fin.cases ⟨k.val, by omega⟩ (fun j =>
      if j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)
  let insertPerm : Fin (r.val + 1) → Matching (n + 1) := fun k =>
    have hf_inj : 𝓠 (insertFn k) := by
      intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases (fun _ => rfl) (fun j h => ?_) b
        dsimp only [insertFn, Fin.cases_zero, Fin.cases_succ] at h
        split_ifs at h with hlt
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
      · intro i
        refine Fin.cases (fun h => ?_) (fun j h => ?_) b
        · dsimp only [insertFn, Fin.cases_zero, Fin.cases_succ] at h
          split_ifs at h with hlt
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; omega
        · dsimp only [insertFn, Fin.cases_succ] at h
          split_ifs at h with h1 h2 h2
          · exact congrArg Fin.succ (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; omega
          · exact congrArg Fin.succ (Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val h)))
    Equiv.ofBijective (insertFn k) ⟨hf_inj, 𝓅.mp hf_inj⟩
  have hinsert_apply : ∀ (k : Fin (r.val + 1)) (a : Fin (n + 1)), insertPerm k a = insertFn k a :=
    fun _ _ => rfl
  have hinsert0 : ∀ k : Fin (r.val + 1), (insertPerm k 0).val = k.val := fun k => by
    rw [hinsert_apply]; rfl
  have hinsertS : ∀ (k : Fin (r.val + 1)) (j : Fin n),
      (insertPerm k j.succ).val = if j.val < k.val then j.val else j.val + 1 := fun k j => by
    rw [hinsert_apply]
    dsimp only [insertFn, Fin.cases_succ]
    split_ifs <;> rfl
  have hinsert_inj : 𝓠 insertPerm := by
    intro k₁ k₂ h
    have h0 := congrArg Fin.val (Equiv.congr_fun h 0)
    rw [hinsert0 k₁, hinsert0 k₂] at h0
    exact Fin.ext h0
  have hsub1 : (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) ⊆ T := by
    intro v hv
    rcases 𝓔.mp hv with ⟨k, hvk⟩
    refine ⟨⟨fun j => hvk.1 j.succ, fun j₁ j₂ hlt => ?_⟩, ?_⟩
    · apply hvk.2 j₁.succ j₂.succ
      change (insertPerm k j₁.succ).val < (insertPerm k j₂.succ).val
      rw [hinsertS k j₁, hinsertS k j₂]
      have hlt' : j₁.val < j₂.val := hlt
      split_ifs <;> omega
    · apply hvk.2 0 r.succ
      change (insertPerm k 0).val < (insertPerm k r.succ).val
      rw [hinsert0 k, hinsertS k r]
      have hkr : k.val ≤ r.val := by omega
      split_ifs <;> omega
  let bad : Set (Fin (n + 1) → ℝ) :=
    ⋃ j : Fin n, {v : Fin (n + 1) → ℝ | v 0 = v j.succ}
  have hbad_zero : cubeMeas (n + 1) bad = 0 :=
    measure_iUnion_null fun j => cubeMeas_eq_diag_zero (Fin.succ_ne_zero j).symm
  have hsub2 : (T ∩ {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}) \ bad ⊆
      ⋃ k : Fin (r.val + 1), simplexCell (insertPerm k) := by
    intro v ⟨⟨⟨hvS, hv0r⟩, hv0box⟩, hnotbad⟩
    let kNat := (𝒡.filter fun j : Fin n => v j.succ < v 0).card
    have hk_le : kNat ≤ r.val := by
      have hsub_r : (𝒡.filter fun j : Fin n => v j.succ < v 0).image Fin.val ⊆ 𝒼 r.val := by
        intro x hx
        rcases 𝓃.mp hx with ⟨j, hj, rfl⟩
        have hvj : v j.succ < v 0 := (𝒢.mp hj).2
        have hlt_r : v j.succ < v r.succ := lt_trans hvj hv0r
        refine 𝒽.mpr ?_
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : j = r := Fin.ext heq.symm
          subst this; exact lt_irrefl _ hlt_r
        · exact lt_asymm hlt_r (hvS.2 r j hgt)
      calc kNat = ((𝒡.filter fun j : Fin n => v j.succ < v 0).image Fin.val).card :=
            (𝒾 _ Fin.val_injective).symm
        _ ≤ (𝒼 r.val).card := 𝓀 hsub_r
        _ = r.val := 𝓋 r.val
    let k : Fin (r.val + 1) := ⟨kNat, by omega⟩
    have hlt_iff : ∀ j : Fin n, v j.succ < v 0 ↔ j.val < k.val := by
      intro j
      constructor
      · intro hvj
        have hsub_j : (𝒼 (j.val + 1)) ⊆
            (𝒡.filter fun j' : Fin n => v j'.succ < v 0).image Fin.val := by
          intro x hx
          have hxj : x ≤ j.val := 𝕜.mp (𝒽.mp hx)
          let j' : Fin n := ⟨x, lt_of_le_of_lt hxj j.2⟩
          refine 𝓃.mpr ⟨j', 𝒢.mpr ⟨𝒣 _, ?_⟩, rfl⟩
          rcases eq_or_lt_of_le hxj with rfl | hlt
          · exact hvj
          · exact lt_trans (hvS.2 j' j hlt) hvj
        have hcard := 𝓀 hsub_j
        rw [𝓋, 𝒾 _ Fin.val_injective] at hcard
        exact hcard
      · intro hjk
        by_contra hge
        push Not at hge
        have hne : v 0 ≠ v j.succ := fun h => hnotbad (𝓔.mpr ⟨j, h⟩)
        have hlt0 : v 0 < v j.succ := lt_of_le_of_ne hge hne
        have hsub_j : (𝒡.filter fun j' : Fin n => v j'.succ < v 0).image Fin.val ⊆
            𝒼 j.val := by
          intro x hx
          rcases 𝓃.mp hx with ⟨j', hj', rfl⟩
          have hvj' : v j'.succ < v 0 := (𝒢.mp hj').2
          have hlt' : v j'.succ < v j.succ := lt_trans hvj' hlt0
          refine 𝒽.mpr ?_
          by_contra hge'
          push Not at hge'
          rcases eq_or_lt_of_le hge' with heq | hgt
          · have : j' = j := Fin.ext heq.symm; subst this; exact lt_irrefl _ hlt'
          · exact lt_asymm hlt' (hvS.2 j j' hgt)
        have hcard := 𝓀 hsub_j
        rw [𝓋, 𝒾 _ Fin.val_injective] at hcard
        change k.val ≤ j.val at hcard
        omega
    refine 𝓔.mpr ⟨k, ?_, ?_⟩
    · intro a
      refine Fin.cases hv0box (fun j => hvS.1 j) a
    · intro a b
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j h => ?_) b
        change (insertPerm k 0).val < (insertPerm k j.succ).val at h
        rw [hinsert0 k, hinsertS k j] at h
        have hge : ¬ j.val < k.val := by split_ifs at h with hj <;> omega
        have hvge : ¬ v j.succ < v 0 := fun hlt => hge ((hlt_iff j).mp hlt)
        have hne : v 0 ≠ v j.succ := fun heq => hnotbad (𝓔.mpr ⟨j, heq⟩)
        exact lt_of_le_of_ne (not_lt.mp hvge) hne
      · intro i
        refine Fin.cases (fun h => ?_) (fun j h => ?_) b
        · change (insertPerm k i.succ).val < (insertPerm k 0).val at h
          rw [hinsert0 k, hinsertS k i] at h
          have hlt : i.val < k.val := by split_ifs at h with hi <;> omega
          exact (hlt_iff i).mpr hlt
        · change (insertPerm k i.succ).val < (insertPerm k j.succ).val at h
          rw [hinsertS k i, hinsertS k j] at h
          have hij : i < j := by split_ifs at h <;> exact Fin.lt_def.mpr (by omega)
          exact hvS.2 i j hij
  have hv0_full : cubeMeas (n + 1) ({v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}ᶜ) = 0 := by
    have hpre : {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1} =
        𝒻.pi (𝒦 (fun _ : Fin (n + 1) => (𝒻 : Set ℝ)) 0 (Set.Ioo (0 : ℝ) 1)) := by
      ext v; simp only [𝓮, 𝕛]
      constructor
      · intro h a
        by_cases ha : a = 0
        · subst ha; simpa using h
        · simp [𝒠 ha]
      · intro h; simpa using h 0
    have hmeas : MeasurableSet {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.preimage (measurable_pi_apply 0)
    have : IsProbabilityMeasure (cubeMeas (n + 1)) := cubeMeas_isProb (n + 1)
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hpre]
    unfold cubeMeas
    rw [Measure.pi_pi]
    have h1 : ∀ a : Fin (n + 1),
        unitMeas (𝒦 (fun _ : Fin (n + 1) => (𝒻 : Set ℝ)) 0 (Set.Ioo (0 : ℝ) 1) a) = 1 := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp [unitMeas, Measure.restrict_apply measurableSet_Ioo, 𝔋]
      · simp [𝒠 ha]
    simp [h1]
  have hTeq : cubeMeas (n + 1) T = cubeMeas (n + 1) (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    have hcov : T ⊆ (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) ∪ bad ∪
        {v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}ᶜ := by
      intro v hv
      by_cases hbox : v 0 ∈ Set.Ioo (0 : ℝ) 1
      · by_cases hb : v ∈ bad
        · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl (hsub2 ⟨⟨hv, hbox⟩, hb⟩))
      · exact Or.inr hbox
    calc cubeMeas (n + 1) T
        ≤ cubeMeas (n + 1) ((⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) ∪ bad) +
            cubeMeas (n + 1) ({v : Fin (n + 1) → ℝ | v 0 ∈ Set.Ioo (0 : ℝ) 1}ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ cubeMeas (n + 1) (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) +
            cubeMeas (n + 1) bad + 0 := by
          rw [hv0_full]; gcongr; exact measure_union_le _ _
      _ = cubeMeas (n + 1) (⋃ k : Fin (r.val + 1), simplexCell (insertPerm k)) := by
          rw [hbad_zero, add_zero, add_zero]
  rw [hTeq, measure_iUnion (fun _ _ hne => simplexCell_disjoint (fun h => hne (hinsert_inj h)))
    (fun k => simplexCell_measurable (insertPerm k)), tsum_fintype]
  simp_rw [cubeMeas_simplexCell]
  rw [𝒭, 𝒳, 𝒯, nsmul_eq_mul]

private lemma lintegral_simplexCell_coord {n : ℕ} (π : Matching n) (j : Fin n) :
    ∫⁻ u in simplexCell π, 𝒜 (u j) ∂(cubeMeas n) =
      (((π j).val + 1 : ℕ) : ℝ≥0∞) * (𝒪 (n + 1) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => unitMeas) π
  have hpre : simplexCell π =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π) ⁻¹' simplexCell (Equiv.refl (Fin n)) := by
    ext u
    simp only [𝔲, simplexCell, 𝓮, piCongrLeft_const_apply, Equiv.refl_apply]
    constructor
    · rintro ⟨hbox, hord⟩
      exact ⟨fun i => hbox (π.symm i), fun j₁ j₂ hlt => hord (π.symm j₁) (π.symm j₂) (by simpa using hlt)⟩
    · rintro ⟨hbox, hord⟩
      exact ⟨fun i => by simpa using hbox (π i), fun j₁ j₂ hlt => by simpa using hord (π j₁) (π j₂) hlt⟩
  have heval : ∀ u : Fin n → ℝ, u j = (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u) (π j) := fun u => by
    rw [piCongrLeft_const_apply, Equiv.symm_apply_apply]
  rw [← lintegral_indicator (simplexCell_measurable π)]
  have hind : ∀ u : Fin n → ℝ,
      (simplexCell π).indicator (fun u => 𝒜 (u j)) u =
      ((simplexCell (Equiv.refl (Fin n))).indicator (fun v => 𝒜 (v (π j))))
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u) := by
    intro u
    by_cases hu : u ∈ simplexCell π
    · have hu' : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u ∈ simplexCell (Equiv.refl (Fin n)) := by
        rwa [hpre] at hu
      rw [𝒤 hu, 𝒤 hu', heval u]
    · have hu' : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π u ∉ simplexCell (Equiv.refl (Fin n)) := by
        rwa [hpre] at hu
      rw [𝒥 hu, 𝒥 hu']
  simp_rw [hind]
  unfold cubeMeas
  rw [hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π).measurableEmbedding]
  rw [lintegral_indicator (simplexCell_measurable _)]
  exact lintegral_simplexCell_coord_refl (π j)

-- Profile probability space Ω n = (Fin n × Fin n) → (ℝ × ℝ)

private abbrev ProfSpace (n : ℕ) := (Fin n × Fin n) → (ℝ × ℝ)

private noncomputable def profMeas (n : ℕ) : Measure (ProfSpace n) :=
  Measure.pi (fun _ : Fin n × Fin n => unitMeas.prod unitMeas)

private lemma profMeas_isProb (n : ℕ) : IsProbabilityMeasure (profMeas n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  unfold profMeas
  infer_instance

private noncomputable def matMeas (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => cubeMeas n)

private lemma matMeas_isProb (n : ℕ) : IsProbabilityMeasure (matMeas n) := by
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  unfold matMeas
  infer_instance

private def profToMats (n : ℕ) : ProfSpace n ≃ᵐ (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n × Fin n)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin n))).trans
        (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)))

private lemma profToMats_apply (n : ℕ) (ω : ProfSpace n) :
    profToMats n ω = (fun i j => (ω (i, j)).1, fun j i => (ω (i, j)).2) := rfl

private lemma measurePreserving_curry_cube (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)
      (Measure.pi (fun _ : Fin n × Fin n => unitMeas)) (matMeas n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable, ?_⟩
  have hsymm : Measure.map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm (matMeas n) =
      Measure.pi (fun _ : Fin n × Fin n => unitMeas) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm ⁻¹' 𝒻.pi s =
        𝒻.pi (fun i : Fin n => 𝒻.pi (fun j : Fin n => s (i, j))) := by
      ext f; simp [MeasurableEquiv.curry]
    rw [hpre]
    unfold matMeas cubeMeas
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (𝕬 (fun p : Fin n × Fin n => unitMeas (s p))).symm
  rw [← hsymm, Measure.map_map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable
    (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable]
  simp

private lemma profToMats_measurePreserving (n : ℕ) :
    MeasurePreserving (profToMats n) (profMeas n) ((matMeas n).prod (matMeas n)) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n × Fin n)
    (fun _ => unitMeas) (fun _ => unitMeas)
  have h2 := measurePreserving_curry_cube n
  have h3 := h2.comp (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => unitMeas) (Equiv.prodComm (Fin n) (Fin n)))
  exact (h2.prod h3).comp h1

private def profCell {n : ℕ} (p : Profile n) : Set (ProfSpace n) :=
  {ω | (∀ i : Fin n, (fun j => (ω (i, j)).1) ∈ simplexCell (p.1 i)) ∧
       (∀ j : Fin n, (fun i => (ω (i, j)).2) ∈ simplexCell (p.2 j))}

private lemma profCell_preimage {n : ℕ} (p : Profile n) :
    profCell p = (profToMats n) ⁻¹'
      ((𝒻.pi fun i => simplexCell (p.1 i)) ×ˢ (𝒻.pi fun j => simplexCell (p.2 j))) := by
  ext ω
  simp [profCell, profToMats_apply]

private lemma profCell_measurable {n : ℕ} (p : Profile n) : MeasurableSet (profCell p) := by
  rw [profCell_preimage]
  exact ((MeasurableSet.univ_pi fun i => simplexCell_measurable (p.1 i)).prod
    (MeasurableSet.univ_pi fun j => simplexCell_measurable (p.2 j))).preimage (profToMats n).measurable

private lemma profCell_disjoint {n : ℕ} {p₁ p₂ : Profile n} (hne : p₁ ≠ p₂) :
    Disjoint (profCell p₁) (profCell p₂) := by
  refine 𝓽.mpr fun ω h1 h2 => hne ?_
  ext1
  · funext i
    by_contra hne'
    exact 𝓽.mp (simplexCell_disjoint hne') (h1.1 i) (h2.1 i)
  · funext j
    by_contra hne'
    exact 𝓽.mp (simplexCell_disjoint hne') (h1.2 j) (h2.2 j)

private lemma profMeas_profCell {n : ℕ} (p : Profile n) :
    profMeas n (profCell p) = (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  rw [profCell_preimage]
  have hms : MeasurableSet ((𝒻.pi fun i => simplexCell (p.1 i)) ×ˢ
      (𝒻.pi fun j => simplexCell (p.2 j))) :=
    (MeasurableSet.univ_pi fun i => simplexCell_measurable (p.1 i)).prod
      (MeasurableSet.univ_pi fun j => simplexCell_measurable (p.2 j))
  rw [(profToMats_measurePreserving n).measure_preimage hms.nullMeasurableSet, Measure.prod_prod]
  unfold matMeas
  rw [Measure.pi_pi, Measure.pi_pi]
  simp_rw [cubeMeas_simplexCell]
  simp only [𝖁, 𝒳, 𝒯]
  have hcard : 𝒩 (Profile n) = 𝒪 n ^ n * 𝒪 n ^ n := by
    simp [Profile, 𝓉, 𝕭, 𝔐, 𝒯]
  rw [hcard, 𝓩, Nat.cast_pow, 𝔈 (Or.inl (pow_ne_zero _ (𝓚.mpr (𝔄 n))))
    (Or.inl (𝕰 (𝓐 _))), 𝕹]

private lemma profMeas_iUnion_profCell (n : ℕ) :
    profMeas n (⋃ p : Profile n, profCell p) = 1 := by
  rw [measure_iUnion (fun _ _ hne => profCell_disjoint hne) profCell_measurable, tsum_fintype]
  simp_rw [profMeas_profCell]
  rw [𝒭, 𝒳, nsmul_eq_mul, 𝔖 (𝓚.mpr (𝓏 (α := Profile n)).ne')
      (𝓐 _)]

private noncomputable def matchedX {n : ℕ} (ω : ProfSpace n) : ℝ :=
  ∑ p : Profile n, (profCell p).indicator (fun ω => ∑ i : Fin n, (ω (i, partner p i)).1) ω

private noncomputable def matchedY {n : ℕ} (ω : ProfSpace n) : ℝ :=
  ∑ p : Profile n, (profCell p).indicator (fun ω => ∑ j : Fin n, (ω ((partner p).symm j, j)).2) ω

private lemma matchedX_on_profCell {n : ℕ} {p : Profile n} {ω : ProfSpace n} (hω : ω ∈ profCell p) :
    matchedX ω = ∑ i : Fin n, (ω (i, partner p i)).1 := by
  unfold matchedX
  rw [𝔢 p]
  · exact 𝒤 hω _
  · intro q _ hqp
    exact 𝒥 (𝓽.mp (profCell_disjoint hqp.symm) hω) _
  · intro h; exact absurd (𝒣 p) h

private lemma matchedY_on_profCell {n : ℕ} {p : Profile n} {ω : ProfSpace n} (hω : ω ∈ profCell p) :
    matchedY ω = ∑ j : Fin n, (ω ((partner p).symm j, j)).2 := by
  unfold matchedY
  rw [𝔢 p]
  · exact 𝒤 hω _
  · intro q _ hqp
    exact 𝒥 (𝓽.mp (profCell_disjoint hqp.symm) hω) _
  · intro h; exact absurd (𝒣 p) h

private lemma matchedX_measurable (n : ℕ) : Measurable (matchedX (n := n)) := by
  unfold matchedX
  refine 𝒿 𝒡 fun p _ => ?_
  refine Measurable.indicator ?_ (profCell_measurable p)
  exact 𝒿 𝒡 fun i _ => measurable_fst.comp (measurable_pi_apply (i, partner p i))

private lemma matchedY_measurable (n : ℕ) : Measurable (matchedY (n := n)) := by
  unfold matchedY
  refine 𝒿 𝒡 fun p _ => ?_
  refine Measurable.indicator ?_ (profCell_measurable p)
  exact 𝒿 𝒡 fun j _ => measurable_snd.comp (measurable_pi_apply ((partner p).symm j, j))

private lemma lintegral_matMeas_row_coord {n : ℕ} (W : Fin n → Matching n) (i₀ j₀ : Fin n) :
    ∫⁻ U in 𝒻.pi (fun i => simplexCell (W i)), 𝒜 (U i₀ j₀) ∂(matMeas n) =
      (((W i₀ j₀).val + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        matMeas n (𝒻.pi fun i => simplexCell (W i)) := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have : IsProbabilityMeasure (cubeMeas (m + 1)) := cubeMeas_isProb (m + 1)
    have : IsProbabilityMeasure (matMeas (m + 1)) := matMeas_isProb (m + 1)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => cubeMeas (m + 1)) i₀
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin (m + 1) → ℝ) i₀
    let S1 : Set (Fin (m + 1) → ℝ) := simplexCell (W i₀)
    let S2 : Set (Fin m → Fin (m + 1) → ℝ) := 𝒻.pi fun k => simplexCell (W (i₀.succAbove k))
    have hpre : 𝒻.pi (fun i => simplexCell (W i)) = e ⁻¹' (S1 ×ˢ S2) := by
      ext U
      simp only [𝕛, 𝔲, 𝕣, S1, S2, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro hU; exact ⟨hU i₀, fun k => hU (i₀.succAbove k)⟩
      · rintro ⟨h0, hrest⟩ i
        by_cases hi : i = i₀
        · subst hi; exact h0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hrest k
    have hS1m : MeasurableSet S1 := simplexCell_measurable (W i₀)
    have hS2m : MeasurableSet S2 := MeasurableSet.univ_pi fun k => simplexCell_measurable (W (i₀.succAbove k))
    have hfullm : MeasurableSet (𝒻.pi fun i => simplexCell (W i)) :=
      MeasurableSet.univ_pi fun i => simplexCell_measurable (W i)
    rw [← lintegral_indicator hfullm]
    have hind : ∀ U : Fin (m + 1) → Fin (m + 1) → ℝ,
        (𝒻.pi fun i => simplexCell (W i)).indicator (fun U => 𝒜 (U i₀ j₀)) U =
        ((S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 j₀))) (e U) := by
      intro U
      by_cases hU : U ∈ 𝒻.pi (fun i => simplexCell (W i))
      · have hU' : e U ∈ S1 ×ˢ S2 := by rwa [hpre] at hU
        rw [𝒤 hU, 𝒤 hU']; rfl
      · have hU' : e U ∉ S1 ×ˢ S2 := by rwa [hpre] at hU
        rw [𝒥 hU, 𝒥 hU']
    simp_rw [hind]
    unfold matMeas
    rw [hmp.lintegral_comp_emb e.measurableEmbedding]
    rw [lintegral_indicator (hS1m.prod hS2m)]
    have hprod_int : ∫⁻ z in S1 ×ˢ S2, 𝒜 (z.1 j₀)
          ∂((cubeMeas (m + 1)).prod (Measure.pi fun _ : Fin m => cubeMeas (m + 1))) =
        (∫⁻ u in S1, 𝒜 (u j₀) ∂(cubeMeas (m + 1))) *
          (Measure.pi fun _ : Fin m => cubeMeas (m + 1)) S2 := by
      rw [← lintegral_indicator (hS1m.prod hS2m), lintegral_prod]
      · have hrow : ∀ u : Fin (m + 1) → ℝ,
            ∫⁻ rest : Fin m → Fin (m + 1) → ℝ,
              (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 j₀)) (u, rest)
              ∂(Measure.pi fun _ : Fin m => cubeMeas (m + 1)) =
            S1.indicator (fun u => 𝒜 (u j₀)) u *
              (Measure.pi fun _ : Fin m => cubeMeas (m + 1)) S2 := by
          intro u
          by_cases hu : u ∈ S1
          · rw [𝒤 hu]
            have hslice : ∀ rest, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 j₀)) (u, rest) =
                S2.indicator (fun _ => 𝒜 (u j₀)) rest := fun rest => by
              by_cases hr : rest ∈ S2 <;> simp [hu, hr]
            simp_rw [hslice]
            rw [lintegral_indicator hS2m, setLIntegral_const]
          · rw [𝒥 hu, zero_mul]
            have h0 : ∀ rest, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 j₀)) (u, rest) = 0 := fun rest => by
              simp [hu]
            simp [h0]
        simp_rw [hrow]
        rw [lintegral_mul_const _ (by measurability), lintegral_indicator hS1m]
      · exact ((𝒱.comp ((measurable_pi_apply j₀).comp measurable_fst)).indicator
          (hS1m.prod hS2m)).aemeasurable
    rw [hprod_int, lintegral_simplexCell_coord (W i₀) j₀]
    have hmeas_eq : (Measure.pi fun _ : Fin (m + 1) => cubeMeas (m + 1)) (𝒻.pi fun i => simplexCell (W i)) =
        cubeMeas (m + 1) S1 * (Measure.pi fun _ : Fin m => cubeMeas (m + 1)) S2 := by
      rw [hpre, hmp.measure_preimage (hS1m.prod hS2m).nullMeasurableSet, Measure.prod_prod]
    rw [hmeas_eq, cubeMeas_simplexCell (W i₀)]
    have hfac : (𝒪 (m + 1 + 1) : ℝ≥0∞)⁻¹ =
        ((m + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ * (𝒪 (m + 1) : ℝ≥0∞)⁻¹ := by
      rw [𝔑, 𝓩, 𝔈
        (Or.inl (𝓚.mpr (𝕚 (m + 1))))
        (Or.inl (𝓐 _))]
    rw [hfac]
    ring

private lemma lintegral_matchedX {n : ℕ} :
    ∫⁻ ω : ProfSpace n, 𝒜 (matchedX ω) ∂(profMeas n) = 𝒜 (avg (totalProposals (n := n)) / ((n + 1 : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  have hun := profMeas_iUnion_profCell n
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _), measure_univ, hun, tsub_self]
  have hsplit : ∫⁻ ω : ProfSpace n, 𝒜 (matchedX ω) ∂(profMeas n) =
      ∑ p : Profile n, ∫⁻ ω in profCell p, 𝒜 (∑ i : Fin n, (ω (i, partner p i)).1) ∂(profMeas n) := by
    have hae : (fun ω : ProfSpace n => 𝒜 (matchedX ω)) =ᵐ[profMeas n]
        (⋃ p : Profile n, profCell p).indicator (fun ω => 𝒜 (matchedX ω)) := by
      filter_upwards [mem_ae_iff.mpr hcompl] with ω hω
      exact (𝒤 hω (fun ω => 𝒜 (matchedX ω))).symm
    rw [lintegral_congr_ae hae, lintegral_indicator (MeasurableSet.iUnion profCell_measurable),
      lintegral_iUnion profCell_measurable (fun _ _ hne => profCell_disjoint hne), tsum_fintype]
    refine 𝒬 rfl fun p _ => setLIntegral_congr_fun (profCell_measurable p) fun ω hω => ?_
    rw [matchedX_on_profCell hω]
  rw [hsplit]
  have hcell : ∀ p : Profile n,
      ∫⁻ ω in profCell p, 𝒜 (∑ i : Fin n, (ω (i, partner p i)).1) ∂(profMeas n) = 𝒜 (totalProposals p) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
    intro p
    have hsum_ofReal : ∀ ω ∈ profCell p, 𝒜 (∑ i : Fin n, (ω (i, partner p i)).1) =
          ∑ i : Fin n, 𝒜 ((ω (i, partner p i)).1) := by
      intro ω hω
      exact 𝓜 fun i _ => (hω.1 i).1 (partner p i) |>.1.le
    rw [setLIntegral_congr_fun (profCell_measurable p) hsum_ofReal,
      lintegral_finsetSum 𝒡 fun i _ => by measurability]
    have hcoord : ∀ i : Fin n,
        ∫⁻ ω in profCell p, 𝒜 ((ω (i, partner p i)).1) ∂(profMeas n) =
          (((p.1 i (partner p i)).val + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
      intro i
      let S1 : Set (Fin n → Fin n → ℝ) := 𝒻.pi fun u => simplexCell (p.1 u)
      let S2 : Set (Fin n → Fin n → ℝ) := 𝒻.pi fun v => simplexCell (p.2 v)
      have hS1m : MeasurableSet S1 := MeasurableSet.univ_pi fun u => simplexCell_measurable (p.1 u)
      have hS2m : MeasurableSet S2 := MeasurableSet.univ_pi fun v => simplexCell_measurable (p.2 v)
      rw [← lintegral_indicator (profCell_measurable p)]
      have hind : ∀ ω : ProfSpace n,
          (profCell p).indicator (fun ω => 𝒜 ((ω (i, partner p i)).1)) ω =
          ((S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 i (partner p i)))) (profToMats n ω) := by
        intro ω
        by_cases hω : ω ∈ profCell p
        · have hω' : profToMats n ω ∈ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [𝒤 hω, 𝒤 hω', profToMats_apply]
        · have hω' : profToMats n ω ∉ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [𝒥 hω, 𝒥 hω']
      simp_rw [hind]
      rw [(profToMats_measurePreserving n).lintegral_comp_emb (profToMats n).measurableEmbedding]
      rw [lintegral_prod]
      · have hrow : ∀ U : Fin n → Fin n → ℝ,
            ∫⁻ V : Fin n → Fin n → ℝ, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 i (partner p i))) (U, V) ∂(matMeas n) =
            S1.indicator (fun U => 𝒜 (U i (partner p i))) U * matMeas n S2 := by
          intro U
          by_cases hU : U ∈ S1
          · rw [𝒤 hU]
            have hslice : ∀ V, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 i (partner p i))) (U, V) =
                S2.indicator (fun _ => 𝒜 (U i (partner p i))) V := fun V => by
              by_cases hV : V ∈ S2 <;> simp [hU, hV]
            simp_rw [hslice]
            rw [lintegral_indicator hS2m, setLIntegral_const]
          · rw [𝒥 hU, zero_mul]
            have h0 : ∀ V, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.1 i (partner p i))) (U, V) = 0 := fun V => by
              simp [hU]
            simp [h0]
        simp_rw [hrow]
        rw [lintegral_mul_const _ (by measurability), lintegral_indicator hS1m]
        rw [lintegral_matMeas_row_coord p.1 i (partner p i)]
        have hprod_m : matMeas n S1 * matMeas n S2 = (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
          rw [← Measure.prod_prod, ← (profToMats_measurePreserving n).measure_preimage (hS1m.prod hS2m).nullMeasurableSet,
            ← profCell_preimage p, profMeas_profCell p]
        rw [mul_assoc, hprod_m]
      · exact ((𝒱.comp ((measurable_pi_apply (partner p i)).comp
          ((measurable_pi_apply i).comp measurable_fst))).indicator (hS1m.prod hS2m)).aemeasurable
    simp_rw [hcoord]
    rw [← 𝓗, ← 𝓗]
    congr 2
    unfold totalProposals
    rw [𝓜 fun i _ => 𝒲 _]
    refine 𝒬 rfl fun i _ => by rw [𝓊]
  simp_rw [hcell]
  rw [← 𝓗, ← 𝓗]
  have hnn : ∀ p : Profile n, 0 ≤ totalProposals p := fun p => 𝒸 fun i _ => 𝒲 _
  rw [← 𝓜 (fun p _ => hnn p)]
  unfold avg
  rw [div_div, 𝓾 (by positivity)]
  rw [𝒶 (𝒲 _), 𝓊, 𝓊, 𝔗, 𝔈 (Or.inl (𝓚.mpr (𝓏 (α := Profile n)).ne'))
      (Or.inl (𝓐 _))]
  ring

private lemma lintegral_matchedY {n : ℕ} :
    ∫⁻ ω : ProfSpace n, 𝒜 (matchedY ω) ∂(profMeas n) = 𝒜 (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure (matMeas n) := matMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  have hun := profMeas_iUnion_profCell n
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _), measure_univ, hun, tsub_self]
  have hsplit : ∫⁻ ω : ProfSpace n, 𝒜 (matchedY ω) ∂(profMeas n) =
      ∑ p : Profile n, ∫⁻ ω in profCell p, 𝒜 (∑ j : Fin n, (ω ((partner p).symm j, j)).2) ∂(profMeas n) := by
    have hae : (fun ω : ProfSpace n => 𝒜 (matchedY ω)) =ᵐ[profMeas n]
        (⋃ p : Profile n, profCell p).indicator (fun ω => 𝒜 (matchedY ω)) := by
      filter_upwards [mem_ae_iff.mpr hcompl] with ω hω
      exact (𝒤 hω (fun ω => 𝒜 (matchedY ω))).symm
    rw [lintegral_congr_ae hae, lintegral_indicator (MeasurableSet.iUnion profCell_measurable),
      lintegral_iUnion profCell_measurable (fun _ _ hne => profCell_disjoint hne), tsum_fintype]
    refine 𝒬 rfl fun p _ => setLIntegral_congr_fun (profCell_measurable p) fun ω hω => ?_
    rw [matchedY_on_profCell hω]
  rw [hsplit]
  have hcell : ∀ p : Profile n,
      ∫⁻ ω in profCell p, 𝒜 (∑ j : Fin n, (ω ((partner p).symm j, j)).2) ∂(profMeas n) = 𝒜 (totalManRanks p) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
    intro p
    have hsum_ofReal : ∀ ω ∈ profCell p, 𝒜 (∑ j : Fin n, (ω ((partner p).symm j, j)).2) =
          ∑ j : Fin n, 𝒜 ((ω ((partner p).symm j, j)).2) := by
      intro ω hω
      exact 𝓜 fun j _ => (hω.2 j).1 ((partner p).symm j) |>.1.le
    rw [setLIntegral_congr_fun (profCell_measurable p) hsum_ofReal,
      lintegral_finsetSum 𝒡 fun j _ => by measurability]
    have hcoord : ∀ j : Fin n,
        ∫⁻ ω in profCell p, 𝒜 ((ω ((partner p).symm j, j)).2) ∂(profMeas n) =
          (((p.2 j ((partner p).symm j)).val + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
      intro j
      let S1 : Set (Fin n → Fin n → ℝ) := 𝒻.pi fun u => simplexCell (p.1 u)
      let S2 : Set (Fin n → Fin n → ℝ) := 𝒻.pi fun v => simplexCell (p.2 v)
      have hS1m : MeasurableSet S1 := MeasurableSet.univ_pi fun u => simplexCell_measurable (p.1 u)
      have hS2m : MeasurableSet S2 := MeasurableSet.univ_pi fun v => simplexCell_measurable (p.2 v)
      rw [← lintegral_indicator (profCell_measurable p)]
      have hind : ∀ ω : ProfSpace n,
          (profCell p).indicator (fun ω => 𝒜 ((ω ((partner p).symm j, j)).2)) ω =
          ((S1 ×ˢ S2).indicator (fun z => 𝒜 (z.2 j ((partner p).symm j)))) (profToMats n ω) := by
        intro ω
        by_cases hω : ω ∈ profCell p
        · have hω' : profToMats n ω ∈ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [𝒤 hω, 𝒤 hω', profToMats_apply]
        · have hω' : profToMats n ω ∉ S1 ×ˢ S2 := by rwa [profCell_preimage] at hω
          rw [𝒥 hω, 𝒥 hω']
      simp_rw [hind]
      rw [(profToMats_measurePreserving n).lintegral_comp_emb (profToMats n).measurableEmbedding]
      rw [lintegral_prod_symm]
      · have hcol : ∀ V : Fin n → Fin n → ℝ,
            ∫⁻ U : Fin n → Fin n → ℝ, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.2 j ((partner p).symm j))) (U, V) ∂(matMeas n) =
            S2.indicator (fun V => 𝒜 (V j ((partner p).symm j))) V * matMeas n S1 := by
          intro V
          by_cases hV : V ∈ S2
          · rw [𝒤 hV]
            have hslice : ∀ U, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.2 j ((partner p).symm j))) (U, V) =
                S1.indicator (fun _ => 𝒜 (V j ((partner p).symm j))) U := fun U => by
              by_cases hU : U ∈ S1 <;> simp [hU, hV]
            simp_rw [hslice]
            rw [lintegral_indicator hS1m, setLIntegral_const]
          · rw [𝒥 hV, zero_mul]
            have h0 : ∀ U, (S1 ×ˢ S2).indicator (fun z => 𝒜 (z.2 j ((partner p).symm j))) (U, V) = 0 := fun U => by
              simp [hV]
            simp [h0]
        simp_rw [hcol]
        rw [lintegral_mul_const _ (by measurability), lintegral_indicator hS2m]
        rw [lintegral_matMeas_row_coord p.2 j ((partner p).symm j)]
        have hprod_m : matMeas n S2 * matMeas n S1 = (𝒩 (Profile n) : ℝ≥0∞)⁻¹ := by
          rw [mul_comm, ← Measure.prod_prod, ← (profToMats_measurePreserving n).measure_preimage (hS1m.prod hS2m).nullMeasurableSet,
            ← profCell_preimage p, profMeas_profCell p]
        rw [mul_assoc, hprod_m]
      · exact ((𝒱.comp ((measurable_pi_apply ((partner p).symm j)).comp
          ((measurable_pi_apply j).comp measurable_snd))).indicator (hS1m.prod hS2m)).aemeasurable
    simp_rw [hcoord]
    rw [← 𝓗, ← 𝓗]
    congr 2
    unfold totalManRanks
    rw [𝓜 fun j _ => 𝒲 _]
    refine 𝒬 rfl fun j _ => by rw [𝓊]
  simp_rw [hcell]
  rw [← 𝓗, ← 𝓗]
  have hnn : ∀ p : Profile n, 0 ≤ totalManRanks p := fun p => 𝒸 fun j _ => 𝒲 _
  rw [← 𝓜 (fun p _ => hnn p)]
  unfold avg
  rw [div_div, 𝓾 (by positivity)]
  rw [𝒶 (𝒲 _), 𝓊, 𝓊, 𝔗, 𝔈 (Or.inl (𝓚.mpr (𝓏 (α := Profile n)).ne'))
      (Or.inl (𝓐 _))]
  ring

-- Section 4: Simplex-sum lintegral identity and Gamma tail bound

private lemma lintegral_Ioc_sub_pow (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y in Set.Ioc (0 : ℝ) t, 𝒜 ((t - y) ^ m) = 𝒜 (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  have hint : IntervalIntegrable (fun y : ℝ => (t - y) ^ m) volume 0 t :=
    ((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 t
  have h1 : ∫ y in (0 : ℝ)..t, (t - y) ^ m = t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ m) t, sub_self, sub_zero, integral_pow]
    simp
  rw [← h1, intervalIntegral.integral_of_le ht]
  rw [ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le ht |>.mp hint)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact pow_nonneg (sub_nonneg.mpr hy.2) m

private lemma lintegral_simplex_sum : ∀ (m : ℕ) (f : ℝ → ℝ≥0∞), Measurable f →
    ∫⁻ x : Fin (m + 1) → ℝ,
      ({x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => f (∑ i, x i)) x)
      ∂(Measure.pi fun _ : Fin (m + 1) => volume) =
    (𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (0 : ℝ), f t * 𝒜 (t ^ m) := by
  intro m
  induction m with
  | zero =>
    intro f hf
    have hmp := measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
    have hind : ∀ x : Fin 1 → ℝ,
        ({x : Fin 1 → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => f (∑ i, x i)) x) =
        ((Set.Ici (0 : ℝ)).indicator (fun t => f t * 𝒜 (t ^ 0)))
          (MeasurableEquiv.funUnique (Fin 1) ℝ x) := by
      intro x
      by_cases hx : 0 ≤ x 0
      · have hmem : x ∈ {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i} := fun i => by fin_cases i; exact hx
        rw [𝒤 hmem, 𝒤 (show MeasurableEquiv.funUnique (Fin 1) ℝ x ∈ Set.Ici (0                                       : ℝ) from hx)]
        simp
      · have hnot : x ∉ {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i} := fun h => hx (h 0)
        rw [𝒥 hnot, 𝒥 (show MeasurableEquiv.funUnique (Fin 1) ℝ x ∉ Set.Ici (0 : ℝ) from hx)]
    simp_rw [hind]
    have hpi : (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)) =
        (@Measure.pi (Fin 1) (fun _ => ℝ) Unique.fintype _ fun _ => volume) := by
      congr 1
    change (∫⁻ x : Fin 1 → ℝ, (Set.Ici (0 : ℝ)).indicator (fun t => f t * 𝒜 (t ^ 0))
      (MeasurableEquiv.funUnique (Fin 1) ℝ x) ∂(Measure.pi fun _ : Fin 1 => volume)) = _
    rw [hpi, hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding,
      lintegral_indicator measurableSet_Ici]
    simp
  | succ m ih =>
    intro f hf
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure ℝ)) (0 : Fin (m + 2))
    let P : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Ici (0 : ℝ) ×ˢ {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i}
    have hPm : MeasurableSet P := by
      have hset : {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i} =
          ⋂ i : Fin (m + 1), (fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Ici (0 : ℝ) := by
        ext v; simp
      exact measurableSet_Ici.prod (hset ▸ MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i))
    have hind : ∀ x : Fin (m + 2) → ℝ,
        ({x : Fin (m + 2) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => f (∑ i, x i)) x) =
        (P.indicator (fun z => f (z.1 + ∑ i, z.2 i)))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0 x) := by
      intro x
      have hmem_iff : x ∈ {x : Fin (m + 2) → ℝ | ∀ i, 0 ≤ x i} ↔
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0 x ∈ P := by
        simp only [P, 𝕣, 𝔴, 𝓮, MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · intro hx; exact ⟨hx 0, fun i => hx i.succ⟩
        · rintro ⟨h0, hrest⟩ i; exact Fin.cases h0 hrest i
      by_cases hx : x ∈ {x : Fin (m + 2) → ℝ | ∀ i, 0 ≤ x i}
      · rw [𝒤 hx, 𝒤 (hmem_iff.mp hx)]
        simp [Fin.sum_univ_succ, Fin.tail]
      · rw [𝒥 hx, 𝒥 (fun h => hx (hmem_iff.mpr h))]
    simp_rw [hind]
    rw [hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0).measurableEmbedding]
    have hmeas_sum : Measurable (fun z : ℝ × (Fin (m + 1) → ℝ) => f (z.1 + ∑ i, z.2 i)) :=
      hf.comp (measurable_fst.add (𝒿 𝒡 fun i _ =>
        (measurable_pi_apply i).comp measurable_snd))
    rw [lintegral_prod _ (hmeas_sum.indicator hPm).aemeasurable]
    have hinner : ∀ y : ℝ,
        ∫⁻ v : Fin (m + 1) → ℝ, P.indicator (fun z => f (z.1 + ∑ i, z.2 i)) (y, v)
          ∂(Measure.pi fun _ : Fin (m + 1) => volume) =
        (Set.Ici (0 : ℝ)).indicator
          (fun y => (𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ici (0 : ℝ), f (y + s) * 𝒜 (s ^ m)) y := by
      intro y
      by_cases hy : y ∈ Set.Ici (0 : ℝ)
      · rw [𝒤 hy]
        have hslice : ∀ v : Fin (m + 1) → ℝ,
            P.indicator (fun z => f (z.1 + ∑ i, z.2 i)) (y, v) =
            {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i}.indicator (fun v => f (y + ∑ i, v i)) v := fun v => by
          by_cases hv : ∀ i, 0 ≤ v i <;> simp [P, 𝔴.mp hy, hv]
        simp_rw [hslice]
        exact ih (fun s => f (y + s)) (hf.comp (measurable_const.add measurable_id))
      · rw [𝒥 hy]
        have h0 : ∀ v, P.indicator (fun z => f (z.1 + ∑ i, z.2 i)) (y, v) = 0 := fun v => by
          simp [P, hy]
        simp [h0]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ici, lintegral_const_mul _]
    · have hshift : ∀ y : ℝ,
          ∫⁻ s in Set.Ici (0 : ℝ), f (y + s) * 𝒜 (s ^ m) =
          ∫⁻ t : ℝ, ({t : ℝ | y ≤ t}.indicator (fun t => f t * 𝒜 ((t - y) ^ m)) t) := by
        intro y
        rw [← lintegral_indicator measurableSet_Ici]
        have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun t => ({t : ℝ | y ≤ t}.indicator (fun t => f t * 𝒜 ((t - y) ^ m)) t)) y
        rw [← htr]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Set.Ici (0 : ℝ)
        · have hmem : s + y ∈ {t : ℝ | y ≤ t} := by simp only [𝓮]; linarith [𝔴.mp hs]
          rw [𝒤 hs, 𝒤 hmem]
          simp [add_comm]
        · have hnot : s + y ∉ {t : ℝ | y ≤ t} := by simp only [𝓮]; linarith [show ¬ (0 : ℝ) ≤ s from hs]
          rw [𝒥 hs, 𝒥 hnot]
      simp_rw [hshift]
      let Q : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ z.2}
      have hQm : MeasurableSet Q :=
        (measurableSet_Ici.preimage measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
      have hswap : ∫⁻ y in Set.Ici (0 : ℝ),
            (∫⁻ t : ℝ, {t : ℝ | y ≤ t}.indicator (fun t => f t * 𝒜 ((t - y) ^ m)) t) =
          ∫⁻ t in Set.Ici (0 : ℝ), f t * ∫⁻ y in Set.Ioc (0 : ℝ) t, 𝒜 ((t - y) ^ m) := by
        rw [← lintegral_indicator measurableSet_Ici]
        have hlhs : ∀ y : ℝ,
            (Set.Ici (0 : ℝ)).indicator
              (fun y => ∫⁻ t : ℝ, {t : ℝ | y ≤ t}.indicator (fun t => f t * 𝒜 ((t - y) ^ m)) t) y =
            ∫⁻ t : ℝ, Q.indicator (fun z => f z.2 * 𝒜 ((z.2 - z.1) ^ m)) (y, t) := by
          intro y
          by_cases hy : y ∈ Set.Ici (0 : ℝ)
          · rw [𝒤 hy]
            refine lintegral_congr fun t => ?_
            by_cases hyt : y ≤ t <;> simp [Q, 𝔴.mp hy, hyt]
          · rw [𝒥 hy]
            have h0 : ∀ t, Q.indicator (fun z => f z.2 * 𝒜 ((z.2 - z.1) ^ m)) (y, t) = 0 := fun t => by
              simp [Q, show ¬ (0 : ℝ) ≤ y from hy]
            simp [h0]
        simp_rw [hlhs]
        have hQmeas : Measurable (Q.indicator (fun z : ℝ × ℝ => f z.2 * 𝒜 ((z.2 - z.1) ^ m))) :=
          ((hf.comp measurable_snd).mul (𝒱.comp ((measurable_snd.sub measurable_fst).pow_const m))).indicator hQm
        rw [← lintegral_prod _ hQmeas.aemeasurable, lintegral_prod_symm _ hQmeas.aemeasurable]
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Set.Ici (0 : ℝ)
        · rw [𝒤 ht]
          have hslice : ∀ y : ℝ,
              Q.indicator (fun z => f z.2 * 𝒜 ((z.2 - z.1) ^ m)) (y, t) =
              f t * (Set.Icc (0 : ℝ) t).indicator (fun y => 𝒜 ((t - y) ^ m)) y := fun y => by
            by_cases hy : 0 ≤ y ∧ y ≤ t <;> simp [Q, hy]
          simp_rw [hslice]
          rw [lintegral_const_mul _ (by measurability), lintegral_indicator measurableSet_Icc]
          congr 1
          have hae : (Set.Icc (0 : ℝ) t : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) t := Ioc_ae_eq_Icc.symm
          exact Measure.restrict_congr_set hae ▸ rfl
        · rw [𝒥 ht]
          have h0 : ∀ y, Q.indicator (fun z => f z.2 * 𝒜 ((z.2 - z.1) ^ m)) (y, t) = 0 := fun y => by
            simp only [Set.indicator_apply, Q, 𝓮, ite_eq_right_iff]
            rintro ⟨h1, h2⟩; exact absurd (le_trans h1 h2) ht
          simp [h0]
      rw [hswap]
      have heval : ∀ t ∈ Set.Ici (0 : ℝ),
          f t * (∫⁻ y in Set.Ioc (0 : ℝ) t, 𝒜 ((t - y) ^ m)) =
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (f t * 𝒜 (t ^ (m + 1))) := by
        intro t ht
        rw [lintegral_Ioc_sub_pow m ht, 𝓾 (by positivity), 𝓊, 𝔗]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ici heval, lintegral_const_mul _ (by measurability)]
      rw [← mul_assoc]
      congr 1
      rw [𝔑, 𝓩, 𝔈
        (Or.inl (𝓚.mpr (𝕚 m)))
        (Or.inl (𝓐 _)), mul_comm]
    · have hm_prod : Measurable (fun z : ℝ × ℝ => f (z.1 + z.2) * 𝒜 (z.2 ^ m)) :=
        (hf.comp (measurable_fst.add measurable_snd)).mul
          (𝒱.comp (measurable_snd.pow_const m))
      exact Measurable.lintegral_prod_right hm_prod

private lemma lintegral_pow_exp_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ici (0 : ℝ), 𝒜 (t ^ m * 𝒞 (-(a * t))) = 𝒜 ((𝒪 m : ℝ) / a ^ (m + 1)) := by
  have hIoi : ∫⁻ t in Set.Ici (0 : ℝ), 𝒜 (t ^ m * 𝒞 (-(a * t))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), 𝒜 (t ^ m * 𝒞 (-(a * t))) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  rw [hIoi]
  have hgam : ∫ x in Set.Ioi (0 : ℝ), 𝒞 (-x) * x ^ ((m : ℝ)) = (𝒪 m : ℝ) := by
    have h1 := 𝖐 (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    rw [𝖏 m] at h1
    simpa [add_sub_cancel_right] using h1.symm
  have hconv : IntegrableOn (fun x : ℝ => 𝒞 (-x) * x ^ (m : ℝ)) (Set.Ioi (0 : ℝ)) volume := by
    simpa [add_sub_cancel_right] using 𝖑 (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  have hchange : ∫ t in Set.Ioi (0 : ℝ), (a * t) ^ m * 𝒞 (-(a * t)) =
      a⁻¹ * (𝒪 m : ℝ) := by
    have h1 := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ m * 𝒞 (-u)) 0 ha
    rw [mul_zero] at h1
    have heq : ∫ u in Set.Ioi (0 : ℝ), u ^ m * 𝒞 (-u) = (𝒪 m : ℝ) := by
      rw [← hgam]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [𝔔, mul_comm]
    rw [h1, heq, smul_eq_mul]
  have hpow : ∀ t : ℝ, t ^ m * 𝒞 (-(a * t)) = (a ^ m)⁻¹ * ((a * t) ^ m * 𝒞 (-(a * t))) := by
    intro t
    rw [mul_pow]
    field_simp [ha.ne']
  have hint_a : IntegrableOn (fun t : ℝ => t ^ m * 𝒞 (-(a * t))) (Set.Ioi (0 : ℝ)) volume := by
    have hcomp : IntegrableOn (fun t : ℝ => 𝒞 (-(a * t)) * (a * t) ^ (m : ℝ)) (Set.Ioi (0 : ℝ)) volume := by
      have hconv_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => 𝒞 (-x) * x ^ (m : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hconv
      have hscaled := hconv_ind.comp_mul_left' ha.ne'
      have heq_ind : ∀ t : ℝ,
          ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => 𝒞 (-x) * x ^ (m : ℝ))) (a * t) =
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => 𝒞 (-(a * t)) * (a * t) ^ (m : ℝ)) t := fun t => by
        by_cases ht : 0 < t
        · have hat : 0 < a * t := mul_pos ha ht
          simp [𝕎, ht, hat]
        · have hat : ¬ 0 < a * t := by rw [mul_pos_iff_of_pos_left ha]; exact ht
          simp [𝕎, ht, hat]
      exact (integrable_indicator_iff measurableSet_Ioi).mp (hscaled.congr (ae_of_all _ heq_ind))
    have hsm : IntegrableOn (fun t : ℝ => (a ^ m)⁻¹ * (𝒞 (-(a * t)) * (a * t) ^ (m : ℝ)))
        (Set.Ioi (0 : ℝ)) volume := hcomp.const_mul (a ^ m)⁻¹
    refine Integrable.congr hsm ?_
    filter_upwards with t
    rw [hpow t, 𝔔, mul_comm (𝒞 (-(a * t)))]
  have hint_val : ∫ t in Set.Ioi (0 : ℝ), t ^ m * 𝒞 (-(a * t)) = (𝒪 m : ℝ) / a ^ (m + 1) := by
    have h1 : ∫ t in Set.Ioi (0 : ℝ), t ^ m * 𝒞 (-(a * t)) =
        (a ^ m)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (a * t) ^ m * 𝒞 (-(a * t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => hpow t
    rw [h1, hchange, pow_succ]
    field_simp [ha.ne']
  rw [← hint_val, ofReal_integral_eq_lintegral_ofReal hint_a]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (pow_nonneg ht.le m) (𝓁 _)

private lemma gamma_tail_bound (m : ℕ) {A lam : ℝ} (hA : 0 ≤ A) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici A, 𝒜 (t ^ m * 𝒞 (-t)) ≤ 𝒜 (𝒞 (-(lam * A)) / (1 - lam) ^ (m + 1)) := by
  have h1ml_pos : 0 < 1 - lam := by linarith
  have hpt : ∀ t ∈ Set.Ici A, 𝒜 (t ^ m * 𝒞 (-t)) ≤ 𝒜 (𝒞 (-(lam * A))) * 𝒜 (t ^ m * 𝒞 (-((1 - lam) * t))) := by
    intro t ht
    rw [← 𝒶 (𝓁 _)]
    apply 𝓒
    have ht0 : 0 ≤ t := le_trans hA ht
    have hexp : 𝒞 (-t) ≤ 𝒞 (-(lam * A)) * 𝒞 (-((1 - lam) * t)) := by
      rw [← 𝔫]
      apply 𝓭.mpr
      have h1 : lam * A ≤ lam * t := mul_le_mul_of_nonneg_left ht hlam0.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg ht0 m)
    linarith
  calc (𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici A, 𝒜 (t ^ m * 𝒞 (-t))
      ≤ (𝒪 m : ℝ≥0∞)⁻¹ *
          ∫⁻ t in Set.Ici A, 𝒜 (𝒞 (-(lam * A))) * 𝒜 (t ^ m * 𝒞 (-((1 - lam) * t))) := by
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ici hpt) bot_le
    _ ≤ (𝒪 m : ℝ≥0∞)⁻¹ *
          ∫⁻ t in Set.Ici (0 : ℝ), 𝒜 (𝒞 (-(lam * A))) * 𝒜 (t ^ m * 𝒞 (-((1 - lam) * t))) := by
        gcongr
    _ = (𝒪 m : ℝ≥0∞)⁻¹ * (𝒜 (𝒞 (-(lam * A))) * 𝒜 ((𝒪 m : ℝ) / (1 - lam) ^ (m + 1))) := by
        rw [lintegral_const_mul _ (by measurability), lintegral_pow_exp_mul m h1ml_pos]
    _ = 𝒜 (𝒞 (-(lam * A)) / (1 - lam) ^ (m + 1)) := by
        rw [← 𝒶 (𝓁 _)]
        have hfac_pos : (0 : ℝ) < (𝒪 m : ℝ) := by exact_mod_cast 𝕘 m
        have hfac_eq : (𝒪 m : ℝ≥0∞)⁻¹ = 𝒜 ((𝒪 m : ℝ)⁻¹) := by
          rw [𝕷 hfac_pos, 𝓊]
        rw [hfac_eq, ← 𝒶 (inv_nonneg.mpr hfac_pos.le)]
        congr 1
        field_simp [hfac_pos.ne', h1ml_pos.ne']

-- Section 5: Pittel stability bound and completion of H3

private lemma lintegral_cubeMeas_prod (n : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y : Fin n → ℝ, ∏ k : Fin n, g (y k) ∂(cubeMeas n) = (∫⁻ t : ℝ, g t ∂unitMeas) ^ n := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  induction n with
  | zero =>
    have : IsProbabilityMeasure (cubeMeas 0) := cubeMeas_isProb 0
    simp
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) (0 : Fin (m + 1))
    have hrew : ∀ y : Fin (m + 1) → ℝ,
        ∏ k : Fin (m + 1), g (y k) =
        (fun z : ℝ × (Fin m → ℝ) => g z.1 * ∏ k : Fin m, g (z.2 k))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 y) := fun y => by
      simp [Fin.prod_univ_succ, Fin.tail]
    unfold cubeMeas
    rw [lintegral_congr hrew]
    rw [hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurableEmbedding
      (f := fun z : ℝ × (Fin m → ℝ) => g z.1 * ∏ k : Fin m, g (z.2 k))]
    rw [lintegral_prod _ (by measurability)]
    have hinner : ∀ t : ℝ,
        ∫⁻ rest : Fin m → ℝ, g t * ∏ k : Fin m, g (rest k) ∂(Measure.pi fun _ : Fin m => unitMeas) =
        g t * (∫⁻ s : ℝ, g s ∂unitMeas) ^ m := by
      intro t
      rw [lintegral_const_mul _ (by measurability)]
      exact congrArg (g t * ·) ih
    simp_rw [hinner]
    rw [lintegral_mul_const _ hg, pow_succ']

private lemma lintegral_unitMeas_exp_neg {X : ℝ} (hX : 0 < X) :
    ∫⁻ t : ℝ, 𝒜 (𝒞 (-(X * t))) ∂unitMeas = 𝒜 ((1 - 𝒞 (-X)) / X) := by
  unfold unitMeas
  have h1 : ∫ t in (0 : ℝ)..1, 𝒞 (-(X * t)) = (1 - 𝒞 (-X)) / X := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -(𝒞 (-(X * u)) / X)) (𝒞 (-(X * t))) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ => -(X * u)) (-X) t := by
        have h := (hasDerivAt_id t).const_mul (-X)
        simpa [neg_mul] using h
      have hd2 : HasDerivAt (fun u : ℝ => 𝒞 (-(X * u))) (𝒞 (-(X * t)) * (-X)) t :=
        hd1.exp
      have hd3 : HasDerivAt (fun u : ℝ => -(𝒞 (-(X * u)) / X))
          (-(𝒞 (-(X * t)) * (-X) / X)) t := (hd2.div_const X).neg
      convert hd3 using 1
      field_simp [hX.ne']
    have hint : IntervalIntegrable (fun t : ℝ => 𝒞 (-(X * t))) volume 0 1 :=
      (𝔍.comp (continuous_const.mul continuous_id |>.neg)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_one, mul_zero, neg_zero, 𝖍]
    ring
  rw [← h1, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hint : IntegrableOn (fun t : ℝ => 𝒞 (-(X * t))) (Set.Ioc (0 : ℝ) 1) volume :=
    ((𝔍.comp (continuous_const.mul continuous_id |>.neg)).intervalIntegrable 0 1 |>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => 𝓁 _),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma cubeMeas_le_pi_volume : ∀ n : ℕ,
    cubeMeas n ≤ Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  intro n
  induction n with
  | zero =>
    refine Measure.le_intro fun s _ _ => ?_
    have h1 : ∀ t : Set (Fin 0 → ℝ), cubeMeas 0 t = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) t := by
      intro t
      by_cases ht : (Fin.elim0 : Fin 0 → ℝ) ∈ t
      · have htop : t = 𝒻 := by
          ext f; simp only [𝓑, iff_true]
          have : f = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [this]
        rw [htop]
        have : IsProbabilityMeasure (cubeMeas 0) := cubeMeas_isProb 0
        rw [measure_univ]
        have hvol0 : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) 𝒻 = 1 := by
          have : (𝒻 : Set (Fin 0 → ℝ)) = 𝒻.pi (fun _ => 𝒻) := by ext; simp
          rw [this, Measure.pi_pi]; simp
        rw [hvol0]
      · have hemp : t = ∅ := by
          ext f; simp only [Set.mem_empty_iff_false, iff_false]
          have : f = Fin.elim0 := funext fun i => Fin.elim0 i
          rwa [this]
        rw [hemp, measure_empty, measure_empty]
    rw [h1 s]
  | succ m ih =>
    refine Measure.le_intro fun s hs _ => ?_
    have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitMeas) (0 : Fin (m + 1))
    have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) (0 : Fin (m + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpre : s = e ⁻¹' (e.symm ⁻¹' s) := by ext x; simp
    have hms : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
    unfold cubeMeas
    rw [hpre, hmp1.measure_preimage hms.nullMeasurableSet, hmp2.measure_preimage hms.nullMeasurableSet]
    exact Measure.prod_mono Measure.restrict_le_self ih (e.symm ⁻¹' s)

private lemma cubeMeas_le_volume_pi (n : ℕ) :
    cubeMeas n ≤ (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  refine Measure.le_intro fun s hs _ => ?_
  have hcompl : cubeMeas n ((𝒻.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1))ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) (measure_ne_top _ _),
      measure_univ]
    unfold cubeMeas
    rw [Measure.pi_pi]
    have h1 : unitMeas (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp [unitMeas, Measure.restrict_apply measurableSet_Ioo, 𝔋]
    simp [h1]
  have hbox : cubeMeas n s ≤ cubeMeas n (s ∩ 𝒻.pi (fun _ => Set.Ioo (0 : ℝ) 1)) := by
    have hcov : s ⊆ (s ∩ 𝒻.pi (fun _ => Set.Ioo (0 : ℝ) 1)) ∪
        (𝒻.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1))ᶜ := fun x hx => by
      by_cases h : x ∈ 𝒻.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    calc cubeMeas n s
        ≤ cubeMeas n (s ∩ 𝒻.pi (fun _ => Set.Ioo (0 : ℝ) 1)) +
            cubeMeas n ((𝒻.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1))ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = cubeMeas n (s ∩ 𝒻.pi (fun _ => Set.Ioo (0 : ℝ) 1)) := by rw [hcompl, add_zero]
  have hsub : s ∩ 𝒻.pi (fun _ => Set.Ioo (0 : ℝ) 1) ⊆ s ∩ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} :=
    fun x ⟨hx1, hx2⟩ => ⟨hx1, fun i => (hx2 i (𝓑 i)).1.le⟩
  rw [Measure.restrict_apply hs]
  exact hbox.trans ((cubeMeas_le_pi_volume n _).trans (measure_mono hsub))

private lemma sum_offdiag_add_diag {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), f p.1 p.2) +
    ∑ i : Fin n, f i i = ∑ p : Fin n × Fin n, f p.1 p.2 := by
  have hdisj : Disjoint (𝒡.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
      (𝒡.filter fun p : Fin n × Fin n => p.1 = p.2) :=
    𝓦.mpr fun _ _ h1 h2 => h1 h2
  have hun : (𝒡.filter fun p : Fin n × Fin n => p.1 ≠ p.2) ∪
      (𝒡.filter fun p : Fin n × Fin n => p.1 = p.2) = 𝒡 := by
    ext p; by_cases h : p.1 = p.2 <;> simp [h]
  have hdiag : ∑ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 = p.2), f p.1 p.2 =
      ∑ i : Fin n, f i i := by
    refine 𝔟 (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒣 _
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
      have hb1 : a₁ = b₁ := (𝒢.mp h1).2
      have hb2 : a₂ = b₂ := (𝒢.mp h2).2
      exact Prod.ext ha (hb1.symm.trans (ha.trans hb2))
    · intro i _; exact ⟨(i, i), 𝒢.mpr ⟨𝒣 _, rfl⟩, rfl⟩
    · intro ⟨a, b⟩ h; have hab : a = b := (𝒢.mp h).2; simp [hab]
  rw [← hdiag, ← 𝕻 hdisj, hun]

private def stabSet {n : ℕ} (m : Matching n) : Set (ProfSpace n) :=
  {ω | (∀ i j, ω (i, j) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
       (∀ i j, ¬ ((ω (i, j)).1 < (ω (i, m i)).1 ∧ (ω (i, j)).2 < (ω (m.symm j, j)).2))}

private lemma profCell_subset_stabSet {n : ℕ} (p : Profile n) :
    profCell p ⊆ stabSet (partner p) := by
  intro ω hω
  have hstab : stable p (partner p) := (gsRun_proposerOptimal p).1.1
  refine ⟨fun i j => ⟨(hω.1 i).1 j, (hω.2 j).1 i⟩, fun i j ⟨h1, h2⟩ => ?_⟩
  apply hstab i j
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : partner p i = j := (p.1 i).injective heq
      subst this; exact lt_irrefl _ h1
    · exact lt_asymm h1 ((hω.1 i).2 _ _ hlt)
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : (partner p).symm j = i := (p.2 j).injective heq
      subst this; exact lt_irrefl _ h2
    · exact lt_asymm h2 ((hω.2 j).2 _ _ hlt)

private lemma pittel_stability_bound {n : ℕ} (m : Matching n)
    (Q : Set ((Fin n → ℝ) × (Fin n → ℝ))) (hQ : MeasurableSet Q) :
    profMeas n (stabSet m ∩ {ω : ProfSpace n | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) ≤
      ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        (Q ∩ (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
              (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)).indicator
          (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
            (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  let pairM : Measure (ℝ × ℝ) := unitMeas.prod unitMeas
  have : IsProbabilityMeasure pairM := by unfold pairM; infer_instance
  let permIdx : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr (Equiv.refl (Fin n)) m.symm
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ × ℝ) permIdx
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n => ℝ × ℝ)
    (fun p : Fin n × Fin n => p.1 = p.2)
  let diagEquiv : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i, i), rfl⟩
      left_inv := fun ⟨⟨i, j⟩, h⟩ => by dsimp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  let e3d := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) diagEquiv).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  let e3 := MeasurableEquiv.prodCongr e3d
    (MeasurableEquiv.refl ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ))
  let e := (e1.trans e2).trans e3
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => pairM) permIdx
  have hmp2 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n => pairM)
    (fun p : Fin n × Fin n => p.1 = p.2)
  have hmp3d := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => unitMeas) (fun _ => unitMeas)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin n => pairM) diagEquiv)
  have hmp3 := hmp3d.prod (MeasurePreserving.id (Measure.pi fun _ : {p : Fin n × Fin n // ¬ (p.1 = p.2)} => pairM))
  have hmp : MeasurePreserving e (profMeas n)
      (((cubeMeas n).prod (cubeMeas n)).prod
        (Measure.pi fun _ : {p : Fin n × Fin n // ¬ (p.1 = p.2)} => pairM)) :=
    hmp3.comp (hmp2.comp hmp1)
  have he_fst : ∀ ω : ProfSpace n, (e ω).1 = (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) := by
    intro ω
    ext i
    · change (e1 ω (i, i)).1 = (ω (i, m i)).1
      rw [piCongrLeft_const_apply]; rfl
    · change (e1 ω (i, i)).2 = (ω (i, m i)).2
      rw [piCongrLeft_const_apply]; rfl
  have he_snd : ∀ (ω : ProfSpace n) (p : {p : Fin n × Fin n // ¬ (p.1 = p.2)}),
      (e ω).2 p = ω (p.1.1, m p.1.2) := by
    intro ω p
    change e1 ω p.1 = ω (p.1.1, m p.1.2)
    rw [piCongrLeft_const_apply]; rfl
  let Qbox : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Q ∩ (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
        (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hQbox_m : MeasurableSet Qbox :=
    hQ.inter ((MeasurableSet.univ_pi fun _ => measurableSet_Ioo).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  let R : Set (((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ)) :=
    {w | w.1 ∈ Qbox ∧ ∀ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)},
      ¬ ((w.2 p).1 < w.1.1 p.1.1 ∧ (w.2 p).2 < w.1.2 p.1.2)}
  have hRm : MeasurableSet R := by
    have h1 : MeasurableSet {w : ((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ) |
        w.1 ∈ Qbox} := hQbox_m.preimage measurable_fst
    have h2 : MeasurableSet {w : ((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ) |
        ∀ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)}, ¬ ((w.2 p).1 < w.1.1 p.1.1 ∧ (w.2 p).2 < w.1.2 p.1.2)} := by
      have : {w : ((Fin n → ℝ) × (Fin n → ℝ)) × ({p : Fin n × Fin n // ¬ (p.1 = p.2)} → ℝ × ℝ) |
          ∀ p, ¬ ((w.2 p).1 < w.1.1 p.1.1 ∧ (w.2 p).2 < w.1.2 p.1.2)} =
          ⋂ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)},
            ({w | (w.2 p).1 < w.1.1 p.1.1} ∩ {w | (w.2 p).2 < w.1.2 p.1.2})ᶜ := by
        ext w; simp
      rw [this]
      exact MeasurableSet.iInter fun p =>
        ((measurableSet_lt (measurable_fst.comp ((measurable_pi_apply p).comp measurable_snd))
            ((measurable_pi_apply p.1.1).comp (measurable_fst.comp measurable_fst))).inter
         (measurableSet_lt (measurable_snd.comp ((measurable_pi_apply p).comp measurable_snd))
            ((measurable_pi_apply p.1.2).comp (measurable_snd.comp measurable_fst)))).compl
    exact h1.inter h2
  have hsub : stabSet m ∩ {ω : ProfSpace n | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q} ⊆ e ⁻¹' R := by
    intro ω ⟨⟨hbox, hstab⟩, hQω⟩
    refine ⟨?_, fun p => ?_⟩
    · rw [he_fst]
      exact ⟨hQω, fun i _ => (hbox i (m i)).1, fun i _ => (hbox i (m i)).2⟩
    · rw [he_snd, he_fst]
      have h := hstab p.1.1 (m p.1.2)
      simpa using h
  calc profMeas n (stabSet m ∩ {ω : ProfSpace n | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q})
      ≤ profMeas n (e ⁻¹' R) := measure_mono hsub
    _ = (((cubeMeas n).prod (cubeMeas n)).prod
          (Measure.pi fun _ : {p : Fin n × Fin n // ¬ (p.1 = p.2)} => pairM)) R :=
        hmp.measure_preimage hRm.nullMeasurableSet
    _ = ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
          Qbox.indicator
            (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
        rw [Measure.prod_apply hRm]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Qbox
        · rw [𝒤 hz]
          have hpre : Prod.mk z ⁻¹' R = 𝒻.pi fun p : {p : Fin n × Fin n // ¬ (p.1 = p.2)} =>
              {ab : ℝ × ℝ | ¬ (ab.1 < z.1 p.1.1 ∧ ab.2 < z.2 p.1.2)} := by
            ext o; simp [R, hz]
          rw [hpre, Measure.pi_pi]
          have hfactor : ∀ p : {p : Fin n × Fin n // ¬ (p.1 = p.2)},
              pairM {ab : ℝ × ℝ | ¬ (ab.1 < z.1 p.1.1 ∧ ab.2 < z.2 p.1.2)} = 𝒜 (1 - z.1 p.1.1 * z.2 p.1.2) := fun p =>
            pairMeas_not_block (hz.2.1 p.1.1 (𝓑 _)).1.le (hz.2.1 p.1.1 (𝓑 _)).2.le
              (hz.2.2 p.1.2 (𝓑 _)).1.le (hz.2.2 p.1.2 (𝓑 _)).2.le
          simp_rw [hfactor]
          rw [← 𝔬 fun p _ => by
            have hx := hz.2.1 p.1.1 (𝓑 _)
            have hy := hz.2.2 p.1.2 (𝓑 _)
            nlinarith [hx.1, hx.2, hy.1, hy.2]]
          congr 1
          exact (𝖀 (𝒡.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
            (fun p => by simp) (fun p => 1 - z.1 p.1 * z.2 p.2)).symm
        · rw [𝒥 hz]
          have hpre : Prod.mk z ⁻¹' R = ∅ := by ext o; simp [R, hz]
          rw [hpre, measure_empty]

private lemma profMeas_matchedX_le {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (_hB : 0 < B) :
    profMeas n {ω : ProfSpace n | matchedX ω ≤ B} ≤ 𝒜 ((n : ℝ) * B * 𝒞 B * 𝒞 (-(((n - 1 : ℕ) : ℝ) * 𝒞 (-B)))) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  let Q : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {z | ∑ i : Fin n, z.1 i ≤ B}
  have hQ : MeasurableSet Q :=
    measurableSet_le (𝒿 𝒡 fun i _ =>
      (measurable_pi_apply i).comp measurable_fst) measurable_const
  have hcov : {ω : ProfSpace n | matchedX ω ≤ B} ⊆
      (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) ∪
      (⋃ p : Profile n, profCell p)ᶜ := by
    intro ω hω
    by_cases hcell : ω ∈ ⋃ p : Profile n, profCell p
    · rcases 𝓔.mp hcell with ⟨p, hp⟩
      left
      refine 𝓔.mpr ⟨partner p, profCell_subset_stabSet p hp, ?_⟩
      change ∑ i : Fin n, (ω (i, partner p i)).1 ≤ B
      rwa [← matchedX_on_profCell hp]
    · exact Or.inr hcell
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _),
      measure_univ, profMeas_iUnion_profCell n, tsub_self]
  have hunion : profMeas n {ω : ProfSpace n | matchedX ω ≤ B} ≤
      (𝒪 n : ℝ≥0∞) *
        ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
          (Q ∩ (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
                (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)).indicator
            (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
    calc profMeas n {ω : ProfSpace n | matchedX ω ≤ B}
        ≤ profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) +
            profMeas n ((⋃ p : Profile n, profCell p)ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) := by
          rw [hcompl, add_zero]
      _ ≤ ∑ m : Matching n, profMeas n (stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) :=
          (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _m : Matching n, ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
            (Q ∩ (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ×ˢ
                  (𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1)).indicator
              (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
                (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := 𝒰 fun m _ => pittel_stability_bound m Q hQ
      _ = _ := by rw [𝒭, 𝒳, 𝔐, 𝒯, nsmul_eq_mul]
  -- Pointwise bound on the off-diagonal product: ∏_{i ≠ k} (1 - x_i y_k) ≤ exp(X) * ∏_k exp(-X y_k)
  let box1 : Set (Fin n → ℝ) := 𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1
  have hbox1_m : MeasurableSet box1 := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQbox_m : MeasurableSet (Q ∩ box1 ×ˢ box1) := hQ.inter (hbox1_m.prod hbox1_m)
  have hpt : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
      (Q ∩ box1 ×ˢ box1).indicator
        (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
          (1 - z.1 p.1 * z.2 p.2))) z ≤
      ({x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
        (fun x => 𝒜 (𝒞 (∑ i, x i))) z.1) *
        (∏ k : Fin n, 𝒜 (𝒞 (-((∑ i, z.1 i) * z.2 k)))) := by
    intro ⟨x, y⟩
    by_cases hmem : (x, y) ∈ Q ∩ box1 ×ˢ box1
    · rw [𝒤 hmem]
      have hxpos : ∀ i : Fin n, 0 < x i := fun i => (hmem.2.1 i (𝓑 i)).1
      have hxle1 : ∀ i : Fin n, x i ≤ 1 := fun i => (hmem.2.1 i (𝓑 i)).2.le
      have hypos : ∀ k : Fin n, 0 < y k := fun k => (hmem.2.2 k (𝓑 k)).1
      have hyle1 : ∀ k : Fin n, y k ≤ 1 := fun k => (hmem.2.2 k (𝓑 k)).2.le
      have hxmem : x ∈ {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B} := ⟨hxpos, hmem.1⟩
      rw [𝒤 hxmem, ← 𝔬 (fun k _ => 𝓁 _),
        ← 𝒶 (𝓁 _)]
      apply 𝓒
      calc ∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), (1 - x p.1 * y p.2)
          ≤ ∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), 𝒞 (-(x p.1 * y p.2)) := by
            refine 𝕅 (fun p _ => by nlinarith [hxpos p.1, hxle1 p.1, hypos p.2, hyle1 p.2])
              (fun p _ => by linarith [𝓿 (-(x p.1 * y p.2))])
        _ = 𝒞 (∑ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), -(x p.1 * y p.2)) :=
            (𝕁 _ _).symm
        _ ≤ 𝒞 (∑ i, x i) * ∏ k : Fin n, 𝒞 (-((∑ i, x i) * y k)) := by
            rw [← 𝕁, ← 𝔫]
            apply 𝓭.mpr
            have hsum_all := (sum_offdiag_add_diag (fun i k => x i * y k)).symm
            have hprod_sum : ∑ p : Fin n × Fin n, x p.1 * y p.2 = ∑ k : Fin n, (∑ i : Fin n, x i) * y k := by
              rw [𝔊]
              refine 𝒬 rfl fun k _ => by rw [𝓗]
            have hdiag_le : ∑ i : Fin n, x i * y i ≤ ∑ i : Fin n, x i := 𝒰 fun i _ => by nlinarith [hxpos i, hyle1 i]
            rw [𝔃, 𝔃]
            linarith
    · rw [𝒥 hmem]; exact bot_le
  have hint_step : ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        (Q ∩ box1 ×ˢ box1).indicator
          (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
            (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) ≤
      ∫⁻ x : Fin n → ℝ,
        {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
          (fun x => 𝒜 (𝒞 (∑ i, x i) * ((1 - 𝒞 (-(∑ i, x i))) / (∑ i, x i)) ^ n)) x
        ∂(cubeMeas n) := by
    refine (lintegral_mono hpt).trans_eq ?_
    have hsum_m1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i : Fin n, z.1 i) := 𝒿 𝒡 fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hmeas_rhs : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ({x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
          (fun x => 𝒜 (𝒞 (∑ i, x i))) z.1) *
        (∏ k : Fin n, 𝒜 (𝒞 (-((∑ i, z.1 i) * z.2 k))))) := by
      have hm1 : MeasurableSet {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B} := by
        have hpos_m : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
          have : {x : Fin n → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioi (0 : ℝ) := by
            ext x; simp
          exact this ▸ MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (measurable_pi_apply i)
        exact hpos_m.inter (measurableSet_le (𝒿 𝒡 fun i _ => measurable_pi_apply i)
          measurable_const)
      refine Measurable.mul ?_ ?_
      · exact ((𝒱.comp (𝓆.comp
          (𝒿 𝒡 fun i _ => measurable_pi_apply i))).indicator hm1).comp measurable_fst
      · exact 𝔸 𝒡 fun k _ =>
          𝒱.comp (𝓆.comp
            ((hsum_m1.mul ((measurable_pi_apply k).comp measurable_snd)).neg))
    rw [lintegral_prod _ hmeas_rhs.aemeasurable]
    refine lintegral_congr fun x => ?_
    dsimp only
    have hmk : ∀ k : Fin n, Measurable (fun y : Fin n → ℝ => 𝒜 (𝒞 (-((∑ i, x i) * y k)))) :=
      fun k => 𝒱.comp (𝓆.comp
        ((measurable_const.mul (measurable_pi_apply k)).neg))
    rw [lintegral_const_mul _ (𝔸 𝒡 fun k _ => hmk k),
      lintegral_cubeMeas_prod n (fun t => 𝒜 (𝒞 (-((∑ i, x i) * t))))
        (𝒱.comp (𝓆.comp
          ((measurable_const.mul measurable_id).neg)))]
    by_cases hx : x ∈ {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}
    · rw [𝒤 hx, 𝒤 hx]
      have hXpos : 0 < ∑ i : Fin n, x i := 𝕙 (fun i _ => hx.1 i) ⟨⟨0, by omega⟩, 𝒣 _⟩
      rw [lintegral_unitMeas_exp_neg hXpos]
      have h1me_nn : 0 ≤ (1 - 𝒞 (-(∑ i, x i))) / (∑ i, x i) := by
        have : 𝒞 (-(∑ i, x i)) ≤ 1 := 𝔧.mpr (by linarith)
        exact div_nonneg (by linarith) hXpos.le
      rw [← 𝕲 h1me_nn, ← 𝒶 (𝓁 _)]
    · rw [𝒥 hx, 𝒥 hx, zero_mul]
  -- Now apply cubeMeas_le_volume_pi + lintegral_simplex_sum (n - 1)!
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let g : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) B).indicator
    (fun X => 𝒜 (𝒞 X * ((1 - 𝒞 (-X)) / X) ^ (m + 1)))
  have hg_meas : Measurable g :=
    (𝒱.comp
      ((𝓆).mul
        ((((measurable_const.sub (𝓆.comp measurable_neg)).div measurable_id).pow_const (m + 1))))).indicator
      measurableSet_Ioc
  have hle_simp : ∫⁻ x : Fin (m + 1) → ℝ,
        {x : Fin (m + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
          (fun x => 𝒜 (𝒞 (∑ i, x i) * ((1 - 𝒞 (-(∑ i, x i))) / (∑ i, x i)) ^ (m + 1))) x
        ∂(cubeMeas (m + 1)) ≤
      (𝒪 m : ℝ≥0∞)⁻¹ *
        ∫⁻ X in Set.Ici (0 : ℝ), g X * 𝒜 (X ^ m) := by
    rw [← lintegral_simplex_sum m g hg_meas]
    have hstep1 : ∫⁻ x : Fin (m + 1) → ℝ,
          {x : Fin (m + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}.indicator
            (fun x => 𝒜 (𝒞 (∑ i, x i) * ((1 - 𝒞 (-(∑ i, x i))) / (∑ i, x i)) ^ (m + 1))) x
          ∂(cubeMeas (m + 1)) ≤
        ∫⁻ x : Fin (m + 1) → ℝ,
          {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => g (∑ i, x i)) x
          ∂(cubeMeas (m + 1)) := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ {x : Fin (m + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ B}
      · have hnn : x ∈ {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := fun i => (hx.1 i).le
        have hXpos : 0 < ∑ i : Fin (m + 1), x i := 𝕙 (fun i _ => hx.1 i) ⟨0, 𝒣 _⟩
        have hIoc : ∑ i : Fin (m + 1), x i ∈ Set.Ioc (0 : ℝ) B := ⟨hXpos, hx.2⟩
        rw [𝒤 hx, 𝒤 hnn]
        simp [g, hIoc]
      · rw [𝒥 hx]; exact bot_le
    refine hstep1.trans ?_
    have h2 := lintegral_mono' (cubeMeas_le_volume_pi (m + 1)) le_rfl
      (f := {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => g (∑ i, x i)))
    refine h2.trans ?_
    have hnonneg_m : MeasurableSet {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} =
          ⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ => x i) ⁻¹' Set.Ici (0 : ℝ) := by ext x; simp
      exact this ▸ MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
    rw [setLIntegral_indicator hnonneg_m, Set.inter_self, ← lintegral_indicator hnonneg_m]
  have hint_bound : ∫⁻ X in Set.Ici (0 : ℝ), g X * 𝒜 (X ^ m) ≤ 𝒜 (B * 𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B)))) := by
    have hpt2 : ∀ X ∈ Set.Ici (0 : ℝ),
        g X * 𝒜 (X ^ m) ≤
          (Set.Ioc (0 : ℝ) B).indicator
            (fun _ => 𝒜 (𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B))))) X := by
      intro X _
      by_cases hX : X ∈ Set.Ioc (0 : ℝ) B
      · simp only [g, 𝒤 hX]
        have hXpos : 0 < X := hX.1
        have hXB : X ≤ B := hX.2
        have h1me_nn : 0 ≤ 1 - 𝒞 (-X) := by linarith [𝔧.mpr (by linarith : -X ≤ 0)]
        rw [← 𝒶 (mul_nonneg (𝓁 _) (pow_nonneg (div_nonneg h1me_nn hXpos.le) _))]
        apply 𝓒
        have hratio_le : (1 - 𝒞 (-X)) / X ≤ 1 := by
          rw [div_le_one hXpos]
          linarith [𝓿 (-X)]
        have hpow_le : (1 - 𝒞 (-X)) ^ m ≤ 𝒞 (-((m : ℝ) * 𝒞 (-B))) := by
          have hbase : 1 - 𝒞 (-X) ≤ 𝒞 (-(𝒞 (-B))) := by
            have h1 : 𝒞 (-B) ≤ 𝒞 (-X) := 𝓭.mpr (by linarith)
            have h2 := 𝓿 (-(𝒞 (-B)))
            linarith
          calc (1 - 𝒞 (-X)) ^ m
              ≤ (𝒞 (-(𝒞 (-B)))) ^ m := pow_le_pow_left₀ h1me_nn hbase m
            _ = 𝒞 ((m : ℝ) * (-(𝒞 (-B)))) := (𝔙 _ m).symm
            _ = 𝒞 (-((m : ℝ) * 𝒞 (-B))) := by ring_nf
        have hexp_le : 𝒞 X ≤ 𝒞 B := 𝓭.mpr hXB
        have hsimp : ((1 - 𝒞 (-X)) / X) ^ (m + 1) * X ^ m =
            ((1 - 𝒞 (-X)) / X) * (1 - 𝒞 (-X)) ^ m := by
          rw [pow_succ', div_pow]
          field_simp [hXpos.ne']
        calc 𝒞 X * ((1 - 𝒞 (-X)) / X) ^ (m + 1) * X ^ m
            = 𝒞 X * (((1 - 𝒞 (-X)) / X) * (1 - 𝒞 (-X)) ^ m) := by rw [mul_assoc, hsimp]
          _ ≤ 𝒞 X * (1 * 𝒞 (-((m               : ℝ) * 𝒞 (-B)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (𝓁 _)
              exact mul_le_mul hratio_le hpow_le (pow_nonneg h1me_nn m) zero_le_one
          _ ≤ 𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B))) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hexp_le (𝓁 _)
      · simp [g, 𝒥 hX]
    calc ∫⁻ X in Set.Ici (0 : ℝ), g X * 𝒜 (X ^ m)
        ≤ ∫⁻ X in Set.Ici (0 : ℝ), (Set.Ioc (0 : ℝ) B).indicator
            (fun _ => 𝒜 (𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B))))) X :=
          setLIntegral_mono' measurableSet_Ici hpt2
      _ ≤ ∫⁻ X : ℝ, (Set.Ioc (0 : ℝ) B).indicator
            (fun _ => 𝒜 (𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B))))) X :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = 𝒜 (𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B)))) * volume (Set.Ioc (0 : ℝ) B) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ = 𝒜 (B * 𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B)))) := by
          rw [𝖆, sub_zero, ← 𝒶 (mul_nonneg (𝓁 _) (𝓁 _))]
          congr 1; ring
  have hfac_cancel : (𝒪 (m + 1) : ℝ≥0∞) * (𝒪 m : ℝ≥0∞)⁻¹ = ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [𝔑, 𝓩, mul_assoc, 𝔖 (𝓚.mpr (𝔄 m)) (𝓐 _),
      mul_one]
  calc profMeas (m + 1) {ω : ProfSpace (m + 1) | matchedX ω ≤ B}
      ≤ (𝒪 (m + 1) : ℝ≥0∞) * ((𝒪 m : ℝ≥0∞)⁻¹ * 𝒜 (B * 𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B))))) :=
        hunion.trans (mul_le_mul_of_nonneg_left (hint_step.trans (hle_simp.trans
          (mul_le_mul_of_nonneg_left hint_bound bot_le))) bot_le)
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * 𝒜 (B * 𝒞 B * 𝒞 (-((m : ℝ) * 𝒞 (-B)))) := by
        rw [← mul_assoc, hfac_cancel]
    _ = 𝒜 (((m + 1 : ℕ) : ℝ) * B * 𝒞 B * 𝒞 (-(((m + 1 - 1 : ℕ) : ℝ) * 𝒞 (-B)))) := by
        rw [← 𝓊 (m + 1), ← 𝒶 (𝒲 _)]
        congr 1; simp [mul_assoc]

private lemma profMeas_matchedY_ge {n : ℕ} (hn : 2 ≤ n) {A B C u : ℝ}
    (hB : 0 < B) (hBC : B < C) (hA : 0 < A) (hu : 0 < u) (hAB : (1 + u) * (n : ℝ) ≤ A * B) :
    profMeas n {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω} ≤ 𝒜 ((n : ℝ) * 𝒝 (C / B) * 𝒞 C * ((1 + u) * 𝒞 (-u)) ^ n) := by
  have : IsProbabilityMeasure unitMeas := unitMeas_isProb
  have : IsProbabilityMeasure (cubeMeas n) := cubeMeas_isProb n
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  let Q : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {z | B ≤ ∑ i : Fin n, z.1 i ∧ (∑ i : Fin n, z.1 i) ≤ C ∧ A ≤ ∑ i : Fin n, z.2 i}
  have hQ : MeasurableSet Q := by
    have hm1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i : Fin n, z.1 i) := 𝒿 𝒡 fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hm2 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i : Fin n, z.2 i) := 𝒿 𝒡 fun i _ => (measurable_pi_apply i).comp measurable_snd
    exact (measurableSet_le measurable_const hm1).inter
      ((measurableSet_le hm1 measurable_const).inter (measurableSet_le measurable_const hm2))
  have hcov : {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω} ⊆
      (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) ∪
      (⋃ p : Profile n, profCell p)ᶜ := by
    intro ω hω
    by_cases hcell : ω ∈ ⋃ p : Profile n, profCell p
    · rcases 𝓔.mp hcell with ⟨p, hp⟩
      left
      refine 𝓔.mpr ⟨partner p, profCell_subset_stabSet p hp, ?_⟩
      have hX : ∑ i : Fin n, (ω (i, partner p i)).1 = matchedX ω := (matchedX_on_profCell hp).symm
      have hY : ∑ i : Fin n, (ω (i, partner p i)).2 = matchedY ω := by
        rw [matchedY_on_profCell hp]
        rw [← Equiv.sum_comp (partner p) (fun j => (ω ((partner p).symm j, j)).2)]
        refine 𝒬 rfl fun i _ => by simp
      exact ⟨hX ▸ hω.1, hX ▸ hω.2.1, hY ▸ hω.2.2⟩
    · exact Or.inr hcell
  have hcompl : profMeas n ((⋃ p : Profile n, profCell p)ᶜ) = 0 := by
    rw [measure_compl (MeasurableSet.iUnion profCell_measurable) (measure_ne_top _ _),
      measure_univ, profMeas_iUnion_profCell n, tsub_self]
  let box1 : Set (Fin n → ℝ) := 𝒻.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1
  have hunion : profMeas n {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω} ≤
      (𝒪 n : ℝ≥0∞) *
        ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
          (Q ∩ box1 ×ˢ box1).indicator
            (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := by
    calc profMeas n {ω : ProfSpace n | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω}
        ≤ profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) +
            profMeas n ((⋃ p : Profile n, profCell p)ᶜ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = profMeas n (⋃ m : Matching n, stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) := by
          rw [hcompl, add_zero]
      _ ≤ ∑ m : Matching n, profMeas n (stabSet m ∩ {ω | (fun i => (ω (i, m i)).1, fun i => (ω (i, m i)).2) ∈ Q}) :=
          (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _m : Matching n, ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
            (Q ∩ box1 ×ˢ box1).indicator
              (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
                (1 - z.1 p.1 * z.2 p.2))) z ∂((cubeMeas n).prod (cubeMeas n)) := 𝒰 fun m _ => pittel_stability_bound m Q hQ
      _ = _ := by rw [𝒭, 𝒳, 𝔐, 𝒯, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  -- Pointwise bound: on Q ∩ box1 ×ˢ box1, ∏_{i ≠ k} (1 - x_i y_k) ≤ exp C * exp(-(∑ x) * (∑ y))
  let F : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun z =>
    ({x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator (fun x => (Set.Icc B C).indicator (fun _ => 1) (∑ i, x i)) z.1) *
    ({y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}.indicator
      (fun y => (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * Y)))) (∑ i, y i)) z.2)
  have hpt : ∀ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
      (Q ∩ box1 ×ˢ box1).indicator
        (fun z => 𝒜 (∏ p ∈ 𝒡.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2),
          (1 - z.1 p.1 * z.2 p.2))) z ≤ F z := by
    intro ⟨x, y⟩
    by_cases hmem : (x, y) ∈ Q ∩ box1 ×ˢ box1
    · rw [𝒤 hmem]
      have hx0 : ∀ i, 0 ≤ x i := fun i => (hmem.2.1 i (𝓑 i)).1.le
      have hx1 : ∀ i, x i ≤ 1 := fun i => (hmem.2.1 i (𝓑 i)).2.le
      have hy0 : ∀ i, 0 ≤ y i := fun i => (hmem.2.2 i (𝓑 i)).1.le
      have hy1 : ∀ i, y i ≤ 1 := fun i => (hmem.2.2 i (𝓑 i)).2.le
      have hXmem : ∑ i, x i ∈ Set.Icc B C := ⟨hmem.1.1, hmem.1.2.1⟩
      have hYmem : ∑ i, y i ∈ Set.Ici A := hmem.1.2.2
      simp only [F, 𝒤 (show x ∈ {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} from hx0), 𝒤 hXmem, one_mul, 𝒤 (show y ∈ {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i} from hy0), 𝒤 hYmem]
      apply 𝓒
      calc ∏ p ∈ 𝒡.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2), (1 - x p.1 * y p.2)
          ≤ ∏ p ∈ 𝒡.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2), 𝒞 (-(x p.1 * y p.2)) := 𝕅 (fun p _ => by nlinarith [hx0 p.1, hx1 p.1, hy0 p.2, hy1 p.2])
              (fun p _ => by linarith [𝓿 (-(x p.1 * y p.2))])
        _ = 𝒞 (∑ p ∈ 𝒡.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≠ p.2), -(x p.1 * y p.2)) :=
            (𝕁 _ _).symm
        _ ≤ 𝒞 C * 𝒞 (-((∑ i, x i) * ∑ i, y i)) := by
            rw [← 𝔫]
            apply 𝓭.mpr
            have hsum_all := (sum_offdiag_add_diag (fun i k => x i * y k)).symm
            have hprod_sum : ∑ p : Fin (m + 1) × Fin (m + 1), x p.1 * y p.2 = (∑ i, x i) * ∑ i, y i := by
              rw [𝓂, 𝓗]
              refine 𝒬 rfl fun i _ => by rw [𝒴]
            have hdiag_le : ∑ i : Fin (m + 1), x i * y i ≤ C :=
              (𝒰 fun i _ => by nlinarith [hx0 i, hy1 i]).trans hmem.1.2.1
            rw [𝔃]
            linarith
    · rw [𝒥 hmem]; exact bot_le
  have hnonneg_m : MeasurableSet {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} := by
    have : {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ => x i) ⁻¹' Set.Ici (0 : ℝ) := by ext x; simp
    exact this ▸ MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
  have hF_meas : Measurable F := by
    unfold F
    have hsm1 : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => ∑ i : Fin (m + 1), z.1 i) := 𝒿 𝒡 fun i _ => (measurable_pi_apply i).comp measurable_fst
    have hsm2 : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => ∑ i : Fin (m + 1), z.2 i) := 𝒿 𝒡 fun i _ => (measurable_pi_apply i).comp measurable_snd
    refine Measurable.mul ?_ ?_
    · exact ((measurable_const.indicator measurableSet_Icc).comp
        (𝒿 𝒡 fun i _ => measurable_pi_apply i) |>.indicator hnonneg_m).comp measurable_fst
    · have h1 : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * Y)))) (∑ i, z.2 i)) := by
        have hmem_m : MeasurableSet {z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | ∑ i, z.2 i ∈ Set.Ici A} :=
          measurableSet_Ici.preimage hsm2
        have hfn : Measurable (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * ∑ i, z.2 i)))) :=
          𝒱.comp (measurable_const.mul (𝓆.comp (hsm1.mul hsm2).neg))
        have heq : (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
            (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * Y)))) (∑ i, z.2 i)) =
            {z | ∑ i, z.2 i ∈ Set.Ici A}.indicator
              (fun z => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * ∑ i, z.2 i)))) := by
          ext z
          by_cases hz : ∑ i, z.2 i ∈ Set.Ici A
          · rw [𝒤 hz, 𝒤 (show z ∈ {z | ∑ i, z.2 i ∈ Set.Ici A} from hz)]
          · rw [𝒥 hz, 𝒥 (show z ∉ {z | ∑ i, z.2 i ∈ Set.Ici A} from hz)]
        rw [heq]; exact hfn.indicator hmem_m
      have heq2 : (fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
          {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}.indicator
            (fun y => (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * Y)))) (∑ i, y i)) z.2) =
          ((Prod.snd : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ) ⁻¹'
            {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}).indicator
            (fun z => (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-((∑ i, z.1 i) * Y)))) (∑ i, z.2 i)) := by
        ext z
        by_cases hz : z.2 ∈ {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i}
        · rw [𝒤 hz, 𝒤 (show z ∈ Prod.snd ⁻¹' {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i} from hz)]
        · rw [𝒥 hz, 𝒥 (show z ∉ Prod.snd ⁻¹' {y : Fin (m + 1) → ℝ | ∀ i, 0 ≤ y i} from hz)]
      rw [heq2]; exact h1.indicator (hnonneg_m.preimage measurable_snd)
  -- Bound the double lintegral via cubeMeas ≤ volume_pi and lintegral_simplex_sum TWICE!
  have hprod_le : (cubeMeas (m + 1)).prod (cubeMeas (m + 1)) ≤
      ((Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)).prod
       (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ))) := by
    have h1 : cubeMeas (m + 1) ≤ Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ) :=
      (cubeMeas_le_volume_pi (m + 1)).trans Measure.restrict_le_self
    exact Measure.prod_mono h1 h1
  have hdouble : ∫⁻ z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ), F z ∂((cubeMeas (m + 1)).prod (cubeMeas (m + 1))) ≤
      (𝒪 m : ℝ≥0∞)⁻¹ * 𝒜 (𝒝 (C / B) * 𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
    refine (lintegral_mono' hprod_le le_rfl).trans ?_
    rw [lintegral_prod _ hF_meas.aemeasurable]
    -- Inner integral over y using lintegral_simplex_sum m!
    have hinner : ∀ x : Fin (m + 1) → ℝ,
        ∫⁻ y : Fin (m + 1) → ℝ, F (x, y) ∂(Measure.pi fun _ : Fin (m + 1) => volume) =
        {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}.indicator
          (fun x => (Set.Icc B C).indicator
            (fun X => (𝒪 m : ℝ≥0∞)⁻¹ *
              ∫⁻ Y in Set.Ici (0 : ℝ),
                (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-(X * Y)))) Y * 𝒜 (Y ^ m)) (∑ i, x i)) x := by
      intro x
      dsimp only [F]
      rw [lintegral_const_mul _ (by
        exact (((𝒱.comp (measurable_const.mul (𝓆.comp
          (measurable_const.mul measurable_id |>.neg)))).indicator measurableSet_Ici).comp
          (𝒿 𝒡 fun i _ => measurable_pi_apply i)).indicator hnonneg_m)]
      rw [lintegral_simplex_sum m
        (fun Y => (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-((∑ i, x i) * Y)))) Y)
        ((𝒱.comp (measurable_const.mul (𝓆.comp
          (measurable_const.mul measurable_id |>.neg)))).indicator measurableSet_Ici)]
      by_cases hx : x ∈ {x : Fin (m + 1) → ℝ | ∀ i, 0 ≤ x i}
      · rw [𝒤 hx, 𝒤 hx]
        by_cases hX : ∑ i, x i ∈ Set.Icc B C
        · rw [𝒤 hX, 𝒤 hX, one_mul]
        · rw [𝒥 hX, 𝒥 hX, zero_mul]
      · rw [𝒥 hx, 𝒥 hx, zero_mul]
    simp_rw [hinner]
    -- Apply lintegral_simplex_sum m on x!
    let innerFn : ℝ → ℝ≥0∞ := (Set.Icc B C).indicator
      (fun X => (𝒪 m : ℝ≥0∞)⁻¹ *
        ∫⁻ Y in Set.Ici (0 : ℝ),
          (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-(X * Y)))) Y * 𝒜 (Y ^ m))
    have hinner_meas : Measurable innerFn := by
      refine Measurable.indicator ?_ measurableSet_Icc
      refine Measurable.const_mul ?_ _
      have hm_prod : Measurable (fun z : ℝ × ℝ =>
          (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-(z.1 * Y)))) z.2 * 𝒜 (z.2 ^ m)) := by
        have hmem_m : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Ici A} := measurableSet_Ici.preimage measurable_snd
        have heq : (fun z : ℝ × ℝ => (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-(z.1 * Y)))) z.2) =
            {z : ℝ × ℝ | z.2 ∈ Set.Ici A}.indicator (fun z => 𝒜 (𝒞 C * 𝒞 (-(z.1 * z.2)))) := by
          ext z
          by_cases hz : z.2 ∈ Set.Ici A
          · rw [𝒤 hz, 𝒤 (show z ∈ {z : ℝ × ℝ | z.2 ∈ Set.Ici A} from hz)]
          · rw [𝒥 hz, 𝒥 (show z ∉ {z : ℝ × ℝ | z.2 ∈ Set.Ici A} from hz)]
        refine Measurable.mul ?_ (𝒱.comp (measurable_snd.pow_const m))
        rw [heq]
        exact (𝒱.comp (measurable_const.mul
          (𝓆.comp (measurable_fst.mul measurable_snd).neg))).indicator hmem_m
      exact Measurable.lintegral_prod_right hm_prod
    rw [lintegral_simplex_sum m innerFn hinner_meas]
    gcongr
    -- Bound innerFn X * ofReal (X ^ m) for X ∈ [B, C]!
    have hX_bound : ∀ X ∈ Set.Ici (0 : ℝ),
        innerFn X * 𝒜 (X ^ m) ≤
          (Set.Icc B C).indicator
            (fun X => 𝒜 (X⁻¹) * 𝒜 (𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1))) X := by
      intro X _
      by_cases hX : X ∈ Set.Icc B C
      · simp only [innerFn, 𝒤 hX]
        have hXpos : 0 < X := lt_of_lt_of_le hB hX.1
        have hIci_sub : ∫⁻ Y in Set.Ici (0 : ℝ),
              (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-(X * Y)))) Y * 𝒜 (Y ^ m) = 𝒜 (𝒞 C) *
              ∫⁻ Y in Set.Ioi A, 𝒜 (Y ^ m * 𝒞 (-(X * Y))) := by
          have hrew : ∀ Y ∈ Set.Ici (0 : ℝ),
              (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C * 𝒞 (-(X * Y)))) Y * 𝒜 (Y ^ m) =
              (Set.Ici A).indicator (fun Y => 𝒜 (𝒞 C) * 𝒜 (Y ^ m * 𝒞 (-(X * Y)))) Y := by
            intro Y hY
            by_cases hYA : Y ∈ Set.Ici A
            · rw [𝒤 hYA, 𝒤 hYA,
                ← 𝒶 (mul_nonneg (𝓁 _) (𝓁 _)),
                ← 𝒶 (𝓁 _)]
              congr 1; ring
            · rw [𝒥 hYA, 𝒥 hYA, zero_mul]
          rw [setLIntegral_congr_fun measurableSet_Ici hrew, setLIntegral_indicator measurableSet_Ici]
          have hinter : Set.Ici A ∩ Set.Ici (0 : ℝ) = Set.Ici A :=
            Set.inter_eq_left.mpr (𝕒.mpr hA.le)
          have hm_ye : Measurable (fun Y : ℝ => 𝒜 (Y ^ m * 𝒞 (-(X * Y)))) :=
            𝒱.comp ((measurable_id.pow_const m).mul
              (𝓆.comp (measurable_const.mul measurable_id |>.neg)))
          rw [hinter, lintegral_const_mul _ hm_ye,
            Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        rw [hIci_sub]
        -- Substitute t = X * Y via lintegral_image_eq_lintegral_abs_deriv_mul!
        have hsub_t : 𝒜 (X ^ m) * ∫⁻ Y in Set.Ioi A, 𝒜 (Y ^ m * 𝒞 (-(X * Y))) = 𝒜 X⁻¹ * ∫⁻ t in Set.Ioi (X * A), 𝒜 (t ^ m * 𝒞 (-t)) := by
          have himg : (fun Y : ℝ => X * Y) '' Set.Ioi A = Set.Ioi (X * A) := by
            ext t; simp only [Set.mem_image, 𝕎]
            constructor
            · rintro ⟨Y, hY, rfl⟩; exact mul_lt_mul_of_pos_left hY hXpos
            · intro ht; exact ⟨t / X, (lt_div_iff₀' hXpos).mpr ht, mul_div_cancel₀ t hXpos.ne'⟩
          have hderiv : ∀ Y ∈ Set.Ioi A, HasDerivWithinAt (fun Y => X * Y) X (Set.Ioi A) Y := fun Y _ => by
            simpa using (hasDerivAt_id Y |>.const_mul X).hasDerivWithinAt
          have hinj : Set.InjOn (fun Y => X * Y) (Set.Ioi A) := fun _ _ _ _ h => mul_left_cancel₀ hXpos.ne' h
          have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
            (fun t => 𝒜 (t ^ m * 𝒞 (-t)))
          rw [himg, abs_of_pos hXpos] at hch
          have hm1 : Measurable (fun Y : ℝ => 𝒜 (Y ^ m * 𝒞 (-(X * Y)))) :=
            𝒱.comp ((measurable_id.pow_const m).mul
              (𝓆.comp (measurable_const.mul measurable_id |>.neg)))
          have hm2 : Measurable (fun Y : ℝ => 𝒜 X * 𝒜 ((X * Y) ^ m * 𝒞 (-(X * Y)))) :=
            measurable_const.mul (𝒱.comp
              (((measurable_const.mul measurable_id).pow_const m).mul
                (𝓆.comp (measurable_const.mul measurable_id |>.neg))))
          rw [hch, ← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2]
          refine setLIntegral_congr_fun measurableSet_Ioi fun Y hY => ?_
          have hY0 : 0 ≤ Y := (lt_trans hA hY).le
          rw [← 𝒶 (pow_nonneg hXpos.le m),
              ← 𝒶 hXpos.le,
              ← 𝒶 (inv_nonneg.mpr hXpos.le)]
          congr 1
          rw [mul_pow]
          field_simp [hXpos.ne']
        have hrearr : (𝒪 m : ℝ≥0∞)⁻¹ *
              (𝒜 (𝒞 C) * ∫⁻ Y in Set.Ioi A, 𝒜 (Y ^ m * 𝒞 (-(X * Y)))) * 𝒜 (X ^ m) = 𝒜 X⁻¹ * 𝒜 (𝒞 C) *
              ((𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (X * A), 𝒜 (t ^ m * 𝒞 (-t))) := by
          have h1 : (𝒪 m : ℝ≥0∞)⁻¹ *
                (𝒜 (𝒞 C) * ∫⁻ Y in Set.Ioi A, 𝒜 (Y ^ m * 𝒞 (-(X * Y)))) * 𝒜 (X ^ m) =
              (𝒪 m : ℝ≥0∞)⁻¹ * 𝒜 (𝒞 C) *
                (𝒜 (X ^ m) * ∫⁻ Y in Set.Ioi A, 𝒜 (Y ^ m * 𝒞 (-(X * Y)))) := by ring
          rw [h1, hsub_t, Measure.restrict_congr_set Ioi_ae_eq_Ici]
          ring
        rw [hrearr]
        have hXA_ge : (1 + u) * ((m + 1 : ℕ) : ℝ) ≤ X * A := by
          calc (1 + u) * ((m + 1 : ℕ) : ℝ) ≤ A * B := hAB
            _ = B * A := mul_comm A B
            _ ≤ X * A := mul_le_mul_of_nonneg_right hX.1 hA.le
        have htail : (𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (X * A), 𝒜 (t ^ m * 𝒞 (-t)) ≤ 𝒜 (((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
          have hmono := lintegral_mono_set (𝕒.mpr hXA_ge)
            (μ := volume) (f := fun t => 𝒜 (t ^ m * 𝒞 (-t)))
          have hlam0 : 0 < u / (1 + u) := div_pos hu (by linarith)
          have hlam1 : u / (1 + u) < 1 := by rw [div_lt_one (by linarith)]; linarith
          refine (mul_le_mul_of_nonneg_left hmono bot_le).trans ?_
          refine (gamma_tail_bound m (by positivity) hlam0 hlam1).trans_eq ?_
          congr 1
          have h1mu : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
          have hexp_arg : -(u / (1 + u) * ((1 + u) * ((m + 1 : ℕ) : ℝ))) = ((m + 1 : ℕ) : ℝ) * (-u) := by
            field_simp [(by linarith : 1 + u ≠ 0)]
          rw [h1mu, hexp_arg, 𝔙, mul_pow, one_div, inv_pow, div_inv_eq_mul, mul_comm]
        calc 𝒜 X⁻¹ * 𝒜 (𝒞 C) *
              ((𝒪 m : ℝ≥0∞)⁻¹ * ∫⁻ t in Set.Ici (X * A), 𝒜 (t ^ m * 𝒞 (-t)))
            ≤ 𝒜 X⁻¹ * 𝒜 (𝒞 C) * 𝒜 (((1 + u) * 𝒞 (-u)) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left htail bot_le
          _ = 𝒜 X⁻¹ * 𝒜 (𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
              rw [mul_assoc, ← 𝒶 (𝓁 _)]
      · simp [innerFn, 𝒥 hX]
    calc ∫⁻ X in Set.Ici (0 : ℝ), innerFn X * 𝒜 (X ^ m)
        ≤ ∫⁻ X in Set.Ici (0 : ℝ), (Set.Icc B C).indicator
            (fun X => 𝒜 X⁻¹ * 𝒜 (𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1))) X :=
          setLIntegral_mono' measurableSet_Ici hX_bound
      _ ≤ ∫⁻ X : ℝ, (Set.Icc B C).indicator
            (fun X => 𝒜 X⁻¹ * 𝒜 (𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1))) X :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = (∫⁻ X in Set.Ioc B C, 𝒜 X⁻¹) * 𝒜 (𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
          have hm_inv : Measurable (fun X : ℝ => 𝒜 X⁻¹) :=
            𝒱.comp measurable_inv
          rw [lintegral_indicator measurableSet_Icc,
            lintegral_mul_const _ hm_inv,
            Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ = 𝒜 (𝒝 (C / B) * 𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
          have hlog_int : ∫⁻ X in Set.Ioc B C, 𝒜 X⁻¹ = 𝒜 (𝒝 (C / B)) := by
            have hint : IntervalIntegrable (fun X : ℝ => X⁻¹) volume B C :=
              intervalIntegral.intervalIntegrable_inv (fun X hX => by
                have : B ≤ X := by rw [Set.uIcc_of_le hBC.le] at hX; exact hX.1
                linarith) continuousOn_id
            have hval : ∫ X in B..C, X⁻¹ = 𝒝 (C / B) := integral_inv_of_pos hB (lt_trans hB hBC)
            rw [← hval, intervalIntegral.integral_of_le hBC.le]
            rw [ofReal_integral_eq_lintegral_ofReal
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hBC.le).mp hint)]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hX
            exact inv_nonneg.mpr (lt_trans hB hX.1).le
          rw [hlog_int, ← 𝒶 (𝓓 ((one_le_div hB).mpr hBC.le))]
          congr 1; ring
  have hfac_cancel : (𝒪 (m + 1) : ℝ≥0∞) * (𝒪 m : ℝ≥0∞)⁻¹ = ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [𝔑, 𝓩, mul_assoc, 𝔖 (𝓚.mpr (𝔄 m)) (𝓐 _),
      mul_one]
  calc profMeas (m + 1) {ω : ProfSpace (m + 1) | B ≤ matchedX ω ∧ matchedX ω ≤ C ∧ A ≤ matchedY ω}
      ≤ (𝒪 (m + 1) : ℝ≥0∞) * ((𝒪 m : ℝ≥0∞)⁻¹ * 𝒜 (𝒝 (C / B) * 𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1))) :=
        hunion.trans (mul_le_mul_of_nonneg_left ((lintegral_mono hpt).trans hdouble) bot_le)
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * 𝒜 (𝒝 (C / B) * 𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
        rw [← mul_assoc, hfac_cancel]
    _ = 𝒜 (((m + 1 : ℕ) : ℝ) * 𝒝 (C / B) * 𝒞 C * ((1 + u) * 𝒞 (-u)) ^ (m + 1)) := by
        rw [← 𝓊 (m + 1), ← 𝒶 (𝒲 _)]
        congr 1; ring

private lemma err_lower_tail_eventually (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ k : ℕ in atTop,
      let n : ℝ := ((k + 2 : ℕ) : ℝ)
      let B : ℝ := (1 - ε) * 𝒝 n
      𝒝 n * (n * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B)))) ≤ ε / 6 := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let M : ℕ := 𝕍 (4 / ε) + 1
  have hM_eps : (4 : ℝ) < (M : ℝ) * ε := by
    have h1 : 4 / ε ≤ (𝕍 (4 / ε) : ℝ) := Nat.le_ceil _
    have h2 : 4 ≤ (𝕍 (4 / ε) : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    have h3 : (M : ℝ) = (𝕍 (4 / ε) : ℝ) + 1 := by simp [M]
    nlinarith
  have hpow_lim : Tendsto (fun k : ℕ =>
      (((𝒪 M : ℝ) * 2 ^ M) / (((k + 2 : ℕ) : ℝ) ^ ((M : ℝ) * ε - 4)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < (M : ℝ) * ε - 4)).comp hnat)
  filter_upwards [hnat.eventually_gt_atTop (4 : ℝ),
      hpow_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with k hk4 hkpow
  dsimp only
  set n : ℝ := ((k + 2 : ℕ) : ℝ)
  set B : ℝ := (1 - ε) * 𝒝 n
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < 𝒝 n := 𝓴 (by linarith)
  have hlog_le_n : 𝒝 n ≤ n := by linarith [𝒺 hn_pos]
  have hB_le : B ≤ n := by nlinarith
  have hexpB : 𝒞 B = n ^ (1 - ε) := by
    rw [𝕈 hn_pos]; congr 1; ring
  have hexpB_le : 𝒞 B ≤ n := by
    rw [hexpB]
    calc n ^ (1 - ε) ≤ n ^ (1 : ℝ) := 𝖉 (by linarith) (by linarith)
      _ = n := 𝕝 n
  have harg_ge : (1 / 2 : ℝ) * n ^ ε ≤ ((k + 1 : ℕ) : ℝ) * 𝒞 (-B) := by
    have hk1_ge : n / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = n - 1 := by simp only [n]; push_cast; ring
      linarith
    have hexp_negB : 𝒞 (-B) = n ^ (ε - 1) := by
      rw [𝕈 hn_pos]; congr 1; ring
    rw [hexp_negB]
    calc (1 / 2 : ℝ) * n ^ ε = (n / 2) * n ^ (ε - 1) := by
          have : n ^ (1 : ℝ) * n ^ (ε - 1) = n ^ ε := by rw [← 𝔇 hn_pos]; ring_nf
          rw [𝕝] at this
          linarith [show (n / 2) * n ^ (ε - 1) = (1 / 2) * (n * n ^ (ε - 1)) by ring]
      _ ≤ ((k + 1 : ℕ) : ℝ) * n ^ (ε - 1) := mul_le_mul_of_nonneg_right hk1_ge (𝔯 hn_pos.le _)
  have hexp_neg_le : 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B))) ≤
      (𝒪 M : ℝ) * 2 ^ M / n ^ ((M : ℝ) * ε) := by
    have hx_pos : 0 < (1 / 2 : ℝ) * n ^ ε := by positivity
    have h1 : 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B))) ≤ 𝒞 (-((1 / 2 : ℝ) * n ^ ε)) :=
      𝓭.mpr (by linarith)
    have h2 : ((1 / 2 : ℝ) * n ^ ε) ^ M / (𝒪 M : ℝ) ≤ 𝒞 ((1 / 2 : ℝ) * n ^ ε) := 𝔳 _ hx_pos.le M
    have h3 : 𝒞 (-((1 / 2 : ℝ) * n ^ ε)) ≤ (𝒪 M : ℝ) / ((1 / 2 : ℝ) * n ^ ε) ^ M := by
      rw [𝕂, inv_eq_one_div, div_le_div_iff₀ (𝔪 _) (pow_pos hx_pos M)]
      rw [div_le_iff₀ (by exact_mod_cast 𝕘 M : (0 : ℝ) < 𝒪 M)] at h2
      linarith
    refine h1.trans (h3.trans_eq ?_)
    rw [mul_pow, ← 𝔔 (n ^ ε), ← 𝖈 hn_pos.le, mul_comm ε (M : ℝ)]
    have hne : n ^ ((M : ℝ) * ε) ≠ 0 := (𝓥 hn_pos _).ne'
    field_simp [hne]
    rw [← mul_pow]; norm_num
  have hpre_le : 𝒝 n * (n * B * 𝒞 B) ≤ n ^ (4 : ℝ) := by
    have h4 : n ^ (4 : ℝ) = n * n * n * n := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, 𝔔]; ring
    rw [h4]
    have h1 : 𝒝 n * n ≤ n * n := mul_le_mul_of_nonneg_right hlog_le_n hn_pos.le
    have h2 : B * 𝒞 B ≤ n * n := mul_le_mul hB_le hexpB_le (𝓁 _) hn_pos.le
    nlinarith [mul_nonneg hlog_pos.le hn_pos.le, mul_nonneg (show 0 ≤ B by nlinarith) (𝓁 B)]
  calc 𝒝 n * (n * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B))))
      = (𝒝 n * (n * B * 𝒞 B)) * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B))) := by ring
    _ ≤ n ^ (4 : ℝ) * ((𝒪 M : ℝ) * 2 ^ M / n ^ ((M : ℝ) * ε)) :=
        mul_le_mul hpre_le hexp_neg_le (𝓁 _) (𝔯 hn_pos.le _)
    _ = (𝒪 M : ℝ) * 2 ^ M / n ^ ((M : ℝ) * ε - 4) := by
        have hsub : n ^ ((M : ℝ) * ε) = n ^ (4 : ℝ) * n ^ ((M : ℝ) * ε - 4) := by
          rw [← 𝔇 hn_pos]; congr 1; ring
        rw [hsub]
        have hne1 : n ^ (4 : ℝ) ≠ 0 := (𝓥 hn_pos _).ne'
        have hne2 : n ^ ((M : ℝ) * ε - 4) ≠ 0 := (𝓥 hn_pos _).ne'
        field_simp [hne1, hne2]
    _ ≤ ε / 6 := hkpow.le

private lemma err_markov_eventually (ε : ℝ) (hε0 : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      let n : ℝ := ((k + 2 : ℕ) : ℝ)
      𝒝 n * ((1 + 𝒝 n) / 𝒨 n) ≤ ε / 6 := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    𝓹.comp hnat
  have hlim : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ) * ((1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / 𝒨 ((k + 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h8 : Tendsto (fun k : ℕ => (128 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat)
    refine squeeze_zero' ?_ ?_ h8
    · filter_upwards [hnat.eventually_gt_atTop (4 : ℝ)] with k hk
      have : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by linarith)
      positivity
    · filter_upwards [hlog_inf.eventually_gt_atTop (1 : ℝ), hnat.eventually_gt_atTop (4 : ℝ)] with k hklog hk4
      set n : ℝ := ((k + 2 : ℕ) : ℝ)
      have hn_pos : 0 < n := by linarith
      have hrp_pos : 0 < n ^ (1 / 8 : ℝ) := 𝓥 hn_pos _
      have hlog_le : 𝒝 n ≤ 8 * n ^ (1 / 8 : ℝ) := by
        have h := 𝒺 hrp_pos
        rw [𝔷 hn_pos] at h; linarith
      have h1 : 𝒝 n * (1 + 𝒝 n) ≤ 2 * (𝒝 n) ^ 2 := by nlinarith
      have h2 : (𝒝 n) ^ 2 ≤ 64 * n ^ (1 / 4 : ℝ) := by
        have hsq : (n ^ (1 / 8 : ℝ)) ^ 2 = n ^ (1 / 4 : ℝ) := by
          rw [sq, ← 𝔇 hn_pos]; norm_num
        have hlog_nn : 0 ≤ 𝒝 n := by linarith
        have hsq2 : (𝒝 n) ^ 2 ≤ (8 * n ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        rw [mul_pow, hsq] at hsq2
        linarith
      have hrp4_pos : 0 < n ^ (1 / 4 : ℝ) := 𝓥 hn_pos _
      have hsq_sqrt : n ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) = 𝒨 n := by
        rw [← 𝔇 hn_pos, 𝓬]; norm_num
      calc 𝒝 n * ((1 + 𝒝 n) / 𝒨 n)
          = (𝒝 n * (1 + 𝒝 n)) / 𝒨 n := by ring
        _ ≤ (128 * n ^ (1 / 4 : ℝ)) / 𝒨 n :=
            div_le_div_of_nonneg_right (by linarith) (𝔘 _)
        _ = 128 / n ^ (1 / 4 : ℝ) := by
            rw [← hsq_sqrt, mul_div_mul_right _ _ hrp4_pos.ne']
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with k hk
  exact hk.le

private lemma err_upper_tail_eventually (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ k : ℕ in atTop,
      let n : ℝ := ((k + 2 : ℕ) : ℝ)
      let B : ℝ := (1 - ε) * 𝒝 n
      𝒝 n * (n * 𝒝 (𝒨 n / B) * 𝒞 (𝒨 n) *
        ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ (k + 2)) ≤ ε / 6 := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    𝓹.comp hnat
  have hsqrt_inf : Tendsto (fun k : ℕ => 𝒨 ((k + 2 : ℕ) : ℝ)) atTop atTop := by
    have : 𝒨 = fun x => x ^ (1 / 2 : ℝ) := funext 𝓬
    rw [this]; exact (tendsto_rpow_atTop (by norm_num)).comp hnat
  have hu_pos : 0 < ε / 2 := by linarith
  have hrho_pos : 0 < (1 + ε / 2) * 𝒞 (-(ε / 2)) := by positivity
  have hrho_lt1 : (1 + ε / 2) * 𝒞 (-(ε / 2)) < 1 := by
    have hlt : 1 + ε / 2 < 𝒞 (ε / 2) := by linarith [𝖎 hu_pos.ne']
    rw [𝕂]
    exact (mul_inv_lt_iff₀ (𝔪 _)).mpr (by linarith)
  set c0 : ℝ := -𝒝 ((1 + ε / 2) * 𝒞 (-(ε / 2)))
  have hc0_pos : 0 < c0 := neg_pos.mpr (𝖋 hrho_pos hrho_lt1)
  have hlim_n : Tendsto (fun k : ℕ => (24 : ℝ) / ((c0 / 2) ^ 4 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hnat.const_mul_atTop (by positivity : 0 < (c0 / 2) ^ 4))
  filter_upwards [hnat.eventually_gt_atTop (16 : ℝ),
      hlog_inf.eventually_gt_atTop (2 : ℝ),
      hsqrt_inf.eventually_gt_atTop (2 / c0 + 4),
      hlim_n.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with k hk16 hklog hksq hklim
  dsimp only
  set n : ℝ := ((k + 2 : ℕ) : ℝ)
  set B : ℝ := (1 - ε) * 𝒝 n
  have hn_pos : 0 < n := by linarith
  have hB_ge1 : 1 ≤ B := by nlinarith
  have hlog_le_n : 𝒝 n ≤ n := by linarith [𝒺 hn_pos]
  have hlog_rat_le : 𝒝 (𝒨 n / B) ≤ n := by
    have h1 : 𝒨 n / B ≤ n := by
      have hsq_le : 𝒨 n ≤ n := by
        rw [𝕓 hn_pos.le]; nlinarith
      exact (div_le_self (𝔘 _) hB_ge1).trans hsq_le
    have hpos : 0 < 𝒨 n / B := by positivity
    exact (𝒺 hpos).trans (by linarith)
  have hrho_pow : ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ (k + 2) = 𝒞 (-(c0 * n)) := by
    rw [← 𝕡 hrho_pos, ← 𝔙]
    congr 1; simp only [c0, n]; ring
  have hexp_comb : 𝒞 (𝒨 n) * 𝒞 (-(c0 * n)) ≤ 𝒞 (-((c0 / 2) * n)) := by
    rw [← 𝔫]
    apply 𝓭.mpr
    have hsq_sq : 𝒨 n * 𝒨 n = n := 𝔀 hn_pos.le
    have h1 : 𝒨 n ≤ (c0 / 2) * n := by
      have : 2 / c0 ≤ 𝒨 n := by linarith
      have : 1 ≤ (c0 / 2) * 𝒨 n := by
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c0 / 2)
        have hcan : (c0 / 2) * (2 / c0) = 1 := by field_simp [hc0_pos.ne']
        linarith
      nlinarith [𝔘 n]
    linarith
  have hexp_dec : 𝒞 (-((c0 / 2) * n)) ≤ 24 / ((c0 / 2) * n) ^ 4 := by
    have hpos : 0 < (c0 / 2) * n := by positivity
    have h1 := 𝔳 ((c0 / 2) * n) hpos.le 4
    have hfac : (𝒪 4 : ℝ) = 24 := by norm_num [𝒪]
    rw [hfac] at h1
    rw [𝕂, inv_eq_one_div, div_le_div_iff₀ (𝔪 _) (pow_pos hpos 4)]
    linarith
  have hpre_le : 𝒝 n * (n * 𝒝 (𝒨 n / B)) ≤ n ^ 3 := by
    have h1 : 𝒝 n * n ≤ n * n := mul_le_mul_of_nonneg_right hlog_le_n hn_pos.le
    have h2 : 𝒝 n * (n * 𝒝 (𝒨 n / B)) ≤ 𝒝 n * (n * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_rat_le hn_pos.le) (by linarith)
    nlinarith
  calc 𝒝 n * (n * 𝒝 (𝒨 n / B) * 𝒞 (𝒨 n) *
          ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ (k + 2))
      = (𝒝 n * (n * 𝒝 (𝒨 n / B))) * (𝒞 (𝒨 n) * 𝒞 (-(c0 * n))) := by
        rw [hrho_pow]; ring
    _ ≤ n ^ 3 * (𝒞 (𝒨 n) * 𝒞 (-(c0 * n))) :=
        mul_le_mul_of_nonneg_right hpre_le (by positivity)
    _ ≤ n ^ 3 * (24 / ((c0 / 2) * n) ^ 4) :=
        mul_le_mul_of_nonneg_left (hexp_comb.trans hexp_dec) (by positivity)
    _ = 24 / ((c0 / 2) ^ 4 * n) := by
        rw [mul_pow]; field_simp [hn_pos.ne', hc0_pos.ne']
    _ ≤ ε / 6 := hklim.le

private lemma avg_totalManRanks_eventually (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ k : ℕ in atTop, 𝒝 ((k + 2 : ℕ) : ℝ) * avg (totalManRanks (n := k + 2)) / (((k + 2 : ℕ) : ℝ) ^ 2) ≤
        1 + 3 * ε := by
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    𝓹.comp hnat
  have hlog_div_sqrt : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ) / 𝒨 ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ => (4 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat)
    refine squeeze_zero (fun k => ?_) (fun k => ?_) h4
    · have : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
      positivity
    · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hrp_pos : 0 < ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := 𝓥 hn_pos _
      have hlog_le : 𝒝 ((k + 2 : ℕ) : ℝ) ≤ 4 * ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h := 𝒺 hrp_pos
        rw [𝔷 hn_pos] at h; linarith
      have hrp_sq : ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 𝒨 ((k + 2 : ℕ) : ℝ) := by
        rw [← 𝔇 hn_pos, 𝓬]; norm_num
      calc 𝒝 ((k + 2 : ℕ) : ℝ) / 𝒨 ((k + 2 : ℕ) : ℝ)
          ≤ (4 * ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / 𝒨 ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le (𝔘 _)
        _ = 4 / ((k + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← hrp_sq, mul_div_mul_right _ _ hrp_pos.ne']
  have hu_pos : 0 < ε / 2 := by linarith
  filter_upwards [hnat.eventually_gt_atTop (16 : ℝ),
      hlog_inf.eventually_gt_atTop (4 / ε + 4),
      hlog_div_sqrt.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)),
      err_lower_tail_eventually ε hε0 hε1,
      err_markov_eventually ε hε0,
      err_upper_tail_eventually ε hε0 hε1] with k hk16 hklog hkls h1 h2 h3
  set n : ℕ := k + 2
  have hn : 2 ≤ n := by omega
  have hn_r : (16 : ℝ) < (n : ℝ) := hk16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < 𝒝 (n : ℝ) := 𝓴 (by linarith)
  set B : ℝ := (1 - ε) * 𝒝 (n : ℝ)
  set A : ℝ := (1 + 2 * ε) * (n : ℝ) / 𝒝 (n : ℝ)
  have hB_pos : 0 < B := by nlinarith
  have hA_pos : 0 < A := by positivity
  have hBC : B < 𝒨 (n : ℝ) := by
    have h1' : 𝒝 (n : ℝ) < (1 / 2) * 𝒨 (n : ℝ) :=
      (div_lt_iff₀ (𝔆.mpr hn_pos)).mp hkls
    nlinarith
  have hAB : (1 + ε / 2) * (n : ℝ) ≤ A * B := by
    have heq : A * B = (1 + 2 * ε) * (1 - ε) * (n : ℝ) := by
      simp only [A, B]; field_simp [hlog_pos.ne']
    rw [heq]
    have hquad : 1 + ε / 2 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
    exact mul_le_mul_of_nonneg_right hquad hn_pos.le
  have : IsProbabilityMeasure (profMeas n) := profMeas_isProb n
  -- Pointwise decomposition of matchedY ≤ A + n * (1_{X ≤ B} + 1_{√n < X} + 1_{B ≤ X ≤ √n ∧ A ≤ Y})
  let E1 : Set (ProfSpace n) := {ω | matchedX ω ≤ B}
  let E2 : Set (ProfSpace n) := {ω | 𝒨 (n : ℝ) < matchedX ω}
  let E3 : Set (ProfSpace n) := {ω | B ≤ matchedX ω ∧ matchedX ω ≤ 𝒨 (n : ℝ) ∧ A ≤ matchedY ω}
  have hE1m : MeasurableSet E1 := measurableSet_le (matchedX_measurable n) measurable_const
  have hE2m : MeasurableSet E2 := measurableSet_lt measurable_const (matchedX_measurable n)
  have hE3m : MeasurableSet E3 :=
    (measurableSet_le measurable_const (matchedX_measurable n)).inter
      ((measurableSet_le (matchedX_measurable n) measurable_const).inter
        (measurableSet_le measurable_const (matchedY_measurable n)))
  have hY_le_n : ∀ ω : ProfSpace n, matchedY ω ≤ (n : ℝ) := by
    intro ω
    by_cases hcell : ω ∈ ⋃ p : Profile n, profCell p
    · rcases 𝓔.mp hcell with ⟨p, hp⟩
      rw [matchedY_on_profCell hp]
      calc ∑ j : Fin n, (ω ((partner p).symm j, j)).2
          ≤ ∑ _j : Fin n, (1 : ℝ) := 𝒰 fun j _ => (hp.2 j).1 ((partner p).symm j) |>.2.le
        _ = (n : ℝ) := by simp
    · have h0 : matchedY ω = 0 := by
        unfold matchedY
        refine 𝔨 fun p _ => 𝒥 (fun hp => hcell (𝓔.mpr ⟨p, hp⟩)) _
      rw [h0]; exact hn_pos.le
  have hpt_Y : ∀ ω : ProfSpace n, 𝒜 (matchedY ω) ≤ 𝒜 A + 𝒜 (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω + 𝒜 (n : ℝ) * E2.indicator (fun _ => (1 : ℝ≥0∞)) ω + 𝒜 (n : ℝ) * E3.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hA_le : A ≤ matchedY ω
    · have hle : 𝒜 (matchedY ω) ≤ 𝒜 (n : ℝ) := 𝓒 (hY_le_n ω)
      by_cases h1' : matchedX ω ≤ B
      · have h1m : E1.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := 𝒤 h1' (fun _ => 1)
        rw [h1m, mul_one]
        exact hle.trans (le_add_self.trans (le_self_add.trans le_self_add))
      · by_cases h2' : 𝒨 (n : ℝ) < matchedX ω
        · have h2m : E2.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := 𝒤 h2' (fun _ => 1)
          rw [h2m, mul_one]
          exact hle.trans (le_add_self.trans le_self_add)
        · have h3' : ω ∈ E3 := ⟨le_of_not_ge h1', le_of_not_gt h2', hA_le⟩
          have h3m : E3.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := 𝒤 h3' (fun _ => 1)
          rw [h3m, mul_one]
          exact hle.trans le_add_self
    · have hle : 𝒜 (matchedY ω) ≤ 𝒜 A := 𝓒 (le_of_not_ge hA_le)
      exact hle.trans (le_self_add.trans (le_self_add.trans le_self_add))
  -- Integrate hpt_Y over profMeas n!
  have hmarkov : profMeas n E2 ≤ 𝒜 ((1 + 𝒝 (n : ℝ)) / 𝒨 (n : ℝ)) := by
    have hsub : E2 ⊆ {ω : ProfSpace n | 𝒜 (𝒨 (n : ℝ)) ≤ 𝒜 (matchedX ω)} :=
      fun ω hω => 𝓒 hω.le
    have hmk := mul_meas_ge_le_lintegral₀ (μ := profMeas n)
      (𝒱.comp (matchedX_measurable n)).aemeasurable
      (𝒜 (𝒨 (n : ℝ)))
    dsimp only [𝔡] at hmk
    rw [lintegral_matchedX] at hmk
    have hX_le : 𝒜 (avg (totalProposals (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤ 𝒜 (1 + 𝒝 (n : ℝ)) := by
      apply 𝓒
      have hcc := avg_totalProposals_le (n := n) (by omega)
      calc avg (totalProposals (n := n)) / ((n + 1 : ℕ) : ℝ)
          ≤ ((n : ℝ) * (1 + 𝒝 (n : ℝ))) / ((n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcc (by positivity)
        _ ≤ 1 + 𝒝 (n : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            nlinarith
    have hsq_pos : 0 < 𝒨 (n : ℝ) := 𝔆.mpr hn_pos
    have hsq_ne0 : 𝒜 (𝒨 (n : ℝ)) ≠ 0 := (𝕳.mpr hsq_pos).ne'
    have hsq_top : 𝒜 (𝒨 (n : ℝ)) ≠ ⊤ := 𝕵
    have h1' : 𝒜 (𝒨 (n : ℝ)) * profMeas n E2 ≤ 𝒜 (1 + 𝒝 (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans (hmk.trans hX_le)
    rw [𝓾 hsq_pos, 𝕸 (Or.inl hsq_ne0) (Or.inl hsq_top), mul_comm]
    exact h1'
  have hE1_le := profMeas_matchedX_le hn hB_pos
  have hE3_le := profMeas_matchedY_ge hn hB_pos hBC hA_pos hu_pos hAB
  have hint_Y : 𝒜 (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤ 𝒜 A + 𝒜 (n : ℝ) * profMeas n E1 + 𝒜 (n : ℝ) * profMeas n E2 + 𝒜 (n : ℝ) * profMeas n E3 := by
    rw [← lintegral_matchedY]
    refine (lintegral_mono hpt_Y).trans_eq ?_
    have hm1 : Measurable (fun ω : ProfSpace n => 𝒜 (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      (measurable_const.indicator hE1m).const_mul _
    have hm2 : Measurable (fun ω : ProfSpace n => 𝒜 (n : ℝ) * E2.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      (measurable_const.indicator hE2m).const_mul _
    have hm3 : Measurable (fun ω : ProfSpace n => 𝒜 (n : ℝ) * E3.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      (measurable_const.indicator hE3m).const_mul _
    have hm01 : Measurable (fun ω : ProfSpace n => 𝒜 A + 𝒜 (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      measurable_const.add hm1
    have hm012 : Measurable (fun ω : ProfSpace n => 𝒜 A + 𝒜 (n : ℝ) * E1.indicator (fun _ => (1 : ℝ≥0∞)) ω + 𝒜 (n : ℝ) * E2.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
      hm01.add hm2
    rw [lintegral_add_left hm012, lintegral_add_left hm01, lintegral_add_left measurable_const]
    simp only [lintegral_const, Measure.restrict_apply_univ, measure_univ, one_mul, mul_one,
      lintegral_const_mul _ (measurable_const.indicator hE1m),
      lintegral_const_mul _ (measurable_const.indicator hE2m),
      lintegral_const_mul _ (measurable_const.indicator hE3m),
      lintegral_indicator hE1m, lintegral_indicator hE2m, lintegral_indicator hE3m]
  have hreal_Y : avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ) ≤
      A + (n : ℝ) * ((n : ℝ) * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B)))) +
          (n : ℝ) * ((1 + 𝒝 (n : ℝ)) / 𝒨 (n : ℝ)) +
          (n : ℝ) * ((n : ℝ) * 𝒝 (𝒨 (n : ℝ) / B) * 𝒞 (𝒨 (n : ℝ)) *
            ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ n) := by
    have hbound : 𝒜 (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤ 𝒜 (A +
          (n : ℝ) * ((n : ℝ) * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B)))) +
          (n : ℝ) * ((1 + 𝒝 (n : ℝ)) / 𝒨 (n : ℝ)) +
          (n : ℝ) * ((n : ℝ) * 𝒝 (𝒨 (n : ℝ) / B) * 𝒞 (𝒨 (n : ℝ)) *
            ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ n)) := by
      have hnn1 : 0 ≤ (n : ℝ) * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B))) := by positivity
      have hnn2 : 0 ≤ (1 + 𝒝 (n : ℝ)) / 𝒨 (n : ℝ) := by positivity
      have hnn3 : 0 ≤ (n : ℝ) * 𝒝 (𝒨 (n : ℝ) / B) * 𝒞 (𝒨 (n : ℝ)) *
          ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ n := by
        have h1' : 0 ≤ 𝒝 (𝒨 (n : ℝ) / B) := 𝓓 ((one_le_div hB_pos).mpr hBC.le)
        positivity
      rw [𝔦 (by positivity) (by positivity), 𝔦 (by positivity) (by positivity), 𝔦 hA_pos.le (by positivity), 𝒶 hn_pos.le, 𝒶 hn_pos.le, 𝒶 hn_pos.le]
      exact hint_Y.trans (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE1_le bot_le))
        (mul_le_mul_of_nonneg_left hmarkov bot_le))
        (mul_le_mul_of_nonneg_left hE3_le bot_le))
    exact (𝕶 (by
      have h1' : 0 ≤ 𝒝 (𝒨 (n : ℝ) / B) := 𝓓 ((one_le_div hB_pos).mpr hBC.le)
      positivity)).mp hbound
  -- Multiply by ((n + 1) * log n) / n^2!
  have hratio_le : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 + ε / 4 := by
    rw [div_le_iff₀ hn_pos]
    have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have : 4 / ε < (n : ℝ) := by linarith [𝒺 hn_pos]
    have : 4 < (n : ℝ) * ε := (div_lt_iff₀ hε0).mp this
    nlinarith
  have hmul_log : 𝒝 (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) ≤
      1 + 2 * ε + ε / 2 := by
    have hstep := mul_le_mul_of_nonneg_left hreal_Y (div_nonneg hlog_pos.le hn_pos.le)
    have hA_term : 𝒝 (n : ℝ) / (n : ℝ) * A = 1 + 2 * ε := by
      simp only [A]; field_simp [hn_pos.ne', hlog_pos.ne']
    have h1' : 𝒝 (n : ℝ) / (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B))))) = 𝒝 (n : ℝ) * ((n : ℝ) * B * 𝒞 B * 𝒞 (-(((k + 1 : ℕ) : ℝ) * 𝒞 (-B)))) := by
      field_simp [hn_pos.ne']
    have h2' : 𝒝 (n : ℝ) / (n : ℝ) * ((n : ℝ) * ((1 + 𝒝 (n : ℝ)) / 𝒨 (n : ℝ))) = 𝒝 (n : ℝ) * ((1 + 𝒝 (n : ℝ)) / 𝒨 (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have h3' : 𝒝 (n : ℝ) / (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * 𝒝 (𝒨 (n : ℝ) / B) * 𝒞 (𝒨 (n : ℝ)) *
          ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ n)) = 𝒝 (n : ℝ) * ((n : ℝ) * 𝒝 (𝒨 (n : ℝ) / B) * 𝒞 (𝒨 (n : ℝ)) *
          ((1 + ε / 2) * 𝒞 (-(ε / 2))) ^ n) := by
      field_simp [hn_pos.ne']
    rw [mul_add, mul_add, mul_add, hA_term, h1', h2', h3'] at hstep
    linarith
  have hfinal_eq : 𝒝 (n : ℝ) * avg (totalManRanks (n := n)) / ((n : ℝ) ^ 2) =
      (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (𝒝 (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ))) := by
    have hnp1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_pos.ne', hnp1_ne]
  rw [hfinal_eq]
  have hnn_avg : 0 ≤ 𝒝 (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)) := by
    have h1' : 0 ≤ avg (totalManRanks (n := n)) :=
      div_nonneg (𝒸 fun p _ => 𝒸 fun j _ => 𝒲 _) (𝒲 _)
    positivity
  calc (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        (𝒝 (n : ℝ) / (n : ℝ) * (avg (totalManRanks (n := n)) / ((n + 1 : ℕ) : ℝ)))
      ≤ (1 + ε / 4) * (1 + 2 * ε + ε / 2) :=
        mul_le_mul hratio_le hmul_log hnn_avg (by linarith)
    _ ≤ 1 + 3 * ε := by nlinarith

private lemma main_H3 : OMA.R_mo_373240_R1.H3 := by
  intro c hc δ hδ
  have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hlog_inf : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    𝓹.comp hnat
  have hlog_div_n : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => (2 : ℝ) / 𝒨 ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hsr : Tendsto 𝒨 atTop atTop := by
        have : 𝒨 = fun x => x ^ (1 / 2 : ℝ) := funext 𝓬
        rw [this]; exact tendsto_rpow_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop (hsr.comp hnat)
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hsq
    · have : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
      positivity
    · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsr_pos : (0 : ℝ) < 𝒨 ((k + 2 : ℕ) : ℝ) := 𝔆.mpr hn_pos
      have hlog_le : 𝒝 ((k + 2 : ℕ) : ℝ) ≤ 2 * 𝒨 ((k + 2 : ℕ) : ℝ) := by
        have h := 𝒺 hsr_pos
        rw [𝔶 hn_pos.le] at h; linarith
      have hsq2 : 𝒨 ((k + 2 : ℕ) : ℝ) * 𝒨 ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := 𝔀 hn_pos.le
      calc 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
          ≤ (2 * 𝒨 ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = 2 / 𝒨 ((k + 2 : ℕ) : ℝ) := by field_simp [hn_pos.ne', hsr_pos.ne']; linarith
  -- Choose small η ∈ (0, 1/8) so that (3/16 * exp(-2c) - δ) * (4/3 + η) ≤ (exp(-2c) - η) * (1/2 - η)^2
  set E : ℝ := 𝒞 (-(2 * c))
  have hE_pos : 0 < E := 𝔪 _
  have hE_le1 : E ≤ 1 := 𝔧.mpr (by linarith)
  set η : ℝ := min (1 / 16) (min (δ / 4) (E / 4))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hη_le16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_leδ : η ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_leE : η ≤ E / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := min (1 / 8) (η / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ η / 2 := min_le_right _ _
  filter_upwards [energy_pos_eventually,
      eigen_pow_tendsto c hc η hη_pos,
      avg_totalManRanks_eventually ε hε0 hε1,
      hnat.eventually_gt_atTop (256 / η),
      hlog_inf.eventually_gt_atTop (32 / η),
      hlog_div_n.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 32))] with k hk_pos hk_eig hk_man hk_n hk_log hk_ldn
  refine ⟨hk_pos, ?_⟩
  have hE_upper : energy k ≤ 4 / 3 + η := by
    refine (energy_upper k).trans ?_
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have h1 : 256 / ((k + 2 : ℕ) : ℝ) ≤ η := by
      rw [div_le_iff₀ hn_pos]
      have := (div_lt_iff₀ hη_pos).mp hk_n
      linarith
    linarith
  have hmass_ge : 1 / 2 - η ≤ mass k := by
    have hm := mass_lower_bound k
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < 𝒝 ((k + 2 : ℕ) : ℝ) := by
      have : 0 < 32 / η := by positivity
      linarith
    have hprop : avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * 𝒝 ((k + 2 : ℕ) : ℝ)) ≤
        1 + 1 / 𝒝 ((k + 2 : ℕ) : ℝ) := by
      have hcc := avg_totalProposals_le (n := k + 2) (by omega)
      calc avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * 𝒝 ((k + 2 : ℕ) : ℝ))
          ≤ (((k + 2 : ℕ) : ℝ) * (1 + 𝒝 ((k + 2 : ℕ) : ℝ))) /
              (((k + 2 : ℕ) : ℝ) * 𝒝 ((k + 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hcc (by positivity)
        _ = 1 + 1 / 𝒝 ((k + 2 : ℕ) : ℝ) := by
            field_simp [hn_pos.ne', hlog_pos.ne']; ring
    have hman' : 𝒝 ((k + 2 : ℕ) : ℝ) * avg (totalManRanks (n := k + 2)) /
        (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) ≤ 1 + 3 * ε := by
      simpa [sq] using hk_man
    have h1log : 1 / 𝒝 ((k + 2 : ℕ) : ℝ) ≤ η / 32 := by
      rw [div_le_iff₀ hlog_pos]
      have := (div_lt_iff₀ hη_pos).mp hk_log
      linarith
    have h4log : 4 / 𝒝 ((k + 2 : ℕ) : ℝ) ≤ η / 8 := by
      have : 4 / 𝒝 ((k + 2 : ℕ) : ℝ) = 4 * (1 / 𝒝 ((k + 2 : ℕ) : ℝ)) := by ring
      linarith
    have h4ldn : 4 * 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ η / 8 := by
      have : 4 * 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
          4 * (𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by ring
      linarith
    linarith
  have hmass_nn : 0 ≤ 1 / 2 - η := by linarith
  have heig_nn : 0 ≤ E - η := by linarith
  have hprod_ge : (E - η) * (1 / 2 - η) ^ 2 ≤ eigen k ^ (2 * (ticks (k + 2) c / 2)) * mass k ^ 2 := by
    have hmsq : (1 / 2 - η) ^ 2 ≤ mass k ^ 2 :=
      pow_le_pow_left₀ hmass_nn hmass_ge 2
    exact mul_le_mul hk_eig hmsq (sq_nonneg _) (le_trans heig_nn hk_eig)
  have halg : (3 / 16 * E - δ) * energy k ≤ (E - η) * (1 / 2 - η) ^ 2 := by
    by_cases hneg : 3 / 16 * E - δ ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hk_pos.le) (mul_nonneg heig_nn (sq_nonneg _))
    · push Not at hneg
      have h1 : (3 / 16 * E - δ) * energy k ≤ (3 / 16 * E - δ) * (4 / 3 + η) :=
        mul_le_mul_of_nonneg_left hE_upper hneg.le
      refine h1.trans ?_
      -- Compare (3/16 E - δ)(4/3 + η) = E/4 + 3/16 E η - 4/3 δ - δ η
      -- with (E - η)(1/4 - η + η^2) = E/4 - E η + E η^2 - η/4 + η^2 - η^3
      -- Difference RHS - LHS = 4/3 δ + δ η - 19/16 E η - η/4 + E η^2 + η^2 - η^3
      -- Since E ≤ 1 and η ≤ δ/4 and η ≤ 1/16: 19/16 E η + η/4 + η^3 ≤ (19/16 + 1/4 + 1/256) η ≤ 2 η ≤ δ/2 < 4/3 δ!
      have hcube : η ^ 3 ≤ η / 16 := by nlinarith [sq_nonneg η]
      nlinarith [sq_nonneg η, mul_nonneg hE_pos.le (sq_nonneg η), mul_nonneg hδ.le hη_pos.le]
  exact halg.trans hprod_ge

end OMA.Proof_mo_373240_R1_H3

theorem h3 : OMA.R_mo_373240_R1.H3 :=
  OMA.Proof_mo_373240_R1_H3.main_H3

-- ======== from H4.lean ========

/-!
# Parity, single-rank upper bound, and late decorrelation for stable matching noise

This file proves `OMA.R_mo_373240_R1.H4`, establishing all three upper-bound and parity clauses
for the overlap of the proposer-optimal stable matching under the random transposition walk:
1. Uniform parity stability: `overlap (k + 2) (2 * (t / 2)) - δ ≤ overlap (k + 2) t`.
2. Exponential upper bound at scale `c * n * (n - 1)`:
   `overlap (k + 2) (ticks (k + 2) c) ≤ exp (-c) + δ`.
3. Loss of macroscopic overlap on super-relaxation scales:
   `t k / relaxation (k + 2) → ∞ ⟹ overlap (k + 2) (t k) → 0`.

## Proof Strategy

1. **Markov operator properties**: `step` and `tagStep` are symmetric, positive, constant-preserving
   Markov operators obtained by averaging uniformly over `distinctMoves n` of size
   `moveCount n = 2 * n^2 * (n - 1)`. Using positivity of `I - P` and `I + P`, we obtain the
   algebraic parity bound `overlap n (2 * s) - overlap n (2 * s + 1) ≤ n * moment matched (matched - tagStep matched)`.
2. **Single tagged rank evolution**: for fixed `i, j, r₀`, `rankInd i j r₀ - 1 / n` is an exact
   eigenfunction of `step` with eigenvalue `1 - 1 / relaxation n`. Summing over `r₀ < M` yields
   `(step^[t] (smallRank M i j)) x ≤ M / n + (1 - 1 / relaxation n)^t`, which splits `matched`
   at threshold `M = Nat.sqrt n + 1` to give
   `overlap n t ≤ (1 - 1 / relaxation n)^t + M / n + avg (totalProposals) / (n * M)`.
3. **Gale–Shapley, transcript stability, and Coupon Collector**: deterministic McVitie–Wilson
   proposals construct the unique proposer-optimal matching `partner p`, show that any move not
   touching a proposed edge preserves `partner p` (giving Dirichlet energy `≤ 2 * avg totalProposals / (n * (n - 1))`),
   and bound `avg totalProposals ≤ n * H_n ≤ n * (1 + log n)` by well-founded induction over
   compatible partial proposal transcripts.
-/

namespace OMA.Proof_mo_373240_R1_H4

open Filter
open scoped Topology
open OMA.S_mo_373240 OMA.R_mo_373240_R1

private def distinctMoves (n : ℕ) : Finset (Move n) :=
  𝒡.filter fun m : Move n => m.2.1 ≠ m.2.2

private lemma card_distinctMoves (n : ℕ) (hn : 2 ≤ n) :
    ((distinctMoves n).card : ℝ) = moveCount n := by
  have h1 : (distinctMoves n).card = 2 * n * (n * (n - 1)) := by
    have hprod : distinctMoves n =
        (𝒡 : Finset (Bool × Fin n)) ×ˢ
          ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2) := by
      ext m
      simp [distinctMoves]
    rw [hprod, 𝔥, 𝒳, 𝓉, 𝕯, 𝒯]
    congr 1
    have hcomp : ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).card +
        ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n * n := by
      have hdisj : Disjoint ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2)
          ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) :=
        𝓦.mpr fun _ _ h1 h2 => h1 h2
      rw [← 𝓈 hdisj]
      have hun : ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2) ∪
          ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) = 𝒡 := by
        ext p; by_cases h : p.1 = p.2 <;> simp [h]
      rw [hun, 𝒳, 𝓉, 𝒯]
    have hdiag : ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n := by
      have hbij : (𝒡 : Finset (Fin n)).card =
          ((𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card := by
        refine 𝓫 (fun i _ => (i, i)) ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          have heq : p.1 = p.2 := (𝒢.mp hp).2
          exact ⟨p.1, 𝒣 _, Prod.ext rfl heq⟩
      rw [← hbij, 𝒳, 𝒯]
    have hmul : n * (n - 1) + n = n * n := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    omega
  rw [h1, moveCount]
  have hn1 : 1 ≤ n := by omega
  rw [𝓩, 𝓩, 𝓩, 𝔭 hn1]
  push_cast
  ring

private lemma moveCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < moveCount n := by
  unfold moveCount
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma relaxation_pos {n : ℕ} (hn : 2 ≤ n) : 0 < relaxation n := by
  unfold relaxation
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma swapAt_involutive {n : ℕ} (x : Profile n) (m : Move n) :
    swapAt (swapAt x m) m = x := by
  rcases x with ⟨w, q⟩
  rcases m with ⟨⟨b, i⟩, ⟨a, c⟩⟩
  cases b
  · simp only [swapAt, 𝕑, ↓reduceIte, 𝔛, 𝒧]
    congr 1
    ext j u
    by_cases hji : j = i
    · subst hji; simp [Equiv.swap_apply_self]
    · simp [hji]
  · simp only [swapAt, ↓reduceIte, 𝔛, 𝒧]
    congr 1
    ext j u
    by_cases hji : j = i
    · subst hji; simp [Equiv.swap_apply_self]
    · simp [hji]

private lemma swapAt_diag {n : ℕ} (x : Profile n) (m : Move n) (h : m.2.1 = m.2.2) :
    swapAt x m = x := by
  rcases x with ⟨w, q⟩
  rcases m with ⟨⟨b, i⟩, ⟨a, c⟩⟩
  dsimp only at h
  subst h
  cases b <;> simp [swapAt]

private lemma step_eq_avg_distinct {n : ℕ} (hn : 2 ≤ n) (f : Profile n → ℝ) (x : Profile n) :
    step f x = (∑ m ∈ distinctMoves n, f (swapAt x m)) / moveCount n := by
  unfold step
  have hsum : ∑ m : Move n, (f (swapAt x m) - f x) =
      ∑ m ∈ distinctMoves n, (f (swapAt x m) - f x) := by
    refine (𝓲 (𝓘 _) fun m _ hm => ?_).symm
    have hdiag : m.2.1 = m.2.2 := by
      simp only [distinctMoves, 𝒢, 𝒣, true_and, not_not] at hm
      exact hm
    rw [swapAt_diag x m hdiag, sub_self]
  rw [hsum, 𝒷, 𝒭, nsmul_eq_mul, card_distinctMoves n hn]
  have hmc : moveCount n ≠ 0 := (moveCount_pos hn).ne'
  field_simp [hmc]
  ring

private lemma tagStep_eq_avg_distinct {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) (x : TaggedState n) :
    tagStep f x = (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n :=
  step_eq_avg_distinct hn (fun p => f (x.1, p)) x.2

private lemma step_add {n : ℕ} (hn : 2 ≤ n) (f g : Profile n → ℝ) :
    step (fun x => f x + g x) = fun x => step f x + step g x := by
  ext x
  rw [step_eq_avg_distinct hn, step_eq_avg_distinct hn, step_eq_avg_distinct hn, 𝒵, add_div]

private lemma step_smul {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (f : Profile n → ℝ) :
    step (fun x => a * f x) = fun x => a * step f x := by
  ext x
  rw [step_eq_avg_distinct hn, step_eq_avg_distinct hn, ← 𝒴, mul_div_assoc]

private lemma step_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    step (fun _ : Profile n => c) = fun _ => c := by
  ext x
  rw [step_eq_avg_distinct hn, 𝒭, nsmul_eq_mul, card_distinctMoves n hn,
    mul_div_cancel_left₀ _ (moveCount_pos hn).ne']

private lemma step_iter_add {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f g : Profile n → ℝ) :
    (step^[t]) (fun x => f x + g x) = fun x => (step^[t]) f x + (step^[t]) g x := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [𝓌]
    rw [step_add hn, ih]

private lemma step_iter_sum {n : ℕ} (hn : 2 ≤ n) {ι : Type*} (s : Finset ι) (t : ℕ)
    (f : ι → Profile n → ℝ) (x : Profile n) :
    (step^[t]) (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, (step^[t]) (f i) x := by
  classical
  induction s using 𝖃 with
  | empty =>
    simp only [𝕿]
    have h0 : ∀ k, (step^[k]) (fun _ : Profile n => (0 : ℝ)) = fun _ => 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp only [𝓌, step_const hn, ihk]
    exact congrFun (h0 t) x
  | insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact 𝔓 ha
    rw [heq, step_iter_add hn t]
    dsimp only
    rw [ih, 𝔓 ha]

private lemma tagStep_add {n : ℕ} (hn : 2 ≤ n) (f g : TaggedState n → ℝ) :
    tagStep (fun x => f x + g x) = fun x => tagStep f x + tagStep g x := by
  ext x
  rw [tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn, 𝒵, add_div]

private lemma tagStep_mono {n : ℕ} (hn : 2 ≤ n) {f g : TaggedState n → ℝ} (hfg : ∀ x, f x ≤ g x) :
    ∀ x, tagStep f x ≤ tagStep g x := by
  intro x
  rw [tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn]
  exact div_le_div_of_nonneg_right (𝒰 fun m _ => hfg _) (moveCount_pos hn).le

private lemma tagStep_iter_mono {n : ℕ} (hn : 2 ≤ n) (t : ℕ) {f g : TaggedState n → ℝ}
    (hfg : ∀ x, f x ≤ g x) : ∀ x, (tagStep^[t]) f x ≤ (tagStep^[t]) g x := by
  induction t with
  | zero => exact hfg
  | succ t ih =>
    intro x
    simp only [𝓄]
    exact tagStep_mono hn ih x

private lemma tagStep_iter_add {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f g : TaggedState n → ℝ) :
    (tagStep^[t]) (fun x => f x + g x) = fun x => (tagStep^[t]) f x + (tagStep^[t]) g x := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [𝓌]
    rw [tagStep_add hn, ih]

private lemma tagStep_iter_eq_step_iter {n : ℕ} (t : ℕ) (f : TaggedState n → ℝ) (x : TaggedState n) :
    (tagStep^[t]) f x = (step^[t]) (fun p => f (x.1, p)) x.2 := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [𝓌]
    exact ih (tagStep f)

private lemma avg_swapAt {n : ℕ} (m : Move n) (f : Profile n → ℝ) :
    avg (fun p => f (swapAt p m)) = avg f := by
  unfold avg
  congr 1
  let e : Equiv.Perm (Profile n) :=
    { toFun := fun p => swapAt p m
      invFun := fun p => swapAt p m
      left_inv := fun p => swapAt_involutive p m
      right_inv := fun p => swapAt_involutive p m }
  exact 𝔩 e _ _ fun _ => rfl

private lemma avg_tagSwapAt {n : ℕ} (m : Move n) (f : TaggedState n → ℝ) :
    avg (fun x : TaggedState n => f (x.1, swapAt x.2 m)) = avg f := by
  unfold avg
  congr 1
  let e : Equiv.Perm (TaggedState n) :=
    { toFun := fun x => (x.1, swapAt x.2 m)
      invFun := fun x => (x.1, swapAt x.2 m)
      left_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m)
      right_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m) }
  exact 𝔩 e _ _ fun _ => rfl

private lemma avg_tagStep {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) :
    avg (tagStep f) = avg f := by
  have h1 : avg (tagStep f) =
      (∑ m ∈ distinctMoves n, avg (fun x : TaggedState n => f (x.1, swapAt x.2 m))) / moveCount n := by
    unfold avg
    simp_rw [tagStep_eq_avg_distinct hn]
    rw [← 𝒹, 𝓇, div_div, mul_comm (moveCount n), ← div_div]
    congr 1
    rw [← 𝒹]
  rw [h1]
  simp_rw [avg_tagSwapAt]
  rw [𝒭, nsmul_eq_mul, card_distinctMoves n hn,
    mul_div_cancel_left₀ _ (moveCount_pos hn).ne']

private lemma avg_tagStep_iter {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f : TaggedState n → ℝ) :
    avg ((tagStep^[t]) f) = avg f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [𝓄]
    rw [avg_tagStep hn, ih]

private lemma moment_tagStep_symm {n : ℕ} (hn : 2 ≤ n) (f g : TaggedState n → ℝ) :
    moment (tagStep f) g = moment f (tagStep g) := by
  unfold moment avg
  simp_rw [tagStep_eq_avg_distinct hn]
  congr 1
  calc ∑ x : TaggedState n, (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n * g x
      = (∑ m ∈ distinctMoves n, ∑ x : TaggedState n, f (x.1, swapAt x.2 m) * g x) / moveCount n := by
        simp_rw [div_mul_eq_mul_div, 𝓗]
        rw [← 𝒹, 𝓇]
    _ = (∑ m ∈ distinctMoves n, ∑ x : TaggedState n, f x * g (x.1, swapAt x.2 m)) / moveCount n := by
        congr 1
        refine 𝒬 rfl fun m _ => ?_
        let e : Equiv.Perm (TaggedState n) :=
          { toFun := fun x => (x.1, swapAt x.2 m)
            invFun := fun x => (x.1, swapAt x.2 m)
            left_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m)
            right_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m) }
        exact 𝔩 e _ _ fun x => by
          change f (x.1, swapAt x.2 m) * g x = f (x.1, swapAt x.2 m) * g (x.1, swapAt (swapAt x.2 m) m)
          rw [swapAt_involutive]
    _ = ∑ x : TaggedState n, f x * ((∑ m ∈ distinctMoves n, g (x.1, swapAt x.2 m)) / moveCount n) := by
        rw [𝓇, 𝒹]
        refine 𝒬 rfl fun x _ => ?_
        rw [← 𝒴, mul_div_assoc]

private lemma moment_tagStep_iter_symm {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f g : TaggedState n → ℝ) :
    moment ((tagStep^[t]) f) g = moment f ((tagStep^[t]) g) := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [𝓄]
    rw [moment_tagStep_symm hn, ih, ← 𝓌, 𝓄]

private lemma moment_sub_tagStep_eq {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) :
    moment f (fun x => f x - tagStep f x) =
      (1 / 2 : ℝ) * (∑ m ∈ distinctMoves n, avg fun x => (f (x.1, swapAt x.2 m) - f x) ^ 2) / moveCount n := by
  have h1 : moment f (fun x => f x - tagStep f x) =
      (∑ m ∈ distinctMoves n, avg fun x => f x * (f x - f (x.1, swapAt x.2 m))) / moveCount n := by
    unfold moment avg
    simp_rw [tagStep_eq_avg_distinct hn]
    have hmc : moveCount n ≠ 0 := (moveCount_pos hn).ne'
    have hcard := card_distinctMoves n hn
    have hterm : ∀ x : TaggedState n,
        f x * (f x - (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n) =
          (∑ m ∈ distinctMoves n, f x * (f x - f (x.1, swapAt x.2 m))) / moveCount n := by
      intro x
      simp_rw [mul_sub, 𝒷, 𝒭, nsmul_eq_mul, hcard, ← 𝒴]
      field_simp [hmc]
    simp_rw [hterm]
    rw [← 𝒹, 𝓇, div_div, mul_comm (moveCount n), ← div_div]
    congr 1
    rw [← 𝒹]
  have h2 : ∀ m : Move n,
      avg (fun x : TaggedState n => f x * (f x - f (x.1, swapAt x.2 m))) =
        (1 / 2 : ℝ) * avg (fun x => (f (x.1, swapAt x.2 m) - f x) ^ 2) := by
    intro m
    have hsym := avg_tagSwapAt m (fun x : TaggedState n => f x * (f x - f (x.1, swapAt x.2 m)))
    have hsym' : avg (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) - f x)) =
        avg (fun x : TaggedState n => f x * (f x - f (x.1, swapAt x.2 m))) := by
      have heq : (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) - f x)) =
          (fun x : TaggedState n => f (x.1, swapAt x.2 m) *
            (f (x.1, swapAt x.2 m) - f (x.1, swapAt (swapAt x.2 m) m))) := by
        ext x; rw [swapAt_involutive]
      rw [heq]; exact hsym
    have hadd : avg (fun x : TaggedState n => (f (x.1, swapAt x.2 m) - f x) ^ 2) =
        avg (fun x => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) - f x)) +
          avg (fun x => f x * (f x - f (x.1, swapAt x.2 m))) := by
      unfold avg
      rw [← add_div, ← 𝒵]
      congr 1
      refine 𝒬 rfl fun x _ => by ring
    rw [hsym'] at hadd
    linarith
  rw [h1]
  simp_rw [h2, ← 𝒴]

private lemma moment_add_tagStep_nonneg {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) :
    0 ≤ moment f (fun x => f x + tagStep f x) := by
  have h1 : moment f (fun x => f x + tagStep f x) =
      (∑ m ∈ distinctMoves n, avg fun x => f x * (f x + f (x.1, swapAt x.2 m))) / moveCount n := by
    unfold moment avg
    simp_rw [tagStep_eq_avg_distinct hn]
    have hmc : moveCount n ≠ 0 := (moveCount_pos hn).ne'
    have hcard := card_distinctMoves n hn
    have hterm : ∀ x : TaggedState n,
        f x * (f x + (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n) =
          (∑ m ∈ distinctMoves n, f x * (f x + f (x.1, swapAt x.2 m))) / moveCount n := by
      intro x
      simp_rw [mul_add, 𝒵, 𝒭, nsmul_eq_mul, hcard, ← 𝒴]
      field_simp [hmc]
    simp_rw [hterm]
    rw [← 𝒹, 𝓇, div_div, mul_comm (moveCount n), ← div_div]
    congr 1
    rw [← 𝒹]
  have h2 : ∀ m : Move n,
      avg (fun x : TaggedState n => f x * (f x + f (x.1, swapAt x.2 m))) =
        (1 / 2 : ℝ) * avg (fun x => (f (x.1, swapAt x.2 m) + f x) ^ 2) := by
    intro m
    have hsym := avg_tagSwapAt m (fun x : TaggedState n => f x * (f x + f (x.1, swapAt x.2 m)))
    have hsym' : avg (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) + f x)) =
        avg (fun x : TaggedState n => f x * (f x + f (x.1, swapAt x.2 m))) := by
      have heq : (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) + f x)) =
          (fun x : TaggedState n => f (x.1, swapAt x.2 m) *
            (f (x.1, swapAt x.2 m) + f (x.1, swapAt (swapAt x.2 m) m))) := by
        ext x; rw [swapAt_involutive]
      rw [heq]; exact hsym
    have hadd : avg (fun x : TaggedState n => (f (x.1, swapAt x.2 m) + f x) ^ 2) =
        avg (fun x => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) + f x)) +
          avg (fun x => f x * (f x + f (x.1, swapAt x.2 m))) := by
      unfold avg
      rw [← add_div, ← 𝒵]
      congr 1
      refine 𝒬 rfl fun x _ => by ring
    rw [hsym'] at hadd
    linarith
  rw [h1]
  refine div_nonneg (𝒸 fun m _ => ?_) (moveCount_pos hn).le
  rw [h2 m]
  refine mul_nonneg (by positivity) ?_
  unfold avg
  exact div_nonneg (𝒸 fun _ _ => sq_nonneg _) (𝒲 _)

private lemma dirichlet_tagStep_antitone {n : ℕ} (hn : 2 ≤ n) (g : TaggedState n → ℝ) :
    moment (tagStep g) (fun x => tagStep g x - tagStep (tagStep g) x) ≤
      moment g (fun x => g x - tagStep g x) := by
  let h : TaggedState n → ℝ := fun x => g x - tagStep g x
  have hnonneg : 0 ≤ moment h (fun x => h x + tagStep h x) := moment_add_tagStep_nonneg hn h
  have htag_h : ∀ x, tagStep h x = tagStep g x - tagStep (tagStep g) x := by
    intro x
    have h1 := tagStep_add hn g (fun y => -tagStep g y)
    have hneg : tagStep (fun y => -tagStep g y) x = -tagStep (tagStep g) x := by
      rw [tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn, 𝔃, neg_div]
    have hsub : h = fun y => g y + (-tagStep g y) := by ext y; simp [h, sub_eq_add_neg]
    rw [hsub, h1]
    dsimp only
    rw [hneg, ← sub_eq_add_neg]
  have hdiff : moment g (fun x => g x - tagStep g x) -
      moment (tagStep g) (fun x => tagStep g x - tagStep (tagStep g) x) =
      moment h (fun x => h x + tagStep h x) := by
    have h_gg : moment (tagStep g) (tagStep g) = moment g (tagStep (tagStep g)) :=
      moment_tagStep_symm hn g (tagStep g)
    have h_gPg : moment (tagStep g) g = moment g (tagStep g) :=
      moment_tagStep_symm hn g g
    have h_expand1 : moment h (fun x => h x + tagStep h x) =
        moment g g - moment g (tagStep (tagStep g)) - moment (tagStep g) g +
          moment (tagStep g) (tagStep (tagStep g)) := by
      unfold moment avg
      simp_rw [htag_h]
      simp only [h]
      have hsum : ∀ x : TaggedState n,
          (g x - tagStep g x) * (g x - tagStep g x + (tagStep g x - tagStep (tagStep g) x)) =
            g x * g x - g x * tagStep (tagStep g) x - tagStep g x * g x +
              tagStep g x * tagStep (tagStep g) x := fun x => by ring
      simp_rw [hsum, 𝒵, 𝒷]
      ring
    have h_expand2 : moment g (fun x => g x - tagStep g x) = moment g g - moment g (tagStep g) := by
      unfold moment avg
      simp_rw [mul_sub, 𝒷, sub_div]
    have h_expand3 : moment (tagStep g) (fun x => tagStep g x - tagStep (tagStep g) x) =
        moment (tagStep g) (tagStep g) - moment (tagStep g) (tagStep (tagStep g)) := by
      unfold moment avg
      simp_rw [mul_sub, 𝒷, sub_div]
    rw [h_expand1, h_expand2, h_expand3, h_gg, h_gPg]
    ring
  linarith

private lemma overlap_parity_bound {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    overlap n (2 * (t / 2)) - overlap n t ≤
      (n : ℝ) * moment (matched (n := n)) (fun x => matched x - tagStep matched x) := by
  have hdir_nonneg : 0 ≤ moment (matched (n := n)) (fun x => matched x - tagStep matched x) := by
    rw [moment_sub_tagStep_eq hn]
    refine div_nonneg (mul_nonneg (by positivity) (𝒸 fun m _ => ?_)) (moveCount_pos hn).le
    unfold avg
    exact div_nonneg (𝒸 fun _ _ => sq_nonneg _) (𝒲 _)
  rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
  · have heq : 2 * (t / 2) = t := by omega
    rw [heq, sub_self]
    exact mul_nonneg (𝒲 n) hdir_nonneg
  · have hdiv : 2 * (t / 2) = 2 * s := by omega
    have ht_eq : t = 2 * s + 1 := by omega
    rw [hdiv, ht_eq]
    unfold overlap
    have hiter_dir : ∀ k : ℕ,
        moment ((tagStep^[k]) (matched (n := n)))
          (fun x => (tagStep^[k]) matched x - tagStep ((tagStep^[k]) matched) x) ≤
        moment (matched (n := n)) (fun x => matched x - tagStep matched x) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [𝓄]
        exact (dirichlet_tagStep_antitone hn _).trans ih
    have hsym_diff : moment (matched (n := n)) ((tagStep^[2 * s]) matched) -
        moment (matched (n := n)) ((tagStep^[2 * s + 1]) matched) =
        moment ((tagStep^[s]) (matched (n := n)))
          (fun x => (tagStep^[s]) matched x - tagStep ((tagStep^[s]) matched) x) := by
      have h1 : moment ((tagStep^[s]) (matched (n := n))) ((tagStep^[s]) matched) =
          moment (matched (n := n)) ((tagStep^[2 * s]) matched) := by
        rw [moment_tagStep_iter_symm hn s, ← 𝔌, show s + s = 2 * s by omega]
      have h2 : moment ((tagStep^[s]) (matched (n := n))) (tagStep ((tagStep^[s]) matched)) =
          moment (matched (n := n)) ((tagStep^[2 * s + 1]) matched) := by
        have hsucc : tagStep ((tagStep^[s]) (matched (n := n))) = (tagStep^[s + 1]) matched :=
          (𝓄 tagStep s matched).symm
        rw [hsucc, moment_tagStep_iter_symm hn s, ← 𝔌,
          show s + (s + 1) = 2 * s + 1 by omega]
      have hsub : moment ((tagStep^[s]) (matched (n := n)))
          (fun x => (tagStep^[s]) matched x - tagStep ((tagStep^[s]) matched) x) =
          moment ((tagStep^[s]) (matched (n := n))) ((tagStep^[s]) matched) -
          moment ((tagStep^[s]) (matched (n := n))) (tagStep ((tagStep^[s]) matched)) := by
        unfold moment avg
        simp_rw [mul_sub, 𝒷, sub_div]
      rw [hsub, h1, h2]
    change (n : ℝ) * moment matched ((tagStep^[2 * s]) matched) -
      (n : ℝ) * moment matched ((tagStep^[2 * s + 1]) matched) ≤ _
    rw [← mul_sub, hsym_diff]
    exact mul_le_mul_of_nonneg_left (hiter_dir s) (𝒲 n)

-- Section 2: Single tagged rank evolution

private def rankInd {n : ℕ} (i j r₀ : Fin n) (x : Profile n) : ℝ :=
  if x.1 i j = r₀ then 1 else 0

private lemma step_rankInd {n : ℕ} (hn : 2 ≤ n) (i j r₀ : Fin n) (x : Profile n) :
    step (rankInd i j r₀) x =
      (1 / (n : ℝ)) + (1 - 1 / relaxation n) * (rankInd i j r₀ x - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmc_eq : moveCount n = 2 * (n : ℝ) * relaxation n := by
    unfold moveCount relaxation; ring
  unfold step
  let hitMoves : Finset (Move n) :=
    𝒡.filter fun m : Move n => m.1.1 = true ∧ m.1.2 = i
  have hsum_hit : ∑ m : Move n, (rankInd i j r₀ (swapAt x m) - rankInd i j r₀ x) =
      ∑ p : Fin n × Fin n,
        (rankInd i j r₀ (swapAt x ((true, i), p)) - rankInd i j r₀ x) := by
    have hsub : ∑ m : Move n, (rankInd i j r₀ (swapAt x m) - rankInd i j r₀ x) =
        ∑ m ∈ hitMoves, (rankInd i j r₀ (swapAt x m) - rankInd i j r₀ x) := by
      refine (𝓲 (𝓘 _) fun m _ hm => ?_).symm
      rcases m with ⟨⟨b, u⟩, ⟨a, c⟩⟩
      cases b
      · simp [swapAt, rankInd]
      · have hui : u ≠ i := by
          simp only [hitMoves, 𝒢, 𝒣, true_and, true_and] at hm
          exact hm
        simp [swapAt, rankInd, 𝒠 hui.symm]
    rw [hsub]
    refine 𝔟 (fun m _ => m.2) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒣 _
    · intro m₁ hm₁ m₂ hm₂ h
      rcases 𝒢.mp hm₁ with ⟨_, hb₁, hi₁⟩
      rcases 𝒢.mp hm₂ with ⟨_, hb₂, hi₂⟩
      rcases m₁ with ⟨⟨b₁, u₁⟩, p₁⟩
      rcases m₂ with ⟨⟨b₂, u₂⟩, p₂⟩
      dsimp only at hb₁ hi₁ hb₂ hi₂ h
      subst hb₁; subst hi₁; subst hb₂; subst hi₂; subst h; rfl
    · intro p _
      exact ⟨((true, i), p), 𝒢.mpr ⟨𝒣 _, rfl, rfl⟩, rfl⟩
    · intro m hm
      rcases 𝒢.mp hm with ⟨_, hb, hi⟩
      rcases m with ⟨⟨b, u⟩, p⟩
      dsimp only at hb hi
      subst hb; subst hi; rfl
  rw [hsum_hit]
  have hswap_rank : ∀ p : Fin n × Fin n,
      (swapAt x ((true, i), p)).1 i j = Equiv.swap p.1 p.2 (x.1 i j) := by
    intro p; simp [swapAt]
  by_cases hr : x.1 i j = r₀
  · have hterm : ∀ p : Fin n × Fin n,
        rankInd i j r₀ (swapAt x ((true, i), p)) - rankInd i j r₀ x =
          if (p.1 = r₀ ∧ p.2 ≠ r₀) ∨ (p.1 ≠ r₀ ∧ p.2 = r₀) then (-1 : ℝ) else 0 := by
      rintro ⟨a, b⟩
      simp only [rankInd, hswap_rank (a, b), hr, ↓reduceIte]
      by_cases h1 : a = r₀
      · subst h1
        by_cases h2 : b = a
        · subst h2; simp
        · simp [h2, Equiv.swap_apply_left]
      · by_cases h2 : b = r₀
        · subst h2; simp [h1, Equiv.swap_apply_right]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    simp_rw [hterm]
    rw [𝔎, 𝓱, add_zero, 𝒭, nsmul_eq_mul]
    have hcard_p : ((𝒡 : Finset (Fin n × Fin n)).filter
        fun p => (p.1 = r₀ ∧ p.2 ≠ r₀) ∨ (p.1 ≠ r₀ ∧ p.2 = r₀)).card = 2 * (n - 1) := by
      let S1 := (𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 = r₀ ∧ p.2 ≠ r₀
      let S2 := (𝒡 : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ r₀ ∧ p.2 = r₀
      have hun : ((𝒡 : Finset (Fin n × Fin n)).filter
          fun p => (p.1 = r₀ ∧ p.2 ≠ r₀) ∨ (p.1 ≠ r₀ ∧ p.2 = r₀)) = S1 ∪ S2 := by
        ext p; simp [S1, S2]
      have hdisj : Disjoint S1 S2 := 𝓦.mpr fun p _ h1 h2 => h2.1 h1.1
      have hc1 : S1.card = n - 1 := by
        have hbij : (𝒡.erase r₀ : Finset (Fin n)).card = S1.card := by
          refine 𝓫 (fun q _ => (r₀, q)) ?_ ?_ ?_
          · intro q hq; simp [S1, 𝓯 hq]
          · intro q₁ _ q₂ _ h; exact (Prod.mk.inj h).2
          · intro p hp
            rcases (𝒢.mp hp).2 with ⟨h1, h2⟩
            exact ⟨p.2, 𝕐.mpr ⟨h2, 𝒣 _⟩, Prod.ext h1.symm rfl⟩
        rw [← hbij, 𝔵 (𝒣 r₀), 𝒳, 𝒯]
      have hc2 : S2.card = n - 1 := by
        have hbij : (𝒡.erase r₀ : Finset (Fin n)).card = S2.card := by
          refine 𝓫 (fun q _ => (q, r₀)) ?_ ?_ ?_
          · intro q hq; simp [S2, 𝓯 hq]
          · intro q₁ _ q₂ _ h; exact (Prod.mk.inj h).1
          · intro p hp
            rcases (𝒢.mp hp).2 with ⟨h1, h2⟩
            exact ⟨p.1, 𝕐.mpr ⟨h1, 𝒣 _⟩, Prod.ext rfl h2.symm⟩
        rw [← hbij, 𝔵 (𝒣 r₀), 𝒳, 𝒯]
      rw [hun, 𝓈 hdisj, hc1, hc2]; omega
    rw [hcard_p]
    have hcast : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      have : 1 ≤ n := by omega
      rw [𝓩, 𝔭 this]; push_cast; ring
    rw [hcast, rankInd, if_pos hr, moveCount, relaxation]
    field_simp [hn_pos.ne', hnm1_pos.ne']
    ring
  · have hterm : ∀ p : Fin n × Fin n,
        rankInd i j r₀ (swapAt x ((true, i), p)) - rankInd i j r₀ x =
          if (p.1 = x.1 i j ∧ p.2 = r₀) ∨ (p.1 = r₀ ∧ p.2 = x.1 i j) then (1 : ℝ) else 0 := by
      rintro ⟨a, b⟩
      simp only [rankInd, hswap_rank (a, b), hr, ↓reduceIte, sub_zero]
      by_cases h1 : a = x.1 i j
      · by_cases h2 : b = r₀
        · subst h1; subst h2; simp [Equiv.swap_apply_left]
        · subst h1; simp [h2, hr, Equiv.swap_apply_left]
      · by_cases h2 : b = x.1 i j
        · by_cases h3 : a = r₀
          · subst h2; subst h3; simp [Equiv.swap_apply_right]
          · subst h2; simp [h3, hr, Equiv.swap_apply_right]
        · simp [h1, h2, hr, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    simp_rw [hterm]
    rw [𝔎, 𝓱, add_zero, 𝒭, nsmul_eq_mul]
    have hcard_p : ((𝒡 : Finset (Fin n × Fin n)).filter
        fun p => (p.1 = x.1 i j ∧ p.2 = r₀) ∨ (p.1 = r₀ ∧ p.2 = x.1 i j)).card = 2 := by
      have heq : ((𝒡 : Finset (Fin n × Fin n)).filter
          fun p => (p.1 = x.1 i j ∧ p.2 = r₀) ∨ (p.1 = r₀ ∧ p.2 = x.1 i j)) =
          {(x.1 i j, r₀), (r₀, x.1 i j)} := by
        ext p
        simp only [𝒢, 𝒣, true_and, 𝔂, 𝖂, Prod.ext_iff]
      have hne : (x.1 i j, r₀) ≠ (r₀, x.1 i j) := fun h => hr (Prod.mk.inj h).1
      rw [heq, 𝖄 hne]
    rw [hcard_p, rankInd, if_neg hr, moveCount, relaxation]
    push_cast
    field_simp [hn_pos.ne', hnm1_pos.ne']
    ring

private lemma step_iter_rankInd {n : ℕ} (hn : 2 ≤ n) (i j r₀ : Fin n) (t : ℕ) (x : Profile n) :
    (step^[t]) (rankInd i j r₀) x =
      (1 / (n : ℝ)) + (1 - 1 / relaxation n) ^ t * (rankInd i j r₀ x - 1 / (n : ℝ)) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    simp only [𝓄]
    have hfun : (step^[t]) (rankInd i j r₀) =
        fun y => (1 / (n : ℝ)) + (1 - 1 / relaxation n) ^ t * (rankInd i j r₀ y - 1 / (n : ℝ)) :=
      funext ih
    rw [hfun, step_add hn, step_const hn, step_smul hn]
    dsimp only
    have hsub : step (fun y => rankInd i j r₀ y - 1 / (n : ℝ)) x =
        step (rankInd i j r₀) x - 1 / (n : ℝ) := by
      have heq : (fun y => rankInd i j r₀ y - 1 / (n : ℝ)) = fun y => rankInd i j r₀ y + (-1 / (n : ℝ)) := by
        ext y; ring
      rw [heq, step_add hn, step_const hn]; ring
    rw [hsub, step_rankInd hn i j r₀ x]
    ring

private def smallRank {n : ℕ} (M : ℕ) (i j : Fin n) (x : Profile n) : ℝ :=
  if (x.1 i j).1 < M then 1 else 0

private lemma step_iter_smallRank_le {n : ℕ} (hn : 2 ≤ n) (M : ℕ) (i j : Fin n) (t : ℕ)
    (x : Profile n) :
    (step^[t]) (smallRank M i j) x ≤ (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by
  let Rset : Finset (Fin n) := 𝒡.filter fun r₀ : Fin n => r₀.1 < M
  have hdecomp : smallRank M i j = fun y => ∑ r₀ ∈ Rset, rankInd i j r₀ y := by
    ext y
    simp only [smallRank, rankInd, Rset]
    rw [𝔒]
    simp only [𝒢, 𝒣, true_and]
  rw [hdecomp, step_iter_sum hn Rset t]
  simp_rw [step_iter_rankInd hn i j _ t x]
  rw [𝒵, ← 𝒴]
  have hcard_R : Rset.card ≤ M := by
    have hsub : Rset.image Fin.val ⊆ 𝒼 M := by
      intro a ha
      rcases 𝓃.mp ha with ⟨r₀, hr₀, rfl⟩
      exact 𝒽.mpr (𝒢.mp hr₀).2
    calc Rset.card = (Rset.image Fin.val).card := (𝒾 _ Fin.val_injective).symm
      _ ≤ (𝒼 M).card := 𝓀 hsub
      _ = M := 𝓋 M
  have h1 : ∑ _r₀ ∈ Rset, (1 / (n : ℝ)) ≤ (M : ℝ) / (n : ℝ) := by
    rw [𝒭, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (𝓷.mpr hcard_R) (𝒲 n)
  have h2 : ∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ)) ≤ 1 := by
    have hle : ∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ)) ≤ ∑ r₀ ∈ Rset, rankInd i j r₀ x := 𝒰 fun _ _ => sub_le_self _ (by positivity)
    have hsum1 : ∑ r₀ ∈ Rset, rankInd i j r₀ x = smallRank M i j x :=
      (congrFun hdecomp x).symm
    have hsm : smallRank M i j x ≤ 1 := by
      simp only [smallRank]; split_ifs <;> norm_num
    linarith
  have hlam_nn : 0 ≤ 1 - 1 / relaxation n := by
    have hrel : (2 : ℝ) ≤ relaxation n := by
      unfold relaxation
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have : 1 / relaxation n ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hpow_le : (1 - 1 / relaxation n) ^ t * (∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ))) ≤
      (1 - 1 / relaxation n) ^ t := by
    calc (1 - 1 / relaxation n) ^ t * (∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ)))
        ≤ (1 - 1 / relaxation n) ^ t * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hlam_nn t)
      _ = (1 - 1 / relaxation n) ^ t := mul_one _
  linarith

private noncomputable def totalProposals {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1 : ℝ)

private lemma overlap_upper_master {n : ℕ} (hn : 2 ≤ n) (M : ℕ) (hM : 1 ≤ M) (t : ℕ) :
    overlap n t ≤ (1 - 1 / relaxation n) ^ t + (M : ℝ) / (n : ℝ) +
      avg (totalProposals (n := n)) / ((n : ℝ) * (M : ℝ)) := by
  let gSmall : TaggedState n → ℝ := fun x => smallRank M x.1.1 x.1.2 x.2
  let gLarge : TaggedState n → ℝ := fun x =>
    if M ≤ (x.2.1 x.1.1 x.1.2).1 ∧ partner x.2 x.1.1 = x.1.2 then 1 else 0
  have hpoint : ∀ x : TaggedState n, matched x ≤ gSmall x + gLarge x := by
    intro x
    simp only [matched, gSmall, smallRank, gLarge]
    by_cases hlt : (x.2.1 x.1.1 x.1.2).1 < M
    · split_ifs <;> linarith
    · have hge : M ≤ (x.2.1 x.1.1 x.1.2).1 := by omega
      by_cases hm : partner x.2 x.1.1 = x.1.2
      · simp [hlt, hge, hm]
      · simp [hlt, hm]
  have hmatched_nn : ∀ x : TaggedState n, 0 ≤ matched x := fun x => by
    simp only [matched]; split_ifs <;> norm_num
  have hmatched_le1 : ∀ x : TaggedState n, matched x ≤ 1 := fun x => by
    simp only [matched]; split_ifs <;> norm_num
  have hstep_le : ∀ x : TaggedState n,
      (tagStep^[t]) matched x ≤ (tagStep^[t]) gSmall x + (tagStep^[t]) gLarge x := by
    intro x
    rw [← congrFun (tagStep_iter_add hn t gSmall gLarge) x]
    exact tagStep_iter_mono hn t hpoint x
  have hsplit : overlap n t ≤ (n : ℝ) * moment matched ((tagStep^[t]) gSmall) +
      (n : ℝ) * moment matched ((tagStep^[t]) gLarge) := by
    unfold overlap moment avg
    rw [← mul_add, ← add_div, ← 𝒵]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (𝒰 fun x _ => ?_) (𝒲 _)) (𝒲 n)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hstep_le x) (hmatched_nn x)
  have havg_matched : (n : ℝ) * avg (matched (n := n)) = 1 := by
    unfold avg
    have hcard : (𝒩 (TaggedState n) : ℝ) = (n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ) := by
      simp [TaggedState, 𝓉, 𝒯, mul_assoc]
    have hsum : ∑ x : TaggedState n, matched x = (n : ℝ) * (𝒩 (Profile n) : ℝ) := by
      have h1 : ∑ x : TaggedState n, matched x =
          ∑ p : Profile n, ∑ i : Fin n, ∑ j : Fin n, if partner p i = j then (1 : ℝ) else 0 := by
        rw [𝓂, 𝓇]
        refine 𝒬 rfl fun p _ => ?_
        rw [𝓂]
        rfl
      rw [h1]
      simp [𝔒, mul_comm]
    rw [hsum, hcard]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hp_ne : (𝒩 (Profile n) : ℝ) ≠ 0 := by
      exact_mod_cast (𝓏 (α := Profile n)).ne'
    field_simp [hn_ne, hp_ne]
  have hterm1 : (n : ℝ) * moment matched ((tagStep^[t]) gSmall) ≤
      (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by
    have hbound : ∀ x : TaggedState n, (tagStep^[t]) gSmall x ≤
        (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by
      intro x
      rw [tagStep_iter_eq_step_iter t gSmall x]
      exact step_iter_smallRank_le hn M x.1.1 x.1.2 t x.2
    have hmom : moment matched ((tagStep^[t]) gSmall) ≤
        ((M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t) * avg (matched (n := n)) := by
      unfold moment avg
      rw [← mul_div_assoc, 𝒴]
      refine div_le_div_of_nonneg_right (𝒰 fun x _ => ?_) (𝒲 _)
      rw [mul_comm _ (matched x)]
      exact mul_le_mul_of_nonneg_left (hbound x) (hmatched_nn x)
    calc (n : ℝ) * moment matched ((tagStep^[t]) gSmall)
        ≤ (n : ℝ) * (((M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t) * avg (matched (n := n))) :=
          mul_le_mul_of_nonneg_left hmom (𝒲 n)
      _ = ((M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t) * ((n : ℝ) * avg (matched (n := n))) := by ring
      _ = (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by rw [havg_matched, mul_one]
  have hterm2 : (n : ℝ) * moment matched ((tagStep^[t]) gLarge) ≤
      avg (totalProposals (n := n)) / ((n : ℝ) * (M : ℝ)) := by
    have hgL_nn : ∀ x : TaggedState n, 0 ≤ gLarge x := fun x => by
      simp only [gLarge]; split_ifs <;> norm_num
    have hstep_gL_nn : ∀ x : TaggedState n, 0 ≤ (tagStep^[t]) gLarge x := by
      intro x
      have h0 : ∀ k, (tagStep^[k]) (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [𝓌]
          have hzero : tagStep (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
            ext y; rw [tagStep_eq_avg_distinct hn]; simp
          rw [hzero, ihk]
      have := tagStep_iter_mono hn t hgL_nn x
      rwa [congrFun (h0 t) x] at this
    have hmom_le : moment matched ((tagStep^[t]) gLarge) ≤ avg gLarge := by
      rw [← avg_tagStep_iter hn t gLarge]
      unfold moment avg
      refine div_le_div_of_nonneg_right (𝒰 fun x _ => ?_) (𝒲 _)
      calc matched x * (tagStep^[t]) gLarge x
          ≤ 1 * (tagStep^[t]) gLarge x := mul_le_mul_of_nonneg_right (hmatched_le1 x) (hstep_gL_nn x)
        _ = (tagStep^[t]) gLarge x := one_mul _
    have havg_gL : (n : ℝ) * avg gLarge ≤ avg (totalProposals (n := n)) / ((n : ℝ) * (M : ℝ)) := by
      unfold avg
      have hcard : (𝒩 (TaggedState n) : ℝ) = (n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ) := by
        simp [TaggedState, 𝓉, 𝒯, mul_assoc]
      have hsum : ∑ x : TaggedState n, gLarge x =
          ∑ p : Profile n, ∑ i : Fin n, if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0 := by
        rw [𝓂, 𝓇]
        refine 𝒬 rfl fun p _ => ?_
        rw [𝓂]
        refine 𝒬 rfl fun i _ => ?_
        have hinner : ∑ j : Fin n, gLarge ((i, j), p) =
            if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0 := by
          rw [𝔢 (partner p i)]
          · simp [gLarge]
          · intro j _ hj; simp [gLarge, Ne.symm hj]
          · intro h; exact absurd (𝒣 _) h
        exact hinner
      have hmarkov : ∑ p : Profile n, ∑ i : Fin n, (if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0) ≤
          (∑ p : Profile n, totalProposals p) / (M : ℝ) := by
        rw [𝒹]
        refine 𝒰 fun p _ => ?_
        unfold totalProposals
        rw [𝒹]
        refine 𝒰 fun i _ => ?_
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        split_ifs with hge
        · rw [le_div_iff₀ hM_pos, one_mul]
          have : (M : ℝ) ≤ ((p.1 i (partner p i)).1 : ℝ) := by exact_mod_cast hge
          linarith
        · positivity
      rw [hsum, hcard]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hp_pos : (0 : ℝ) < (𝒩 (Profile n) : ℝ) := by
        exact_mod_cast (𝓏 (α := Profile n))
      calc (n : ℝ) * ((∑ p : Profile n, ∑ i : Fin n, if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0) /
              ((n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ)))
          ≤ (n : ℝ) * (((∑ p : Profile n, totalProposals p) / (M : ℝ)) /
              ((n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmarkov (by positivity)) hn_pos.le
        _ = ((∑ p : Profile n, totalProposals p) / (𝒩 (Profile n) : ℝ)) / ((n : ℝ) * (M : ℝ)) := by
            field_simp [hn_pos.ne', hM_pos.ne', hp_pos.ne']
    exact (mul_le_mul_of_nonneg_left hmom_le (𝒲 n)).trans havg_gL
  linarith

-- Section 3: Deterministic McVitie–Wilson Gale–Shapley, transcript stability, and Coupon Collector

private def isMatched {n : ℕ} (engaged : Fin n → Option (Fin n)) (i : Fin n) : Prop :=
  ∃ j : Fin n, engaged j = some i

private structure GSState (n : ℕ) where
  hist : Fin n → List (Fin n)
  engaged : Fin n → Option (Fin n)

private def compatOne {n : ℕ} (L : List (Fin n)) (π : Matching n) : Prop :=
  ∀ (r : ℕ) (hr : r < L.length) (hrn : r < n), π.symm ⟨r, hrn⟩ = L[r]'hr

private noncomputable def compat {n : ℕ} (hist : Fin n → List (Fin n)) : Finset (Fin n → Matching n) := by
  classical
  exact 𝒡.filter fun W => ∀ i : Fin n, compatOne (hist i) (W i)

private def validGS {n : ℕ} (M : Fin n → Matching n) (st : GSState n) : Prop :=
  (∀ i, (st.hist i).Nodup) ∧
  (∀ i, (st.hist i).length ≤ n) ∧
  (∀ j i, st.engaged j = some i →
    ∃ hpos : 0 < (st.hist i).length, (st.hist i)[(st.hist i).length - 1]'(by omega) = j) ∧
  (∀ j₁ j₂ i, st.engaged j₁ = some i → st.engaged j₂ = some i → j₁ = j₂) ∧
  (∀ i j, j ∈ st.hist i → ∃ i', st.engaged j = some i' ∧ M j i' ≤ M j i)

private lemma validGS_unmatched_lt {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i : Fin n} (hi : ¬ isMatched st.engaged i) :
    (st.hist i).length < n := by
  rcases hv with ⟨hnodup, hlen, -, hinj, hprop⟩
  by_contra hge
  have heq : (st.hist i).length = n := le_antisymm (hlen i) (by omega)
  have hall_mem : ∀ j : Fin n, j ∈ st.hist i := by
    have hcard : (st.hist i).toFinset.card = n := by
      rw [𝓼 (hnodup i), heq]
    have htop : (st.hist i).toFinset = 𝒡 := 𝔹 _ (by rwa [𝒯])
    intro j
    exact 𝓻.mp (htop ▸ 𝒣 j)
  have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j =>
    let ⟨i', h1, _⟩ := hprop i j (hall_mem j); ⟨i', h1⟩
  let f : Fin n → Fin n := fun j => (hall_eng j).choose
  have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
  have hf_inj : 𝓠 f := fun j₁ j₂ h => hinj j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
  have hf_surj : 𝔾 f := 𝓅.mp hf_inj
  obtain ⟨j, hj⟩ := hf_surj i
  exact hi ⟨j, by rw [hf_eq j, hj]⟩

private noncomputable def firstUnmatched {n : ℕ} (engaged : Fin n → Option (Fin n)) : Option (Fin n) := by
  classical
  let U : Finset (Fin n) := 𝒡.filter fun i => ¬ isMatched engaged i
  exact if h : U.Nonempty then some (U.min' h) else none

private lemma firstUnmatched_none_iff {n : ℕ} (engaged : Fin n → Option (Fin n)) :
    firstUnmatched engaged = none ↔ ∀ i : Fin n, isMatched engaged i := by
  classical
  unfold firstUnmatched
  dsimp only
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨i, hi⟩
    push Not
    exact ⟨i, (𝒢.mp hi).2⟩
  · simp only [true_iff]
    intro i
    by_contra hnot
    exact h ⟨i, 𝒢.mpr ⟨𝒣 i, hnot⟩⟩

private lemma firstUnmatched_some_not_matched {n : ℕ} {engaged : Fin n → Option (Fin n)} {i : Fin n}
    (h : firstUnmatched engaged = some i) : ¬ isMatched engaged i := by
  classical
  unfold firstUnmatched at h
  dsimp only at h
  split_ifs at h with hne
  have heq : 𝕞 _ hne = i := 𝓰 h
  have hmem := 𝕕 _ hne
  rw [heq] at hmem
  exact (𝒢.mp hmem).2

private def gsNextState {n : ℕ} (M : Fin n → Matching n) (st : GSState n) (i j : Fin n) : GSState n :=
  let hist' := 𝒦 st.hist i (st.hist i ++ [j])
  let engaged' := match st.engaged j with
    | none => 𝒦 st.engaged j (some i)
    | some i' => if M j i < M j i' then 𝒦 st.engaged j (some i) else st.engaged
  ⟨hist', engaged'⟩

private lemma validGS_next {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i j : Fin n} (hi : ¬ isMatched st.engaged i) (hj : j ∉ st.hist i) :
    validGS M (gsNextState M st i j) := by
  have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
  rcases hv with ⟨hnodup, hlen, hlast, hinj, hprop⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui
      rw [𝒧, 𝕔]
      exact ⟨hnodup u, 𝕉 j, fun a ha b hb => by
        simp only [𝓸] at hb; subst hb; exact fun h => hj (h ▸ ha)⟩
    · simp [𝒠 hui, hnodup u]
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui; simp; omega
    · simp [𝒠 hui, hlen u]
  · intro m u hmu
    dsimp only [gsNextState] at hmu ⊢
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hmj : m = j
      · subst hmj
        simp only [𝒧, 𝓎] at hmu
        subst hmu
        refine ⟨by simp, ?_⟩
        simp
      · rw [𝒠 hmj] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [𝒠 hui] using hpos,
          by simpa [𝒠 hui] using hl⟩
    | some i' =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hmu
        by_cases hmj : m = j
        · subst hmj
          simp only [𝒧, 𝓎] at hmu
          subst hmu
          refine ⟨by simp, ?_⟩
          simp
        · rw [𝒠 hmj] at hmu
          have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
          obtain ⟨hpos, hl⟩ := hlast m u hmu
          exact ⟨by simpa [𝒠 hui] using hpos,
            by simpa [𝒠 hui] using hl⟩
      · rw [if_neg hpref] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [𝒠 hui] using hpos,
          by simpa [𝒠 hui] using hl⟩
  · intro m₁ m₂ u hm₁ hm₂
    dsimp only [gsNextState] at hm₁ hm₂
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
      · exact h1.trans h2.symm
      · subst h1; simp only [𝒧, 𝓎] at hm₁
        rw [𝒠 h2] at hm₂
        exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
      · subst h2; simp only [𝒧, 𝓎] at hm₂
        rw [𝒠 h1] at hm₁
        exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
      · rw [𝒠 h1] at hm₁
        rw [𝒠 h2] at hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
    | some i' =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hm₁ hm₂
        by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
        · exact h1.trans h2.symm
        · subst h1; simp only [𝒧, 𝓎] at hm₁
          rw [𝒠 h2] at hm₂
          exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
        · subst h2; simp only [𝒧, 𝓎] at hm₂
          rw [𝒠 h1] at hm₁
          exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
        · rw [𝒠 h1] at hm₁
          rw [𝒠 h2] at hm₂
          exact hinj m₁ m₂ u hm₁ hm₂
      · rw [if_neg hpref] at hm₁ hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
  · intro u m hum
    dsimp only [gsNextState] at hum ⊢
    by_cases hmj : m = j
    · subst hmj
      cases hcur : st.engaged m with
      | none =>
        have hui : u = i := by
          by_contra hne
          rw [𝒠 hne] at hum
          obtain ⟨i', hi', -⟩ := hprop u m hum
          rw [hcur] at hi'; simp at hi'
        subst hui
        exact ⟨u, by simp, le_rfl⟩
      | some i' =>
        dsimp only
        by_cases hpref : M m i < M m i'
        · rw [if_pos hpref]
          refine ⟨i, by simp, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_rfl
          · rw [𝒠 hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact le_trans hpref.le hle
        · rw [if_neg hpref]
          refine ⟨i', hcur, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_of_not_gt hpref
          · rw [𝒠 hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact hle
    · have hum' : m ∈ st.hist u := by
        by_cases hui : u = i
        · subst hui
          simp only [𝒧, 𝔞, 𝓸] at hum
          exact hum.resolve_right hmj
        · rwa [𝒠 hui] at hum
      obtain ⟨i', hi', hle⟩ := hprop u m hum'
      refine ⟨i', ?_, hle⟩
      cases hcur : st.engaged j with
      | none => simp [𝒠 hmj, hi']
      | some i'' =>
        by_cases hpref : M j i < M j i''
        · simp [hpref, 𝒠 hmj, hi']
        · simp [hpref, hi']

private def noStableReject {n : ℕ} (W M : Fin n → Matching n) (st : GSState n) : Prop :=
  ∀ m' : Matching n, stable (W, M) m' → ∀ i j : Fin n,
    j ∈ st.hist i → st.engaged j ≠ some i → m' i ≠ j

private lemma noStableReject_next {n : ℕ} {W M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) (hcomp : ∀ u, compatOne (st.hist u) (W u))
    (hnr : noStableReject W M st) {i : Fin n} (hi : ¬ isMatched st.engaged i)
    (hlt : (st.hist i).length < n) :
    let j := (W i).symm ⟨(st.hist i).length, hlt⟩
    noStableReject W M (gsNextState M st i j) := by
  intro j m' hm' u m hum hnot_eng hm'_eq
  have hj_not : j ∉ st.hist i := by
    intro hmem
    obtain ⟨r, hr, heq⟩ := 𝓛 hmem
    have h1 := hcomp i r hr (lt_trans hr hlt)
    have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
      h1.trans heq
    have h3 := congrArg Fin.val ((W i).symm.injective h2)
    dsimp only at h3
    omega
  -- Helper: if u' is engaged to j, then u' prefers j over any later proposals, and every j' better than j for u' was already proposed
  have hprefer_better : ∀ (v : Fin n) (a : Fin n),
      W v a < W v j → v = i → a ∈ st.hist i := by
    intro v a hwa hvi
    subst hvi
    have hrank : (W v a).1 < (st.hist v).length := by
      have : W v j = ⟨(st.hist v).length, hlt⟩ := (W v).apply_symm_apply _
      rw [this] at hwa
      exact hwa
    have h1 := hcomp v (W v a).1 hrank (W v a).2
    have h2 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h2] at h1
    rw [h1]
    exact 𝓙 hrank
  have hprefer_eng : ∀ (v : Fin n) (a : Fin n), st.engaged j = some v →
      W v a < W v j → a ∈ st.hist v := by
    intro v a hv_eng hwa
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 j v hv_eng
    have hlen_v := hv.2.1 v
    have h1 := hcomp v ((st.hist v).length - 1) (by omega) (by omega)
    rw [hlast] at h1
    have hrank_j : (W v j).1 = (st.hist v).length - 1 := by
      have := congrArg (W v) h1
      rw [(W v).apply_symm_apply] at this
      exact congrArg Fin.val this.symm
    have hrank_a : (W v a).1 < (st.hist v).length := by
      have : (W v a).1 < (W v j).1 := hwa
      omega
    have h2 := hcomp v (W v a).1 hrank_a (W v a).2
    have h3 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h3] at h2
    rw [h2]
    exact 𝓙 hrank_a
  -- Check if (u, m) is newly rejected at this step
  dsimp only [gsNextState] at hum hnot_eng
  by_cases hmj : m = j
  · subst hmj
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      have hui : u ≠ i := fun h => hnot_eng (by simp [h])
      rw [𝒠 hui] at hum
      obtain ⟨i', hi', -⟩ := hv.2.2.2.2 u j hum
      rw [hcur] at hi'; simp at hi'
    | some i' =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hnot_eng
        have hui : u ≠ i := fun h => hnot_eng (by simp [h])
        rw [𝒠 hui] at hum
        by_cases hui' : u = i'
        · subst hui'
          have hm'_i_gt : W i j < W i (m' i) → False := by
            intro hlt_wi
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i j ⟨hlt_wi, by rw [hsym]; exact hpref⟩
          have hm'_i_ne : m' i ≠ j := fun h => hui (m'.injective (h.trans hm'_eq.symm)).symm
          have hlt_im : W i (m' i) < W i j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i_gt) (fun h => hm'_i_ne ((W i).injective h))
          have hmem_hi : m' i ∈ st.hist i := hprefer_better i (m' i) hlt_im rfl
          have hnot_i_eng : st.engaged (m' i) ≠ some i := fun h => hi ⟨m' i, h⟩
          exact hnr m' hm' i (m' i) hmem_hi hnot_i_eng rfl
        · exact hnr m' hm' u j hum (by rw [hcur]; intro h; exact hui' (𝓰 h).symm) hm'_eq
      · rw [if_neg hpref] at hnot_eng
        by_cases hui : u = i
        · subst hui
          have hi'_ne : i' ≠ u := fun h => hi ⟨j, h ▸ hcur⟩
          have hpref' : M j i' < M j u :=
            lt_of_le_of_ne (le_of_not_gt hpref) (fun h => hi'_ne ((M j).injective h))
          have hm'_i'_gt : W i' j < W i' (m' i') → False := by
            intro hlt_wi'
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i' j ⟨hlt_wi', by rw [hsym]; exact hpref'⟩
          have hm'_i'_ne : m' i' ≠ j := fun h => hi'_ne (m'.injective (h.trans hm'_eq.symm))
          have hlt_i'm : W i' (m' i') < W i' j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i'_gt) (fun h => hm'_i'_ne ((W i').injective h))
          have hmem_hi' : m' i' ∈ st.hist i' := hprefer_eng i' (m' i') hcur hlt_i'm
          have hnot_i'_eng : st.engaged (m' i') ≠ some i' := fun h =>
            hm'_i'_ne (hv.2.2.2.1 (m' i') j i' h hcur)
          exact hnr m' hm' i' (m' i') hmem_hi' hnot_i'_eng rfl
        · rw [𝒠 hui] at hum
          exact hnr m' hm' u j hum hnot_eng hm'_eq
  · have hum' : m ∈ st.hist u := by
      by_cases hui : u = i
      · subst hui
        simp only [𝒧, 𝔞, 𝓸] at hum
        exact hum.resolve_right hmj
      · rwa [𝒠 hui] at hum
    have hnot_eng' : st.engaged m ≠ some u := by
      cases hcur : st.engaged j with
      | none => simpa [hcur, 𝒠 hmj] using hnot_eng
      | some i' =>
        by_cases hpref : M j i < M j i'
        · simpa [hcur, hpref, 𝒠 hmj] using hnot_eng
        · simpa [hcur, hpref] using hnot_eng
    exact hnr m' hm' u m hum' hnot_eng' hm'_eq

private noncomputable def gsRunAux {n : ℕ} (W M : Fin n → Matching n) :
    ℕ → GSState n → GSState n
  | 0, st => st
  | fuel + 1, st =>
    match firstUnmatched st.engaged with
    | none => st
    | some i =>
      if hlt : (st.hist i).length < n then
        gsRunAux W M fuel (gsNextState M st i ((W i).symm ⟨(st.hist i).length, hlt⟩))
      else st

private def initGS (n : ℕ) : GSState n := ⟨fun _ => [], fun _ => none⟩

private noncomputable def gsRun {n : ℕ} (p : Profile n) : GSState n :=
  gsRunAux p.1 p.2 (n * n) (initGS n)

private lemma gsRunAux_spec {n : ℕ} (W M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      (∀ u, compatOne (st.hist u) (W u)) →
      noStableReject W M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      let fin := gsRunAux W M fuel st
      validGS M fin ∧
      (∀ u, compatOne (fin.hist u) (W u)) ∧
      noStableReject W M fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    refine ⟨hv, hcomp, hnr, fun u => ?_⟩
    by_contra hu
    have hlt := validGS_unmatched_lt hv hu
    have hsum_lt : ∑ v : Fin n, (st.hist v).length < n * n := by
      calc ∑ v : Fin n, (st.hist v).length
          < ∑ _v : Fin n, n := 𝓺 (fun v _ => hv.2.1 v) ⟨u, 𝒣 u, hlt⟩
        _ = n * n := by simp
    omega
  | succ fuel ih =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    cases hfu : firstUnmatched st.engaged with
    | none =>
      exact ⟨hv, hcomp, hnr, (firstUnmatched_none_iff st.engaged).mp hfu⟩
    | some i =>
      dsimp only
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      rw [dif_pos hlt]
      let j := (W i).symm ⟨(st.hist i).length, hlt⟩
      have hj_not : j ∉ st.hist i := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := 𝓛 hmem
        have h1 := hcomp i r hr (lt_trans hr hlt)
        have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
          h1.trans heq
        have h3 := congrArg Fin.val ((W i).symm.injective h2)
        dsimp only at h3
        omega
      have hv' : validGS M (gsNextState M st i j) := validGS_next hv hi hj_not
      have hcomp' : ∀ u, compatOne ((gsNextState M st i j).hist u) (W u) := by
        intro u
        dsimp only [gsNextState]
        by_cases hui : u = i
        · subst hui
          rw [𝒧]
          intro r hr hrn
          simp only [𝓢, 𝓖] at hr
          by_cases hrl : r < (st.hist u).length
          · rw [𝓡 hrl]
            exact hcomp u r hrl hrn
          · have hreq : r = (st.hist u).length := by omega
            subst hreq
            simp [j]
        · rw [𝒠 hui]
          exact hcomp u
      have hnr' : noStableReject W M (gsNextState M st i j) :=
        noStableReject_next hv hcomp hnr hi hlt
      have hsum_inc : ∑ u : Fin n, ((gsNextState M st i j).hist u).length =
          (∑ u : Fin n, (st.hist u).length) + 1 := by
        dsimp only [gsNextState]
        rw [← 𝓣 _ _ (𝒣 i),
            ← 𝓣 _ (fun u => (st.hist u).length) (𝒣 i)]
        simp only [𝒧, 𝓢, 𝓖]
        have hrest : ∑ u ∈ 𝒡.erase i, (𝒦 st.hist i (st.hist i ++ [j]) u).length =
            ∑ u ∈ 𝒡.erase i, (st.hist u).length := 𝒬 rfl fun u hu => by rw [𝒠 (𝓯 hu)]
        rw [hrest]
        omega
      have hsum_le : ∑ u : Fin n, (st.hist u).length < n * n := by
        calc ∑ u : Fin n, (st.hist u).length
            < ∑ _u : Fin n, n := 𝓺 (fun u _ => hv.2.1 u) ⟨i, 𝒣 i, hlt⟩
          _ = n * n := by simp
      exact ih (gsNextState M st i j) hv' hcomp' hnr' (by omega)

private lemma gsRun_proposerOptimal {n : ℕ} (p : Profile n) :
    let fin := gsRun p
    proposerOptimal p (partner p) ∧
    (∀ i : Fin n, fin.engaged (partner p i) = some i) ∧
    (∀ i : Fin n, (fin.hist i).length = (p.1 i (partner p i)).1 + 1) ∧
    (∀ i j : Fin n, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (partner p i)).1) := by
  have hv0 : validGS p.2 (initGS n) := by
    refine ⟨fun _ => 𝔏, fun _ => 𝔁 n, ?_, ?_, ?_⟩ <;> simp [initGS]
  have hcomp0 : ∀ u, compatOne ((initGS n).hist u) (p.1 u) := fun u r hr _ => by simp [initGS] at hr
  have hnr0 : noStableReject p.1 p.2 (initGS n) := fun _ _ _ _ hm _ _ => by simp [initGS] at hm
  let fin := gsRun p
  obtain ⟨hv, hcomp, hnr, hall⟩ :
      validGS p.2 fin ∧
      (∀ u, compatOne (fin.hist u) (p.1 u)) ∧
      noStableReject p.1 p.2 fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) :=
    gsRunAux_spec p.1 p.2 (n * n) (initGS n) hv0 hcomp0 hnr0 (by simp [initGS])
  let f : Fin n → Fin n := fun i => (hall i).choose
  have hf_eng : ∀ i, fin.engaged (f i) = some i := fun i => (hall i).choose_spec
  have hf_inj : 𝓠 f := by
    intro i₁ i₂ h
    have h1 := hf_eng i₁
    rw [h, hf_eng i₂] at h1
    exact (𝓰 h1).symm
  have hf_bij : 𝕃 f := ⟨hf_inj, 𝓅.mp hf_inj⟩
  let m : Matching n := Equiv.ofBijective f hf_bij
  have hm_eng : ∀ i, fin.engaged (m i) = some i := fun i => hf_eng i
  have hm_len : ∀ i, (fin.hist i).length = (p.1 i (m i)).1 + 1 := by
    intro i
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 (m i) i (hm_eng i)
    have h1 := hcomp i ((fin.hist i).length - 1) (by omega) (by have := hv.2.1 i; omega)
    rw [hlast] at h1
    have h2 := congrArg (p.1 i) h1
    rw [(p.1 i).apply_symm_apply] at h2
    have h3 := congrArg Fin.val h2
    dsimp only at h3
    omega
  have hm_hist : ∀ i j, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (m i)).1 := by
    intro i j
    constructor
    · intro hj
      obtain ⟨r, hr, heq⟩ := 𝓛 hj
      have h1 := hcomp i r hr (lt_of_lt_of_le hr (hv.2.1 i))
      rw [heq] at h1
      have h2 := congrArg (p.1 i) h1
      rw [(p.1 i).apply_symm_apply] at h2
      have h3 := congrArg Fin.val h2
      dsimp only at h3
      have := hm_len i
      omega
    · intro hle
      have hlt : (p.1 i j).1 < (fin.hist i).length := by rw [hm_len i]; omega
      have h1 := hcomp i (p.1 i j).1 hlt (p.1 i j).2
      have h2 : (p.1 i).symm ⟨(p.1 i j).1, (p.1 i j).2⟩ = j := by simp
      rw [h2] at h1
      rw [h1]
      exact 𝓙 hlt
  have hm_opt : proposerOptimal p m := by
    refine ⟨?_, ?_⟩
    · intro i j ⟨h1, h2⟩
      have hmem : j ∈ fin.hist i := (hm_hist i j).mpr (le_of_lt h1)
      obtain ⟨i', hi', hle⟩ := hv.2.2.2.2 i j hmem
      have hi'_eq : i' = m.symm j := by
        have h3 := hm_eng (m.symm j)
        rw [m.apply_symm_apply, hi'] at h3
        exact 𝓰 h3
      subst hi'_eq
      exact not_le_of_gt h2 hle
    · intro m' hm' i
      by_contra hlt
      push Not at hlt
      have hmem : m' i ∈ fin.hist i := (hm_hist i (m' i)).mpr (le_of_lt hlt)
      have hne : m' i ≠ m i := fun h => ne_of_lt hlt (congrArg (p.1 i) h)
      have hnot_eng : fin.engaged (m' i) ≠ some i := fun h => hne (hv.2.2.2.1 (m' i) (m i) i h (hm_eng i))
      exact hnr m' hm' i (m' i) hmem hnot_eng rfl
  have hpartner_eq : partner p = m := by
    unfold partner
    rw [dif_pos ⟨m, hm_opt⟩]
    have hopt' := (⟨m, hm_opt⟩ : ∃ m, proposerOptimal p m).choose_spec
    refine Equiv.ext fun i => ?_
    apply (p.1 i).injective
    exact le_antisymm (hopt'.2 m hm_opt.1 i) (hm_opt.2 _ hopt'.1 i)
  rw [hpartner_eq]
  exact ⟨hm_opt, hm_eng, hm_len, hm_hist⟩

private lemma gsRunAux_eq_of_agree {n : ℕ} (W₁ M₁ W₂ M₂ : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M₁ st →
      (∀ u, compatOne (st.hist u) (W₁ u)) →
      (∀ i r (_hr : r < ((gsRunAux W₁ M₁ fuel st).hist i).length) (hrn : r < n),
        (W₁ i).symm ⟨r, hrn⟩ = (W₂ i).symm ⟨r, hrn⟩) →
      (∀ i j, j ∈ (gsRunAux W₁ M₁ fuel st).hist i → M₁ j i = M₂ j i) →
      gsRunAux W₁ M₁ fuel st = gsRunAux W₂ M₂ fuel st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro st hv hcomp hW hM
    dsimp only [gsRunAux]
    cases hfu : firstUnmatched st.engaged with
    | none => rfl
    | some i =>
      dsimp only
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      rw [dif_pos hlt, dif_pos hlt]
      have hmono_hist : ∀ (f : ℕ) (s : GSState n) (u : Fin n),
          (s.hist u).length ≤ ((gsRunAux W₁ M₁ f s).hist u).length ∧
          ∀ a ∈ s.hist u, a ∈ (gsRunAux W₁ M₁ f s).hist u := by
        intro f
        induction f with
        | zero => intro s u; exact ⟨le_rfl, fun _ h => h⟩
        | succ f ihf =>
          intro s u
          dsimp only [gsRunAux]
          cases firstUnmatched s.engaged with
          | none => exact ⟨le_rfl, fun _ h => h⟩
          | some i' =>
            dsimp only
            by_cases hlt' : (s.hist i').length < n
            · rw [dif_pos hlt']
              obtain ⟨h1, h2⟩ := ihf (gsNextState M₁ s i' ((W₁ i').symm ⟨(s.hist i').length, hlt'⟩)) u
              have hstep : (s.hist u).length ≤ ((gsNextState M₁ s i' ((W₁ i').symm ⟨(s.hist i').length, hlt'⟩)).hist u).length ∧
                  ∀ a ∈ s.hist u, a ∈ (gsNextState M₁ s i' ((W₁ i').symm ⟨(s.hist i').length, hlt'⟩)).hist u := by
                dsimp only [gsNextState]
                by_cases hu : u = i'
                · subst hu; simp; exact fun a ha => Or.inl ha
                · simp [𝒠 hu]
              exact ⟨hstep.1.trans h1, fun a ha => h2 a (hstep.2 a ha)⟩
            · rw [dif_neg hlt']; exact ⟨le_rfl, fun _ h => h⟩
      let j₁ := (W₁ i).symm ⟨(st.hist i).length, hlt⟩
      let st1 := gsNextState M₁ st i j₁
      have hj₁_not : j₁ ∉ st.hist i := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := 𝓛 hmem
        have h1 := hcomp i r hr (lt_trans hr hlt)
        have h2 : (W₁ i).symm ⟨r, lt_trans hr hlt⟩ = (W₁ i).symm ⟨(st.hist i).length, hlt⟩ := h1.trans heq
        have h3 := congrArg Fin.val ((W₁ i).symm.injective h2)
        dsimp only at h3
        omega
      have hv1 : validGS M₁ st1 := validGS_next hv hi hj₁_not
      have hcomp1 : ∀ u, compatOne (st1.hist u) (W₁ u) := by
        intro u
        dsimp only [st1, gsNextState]
        by_cases hui : u = i
        · subst hui
          rw [𝒧]
          intro r hr hrn
          simp only [𝓢, 𝓖] at hr
          by_cases hrl : r < (st.hist u).length
          · rw [𝓡 hrl]
            exact hcomp u r hrl hrn
          · have hreq : r = (st.hist u).length := by omega
            subst hreq
            simp [j₁]
        · rw [𝒠 hui]
          exact hcomp u
      have hfin_eq : gsRunAux W₁ M₁ (fuel + 1) st = gsRunAux W₁ M₁ fuel st1 := by
        simp [gsRunAux, hfu, hlt, st1, j₁]
      have hlen_lt : (st.hist i).length < ((gsRunAux W₁ M₁ (fuel + 1) st).hist i).length := by
        rw [hfin_eq]
        have h1 := (hmono_hist fuel st1 i).1
        have h2 : (st1.hist i).length = (st.hist i).length + 1 := by simp [st1, gsNextState]
        omega
      have hj_eq : j₁ = (W₂ i).symm ⟨(st.hist i).length, hlt⟩ :=
        hW i (st.hist i).length hlen_lt hlt
      have hnext_eq : gsNextState M₁ st i j₁ = gsNextState M₂ st i ((W₂ i).symm ⟨(st.hist i).length, hlt⟩) := by
        rw [← hj_eq]
        dsimp only [gsNextState]
        congr 1
        cases hcur : st.engaged j₁ with
        | none => rfl
        | some i' =>
          have hj₁_i : j₁ ∈ (gsRunAux W₁ M₁ (fuel + 1) st).hist i := by
            rw [hfin_eq]
            exact (hmono_hist fuel st1 i).2 j₁ (by simp [st1, gsNextState])
          have hM_i : M₁ j₁ i = M₂ j₁ i := hM i j₁ hj₁_i
          obtain ⟨hpos', hlast'⟩ := hv.2.2.1 j₁ i' hcur
          have hj₁_mem_i' : j₁ ∈ st.hist i' := by
            rw [← hlast']
            exact 𝓙 (by omega)
          have hM_i' : M₁ j₁ i' = M₂ j₁ i' := by
            apply hM i' j₁
            rw [hfin_eq]
            apply (hmono_hist fuel st1 i').2
            dsimp only [st1, gsNextState]
            by_cases hu : i' = i
            · subst hu; simp [hj₁_mem_i']
            · simp [𝒠 hu, hj₁_mem_i']
          dsimp only
          rw [hM_i, hM_i']
      rw [← hnext_eq]
      exact ih st1 hv1 hcomp1 (by rwa [← hfin_eq]) (by rwa [← hfin_eq])

private lemma partner_eq_of_non_touching_move {n : ℕ} (p : Profile n) (m : Move n)
    (hW : m.1.1 = true →
      (p.1 m.1.2 (partner p m.1.2)).1 < m.2.1.1 ∧ (p.1 m.1.2 (partner p m.1.2)).1 < m.2.2.1)
    (hM : m.1.1 = false →
      ∀ i : Fin n, (p.1 i m.1.2).1 ≤ (p.1 i (partner p i)).1 →
        p.2 m.1.2 i ≠ m.2.1 ∧ p.2 m.1.2 i ≠ m.2.2) :
    partner (swapAt p m) = partner p := by
  have hv0 : validGS p.2 (initGS n) := by
    refine ⟨fun _ => 𝔏, fun _ => 𝔁 n, ?_, ?_, ?_⟩ <;> simp [initGS]
  have hcomp0 : ∀ u, compatOne ((initGS n).hist u) (p.1 u) := fun u r hr _ => by simp [initGS] at hr
  obtain ⟨-, heng1, hlen1, hhist1⟩ := gsRun_proposerOptimal p
  obtain ⟨-, heng2, -, -⟩ := gsRun_proposerOptimal (swapAt p m)
  have hgs_eq : gsRun p = gsRun (swapAt p m) := by
    unfold gsRun
    refine gsRunAux_eq_of_agree p.1 p.2 (swapAt p m).1 (swapAt p m).2 (n * n) (initGS n) hv0 hcomp0 ?_ ?_
    · intro i r hr hrn
      rcases m with ⟨⟨b, i₀⟩, ⟨a, c⟩⟩
      cases b with
      | false => rfl
      | true =>
        by_cases hii : i = i₀
        · subst hii
          have hlt := hW rfl
          dsimp only at hlt
          have hr_le : r ≤ (p.1 i (partner p i)).1 := by
            have := hlen1 i; dsimp only [gsRun] at this; omega
          have hra : (⟨r, hrn⟩ : Fin n) ≠ a := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hrc : (⟨r, hrn⟩ : Fin n) ≠ c := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [swapAt, ↓reduceIte, 𝒧, Equiv.symm_trans_apply, Equiv.symm_swap]
          rw [Equiv.swap_apply_of_ne_of_ne hra hrc]
        · simp [swapAt, 𝒠 hii]
    · intro i j hj
      rcases m with ⟨⟨b, j₀⟩, ⟨a, c⟩⟩
      cases b with
      | true => rfl
      | false =>
        by_cases hjj : j = j₀
        · subst hjj
          have hle : (p.1 i j).1 ≤ (p.1 i (partner p i)).1 := (hhist1 i j).mp hj
          obtain ⟨hna, hnc⟩ := hM rfl i hle
          simp only [swapAt, 𝕑, ↓reduceIte, 𝒧, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hna hnc]
        · simp [swapAt, 𝒠 hjj]
  refine Equiv.ext fun i => ?_
  have h1 := heng1 i
  have h2 := heng2 i
  rw [← hgs_eq] at h2
  obtain ⟨hv_fin, -, -, -⟩ := gsRunAux_spec p.1 p.2 (n * n) (initGS n) hv0 hcomp0
    (fun _ _ _ _ hm _ _ => by simp [initGS] at hm) (by simp [initGS])
  exact hv_fin.2.2.2.1 (partner (swapAt p m) i) (partner p i) i h2 h1

private lemma dirichlet_matched_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * moment (matched (n := n)) (fun x => matched x - tagStep matched x) ≤
      2 * avg (totalProposals (n := n)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [moment_sub_tagStep_eq hn]
  have hcard_tag : (𝒩 (TaggedState n) : ℝ) = (n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ) := by
    simp [TaggedState, 𝓉, 𝒯, mul_assoc]
  have hinner_diff : ∀ (p : Profile n) (m : Move n),
      (∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2) ≤
        if partner (swapAt p m) = partner p then (0 : ℝ) else 2 * (n : ℝ) := by
    intro p m
    split_ifs with heq
    · have h0 : ∀ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 = 0 := by
        intro ij; simp [matched, heq]
      simp [h0]
    · have hle : ∀ ij : Fin n × Fin n,
          (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 ≤
            matched (ij, swapAt p m) + matched (ij, p) := by
        intro ij
        simp only [matched]
        split_ifs <;> norm_num
      calc ∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2
          ≤ ∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) + matched (ij, p)) := 𝒰 fun ij _ => hle ij
        _ = (∑ ij : Fin n × Fin n, matched (ij, swapAt p m)) + ∑ ij : Fin n × Fin n, matched (ij, p) := 𝒵
        _ = (n : ℝ) + (n : ℝ) := by
            have hsum_m : ∀ q : Profile n, ∑ ij : Fin n × Fin n, matched (ij, q) = (n : ℝ) := by
              intro q
              rw [𝓂]
              simp [matched, 𝔒]
            rw [hsum_m, hsum_m]
        _ = 2 * (n : ℝ) := by ring
  have hbad_count : ∀ p : Profile n,
      ((distinctMoves n).filter fun m => partner (swapAt p m) ≠ partner p).card ≤
        4 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by
    intro p
    let badW : Finset (Move n) :=
      𝒡.filter fun m : Move n => m.1.1 = true ∧
        (m.2.1.1 ≤ (p.1 m.1.2 (partner p m.1.2)).1 ∨ m.2.2.1 ≤ (p.1 m.1.2 (partner p m.1.2)).1)
    let badM : Finset (Move n) :=
      𝒡.filter fun m : Move n => m.1.1 = false ∧
        ∃ i : Fin n, (p.1 i m.1.2).1 ≤ (p.1 i (partner p i)).1 ∧
          (p.2 m.1.2 i = m.2.1 ∨ p.2 m.1.2 i = m.2.2)
    have hsub : (distinctMoves n).filter (fun m => partner (swapAt p m) ≠ partner p) ⊆ badW ∪ badM := by
      intro m hm
      have hne : partner (swapAt p m) ≠ partner p := (𝒢.mp hm).2
      by_contra hnot
      apply hne
      apply partner_eq_of_non_touching_move p m
      · intro htrue
        by_contra hle
        apply hnot
        refine 𝔜 _ (𝒢.mpr ⟨𝒣 _, htrue, ?_⟩)
        omega
      · intro hfalse i hle
        by_contra hhit
        apply hnot
        refine 𝔚 _ (𝒢.mpr ⟨𝒣 _, hfalse, i, hle, ?_⟩)
        tauto
    have hcardW : badW.card ≤ 2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by
      have hbi : badW ⊆ 𝒡.biUnion fun i : Fin n =>
          ((𝒡.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ 𝒡).image
            (fun q => ((true, i), q)) ∪
          (𝒡 ×ˢ (𝒡.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).image
            (fun q => ((true, i), q)) := by
        intro m hm
        rcases m with ⟨⟨b, i⟩, ⟨a, c⟩⟩
        rcases (𝒢.mp hm).2 with ⟨hb, h1 | h2⟩
        · dsimp only at hb h1; subst hb
          refine 𝓶.mpr ⟨i, 𝒣 i, 𝔜 _ ?_⟩
          exact 𝓃.mpr ⟨(a, c), 𝕌.mpr ⟨𝒢.mpr ⟨𝒣 _, h1⟩, 𝒣 _⟩, rfl⟩
        · dsimp only at hb h2; subst hb
          refine 𝓶.mpr ⟨i, 𝒣 i, 𝔚 _ ?_⟩
          exact 𝓃.mpr ⟨(a, c), 𝕌.mpr ⟨𝒣 _, 𝒢.mpr ⟨𝒣 _, h2⟩⟩, rfl⟩
      have hfilt_le : ∀ k : ℕ, (𝒡.filter fun a : Fin n => a.1 ≤ k).card ≤ k + 1 := by
        intro k
        have hsub' : (𝒡.filter fun a : Fin n => a.1 ≤ k).image Fin.val ⊆ 𝒼 (k + 1) := by
          intro x hx
          rcases 𝓃.mp hx with ⟨a, ha, rfl⟩
          exact 𝒽.mpr (𝕗 (𝒢.mp ha).2)
        calc (𝒡.filter fun a : Fin n => a.1 ≤ k).card
            = ((𝒡.filter fun a : Fin n => a.1 ≤ k).image Fin.val).card :=
              (𝒾 _ Fin.val_injective).symm
          _ ≤ (𝒼 (k + 1)).card := 𝓀 hsub'
          _ = k + 1 := 𝓋 (k + 1)
      calc badW.card
          ≤ ∑ i : Fin n, (((𝒡.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ 𝒡).image
              (fun q => ((true, i), q)) ∪
            (𝒡 ×ˢ (𝒡.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).image
              (fun q => ((true, i), q))).card :=
            (𝓀 hbi).trans 𝔺
        _ ≤ ∑ i : Fin n, (2 * n * ((p.1 i (partner p i)).1 + 1)) := by
            refine 𝒰 fun i _ => ?_
            calc _ ≤ (((𝒡.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ 𝒡).image
                    (fun q => ((true, i), q))).card +
                  ((𝒡 ×ˢ (𝒡.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).image
                    (fun q => ((true, i), q))).card := 𝔣 _ _
              _ ≤ ((𝒡.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ (𝒡 : Finset (Fin n))).card +
                  ((𝒡 : Finset (Fin n)) ×ˢ (𝒡.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).card :=
                add_le_add 𝔅 𝔅
              _ ≤ ((p.1 i (partner p i)).1 + 1) * n + n * ((p.1 i (partner p i)).1 + 1) := by
                rw [𝔥, 𝔥, 𝒳, 𝒯]
                exact add_le_add (Nat.mul_le_mul_right n (hfilt_le _)) (Nat.mul_le_mul_left n (hfilt_le _))
              _ = 2 * n * ((p.1 i (partner p i)).1 + 1) := by ring
        _ = 2 * n * ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1) := by rw [← 𝒴]
    have hcardM : badM.card ≤ 2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by
      let propPairs : Finset (Fin n × Fin n) :=
        𝒡.filter fun ij : Fin n × Fin n => (p.1 ij.1 ij.2).1 ≤ (p.1 ij.1 (partner p ij.1)).1
      have hbi : badM ⊆ propPairs.biUnion fun ij =>
          (𝒡.image fun c : Fin n => ((false, ij.2), (p.2 ij.2 ij.1, c))) ∪
          (𝒡.image fun a : Fin n => ((false, ij.2), (a, p.2 ij.2 ij.1))) := by
        intro m hm
        rcases m with ⟨⟨b, j⟩, ⟨a, c⟩⟩
        rcases (𝒢.mp hm).2 with ⟨hb, i, hle, h1 | h2⟩
        · dsimp only at hb h1; subst hb
          refine 𝓶.mpr ⟨(i, j), 𝒢.mpr ⟨𝒣 _, hle⟩, 𝔜 _ (𝓃.mpr ⟨c, 𝒣 _, by simp [h1]⟩)⟩
        · dsimp only at hb h2; subst hb
          refine 𝓶.mpr ⟨(i, j), 𝒢.mpr ⟨𝒣 _, hle⟩, 𝔚 _ (𝓃.mpr ⟨a, 𝒣 _, by simp [h2]⟩)⟩
      have hprop_card : propPairs.card = ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1) := by
        have hfib : propPairs.card = ∑ i : Fin n, (𝒡.filter fun j : Fin n =>
            (p.1 i j).1 ≤ (p.1 i (partner p i)).1).card := by
          have hprod : propPairs = 𝒡.biUnion fun i : Fin n =>
              (𝒡.filter fun j : Fin n => (p.1 i j).1 ≤ (p.1 i (partner p i)).1).image (fun j => (i, j)) := by
            ext ⟨i, j⟩
            simp [propPairs]
          rw [hprod, 𝔉]
          · refine 𝒬 rfl fun i _ => 𝒾 _ (fun j₁ j₂ h => (Prod.mk.inj h).2)
          · intro i₁ _ i₂ _ hne
            refine 𝓳.mpr fun q h1 h2 => hne ?_
            rcases 𝓃.mp h1 with ⟨_, _, rfl⟩
            rcases 𝓃.mp h2 with ⟨_, _, h⟩
            exact (Prod.mk.inj h).1.symm
        rw [hfib]
        refine 𝒬 rfl fun i _ => ?_
        have hbij : (𝒡.filter fun j : Fin n => (p.1 i j).1 ≤ (p.1 i (partner p i)).1).card =
            (𝒼 ((p.1 i (partner p i)).1 + 1)).card := by
          refine 𝓫 (fun j _ => (p.1 i j).1) ?_ ?_ ?_
          · intro j hj; exact 𝒽.mpr (𝕗 (𝒢.mp hj).2)
          · intro j₁ _ j₂ _ h; exact (p.1 i).injective (Fin.ext h)
          · intro r hr
            have hlt : r < n := lt_of_lt_of_le (𝒽.mp hr) (p.1 i (partner p i)).2
            refine ⟨(p.1 i).symm ⟨r, hlt⟩, 𝒢.mpr ⟨𝒣 _, ?_⟩, ?_⟩
            · simp only [Equiv.apply_symm_apply]; exact 𝕜.mp (𝒽.mp hr)
            · simp
        rw [hbij, 𝓋]
      calc badM.card
          ≤ ∑ ij ∈ propPairs, ((𝒡.image fun c : Fin n => ((false, ij.2), (p.2 ij.2 ij.1, c))) ∪
              (𝒡.image fun a : Fin n => ((false, ij.2), (a, p.2 ij.2 ij.1)))).card :=
            (𝓀 hbi).trans 𝔺
        _ ≤ ∑ _ij ∈ propPairs, (2 * n) := by
            refine 𝒰 fun ij _ => ?_
            calc _ ≤ (𝒡.image fun c : Fin n => ((false, ij.2), (p.2 ij.2 ij.1, c))).card +
                  (𝒡.image fun a : Fin n => ((false, ij.2), (a, p.2 ij.2 ij.1))).card := 𝔣 _ _
              _ ≤ (𝒡 : Finset (Fin n)).card + (𝒡 : Finset (Fin n)).card :=
                add_le_add 𝔅 𝔅
              _ = 2 * n := by rw [𝒳, 𝒯]; omega
        _ = 2 * n * propPairs.card := by rw [𝒭, smul_eq_mul, mul_comm]
        _ = 2 * n * ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1) := by rw [hprop_card]
    calc ((distinctMoves n).filter fun m => partner (swapAt p m) ≠ partner p).card
        ≤ (badW ∪ badM).card := 𝓀 hsub
      _ ≤ badW.card + badM.card := 𝔣 badW badM
      _ ≤ 2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) +
          2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := add_le_add hcardW hcardM
      _ = 4 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by ring
  have hsum_le : (∑ m ∈ distinctMoves n, ∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2) ≤
      8 * (n : ℝ) ^ 2 * ∑ p : Profile n, totalProposals p := by
    calc ∑ m ∈ distinctMoves n, ∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2
        = ∑ p : Profile n, ∑ m ∈ distinctMoves n, ∑ ij : Fin n × Fin n,
            (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 := by
          have h1 : ∀ m : Move n,
              (∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2) =
              ∑ p : Profile n, ∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 := fun m => 𝔊 _
          simp_rw [h1]
          exact 𝓇
      _ ≤ ∑ p : Profile n, ∑ m ∈ distinctMoves n,
            if partner (swapAt p m) = partner p then (0 : ℝ) else 2 * (n : ℝ) := 𝒰 fun p _ => 𝒰 fun m _ => hinner_diff p m
      _ = ∑ p : Profile n, (((distinctMoves n).filter fun m => partner (swapAt p m) ≠ partner p).card : ℝ) * (2 * (n : ℝ)) := by
          refine 𝒬 rfl fun p _ => ?_
          rw [𝔎, 𝓱, zero_add, 𝒭, nsmul_eq_mul]
      _ ≤ ∑ p : Profile n, (4 * (n : ℝ) * totalProposals p) * (2 * (n : ℝ)) := by
          refine 𝒰 fun p _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 := 𝓷 (α := ℝ).mpr (hbad_count p)
          simpa [totalProposals] using h1
      _ = 8 * (n : ℝ) ^ 2 * ∑ p : Profile n, totalProposals p := by
          rw [𝒴]
          refine 𝒬 rfl fun p _ => by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp_pos : (0 : ℝ) < (𝒩 (Profile n) : ℝ) := by
    exact_mod_cast (𝓏 (α := Profile n))
  unfold avg
  rw [← 𝒹, hcard_tag]
  have hmc_eq : moveCount n = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := rfl
  rw [hmc_eq]
  have hstep : (n : ℝ) * ((1 / 2 : ℝ) *
        ((∑ m ∈ distinctMoves n, ∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2) /
          ((n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ))) /
        (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) ≤
      (n : ℝ) * ((1 / 2 : ℝ) *
        ((8 * (n : ℝ) ^ 2 * ∑ p : Profile n, totalProposals p) /
          ((n : ℝ) * (n : ℝ) * (𝒩 (Profile n) : ℝ))) /
        (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_le (by positivity)) (by positivity))
      (by positivity)) hn_pos.le
  refine hstep.trans_eq ?_
  field_simp [hn_pos.ne', hnm1_pos.ne', hp_pos.ne']
  ring

-- Coupon collector upper bound on avg totalProposals

private lemma compatOne_append_iff {n : ℕ} {L : List (Fin n)} {j : Fin n} (hlt : L.length < n)
    (π : Matching n) :
    compatOne (L ++ [j]) π ↔ compatOne L π ∧ π.symm ⟨L.length, hlt⟩ = j := by
  constructor
  · intro h
    refine ⟨fun r hr hrn => ?_, ?_⟩
    · have h1 := h r (by simp; omega) hrn
      rwa [𝓡 hr] at h1
    · have h1 := h L.length (by simp) hlt
      simpa using h1
  · rintro ⟨hL, hj⟩ r hr hrn
    simp only [𝓢, 𝓖] at hr
    by_cases hrl : r < L.length
    · rw [𝓡 hrl]
      exact hL r hrl hrn
    · have hreq : r = L.length := by omega
      subst hreq
      simpa using hj

private lemma compat_partition_equal {n : ℕ} (hist : Fin n → List (Fin n)) (i₀ : Fin n)
    (hnodup : (hist i₀).Nodup) (hlt : (hist i₀).length < n) :
    let avail : Finset (Fin n) := 𝒡.filter fun j => j ∉ hist i₀
    avail.card = n - (hist i₀).length ∧
    compat hist = avail.biUnion (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) ∧
    (avail : Set (Fin n)).PairwiseDisjoint (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) ∧
    ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (𝒦 hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (𝒦 hist i₀ (hist i₀ ++ [j₂]))).card := by
  classical
  intro avail
  have havail_card : avail.card = n - (hist i₀).length := by
    have hdisj : Disjoint avail (hist i₀).toFinset := by
      refine 𝓳.mpr fun j hj1 hj2 => (𝒢.mp hj1).2 (𝓻.mp hj2)
    have hun : avail ∪ (hist i₀).toFinset = 𝒡 := by
      ext j
      simp only [𝔕, avail, 𝒢, 𝒣, true_and, 𝓻, iff_true]
      exact (Classical.em (j ∈ hist i₀)).symm
    have hsum := 𝓈 hdisj
    rw [hun, 𝒳, 𝒯, 𝓼 hnodup] at hsum
    omega
  have hpart : compat hist = avail.biUnion (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) := by
    ext W
    simp only [compat, 𝒢, 𝒣, true_and, 𝓶, avail]
    constructor
    · intro hW
      let j := (W i₀).symm ⟨(hist i₀).length, hlt⟩
      have hj_not : j ∉ hist i₀ := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := 𝓛 hmem
        have h1 := hW i₀ r hr (lt_trans hr hlt)
        have h2 : (W i₀).symm ⟨r, lt_trans hr hlt⟩ = (W i₀).symm ⟨(hist i₀).length, hlt⟩ := h1.trans heq
        have h3 := congrArg Fin.val ((W i₀).symm.injective h2)
        dsimp only at h3
        omega
      refine ⟨j, hj_not, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        rw [𝒧, compatOne_append_iff hlt]
        exact ⟨hW u, rfl⟩
      · rw [𝒠 hui]; exact hW u
    · rintro ⟨j, -, hW⟩ u
      by_cases hui : u = i₀
      · subst hui
        have h1 := hW u
        rw [𝒧, compatOne_append_iff hlt] at h1
        exact h1.1
      · have h1 := hW u; rwa [𝒠 hui] at h1
  have hdisj_bi : (avail : Set (Fin n)).PairwiseDisjoint
      (fun j => compat (𝒦 hist i₀ (hist i₀ ++ [j]))) := by
    intro j₁ _ j₂ _ hne
    refine 𝓳.mpr fun W hW1 hW2 => hne ?_
    have h1 := (𝒢.mp hW1).2 i₀
    have h2 := (𝒢.mp hW2).2 i₀
    rw [𝒧, compatOne_append_iff hlt] at h1 h2
    exact h1.2.symm.trans h2.2
  have heq_card : ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (𝒦 hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (𝒦 hist i₀ (hist i₀ ++ [j₂]))).card := by
    intro j₁ hj₁ j₂ hj₂
    have hj₁_not : j₁ ∉ hist i₀ := (𝒢.mp hj₁).2
    have hj₂_not : j₂ ∉ hist i₀ := (𝒢.mp hj₂).2
    let τ : Matching n := Equiv.swap j₁ j₂
    let f : (Fin n → Matching n) → (Fin n → Matching n) :=
      fun W => 𝒦 W i₀ (τ.trans (W i₀))
    refine 𝓫 (fun W _ => f W) ?_ ?_ ?_
    · intro W hW
      refine 𝒢.mpr ⟨𝒣 _, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        have h1 := (𝒢.mp hW).2 u
        rw [𝒧, compatOne_append_iff hlt] at h1 ⊢
        simp only [f, 𝒧]
        refine ⟨fun r hr hrn => ?_, ?_⟩
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
          have hmem : (hist u)[r]'hr ∈ hist u := 𝓙 hr
          have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
          have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_left]
      · have h1 := (𝒢.mp hW).2 u
        rw [𝒠 hui] at h1 ⊢
        simpa [f, 𝒠 hui] using h1
    · intro W₁ _ W₂ _ h
      funext u
      refine Equiv.ext fun a => ?_
      by_cases hui : u = i₀
      · subst hui
        have h1 := Equiv.congr_fun (congrFun h u) (τ a)
        simp only [f, 𝒧, Equiv.trans_apply] at h1
        simpa [τ] using h1
      · have h1 := Equiv.congr_fun (congrFun h u) a
        simpa [f, 𝒠 hui] using h1
    · intro W hW
      refine ⟨f W, 𝒢.mpr ⟨𝒣 _, fun u => ?_⟩, ?_⟩
      · by_cases hui : u = i₀
        · subst hui
          have h1 := (𝒢.mp hW).2 u
          rw [𝒧, compatOne_append_iff hlt] at h1 ⊢
          simp only [f, 𝒧]
          refine ⟨fun r hr hrn => ?_, ?_⟩
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
            have hmem : (hist u)[r]'hr ∈ hist u := 𝓙 hr
            have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
            have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_right]
        · have h1 := (𝒢.mp hW).2 u
          rw [𝒠 hui] at h1 ⊢
          simpa [f, 𝒠 hui] using h1
      · ext u a
        by_cases hui : u = i₀
        · subst hui; simp [f, τ]
        · simp [f, 𝒠 hui]
  exact ⟨havail_card, hpart, hdisj_bi, heq_card⟩

private def matchedMenCount {n : ℕ} (engaged : Fin n → Option (Fin n)) : ℕ :=
  (𝒡.filter fun j : Fin n => (engaged j).isSome).card

private noncomputable def couponBound (n m : ℕ) : ℝ :=
  ∑ k ∈ 𝓪 m n, (n : ℝ) / ((n - k : ℕ) : ℝ)

private lemma couponBound_succ {n m : ℕ} (hm : m < n) :
    couponBound n m = (n : ℝ) / ((n - m : ℕ) : ℝ) + couponBound n (m + 1) := by
  unfold couponBound
  have hIco : 𝓪 m n = insert m (𝓪 (m + 1) n) := by
    ext k; simp only [𝓨, 𝔂]; omega
  rw [hIco, 𝔓 (by simp)]

private lemma couponCollector_aux {n : ℕ} (M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      0 < (compat st.hist).card →
      (∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M fuel st).hist u).length : ℕ) : ℝ) -
          ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) ≤
        couponBound n (matchedMenCount st.engaged) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st _ _ _
    simp only [gsRunAux, sub_self, 𝓱, zero_div]
    unfold couponBound
    exact 𝒸 fun _ _ => by positivity
  | succ fuel ih =>
    intro st hv hfuel hcard_pos
    cases hfu : firstUnmatched st.engaged with
    | none =>
      have hconst : ∀ W ∈ compat st.hist, gsRunAux W M (fuel + 1) st = st := fun W _ => by
        simp [gsRunAux, hfu]
      have hzero : ∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) = 0 := by
        refine 𝔨 fun W hW => by rw [hconst W hW, sub_self]
      rw [hzero, zero_div]
      unfold couponBound
      exact 𝒸 fun _ _ => by positivity
    | some i =>
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      obtain ⟨havail_card, hpart, hdisj_bi, heq_card⟩ :=
        compat_partition_equal st.hist i (hv.1 i) hlt
      let avail : Finset (Fin n) := 𝒡.filter fun j => j ∉ st.hist i
      have havail_pos : 0 < avail.card := by rw [havail_card]; omega
      obtain ⟨j₀, hj₀⟩ := 𝕖.mp havail_pos
      have hcard_split : (compat st.hist).card =
          avail.card * (compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card := by
        rw [hpart, 𝔉 hdisj_bi]
        have hconst : ∑ j ∈ avail, (compat (𝒦 st.hist i (st.hist i ++ [j]))).card =
            ∑ _j ∈ avail, (compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card := 𝒬 rfl fun j hj => heq_card j hj j₀ hj₀
        rw [hconst, 𝒭, smul_eq_mul]
      have hblock_pos : ∀ j ∈ avail, 0 < (compat (𝒦 st.hist i (st.hist i ++ [j]))).card := by
        intro j hj
        rw [heq_card j hj j₀ hj₀]
        by_contra h0
        have heq0 : (compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card = 0 := by omega
        rw [heq0, mul_zero] at hcard_split
        omega
      -- Every unmatched man is in avail!
      let unmMen : Finset (Fin n) := 𝒡.filter fun j => st.engaged j = none
      have hunm_sub : unmMen ⊆ avail := by
        intro j hj
        have hnone : st.engaged j = none := (𝒢.mp hj).2
        refine 𝒢.mpr ⟨𝒣 j, fun hmem => ?_⟩
        obtain ⟨i', hi', -⟩ := hv.2.2.2.2 i j hmem
        rw [hnone] at hi'; simp at hi'
      let m := matchedMenCount st.engaged
      have hunm_card : unmMen.card = n - m := by
        have hdisj : Disjoint unmMen (𝒡.filter fun j : Fin n => (st.engaged j).isSome) := by
          refine 𝓦.mpr fun j _ h1 h2 => ?_
          rw [h1] at h2; simp at h2
        have hun : unmMen ∪ (𝒡.filter fun j : Fin n => (st.engaged j).isSome) = 𝒡 := by
          ext j
          simp only [𝔕, unmMen, 𝒢, 𝒣, true_and, iff_true]
          cases st.engaged j <;> simp
        have hsum := 𝓈 hdisj
        rw [hun, 𝒳, 𝒯] at hsum
        change n = unmMen.card + m at hsum
        omega
      have hm_lt_n : m < n := by
        have hpos_unm : 0 < unmMen.card := by
          by_contra h0
          have hempty : unmMen = ∅ := 𝕇.mp (by omega)
          have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j => by
            cases h : st.engaged j with
            | none =>
              have : j ∈ unmMen := 𝒢.mpr ⟨𝒣 j, h⟩
              rw [hempty] at this; simp at this
            | some i' => exact ⟨i', rfl⟩
          let f : Fin n → Fin n := fun j => (hall_eng j).choose
          have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
          have hf_inj : 𝓠 f := fun j₁ j₂ h =>
            hv.2.2.2.1 j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
          obtain ⟨j, hj⟩ := (𝓅.mp hf_inj) i
          exact hi ⟨j, by rw [hf_eq j, hj]⟩
        omega
      -- Average over blocks j ∈ avail
      have havg_step : ∀ j ∈ avail,
          (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ) ≤
          1 + (if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) := by
        intro j hj
        let st' := gsNextState M st i j
        have hj_not : j ∉ st.hist i := (𝒢.mp hj).2
        have hv' : validGS M st' := validGS_next hv hi hj_not
        have hsum_inc : ∑ u : Fin n, (st'.hist u).length = (∑ u : Fin n, (st.hist u).length) + 1 := by
          dsimp only [st', gsNextState]
          rw [← 𝓣 _ _ (𝒣 i),
              ← 𝓣 _ (fun u => (st.hist u).length) (𝒣 i)]
          simp only [𝒧, 𝓢, 𝓖]
          have hrest : ∑ u ∈ 𝒡.erase i, (𝒦 st.hist i (st.hist i ++ [j]) u).length =
              ∑ u ∈ 𝒡.erase i, (st.hist u).length := 𝒬 rfl fun u hu => by rw [𝒠 (𝓯 hu)]
          rw [hrest]; omega
        have hsum_lt : ∑ u : Fin n, (st.hist u).length < n * n := by
          calc ∑ u : Fin n, (st.hist u).length
              < ∑ _u : Fin n, n := 𝓺 (fun u _ => hv.2.1 u) ⟨i, 𝒣 i, hlt⟩
            _ = n * n := by simp
        have hrun_eq : ∀ W ∈ compat st'.hist, gsRunAux W M (fuel + 1) st = gsRunAux W M fuel st' := by
          intro W hW
          have hW_i := (𝒢.mp hW).2 i
          dsimp only [st', gsNextState] at hW_i
          rw [𝒧, compatOne_append_iff hlt] at hW_i
          simp only [gsRunAux, hfu, dif_pos hlt, hW_i.2]
          rfl
        have hih := ih st' hv' (by omega) (hblock_pos j hj)
        have hrewrite :
            (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) =
            1 + (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) := by
          have hterm : ∀ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) =
              1 + (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ)) := by
            intro W hW
            rw [hrun_eq W hW, hsum_inc]
            push_cast
            ring
          rw [𝒬 rfl hterm, 𝒵, 𝒭, nsmul_eq_mul,
            mul_one, add_div, div_self (𝓚.mpr (hblock_pos j hj).ne')]
        have hm'_eq : matchedMenCount st'.engaged = if j ∈ unmMen then m + 1 else m := by
          by_cases hju : j ∈ unmMen
          · rw [if_pos hju]
            have hnone : st.engaged j = none := (𝒢.mp hju).2
            have hfilt : (𝒡.filter fun b : Fin n => (st'.engaged b).isSome) =
                insert j (𝒡.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [𝒢, 𝒣, true_and, 𝔂]
              dsimp only [st', gsNextState]
              rw [hnone]
              dsimp only
              by_cases hbj : b = j
              · subst hbj; simp
              · simp [hbj]
            have hj_not_in : j ∉ 𝒡.filter fun b : Fin n => (st.engaged b).isSome := by
              simp [hnone]
            unfold matchedMenCount
            rw [hfilt, 𝔱 hj_not_in]
            rfl
          · rw [if_neg hju]
            have hsome : ∃ i', st.engaged j = some i' := by
              cases h : st.engaged j with
              | none => exact absurd (𝒢.mpr ⟨𝒣 j, h⟩) hju
              | some i' => exact ⟨i', rfl⟩
            rcases hsome with ⟨i', hi'⟩
            have hfilt : (𝒡.filter fun b : Fin n => (st'.engaged b).isSome) =
                (𝒡.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [𝒢, 𝒣, true_and]
              dsimp only [st', gsNextState]
              rw [hi']
              dsimp only
              by_cases hpref : M j i < M j i'
              · rw [if_pos hpref]
                by_cases hbj : b = j
                · subst hbj; simp [hi']
                · simp [hbj]
              · rw [if_neg hpref]
            unfold matchedMenCount
            rw [hfilt]
            rfl
        have hst'_hist : st'.hist = 𝒦 st.hist i (st.hist i ++ [j]) := rfl
        rw [← hst'_hist, hrewrite]
        rw [hm'_eq] at hih
        split_ifs at hih ⊢ <;> linarith
      -- Combine averages over avail
      have htotal_avg :
          (∑ W ∈ compat st.hist,
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) =
          (∑ j ∈ avail,
            (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) := by
        have heq_r : ∀ j ∈ avail,
            ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ) =
              ((compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card : ℝ) := fun j hj =>
          congrArg 𝕩 (heq_card j hj j₀ hj₀)
        have hrhs : (∑ j ∈ avail,
            (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) =
            (∑ j ∈ avail,
              ∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
                (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                  ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((avail.card : ℝ) * ((compat (𝒦 st.hist i (st.hist i ++ [j₀]))).card : ℝ)) := by
          rw [𝒬 rfl fun j hj => by rw [heq_r j hj], ← 𝒹, div_div, mul_comm]
        rw [hrhs]
        rw [hpart, 𝕊 hdisj_bi, ← hpart, hcard_split, 𝓩]
      rw [htotal_avg]
      have hsum_le : (∑ j ∈ avail,
          (∑ W ∈ compat (𝒦 st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (𝒦 st.hist i (st.hist i ++ [j]))).card : ℝ)) ≤
          (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
            ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
        calc _ ≤ ∑ j ∈ avail, (1 + if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) := 𝒰 havg_step
          _ = (avail.card : ℝ) +
              (∑ j ∈ avail.filter (· ∈ unmMen), couponBound n (m + 1)) +
              (∑ j ∈ avail.filter (· ∉ unmMen), couponBound n m) := by
              rw [𝒵, 𝒭, nsmul_eq_mul, mul_one, 𝔎, add_assoc]
          _ = (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
              ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
              have hf1 : avail.filter (· ∈ unmMen) = unmMen := by
                ext j; simp only [𝒢]; exact ⟨fun h => h.2, fun h => ⟨hunm_sub h, h⟩⟩
              have hf2 : (avail.filter (· ∉ unmMen)).card = avail.card - unmMen.card := by
                have hdisj : Disjoint (avail.filter (· ∈ unmMen)) (avail.filter (· ∉ unmMen)) :=
                  𝓦.mpr fun _ _ h1 h2 => h2 h1
                have hun : avail.filter (· ∈ unmMen) ∪ avail.filter (· ∉ unmMen) = avail := by
                  ext j; by_cases h : j ∈ unmMen <;> simp [h]
                have hc := 𝓈 hdisj
                rw [hun, hf1] at hc
                omega
              rw [hf1, 𝒭, 𝒭, nsmul_eq_mul, nsmul_eq_mul, hf2, 𝔭 (𝓀 hunm_sub)]
      have hdiv_le : ((avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
          ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m) / (avail.card : ℝ) ≤
          couponBound n m := by
        have hav_rpos : (0 : ℝ) < (avail.card : ℝ) := 𝕥.mpr havail_pos
        have hav_le_n : (avail.card : ℝ) ≤ (n : ℝ) := by
          rw [havail_card]; exact_mod_cast 𝕨 n (st.hist i).length
        have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
        have hcb := couponBound_succ hm_lt_n
        have hunm_r : (unmMen.card : ℝ) = ((n - m : ℕ) : ℝ) := by exact_mod_cast hunm_card
        rw [div_le_iff₀ hav_rpos, hunm_r]
        have hdiff : ((n - m : ℕ) : ℝ) * (couponBound n m - couponBound n (m + 1)) = (n : ℝ) := by
          rw [hcb, add_sub_cancel_right, mul_div_cancel₀ _ hnm_pos.ne']
        nlinarith
      exact (div_le_div_of_nonneg_right hsum_le (𝒲 _)).trans hdiv_le

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ 𝓪 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) ≤ 1 + 𝒝 (n : ℝ) := by
  have hrev : (∑ k ∈ 𝓪 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) =
      ∑ j ∈ 𝒼 n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    refine 𝔟 (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝓨] at hk; exact 𝒽.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [𝓨] at hk₁ hk₂; omega
    · intro j hj
      have hlt : j < n := 𝒽.mp hj
      exact ⟨n - 1 - j, 𝓨.mpr ⟨𝔁 _, by omega⟩, by omega⟩
    · intro k hk
      simp only [𝓨] at hk
      congr 2; omega
  rw [hrev]
  clear hrev
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [𝔿]
      have ihm := ih (by omega)
      have hstep : (1 : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) ≤ 𝒝 ((m' + 1 + 1 : ℕ) : ℝ) - 𝒝 ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 1 + 1 : ℕ) : ℝ) := by positivity
        have hlog := 𝒺 (div_pos hpos1 hpos2)
        rw [𝕟 hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((m' + 1 : ℕ) : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) - 1 =
            -(1 / ((m' + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos2.ne']
          ring
        linarith
      linarith

private lemma avg_totalProposals_le {n : ℕ} (hn : 1 ≤ n) :
    avg (totalProposals (n := n)) ≤ (n : ℝ) * (1 + 𝒝 (n : ℝ)) := by
  have hfixed_M : ∀ M : Fin n → Matching n,
      (∑ W : Fin n → Matching n, totalProposals (W, M)) / (𝒩 (Fin n → Matching n) : ℝ) ≤
        (n : ℝ) * (1 + 𝒝 (n : ℝ)) := by
    intro M
    have hv0 : validGS M (initGS n) := by
      refine ⟨fun _ => 𝔏, fun _ => 𝔁 n, ?_, ?_, ?_⟩ <;> simp [initGS]
    have hcomp_univ : compat (initGS n).hist = 𝒡 := by
      ext W
      simp only [compat, 𝒢, 𝒣, true_and, iff_true]
      intro i r hr _; simp [initGS] at hr
    have hcard_pos : 0 < (compat (initGS n).hist).card := by
      rw [hcomp_univ, 𝒳]; exact 𝓏
    have hcc := couponCollector_aux M (n * n) (initGS n) hv0 (by simp [initGS]) hcard_pos
    have hmatched0 : matchedMenCount (initGS n).engaged = 0 := by
      unfold matchedMenCount initGS; simp
    rw [hcomp_univ, 𝒳, hmatched0] at hcc
    have hsum_eq : ∑ W : Fin n → Matching n, totalProposals (W, M) =
        ∑ W ∈ (𝒡 : Finset (Fin n → Matching n)),
          (((∑ u : Fin n, ((gsRunAux W M (n * n) (initGS n)).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, ((initGS n).hist u).length : ℕ) : ℝ)) := by
      refine 𝒬 rfl fun W _ => ?_
      obtain ⟨-, -, hlen, -⟩ := gsRun_proposerOptimal (W, M)
      have h0 : ∑ u : Fin n, ((initGS n).hist u).length = 0 := by simp [initGS]
      rw [h0, 𝕢, sub_zero, 𝕤]
      unfold totalProposals
      refine 𝒬 rfl fun u _ => ?_
      change _ = (((gsRun (W, M)).hist u).length : ℝ)
      rw [hlen u]
      push_cast
      rfl
    rw [hsum_eq]
    refine hcc.trans ?_
    unfold couponBound
    have hpull : ∑ k ∈ 𝓪 0 n, (n : ℝ) / ((n - k : ℕ) : ℝ) =
        (n : ℝ) * ∑ k ∈ 𝓪 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
      rw [𝒴]
      refine 𝒬 rfl fun k _ => by ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n hn) (𝒲 n)
  unfold avg
  have hcard : (𝒩 (Profile n) : ℝ) =
      (𝒩 (Fin n → Matching n) : ℝ) * (𝒩 (Fin n → Matching n) : ℝ) := by
    simp [Profile, 𝓉]
  rw [𝓂, 𝓇, hcard, ← div_div, 𝒹]
  have hpos : (0 : ℝ) < (𝒩 (Fin n → Matching n) : ℝ) := by
    exact_mod_cast 𝓏 (α := Fin n → Matching n)
  calc (∑ M : Fin n → Matching n,
          (∑ W : Fin n → Matching n, totalProposals (W, M)) / (𝒩 (Fin n → Matching n) : ℝ)) /
        (𝒩 (Fin n → Matching n) : ℝ)
      ≤ (∑ _M : Fin n → Matching n, ((n : ℝ) * (1 + 𝒝 (n : ℝ)))) /
          (𝒩 (Fin n → Matching n) : ℝ) :=
        div_le_div_of_nonneg_right (𝒰 fun M _ => hfixed_M M) hpos.le
    _ = (n : ℝ) * (1 + 𝒝 (n : ℝ)) := by
        rw [𝒭, 𝒳, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

-- Section 4: Asymptotic limits closing all three clauses of H4

private lemma tendsto_log_div_sqrt :
    Tendsto (fun k : ℕ => (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((𝓧 (k + 2) + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 𝒝 (n : ℝ) / ((n : ℝ) ^ ((1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => (4 : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog_nn : 0 ≤ 𝒝 (n : ℝ) := 𝓓 (by exact_mod_cast hn)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_le : 𝒝 (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h := 𝒺 (𝓥 hn_pos (1 / 4 : ℝ))
        rw [𝔷 hn_pos] at h
        linarith
      have hrp_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := 𝓥 hn_pos _
      have hrp_sq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← 𝔇 hn_pos]
        norm_num
      calc 𝒝 (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hlog_le (𝔯 hn_pos.le _)
        _ = 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← hrp_sq, mul_div_mul_right _ _ hrp_pos.ne']
  have h2 : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) :=
    h1.comp (tendsto_add_atTop_nat 2)
  have h3 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hrp : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact tendsto_const_nhds.div_atTop (hrp.comp hnat)
  have hsum : Tendsto (fun k : ℕ => (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h := h3.add h2
    simp only [add_zero] at h
    exact h.congr fun k => by rw [add_div]
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hsum
  · have hlog_nn : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
    positivity
  · have hlog_nn : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have hsqrt_le : (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ≤ ((𝓧 (k + 2) + 1 : ℕ) : ℝ) := by
      rw [← 𝓬]
      rw [𝕓 (by positivity)]
      have hsq : k + 2 < (𝓧 (k + 2) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (k + 2)
      exact_mod_cast hsq.le
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hsqrt_le

private lemma tendsto_sqrt_div_n :
    Tendsto (fun k : ℕ => ((𝓧 (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) / 𝒨 ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto 𝒨 atTop atTop := by
      have : 𝒨 = fun x => x ^ (1 / 2 : ℝ) := funext 𝓬
      rw [this]; exact tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop
      (hsq.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h1
  have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < 𝒨 ((k + 2 : ℕ) : ℝ) := 𝔆.mpr hpos
  have hle1 : (𝓧 (k + 2) : ℝ) ≤ 𝒨 ((k + 2 : ℕ) : ℝ) := by
    rw [𝕠 (by positivity) hpos.le, sq]
    exact_mod_cast Nat.sqrt_le (k + 2)
  have hge1 : (1 : ℝ) ≤ 𝒨 ((k + 2 : ℕ) : ℝ) := by
    rw [𝕠 (by norm_num) hpos.le]
    exact_mod_cast (by omega : 1 ≤ k + 2)
  have hnum : ((𝓧 (k + 2) + 1 : ℕ) : ℝ) ≤ 2 * 𝒨 ((k + 2 : ℕ) : ℝ) := by
    rw [𝕧, 𝕦]; linarith
  calc ((𝓧 (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
      ≤ (2 * 𝒨 ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 2 / 𝒨 ((k + 2 : ℕ) : ℝ) := by
        have hsq2 : 𝒨 ((k + 2 : ℕ) : ℝ) * 𝒨 ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := 𝔀 hpos.le
        field_simp [hpos.ne', hsq_pos.ne']
        linarith

private lemma overlap_nonneg {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : 0 ≤ overlap n t := by
  unfold overlap avg
  have hm_nn : ∀ x : TaggedState n, 0 ≤ matched x := fun x => by
    simp only [matched]; split_ifs <;> norm_num
  have hstep_nn : ∀ x : TaggedState n, 0 ≤ (tagStep^[t]) matched x := by
    intro x
    have h0 : ∀ s, (tagStep^[s]) (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ihs =>
        simp only [𝓌]
        have hz : tagStep (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
          ext y; rw [tagStep_eq_avg_distinct hn]; simp
        rw [hz, ihs]
    have := tagStep_iter_mono hn t hm_nn x
    rwa [congrFun (h0 t) x] at this
  exact mul_nonneg (𝒲 n)
    (div_nonneg (𝒸 fun x _ => mul_nonneg (hm_nn x) (hstep_nn x)) (𝒲 _))

private lemma pow_one_sub_inv_le_exp {R : ℝ} (hR : 1 ≤ R) (t : ℕ) :
    (1 - 1 / R) ^ t ≤ 𝒞 (-(t : ℝ) / R) := by
  have hR_pos : 0 < R := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / R := by
    have : 1 / R ≤ 1 := by rw [div_le_one hR_pos]; exact hR
    linarith
  have hbase_le : 1 - 1 / R ≤ 𝒞 (-(1 / R)) := by
    have := 𝓿 (-(1 / R))
    linarith
  calc (1 - 1 / R) ^ t
      ≤ (𝒞 (-(1 / R))) ^ t := pow_le_pow_left₀ hbase_nn hbase_le t
    _ = 𝒞 ((t : ℝ) * (-(1 / R))) := (𝔙 _ t).symm
    _ = 𝒞 (-(t : ℝ) / R) := by congr 1; ring

private lemma main_H4 : OMA.R_mo_373240_R1.H4 := by
  have herr_tendsto : Tendsto (fun k : ℕ =>
      ((𝓧 (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) +
      (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((𝓧 (k + 2) + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_sqrt_div_n.add tendsto_log_div_sqrt
  have hoverlap_exp : ∀ (k t : ℕ),
      overlap (k + 2) t ≤ 𝒞 (-(t : ℝ) / relaxation (k + 2)) +
        (((𝓧 (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) +
        (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((𝓧 (k + 2) + 1 : ℕ) : ℝ)) := by
    intro k t
    have hn : 2 ≤ k + 2 := by omega
    have hM : 1 ≤ 𝓧 (k + 2) + 1 := by omega
    have h1 := overlap_upper_master hn (𝓧 (k + 2) + 1) hM t
    have h2 := avg_totalProposals_le (n := k + 2) (by omega)
    have hR : 1 ≤ relaxation (k + 2) := by
      unfold relaxation
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hn
      nlinarith
    have h3 := pow_one_sub_inv_le_exp hR t
    have h4 : avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * ((𝓧 (k + 2) + 1 : ℕ) : ℝ)) ≤
        (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((𝓧 (k + 2) + 1 : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hM_pos : (0 : ℝ) < ((𝓧 (k + 2) + 1 : ℕ) : ℝ) := by positivity
      calc avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * ((𝓧 (k + 2) + 1 : ℕ) : ℝ))
          ≤ (((k + 2 : ℕ) : ℝ) * (1 + 𝒝 ((k + 2 : ℕ) : ℝ))) /
              (((k + 2 : ℕ) : ℝ) * ((𝓧 (k + 2) + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((𝓧 (k + 2) + 1 : ℕ) : ℝ) :=
            mul_div_mul_left _ _ hn_pos.ne'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: parity
    intro δ hδ
    have hdir_tendsto : Tendsto (fun k : ℕ =>
        2 * (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun k : ℕ => (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        have h2 : Tendsto (fun k : ℕ => 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hsq : Tendsto (fun k : ℕ => (2 : ℝ) / 𝒨 ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have hsr : Tendsto 𝒨 atTop atTop := by
              have : 𝒨 = fun x => x ^ (1 / 2 : ℝ) := funext 𝓬
              rw [this]; exact tendsto_rpow_atTop (by norm_num)
            exact tendsto_const_nhds.div_atTop
              (hsr.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
          refine squeeze_zero (fun k => ?_) (fun k => ?_) hsq
          · have hlog_nn : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
            positivity
          · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
            have hsr_pos : (0 : ℝ) < 𝒨 ((k + 2 : ℕ) : ℝ) := 𝔆.mpr hn_pos
            have hlog_le : 𝒝 ((k + 2 : ℕ) : ℝ) ≤ 2 * 𝒨 ((k + 2 : ℕ) : ℝ) := by
              have h := 𝒺 hsr_pos
              rw [𝔶 hn_pos.le] at h
              linarith
            have hsq2 : 𝒨 ((k + 2 : ℕ) : ℝ) * 𝒨 ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := 𝔀 hn_pos.le
            calc 𝒝 ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
                ≤ (2 * 𝒨 ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hlog_le hn_pos.le
              _ = 2 / 𝒨 ((k + 2 : ℕ) : ℝ) := by
                  field_simp [hn_pos.ne', hsr_pos.ne']
                  linarith
        simpa [add_div] using h1.add h2
      have h4 := hlog.const_mul (4 : ℝ)
      simp only [mul_zero] at h4
      refine squeeze_zero (fun k => ?_) (fun k => ?_) h4
      · have hlog_nn : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hnm1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          linarith
        positivity
      · have hlog_nn : 0 ≤ 𝒝 ((k + 2 : ℕ) : ℝ) := 𝓓 (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hn2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        have hnm1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by linarith
        have hhalf : ((k + 2 : ℕ) : ℝ) / 2 ≤ ((k + 2 : ℕ) : ℝ) - 1 := by linarith
        calc 2 * (1 + 𝒝 ((k + 2        : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1)
            ≤ 2 * (1 + 𝒝 ((k + 2        : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
          _ = 4 * ((1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ)) := by ring
    filter_upwards [hdir_tendsto.eventually (gt_mem_nhds hδ)] with k hk t
    have hpar := overlap_parity_bound (n := k + 2) (by omega) t
    have hdir := dirichlet_matched_le (n := k + 2) (by omega)
    have hcc := avg_totalProposals_le (n := k + 2) (by omega)
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      linarith
    have hle : 2 * avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) ≤
        2 * (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1) := by
      calc 2 * avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))
          ≤ 2 * (((k + 2 : ℕ) : ℝ) * (1 + 𝒝 ((k + 2 : ℕ) : ℝ))) /
              (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcc (by positivity)) (by positivity)
        _ = 2 * (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1) := by
            field_simp [hn_pos.ne', hnm1_pos.ne']
    linarith
  · -- Clause 2: exponential upper bound at ticks (k + 2) c
    intro c hc δ hδ
    have hrel_inf : Tendsto (fun k : ℕ => relaxation (k + 2)) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      refine tendsto_atTop_mono (fun k => ?_) h1
      unfold relaxation
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    have hexp_lim : Tendsto (fun k : ℕ => 𝒞 (-c + 1 / relaxation (k + 2))) atTop (𝓝 (𝒞 (-c))) := by
      have hinv : Tendsto (fun k : ℕ => 1 / relaxation (k + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hrel_inf
      have hadd := tendsto_const_nhds (x := -c) |>.add hinv
      simp only [add_zero] at hadd
      exact (𝔍.tendsto (-c)).comp hadd
    filter_upwards [hexp_lim.eventually (gt_mem_nhds (by linarith : 𝒞 (-c) < 𝒞 (-c) + δ / 2)),
        herr_tendsto.eventually (gt_mem_nhds (half_pos hδ))] with k hk1 hk2
    have h1 := hoverlap_exp k (ticks (k + 2) c)
    have hR_pos : 0 < relaxation (k + 2) := relaxation_pos (by omega)
    have hfloor : c * relaxation (k + 2) - 1 < (ticks (k + 2) c : ℝ) :=
      Nat.sub_one_lt_floor (c * relaxation (k + 2))
    have harg : -((ticks (k + 2) c : ℝ)) / relaxation (k + 2) ≤ -c + 1 / relaxation (k + 2) := by
      rw [div_le_iff₀ hR_pos]
      have : (-c + 1 / relaxation (k + 2)) * relaxation (k + 2) = -(c * relaxation (k + 2) - 1) := by
        field_simp [hR_pos.ne']
        ring
      linarith
    have hexp_le : 𝒞 (-((ticks (k + 2) c : ℝ)) / relaxation (k + 2)) ≤ 𝒞 (-c + 1 / relaxation (k + 2)) := 𝓭.mpr harg
    linarith
  · -- Clause 3: late decorrelation
    intro t ht
    have hexp_zero : Tendsto (fun k : ℕ => 𝒞 (-((t k : ℝ)) / relaxation (k + 2))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k : ℕ => -((t k : ℝ) / relaxation (k + 2))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ht
      have hcomp := 𝖇.comp hneg
      exact hcomp.congr fun k => by simp only [𝔡, neg_div]
    have htot : Tendsto (fun k : ℕ => 𝒞 (-((t k : ℝ)) / relaxation (k + 2)) +
        (((𝓧 (k + 2) + 1        : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) +
        (1 + 𝒝 ((k + 2 : ℕ) : ℝ)) / ((𝓧 (k + 2) + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hexp_zero.add herr_tendsto
    exact squeeze_zero (fun k => overlap_nonneg (by omega) (t k)) (fun k => hoverlap_exp k (t k)) htot

end OMA.Proof_mo_373240_R1_H4

theorem h4 : OMA.R_mo_373240_R1.H4 :=
  OMA.Proof_mo_373240_R1_H4.main_H4

end OMA.Assembly

/-- The exact upstream target. -/
theorem OMA.solution : type_of% @OMA.S_mo_373240.main :=
  OMA.R_mo_373240_R1.main OMA.Assembly.h1 OMA.Assembly.h2 OMA.Assembly.h3 OMA.Assembly.h4
