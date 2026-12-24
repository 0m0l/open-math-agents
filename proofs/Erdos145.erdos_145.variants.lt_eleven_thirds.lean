import FormalConjectures.ErdosProblems.«145»
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open _root_ renaming mul_le_mul_of_nonneg_left → zMa, mul_le_mul_of_nonneg_right → zMb, div_le_div_of_nonneg_left → zMc, div_le_div_of_nonneg_right → zMd, abs_of_nonneg → zMh, le_max_left → zMm, le_max_right → zMn, lt_of_le_of_lt → zMo, div_nonneg → zMp, mul_nonneg → zMq, pow_nonneg → zMr
open Real renaming rpow_le_rpow_of_exponent_le → zMe, rpow_natCast → zMf, rpow_add → zMg, sqrt_nonneg → zQav, norm_eq_abs → zQbc, inv_rpow → zQbj, rpow_neg_one → zQbq, norm_natCast → zQbr, dist_eq → zQbN, one_rpow → zQbY
open Finset renaming sum_congr → zMi, mem_filter → zMj, mem_product → zMk, sum_le_sum → zMl, range → zQa, orderEmbOfFin_mem → zQb, mem_image → zQc, Icc → zQd, mem_Ico → zQe, mem_Icc → zQf, mem_range → zQh, card_le_card → zQi, univ → zQj, mem_biUnion → zQk, card_image_of_injective → zQl, card_filter_le → zQm, mem_univ → zQo, mem_Ioo → zQp, not_nonempty_iff_eq_empty → zQq, mem_filter → zQr, Ioo → zQs, disjoint_left → zQt, sum_le_sum_of_subset_of_nonneg → zQu, Ico → zQx, card_image_iff → zQy, mul_sum → zQz, sum_filter_add_sum_filter_not → zQA, card_biUnion_le → zQD, mem_image_of_mem → zQH, prod_insert → zQJ, prod_singleton → zQO, min'_le → zQR, card_product → zQS, card_empty → zQV, mem_union_right → zQW, mem_union_left → zQY, eq_empty_iff_forall_notMem → zQZ, mem_sigma → zQab, le_max' → zQaf, max'_mem → zQaj, card_union_le → zQaq, card_pos → zQar, range_orderEmbOfFin → zQas, mem_insert → zQat, mem_singleton → zQaw, min'_mem → zQaC, ne_of_mem_erase → zQaE, sum_empty → zQaG, sum_congr → zQaH, card_filter_add_card_filter_not → zQaI, filter_subset → zQaN, prod_ne_zero_iff → zQaV, sum_eq_zero → zQaW, prod_bij → zQaX, sum_image → zQbd, mem_union → zQbe, sum_biUnion → zQbn, prod_sigma' → zQbo, sum_le_sum → zQbu, prod_union → zQbJ, prod_const → zQbK, card_sigma → zQbL, card_bij → zQbV, mem_coe → zQbX
open Nat renaming cast_nonneg → zQg, mul_div_cancel' → zQn, gcd_dvd_left → zQw, pow_le_pow_left → zQB, lt_pow_succ_log_self → zQC, mul_le_mul_left → zQE, gcd_dvd_right → zQF, pow_log_le_self → zQK, le_of_dvd → zQM, pos_of_ne_zero → zQN, squarefree_iff_prime_squarefree → zQT, pow_le_pow_right → zQU, le_div_iff_mul_le → zQX, squarefree_infinite → zQac, nth_mem_of_infinite → zQad, dvd_add_right → zQae, mul_le_mul_right → zQah, cast_sum → zQai, lt_one_iff → zQak, cast_zero → zQal, log_mono_right → zQan, add_sub_cancel → zQao, nth_strictMono → zQau, le_ceil → zQax, div_mul_le_self → zQaA, cast_sub → zQaB, gcd_mul_left → zQaF, factorial → zQaJ, isCoprime_iff_coprime → zQaK, gcd_pos_of_pos_right → zQaO, cast_one → zQaP, add_le_add_left → zQaQ, lt_nth_iff_count_lt → zQaS, le_mul_of_pos_right → zQaT, gcd_pos_of_pos_left → zQaU, card_Icc → zQaY, mul_div_le → zQbb, zero_le → zQbf, ceil_lt_add_one → zQbg, cast_add → zQbh, sub_add_cancel → zQbl, coprime_primes → zQbm, sub_pos_of_lt → zQbs, floor_le → zQbw, cast_mul → zQbx, dvd_gcd → zQby, div_le_div_right → zQbz, card_Ioo → zQbB, card_Ico → zQbC, nth_count → zQbG, lt_succ_of_le → zQbH, floor_eq_zero → zQbI, lt_succ_self → zQbM, sub_zero → zQbO, mul_comm → zQbP, le_floor → zQbQ, cast_pow → zQbR, cast_inj → zQbS, div_add_mod → zQbU
open Int renaming mul_ediv_cancel' → zQv, gcd_dvd_left → zQG, gcd_dvd_right → zQL, gcd_eq_zero_iff → zQP, gcd_pos_of_ne_zero_left → zQaa, one_le_abs → zQap, le_of_dvd → zQay, gcd_pos_of_ne_zero_right → zQaD, gcd_eq_gcd_ab → zQaL, castRingHom → zQaM, toNat_of_nonneg → zQaR, floor_le → zQaZ, cast_zero → zQbk, mul_ediv_cancel_left → zQbp, le_ceil → zQbt, card_Icc → zQbD, cast_injective → zQbE, dvd_gcd → zQbW, ofNat_dvd → zQbZ
open Function renaming Injective → zQI, onFun → zQQ, Periodic → zQam
open Set renaming Infinite → zQag, PairwiseDisjoint → zQba
open Filter renaming Eventually → zQaz, EventuallyEq → zQbi, eventually_atTop → zQbv
open Metric renaming cauchySeq_iff → zQbA
open List renaming range → zQbF, mem_map → zQbT

-- Adapted from merged reduction Erdos145.erdos_145.variants.lt_eleven_thirds.R1.

/-! The density of each fixed squarefree gap determines all zZcy moments.
A bounded higher moment controls the discarded gaps uniformly as the cutoff grows. -/
-- Credit: @marcusbuffett
namespace OMA.zZd
open Filter Finset Erdos145
open scoped Topology BigOperators

/-- The frequency per unit length of any fixed gap between consecutive squarefree integers exists. -/
def H1 : Prop := ∀ k : ℕ, ∃ d : ℝ,
  Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => s (n+1) - s n = k).card) atTop (𝓝 d)

/-- The squarefree-gap moment bound strictly below the Greaves-Harman-Huxley exponent. -/
def H2 : Prop := ∀ q : ℝ, 0 < q → q < 11/3 → ∃ B : ℝ, ∀ᶠ x : ℝ in atTop,
  (1/x) * (∑ n ∈ A x, ((s (n+1) - s n : ℕ) : ℝ)^q) ≤ B

private lemma zZcy (D : Finset ℕ) (g : ℕ → ℕ) (a : ℝ) (K : ℕ) :
    (∑ k ∈ range K, ((D.filter fun n => g n=k).card : ℝ) * (k:ℝ)^a) =
    ∑ n ∈ D.filter (fun n => g n < K), (g n:ℝ)^a := by
  calc
    _ = ∑ k ∈ range K, ∑ n ∈ D.filter (fun n => g n=k), (g n:ℝ)^a := by
      apply zMi rfl
      intro k _
      rw [← nsmul_eq_mul,← sum_const]
      apply zMi rfl
      intro n hn
      rw [(zMj.mp hn).2]
    _ = _ := by simpa only [mem_range] using sum_fiberwise_eq_sum_filter D (range K) g (fun n => (g n:ℝ)^a)

theorem main : H1 → H2 → type_of% @Erdos145.erdos_145.variants.lt_eleven_thirds := by
  classical
  intro freq bounded a ha
  let g (n : ℕ) := s (n+1) - s n
  have hg (n : ℕ) : ((g n : ℕ) : ℝ) = (s (n+1) : ℝ) - s n :=
    zQaB ((zQau zQac).monotone (Nat.le_succ n))
  let f (x : ℝ) := (1/x) * ∑ n ∈ A x, (g n:ℝ)^a
  suffices h : ∃ β, Tendsto f atTop (𝓝 β) by simpa only [f,hg] using h
  let q := (a + 11/3)/2
  have aq : a < q := by dsimp [q]; linarith [ha.2]
  obtain ⟨B,hB⟩ := bounded q (by linarith [ha.1]) (by dsimp [q]; linarith [ha.2])
  choose d hd using freq
  let T (K : ℕ) (x : ℝ) := ∑ k ∈ range K, (1/x * ((A x).filter fun n => g n=k).card) * (k:ℝ)^a
  have tend (K : ℕ) : Tendsto (T K) atTop (𝓝 (∑ k ∈ range K,d k*(k:ℝ)^a)) :=
    tendsto_finsetSum _ (fun k _ => (hd k).mul_const _)
  have terr (K : ℕ) (hK : 0 < K) : ∀ᶠ x : ℝ in atTop,
      |f x - T K x| ≤ B * (K:ℝ)^(a-q) := by
    filter_upwards [hB,eventually_gt_atTop (0:ℝ)] with x hb hx
    have te : T K x = (1/x) * ∑ n ∈ (A x).filter (fun n => g n < K), (g n:ℝ)^a := by
      unfold T
      rw [← zZcy (A x) g a K,mul_sum]
      exact zMi rfl (fun k _ => by ring)
    let D := (A x).filter (fun n => ¬ g n < K)
    have split := sum_filter_add_sum_filter_not (A x) (fun n => g n < K) (fun n => (g n:ℝ)^a)
    have diff : f x - T K x = (1/x) * ∑ n ∈ D, (g n:ℝ)^a := by
      rw [te]
      unfold f
      dsimp [D]
      rw [← split,mul_add]
      ring
    rw [diff, zMh (by positivity)]
    have hKr : (0:ℝ) < K := by exact_mod_cast hK
    have sumBound : ∑ n ∈ D, (g n:ℝ)^a ≤ (∑ n ∈ A x, (g n:ℝ)^q) * (K:ℝ)^(a-q) := by
      rw [sum_mul]
      apply (zMl (g := fun n => (g n:ℝ)^q*(K:ℝ)^(a-q)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      intro n hn
      have h : (K:ℝ) ≤ g n := by exact_mod_cast (le_of_not_gt (zMj.mp hn).2 : K ≤ g n)
      have pos := hKr.trans_le h
      calc
        (g n:ℝ)^a = (g n:ℝ)^q * (g n:ℝ)^(a-q) := by rw [← Real.rpow_add pos]; ring_nf
        _ ≤ _ := zMa (Real.rpow_le_rpow_of_nonpos hKr h (by linarith)) (by positivity)
    change 1/x * (∑ n ∈ A x, (g n:ℝ)^q) ≤ B at hb
    calc
      _ ≤ (1/x) * ((∑ n ∈ A x, (g n:ℝ)^q) * (K:ℝ)^(a-q)) :=
        zMa sumBound (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact zMb hb (by positivity)
  apply cauchySeq_tendsto_of_complete
  apply zQbA.mpr
  intro ε hε
  have lim : Tendsto (fun K : ℕ => B*(K:ℝ)^(a-q)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_const_nhds (x := B)).mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < q-a)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK,hsmall⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (by linarith : 0 < ε/4))).exists
  have cauch := zQbA.mp (tend K).cauchySeq (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := cauch
  obtain ⟨M,hM⟩ := eventually_atTop.mp (terr K hK)
  refine ⟨max N M,?_⟩
  intro x hx y hy
  have ht := hN x (le_trans (zMm _ _) hx) y (le_trans (zMm _ _) hy)
  have h₁ := hM x (le_trans (zMn _ _) hx)
  have h₂ := hM y (le_trans (zMn _ _) hy)
  rw [zQbN] at ht ⊢
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at ht ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ht.1,ht.2]

end OMA.zZd

-- Adapted from proofs/Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H1.lean.
namespace Child0

/-! The finite-period sieve and zZcy quadratic moment lemmas below are
adapted from @marcusbuffett's merged proof of Erdos489.erdos_489.variants.squarefree,
PR 2102. Its general sieve-gap argument is by Colin Snyder and contributors,
williamjblair/lean-proofs, commit 4f915a323443bfb1709a6805a013812016dca88a.
The conversion to squarefree gaps indexed by a real upper endpoint is new. -/
namespace zZbw
open Filter Finset Asymptotics Classical
open scoped Topology BigOperators NNReal
theorem zZbt
    (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun R : ℕ => ∑' n : ℕ, f (n + R)) atTop (𝓝 0) := by
  have hpartial := hf.tendsto_sum_tsum_nat
  have hsub : Tendsto
      (fun R : ℕ => (∑' n, f n) - ∑ n ∈ zQa R, f n)
      atTop (𝓝 ((∑' n, f n) - ∑' n, f n)) :=
    tendsto_const_nhds.sub hpartial
  have heq : ∀ R : ℕ,
      (∑' n : ℕ, f (n + R)) =
        (∑' n, f n) - ∑ n ∈ zQa R, f n := by
    intro R
    have h := hf.sum_add_tsum_nat_add R
    linarith
  simpa only [heq, sub_self] using hsub

theorem zZV
    (f : ℕ → ℝ) (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ r ∈ T, R ≤ r) → (∑ r ∈ T, f r) ≤ ε := by
  have htend := zZbt f hf
  have hev : ∀ᶠ R : ℕ in atTop, (∑' n : ℕ, f (n + R)) < ε :=
    (tendsto_order.1 htend).2 ε hε
  filter_upwards [hev] with R hR
  intro T hTR
  let U := T.image fun r => r - R
  have hinj : Set.InjOn (fun r => r - R) (T : Set ℕ) := by
    intro r hr s hs hrs
    have hrR := hTR r hr
    have hsR := hTR s hs
    calc
      r = (r - R) + R := (zQbl hrR).symm
      _ = (s - R) + R := congrArg (fun n => n + R) hrs
      _ = s := zQbl hsR
  have hsum : (∑ n ∈ U, f (n + R)) = ∑ r ∈ T, f r := by
    rw [zQbd hinj]
    apply zQaH rfl
    intro r hr
    rw [zQbl (hTR r hr)]
  have hshift : Summable (fun n => f (n + R)) :=
    (summable_nat_add_iff R).2 hf
  have hle : (∑ n ∈ U, f (n + R)) ≤ ∑' n : ℕ, f (n + R) :=
    hshift.sum_le_tsum U (fun n hn => hf0 (n + R))
  rw [hsum] at hle
  exact hle.trans hR.le

lemma zZci (l : List ℕ) :
    zQam (fun n : ℕ => ∀ a ∈ l, ¬ a ∣ n) l.prod := by
  intro n
  apply propext
  constructor
  · intro hn a ha han
    apply hn a ha
    exact (Nat.dvd_add_iff_left (List.dvd_prod ha)).1 han
  · intro hn a ha han
    apply hn a ha
    exact (Nat.dvd_add_iff_left (List.dvd_prod ha)).2 han

noncomputable def zZaE (p : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ a, p a ∧ a ∣ n then Classical.choose h else 0

noncomputable def zZy (p : ℕ → Prop) [DecidablePred p]
    (n : ℕ) : ℕ :=
  Nat.count p (zZaE p n)

theorem zZbp (p : ℕ → Prop) (n : ℕ)
    (h : ∃ a, p a ∧ a ∣ n) :
    p (zZaE p n) ∧ zZaE p n ∣ n := by
  rw [zZaE, dif_pos h]
  exact Classical.choose_spec h

theorem zZbK (p : ℕ → Prop) [DecidablePred p]
    (n : ℕ) (h : ∃ a, p a ∧ a ∣ n) :
    Nat.nth p (zZy p n) = zZaE p n := by
  exact zQbG (zZbp p n h).1

theorem zZaj (p : ℕ → Prop) [DecidablePred p]
    (n : ℕ) (h : ∃ a, p a ∧ a ∣ n) :
    Nat.nth p (zZy p n) ∣ n := by
  rw [zZbK p n h]
  exact (zZbp p n h).2

theorem zZag
    (p : ℕ → Prop) [DecidablePred p] (n R : ℕ)
    (hcov : ∃ a, p a ∧ a ∣ n)
    (havoid : ∀ a ∈ (zQbF R).map (Nat.nth p), ¬a ∣ n) :
    R ≤ zZy p n := by
  by_contra hnot
  have hr : zZy p n < R := by omega
  apply havoid (Nat.nth p (zZy p n))
  · exact zQbT.mpr ⟨zZy p n,
      List.mem_range.mpr hr, rfl⟩
  · exact zZaj p n hcov

def zZcl (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  S.filter fun n => d ∣ n

theorem zZbb
    (S : Finset ℕ) (L G p : ℕ) (hp : 0 < p)
    (hinterval : ∀ n ∈ S, L ≤ n ∧ n ≤ L + G) :
    (zZcl S p).card ≤ G / p + 1 := by
  let M := zZcl S p
  let f : ℕ → ℕ := fun n => (n - L) / p
  have hinj : Set.InjOn f (M : Set ℕ) := by
    intro x hx y hy heq
    have hxS : x ∈ S := (zQr.mp hx).1
    have hyS : y ∈ S := (zQr.mp hy).1
    have hpx : p ∣ x := (zQr.mp hx).2
    have hpy : p ∣ y := (zQr.mp hy).2
    have hxL := (hinterval x hxS).1
    have hyL := (hinterval y hyS).1
    rcases le_total x y with hxy | hyx
    · have hpdiv : p ∣ y - x := Nat.dvd_sub hpy hpx
      have hxlow : p * ((x - L) / p) ≤ x - L := zQbb _ _
      have hyup : y - L < p * ((y - L) / p + 1) := Nat.lt_mul_div_succ _ hp
      have hdiffshift : (y - L) - (x - L) = y - x := by omega
      have hdiff : y - x < p := by
        dsimp [f] at heq
        rw [← heq, Nat.mul_add] at hyup
        simp only [mul_one] at hyup
        rw [← hdiffshift]
        omega
      have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hpdiv hdiff
      omega
    · exact (by
        apply Eq.symm
        apply Nat.le_antisymm hyx
        have hpdiv : p ∣ x - y := Nat.dvd_sub hpx hpy
        have hylow : p * ((y - L) / p) ≤ y - L := zQbb _ _
        have hxup : x - L < p * ((x - L) / p + 1) := Nat.lt_mul_div_succ _ hp
        have hdiffshift : (x - L) - (y - L) = x - y := by omega
        have hdiff : x - y < p := by
          dsimp [f] at heq
          rw [heq, Nat.mul_add] at hxup
          simp only [mul_one] at hxup
          rw [← hdiffshift]
          omega
        have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hpdiv hdiff
        omega)
  have himage : M.image f ⊆ zQa (G / p + 1) := by
    intro q hq
    rcases zQc.mp hq with ⟨n, hn, rfl⟩
    have hnS : n ∈ S := (zQr.mp hn).1
    have hnL := (hinterval n hnS).1
    have hnG := (hinterval n hnS).2
    apply zQh.mpr
    dsimp [f]
    have hsub : n - L ≤ G := by omega
    have := (zQbz hsub : (n - L) / p ≤ G / p)
    omega
  calc
    M.card = (M.image f).card := (zQy.mpr hinj).symm
    _ ≤ (zQa (G / p + 1)).card := zQi himage
    _ = G / p + 1 := Finset.card_range _

theorem zZac
    (S : Finset ℕ) (L G : ℕ) (a label : ℕ → ℕ)
    (ha : ∀ r, 0 < a r)
    (hinterval : ∀ n ∈ S, L ≤ n ∧ n ≤ L + G)
    (hdiv : ∀ n ∈ S, a (label n) ∣ n) :
    (S.card : ℝ) ≤
      (G : ℝ) * (∑ r ∈ S.image label, (a r : ℝ)⁻¹) +
        ((S.image label).card : ℝ) := by
  let T := S.image label
  have hmaps : Set.MapsTo label (S : Set ℕ) (T : Set ℕ) := by
    intro n hn
    exact zQc.mpr ⟨n, hn, rfl⟩
  have hfiber : ∀ r ∈ T,
      ((S.filter fun n => label n = r).card : ℝ) ≤
        (G : ℝ) * (a r : ℝ)⁻¹ + 1 := by
    intro r hr
    have hsubset : (S.filter fun n => label n = r) ⊆ zZcl S (a r) := by
      intro n hn
      have hnS := (zQr.mp hn).1
      have hnr := (zQr.mp hn).2
      apply zQr.mpr
      exact ⟨hnS, hnr ▸ hdiv n hnS⟩
    have hnat : (S.filter fun n => label n = r).card ≤ G / a r + 1 :=
      (zQi hsubset).trans
        (zZbb S L G (a r) (ha r) hinterval)
    have hcast : (((S.filter fun n => label n = r).card : ℕ) : ℝ) ≤
        ((G / a r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hq : ((G / a r : ℕ) : ℝ) ≤ (G : ℝ) / (a r : ℝ) := Nat.cast_div_le
    norm_num only [zQbh, zQaP] at hcast
    calc
      ((S.filter fun n => label n = r).card : ℝ) ≤
          (G / a r : ℕ) + 1 := hcast
      _ ≤ (G : ℝ) / (a r : ℝ) + 1 := by linarith
      _ = (G : ℝ) * (a r : ℝ)⁻¹ + 1 := by rw [div_eq_mul_inv]
  have hcard : S.card = ∑ r ∈ T, (S.filter fun n => label n = r).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [hcard]
  norm_num only [zQai]
  calc
    (∑ r ∈ T, ((S.filter fun n => label n = r).card : ℝ)) ≤
        ∑ r ∈ T, ((G : ℝ) * (a r : ℝ)⁻¹ + 1) :=
      zQbu hfiber
    _ = (G : ℝ) * (∑ r ∈ T, (a r : ℝ)⁻¹) + (T.card : ℝ) := by
      rw [Finset.sum_add_distrib]
      simp [zQz, Finset.sum_const, nsmul_eq_mul]

theorem zZU
    (p : ℕ → Prop) [DecidablePred p]
    (h : (fun n : ℕ => (Nat.count p n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ)))
    (K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * Nat.count p n ≤ n := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hcpos : (0 : ℝ) < 1 / (2 * (K : ℝ)) := by positivity
  have hb := h.bound hcpos
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
  have hncount : (Nat.count p n : ℝ) ≤
      (1 / (2 * (K : ℝ))) * Real.sqrt (n : ℝ) := by
    simpa only [zQbr, zQbc,
      zMh (show (0 : ℝ) ≤ (Nat.count p n : ℝ) by positivity),
      zMh (zQav _)] using hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
  have hmul := zMa hncount hKR.le
  have hcast : ((K * Nat.count p n : ℕ) : ℝ) ≤ (n : ℝ) := by
    norm_num only [zQbx]
    have hid : (K : ℝ) * (1 / (2 * (K : ℝ))) = 1 / 2 := by
      field_simp
    rw [← mul_assoc, hid] at hmul
    nlinarith
  exact_mod_cast hcast

def zZE (p : ℕ → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∀ a, p a → ¬a ∣ n

noncomputable instance divisorSiftedDecidable (p : ℕ → Prop) :
    DecidablePred (zZE p) := Classical.decPred _

def zZcj (q : ℕ → Prop) (d n : ℕ) : Prop :=
  q n ∧ q (n + d) ∧ ∀ k, 0 < k → k < d → ¬q (n + k)

noncomputable def zZb (q : ℕ → Prop) (H n : ℕ) : ℕ := by
  classical
  exact ∑ d ∈ zQx 1 H, if zZcj q d n then d ^ 2 else 0

theorem zZbL
    (q : ℕ → Prop) (hq : zQag {n | q n})
    (i n : ℕ) (hleft : Nat.nth q i < n)
    (hright : n < Nat.nth q (i + 1)) : ¬q n := by
  classical
  intro hn
  have hicount : i < Nat.count q n := (zQaS hq).2 hleft
  have hidx : i + 1 ≤ Nat.count q n := by omega
  have hmono : Nat.nth q (i + 1) ≤ Nat.nth q (Nat.count q n) :=
    (zQau hq).monotone hidx
  have hnth : Nat.nth q (Nat.count q n) = n := zQbG hn
  rw [hnth] at hmono
  exact (not_lt_of_ge hmono) hright

theorem zZN
    (q : ℕ → Prop) (hq : zQag {n | q n})
    (i d : ℕ) (hd : 0 < d) :
    zZcj q d (Nat.nth q i) ↔
      Nat.nth q (i + 1) - Nat.nth q i = d := by
  classical
  have hbmono : StrictMono (Nat.nth q) := zQau hq
  have hbi : q (Nat.nth q i) := zQad hq i
  have hbi1 : q (Nat.nth q (i + 1)) := zQad hq (i + 1)
  constructor
  · rintro ⟨_, hend, hinterior⟩
    have hilt : Nat.nth q i < Nat.nth q i + d := by omega
    have hicount : i < Nat.count q (Nat.nth q i + d) :=
      (zQaS hq).2 hilt
    have hidx : i + 1 ≤ Nat.count q (Nat.nth q i + d) := by omega
    have hnextle : Nat.nth q (i + 1) ≤ Nat.nth q i + d := by
      have hm : Nat.nth q (i + 1) ≤
          Nat.nth q (Nat.count q (Nat.nth q i + d)) :=
        hbmono.monotone hidx
      have hnth : Nat.nth q (Nat.count q (Nat.nth q i + d)) =
          Nat.nth q i + d := zQbG hend
      rwa [hnth] at hm
    have hnextge : Nat.nth q i + d ≤ Nat.nth q (i + 1) := by
      by_contra hnot
      have hstrict : Nat.nth q (i + 1) < Nat.nth q i + d := by omega
      let k := Nat.nth q (i + 1) - Nat.nth q i
      have hstep := hbmono (by omega : i < i + 1)
      have hkpos : 0 < k := zQbs hstep
      have hklt : k < d := by dsimp [k]; omega
      have hsum : Nat.nth q i + k = Nat.nth q (i + 1) := by
        dsimp [k]
        exact Nat.add_sub_of_le hstep.le
      exact hinterior k hkpos hklt (hsum ▸ hbi1)
    have heq : Nat.nth q (i + 1) = Nat.nth q i + d :=
      le_antisymm hnextle hnextge
    omega
  · intro hgap
    have hstep := hbmono (by omega : i < i + 1)
    have heq : Nat.nth q (i + 1) = Nat.nth q i + d := by omega
    refine ⟨hbi, ?_, ?_⟩
    · rw [← heq]
      exact hbi1
    · intro k hk0 hkd hkq
      apply zZbL q hq i (Nat.nth q i + k)
      · omega
      · rw [heq]
        omega
      · exact hkq

theorem zZbW
    (q : ℕ → Prop) (hq : zQag {n | q n})
    (H i : ℕ) :
    zZb q H (Nat.nth q i) =
      if Nat.nth q (i + 1) - Nat.nth q i < H then
        (Nat.nth q (i + 1) - Nat.nth q i) ^ 2 else 0 := by
  classical
  let g := Nat.nth q (i + 1) - Nat.nth q i
  have hg : 0 < g := zQbs (zQau hq (by omega))
  by_cases hgH : g < H
  · rw [if_pos hgH]
    unfold zZb
    have hgmem : g ∈ zQx 1 H := zQe.mpr ⟨hg, hgH⟩
    rw [Finset.sum_eq_single g]
    · rw [if_pos]
      exact zZN q hq i g hg |>.2 rfl
    · intro d hdmem hdne
      rw [if_neg]
      intro hpat
      have heq := (zZN q hq i d
        (by exact (zQe.mp hdmem).1)).1 hpat
      exact hdne heq.symm
    · exact fun h => (h hgmem).elim
  · rw [if_neg hgH]
    unfold zZb
    apply zQaW
    intro d hdmem
    rw [if_neg]
    intro hpat
    have heq := (zZN q hq i d
      (zQe.mp hdmem).1).1 hpat
    have hdH := (zQe.mp hdmem).2
    omega

theorem zZaG
    (q : ℕ → Prop) (H n : ℕ) (hn : ¬q n) :
    zZb q H n = 0 := by
  classical
  unfold zZb
  apply zQaW
  intro d hd
  rw [if_neg]
  exact fun h => hn h.1

theorem zZcf
    (q : ℕ → Prop) (P d : ℕ) (hq : zQam q P) :
    zQam (zZcj q d) P := by
  intro n
  apply propext
  constructor
  · rintro ⟨hn, hend, hint⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hq n ▸ hn
    · have hp := hq (n + d)
      rw [show n + P + d = n + d + P by omega] at hend
      exact hp ▸ hend
    · intro k hk0 hkd
      have hp := hq (n + k)
      have hh := hint k hk0 hkd
      rw [show n + P + k = n + k + P by omega] at hh
      exact hp ▸ hh
  · rintro ⟨hn, hend, hint⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hq n ▸ hn
    · have hp := hq (n + d)
      rw [show n + P + d = n + d + P by omega]
      exact hp.symm ▸ hend
    · intro k hk0 hkd
      have hp := hq (n + k)
      rw [show n + P + k = n + k + P by omega]
      exact hp.symm ▸ hint k hk0 hkd

theorem zZbs
    (q : ℕ → Prop) (H P : ℕ) (hq : zQam q P) :
    zQam (zZb q H) P := by
  intro n
  unfold zZb
  apply zQaH rfl
  intro d hd
  have hp := zZcf q P d hq n
  rw [hp]

theorem zZar
    (q r : ℕ → Prop) (H n : ℕ)
    (hagree : ∀ k, k ≤ H → (q (n + k) ↔ r (n + k))) :
    zZb q H n = zZb r H n := by
  classical
  unfold zZb
  apply zQaH rfl
  intro d hd
  have hdH := (zQe.mp hd).2
  congr 1
  apply propext
  constructor
  · rintro ⟨hn, hend, hint⟩
    refine ⟨(by simpa using (hagree 0 (zQbf H)).mp hn),
      (hagree d hdH.le).mp hend, ?_⟩
    intro k hk0 hkd
    exact fun hk => hint k hk0 hkd ((hagree k (by omega)).mpr hk)
  · rintro ⟨hn, hend, hint⟩
    refine ⟨(by simpa using (hagree 0 (zQbf H)).mpr hn),
      (hagree d hdH.le).mpr hend, ?_⟩
    intro k hk0 hkd
    exact fun hk => hint k hk0 hkd ((hagree k (by omega)).mp hk)

theorem zZav (q : ℕ → Prop) (H n : ℕ) :
    zZb q H n ≤ H ^ 3 := by
  classical
  unfold zZb
  calc
    (∑ d ∈ zQx 1 H, if zZcj q d n then d ^ 2 else 0) ≤
        ∑ d ∈ zQx 1 H, H ^ 2 := by
      apply zQbu
      intro d hd
      split_ifs
      · exact zQB (zQe.mp hd).2.le 2
      · exact zQbf _
    _ = (zQx 1 H).card * H ^ 2 := by simp
    _ ≤ H * H ^ 2 := by
      apply zQah
      simp
    _ = H ^ 3 := by ring

theorem zZbT
    (q : ℕ → Prop) [DecidablePred q] (hq : zQag {n | q n}) (x : ℕ) :
    (zQa (Nat.count q x)).image (Nat.nth q) =
      (zQa x).filter q := by
  ext n
  constructor
  · intro hn
    rcases zQc.mp hn with ⟨i, hi, rfl⟩
    apply zQr.mpr
    exact ⟨zQh.mpr
      (Nat.nth_lt_of_lt_count (zQh.mp hi)),
      zQad hq i⟩
  · intro hn
    have hnr := zQh.mp (zQr.mp hn).1
    have hnq := (zQr.mp hn).2
    apply zQc.mpr
    refine ⟨Nat.count q n, zQh.mpr ?_, zQbG hnq⟩
    exact Nat.count_strict_mono hnq hnr

theorem zZaH
    (q : ℕ → Prop) [DecidablePred q] (hq : zQag {n | q n})
    (H x : ℕ) :
    ∑ n ∈ zQa x, zZb q H n =
      ∑ i ∈ (zQa (Nat.count q x)).filter
        (fun i => Nat.nth q (i + 1) - Nat.nth q i < H),
        (Nat.nth q (i + 1) - Nat.nth q i) ^ 2 := by
  classical
  let S := zQa (Nat.count q x)
  let B := (zQa x).filter q
  have hfilter : (∑ n ∈ B, zZb q H n) =
      ∑ n ∈ zQa x, zZb q H n := by
    apply Finset.sum_subset (zQaN _ _)
    intro n hnx hnB
    apply zZaG q H n
    intro hnq
    exact hnB (zQr.mpr ⟨hnx, hnq⟩)
  have himage : S.image (Nat.nth q) = B := by
    simpa [S, B] using zZbT q hq x
  rw [← hfilter, ← himage, zQbd]
  · rw [Finset.sum_filter]
    change (∑ i ∈ S, zZb q H (Nat.nth q i)) =
      ∑ i ∈ S, if Nat.nth q (i + 1) - Nat.nth q i < H then
        (Nat.nth q (i + 1) - Nat.nth q i) ^ 2 else 0
    apply zQaH rfl
    intro i hi
    rw [zZbW q hq]
  · exact (Nat.nth_injective hq).injOn

def zZg (p : ℕ → Prop) (R n : ℕ) : Prop :=
  ∀ a ∈ (zQbF R).map (Nat.nth p), ¬a ∣ n

theorem zZbc (p : ℕ → Prop) (R : ℕ) :
    zQam (zZg p R)
      ((zQbF R).map (Nat.nth p)).prod :=
  zZci _

theorem zZbD (p : ℕ → Prop)
    (hp : zQag {n | p n}) (R n : ℕ) :
    zZE p n → zZg p R n := by
  intro hn a ha
  rcases zQbT.mp ha with ⟨r, hr, rfl⟩
  exact hn.2 _ (zQad hp r)

theorem zZbH
    (p : ℕ → Prop) (_hp : zQag {n | p n})
    (_hp2 : ∀ n, p n → 2 ≤ n) (R n : ℕ) (hR : 0 < R)
    (hn : zZg p R n) : 0 < n := by
  by_contra hn0
  have heq : n = 0 := by omega
  have hmem : Nat.nth p 0 ∈ (zQbF R).map (Nat.nth p) :=
    zQbT.mpr ⟨0, List.mem_range.mpr hR, rfl⟩
  apply hn (Nat.nth p 0) hmem
  rw [heq]
  exact dvd_zero _

noncomputable def zZk (p : ℕ → Prop) (R M : ℕ) : Finset ℕ := by
  classical
  exact (zQa M).filter fun n =>
    zZg p R n ∧ ¬zZE p n

theorem zZbj
    (p : ℕ → Prop) [DecidablePred p] (hp : zQag {n | p n})
    (hp2 : ∀ n, p n → 2 ≤ n)
    (R M : ℕ) (hR : 0 < R) (ε : ℝ)
    (htail : ∀ T : Finset ℕ, (∀ r ∈ T, R ≤ r) →
      (∑ r ∈ T, ((Nat.nth p r : ℝ)⁻¹)) ≤ ε) :
    ((zZk p R M).card : ℝ) ≤
      (M : ℝ) * ε + (Nat.count p M : ℝ) := by
  classical
  let S := zZk p R M
  let rank := zZy p
  let a := Nat.nth p
  have hinterval : ∀ n ∈ S, 0 ≤ n ∧ n ≤ 0 + M := by
    intro n hn
    have hh : n ∈ zZk p R M := by simpa [S] using hn
    have hnr := zQh.mp (zQr.mp hh).1
    omega
  have hfinite : ∀ n ∈ S, zZg p R n := by
    intro n hn
    have hh : n ∈ zZk p R M := by simpa [S] using hn
    exact (zQr.mp hh).2.1
  have hnotfull : ∀ n ∈ S, ¬zZE p n := by
    intro n hn
    have hh : n ∈ zZk p R M := by simpa [S] using hn
    exact (zQr.mp hh).2.2
  have hpos : ∀ n ∈ S, 0 < n := by
    intro n hn
    exact zZbH p hp hp2 R n hR (hfinite n hn)
  have hcov : ∀ n ∈ S, ∃ d, p d ∧ d ∣ n := by
    intro n hn
    have hnf := hnotfull n hn
    rw [zZE] at hnf
    push Not at hnf
    exact hnf (hpos n hn)
  have hdvd : ∀ n ∈ S, a (rank n) ∣ n := by
    intro n hn
    exact zZaj p n (hcov n hn)
  have hrank : ∀ n ∈ S, R ≤ rank n := by
    intro n hn
    apply zZag p n R (hcov n hn)
    exact hfinite n hn
  have hmass : (∑ r ∈ S.image rank, ((a r : ℝ)⁻¹)) ≤ ε := by
    apply htail
    intro r hr
    rcases zQc.mp hr with ⟨n, hn, rfl⟩
    exact hrank n hn
  have ha : ∀ r, 0 < a r := by
    intro r
    dsimp [a]
    have hh := hp2 _ (zQad hp r)
    exact lt_of_lt_of_le (by omega : 0 < 2) hh
  have hcharge0 := zZac
    S 0 M a rank ha hinterval hdvd
  have hcharge : (S.card : ℝ) ≤
      (M : ℝ) * ε + ((S.image rank).card : ℝ) := by
    calc
      (S.card : ℝ) ≤ (M : ℝ) *
          (∑ r ∈ S.image rank, ((a r : ℝ)⁻¹)) + (S.image rank).card := hcharge0
      _ ≤ (M : ℝ) * ε + (S.image rank).card := by gcongr
  have himage : (S.image rank).card ≤ Nat.count p M := by
    have hsubset : S.image rank ⊆ zQa (Nat.count p M) := by
      intro r hr
      apply zQh.mpr
      rcases zQc.mp hr with ⟨n, hn, rfl⟩
      have hh : n ∈ zZk p R M := by simpa [S] using hn
      have hnM := zQh.mp (zQr.mp hh).1
      have hale : a (rank n) ≤ n := zQM (hpos n hn) (hdvd n hn)
      exact (zQaS hp).2 (zMo hale hnM)
    simpa using zQi hsubset
  dsimp [S] at hcharge ⊢
  calc
    ((zZk p R M).card : ℝ) ≤
        (M : ℝ) * ε + ((zZk p R M).image rank).card := by
      simpa using hcharge
    _ ≤ (M : ℝ) * ε + (Nat.count p M : ℝ) := by
      gcongr

noncomputable def zZal (p : ℕ → Prop) (R H x : ℕ) : Finset ℕ := by
  classical
  exact (zQa (H + 1)).biUnion fun k =>
    (zQa x).filter fun n => n + k ∈ zZk p R (x + H + 1)

theorem zZbu (p : ℕ → Prop) (R H x : ℕ) :
    zZal p R H x ⊆ zQa x := by
  classical
  intro n hn
  rcases zQk.mp hn with ⟨k, hk, hnk⟩
  exact (zQr.mp hnk).1

theorem zZbY (p : ℕ → Prop) (R H x : ℕ) :
    (zZal p R H x).card ≤
      (H + 1) * (zZk p R (x + H + 1)).card := by
  classical
  unfold zZal
  have hfiber : ∀ k ∈ zQa (H + 1),
      ((zQa x).filter fun n =>
        n + k ∈ zZk p R (x + H + 1)).card ≤
          (zZk p R (x + H + 1)).card := by
    intro k hk
    let T := (zQa x).filter fun n =>
      n + k ∈ zZk p R (x + H + 1)
    have himage : T.image (fun n => n + k) ⊆
        zZk p R (x + H + 1) := by
      intro m hm
      rcases zQc.mp hm with ⟨n, hn, rfl⟩
      exact (zQr.mp hn).2
    calc
      ((zQa x).filter fun n =>
          n + k ∈ zZk p R (x + H + 1)).card = T.card := rfl
      _ = (T.image (fun n => n + k)).card :=
        (zQl T (add_left_injective k)).symm
      _ ≤ (zZk p R (x + H + 1)).card :=
        zQi himage
  have h := Finset.card_biUnion_le_card_mul (zQa (H + 1))
    (fun k => (zQa x).filter fun n =>
      n + k ∈ zZk p R (x + H + 1))
    (zZk p R (x + H + 1)).card hfiber
  simpa using h

theorem zZaW
    (p : ℕ → Prop)
    (hp : zQag {n | p n}) (R H x n : ℕ)
    (hnx : n < x) (hgood : n ∉ zZal p R H x) :
    ∀ k, k ≤ H →
      (zZE p (n + k) ↔ zZg p R (n + k)) := by
  classical
  intro k hk
  have hkRange : k ∈ zQa (H + 1) := zQh.mpr (by omega)
  constructor
  · exact zZbD p hp R (n + k)
  · intro hfinite
    by_contra hfull
    have hm : n + k ∈ zZk p R (x + H + 1) := by
      apply zQr.mpr
      exact ⟨zQh.mpr (by omega), hfinite, hfull⟩
    apply hgood
    apply zQk.mpr
    exact ⟨k, hkRange, zQr.mpr ⟨zQh.mpr hnx, hm⟩⟩

theorem zZbJ
    (f : ℕ → ℕ) (P : ℕ) (hf : zQam f P) (q : ℕ) :
    ∑ n ∈ zQa (q * P), f n =
      q * ∑ n ∈ zQa P, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    apply zQaH rfl
    intro n hn
    simpa [Nat.add_comm, zQbP] using (hf.nat_mul q n)

theorem zZbi
    (f : ℕ → ℕ) (P x : ℕ) (hf : zQam f P) :
    ∑ n ∈ zQa x, f n =
      (x / P) * (∑ n ∈ zQa P, f n) +
        ∑ n ∈ zQa (x % P), f n := by
  by_cases hP : P = 0
  · subst P
    simp
  · have hx : x = (x / P) * P + x % P := by
      simpa [zQbP, Nat.add_comm] using (Nat.mod_add_div x P).symm
    conv_lhs => rw [hx]
    rw [Finset.sum_range_add, zZbJ f P hf]
    congr 1
    apply zQaH rfl
    intro n hn
    simpa [zQbP, Nat.add_comm] using (hf.nat_mul (x / P) n)

theorem zZbx (P : ℕ) (hP : 0 < P) :
    Tendsto (fun x : ℕ => ((x / P : ℕ) : ℝ) / (x : ℝ))
      atTop (𝓝 (1 / (P : ℝ))) := by
  have hm := tendsto_mod_div_atTop_nhds_zero_nat hP
  have hbase : Tendsto (fun x : ℕ =>
      (1 - (((x % P : ℕ) : ℝ) / (x : ℝ))) / (P : ℝ))
      atTop (𝓝 ((1 - 0) / (P : ℝ))) :=
    (tendsto_const_nhds.sub hm).div_const (P : ℝ)
  have hbase' : Tendsto (fun x : ℕ =>
      (1 - (((x % P : ℕ) : ℝ) / (x : ℝ))) / (P : ℝ))
      atTop (𝓝 (1 / (P : ℝ))) := by simpa using hbase
  apply hbase'.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hdecomp := Nat.mod_add_div x P
  have hdecompR : ((x % P : ℕ) : ℝ) +
      (P : ℝ) * ((x / P : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast hdecomp
  field_simp
  nlinarith

theorem zZaZ
    (f : ℕ → ℕ) (P : ℕ) (hP : 0 < P)
    (hf : zQam f P) :
    Tendsto (fun x : ℕ =>
      ((∑ n ∈ zQa x, f n : ℕ) : ℝ) / (x : ℝ))
      atTop (𝓝 (((∑ n ∈ zQa P, f n : ℕ) : ℝ) / (P : ℝ))) := by
  let S : ℕ := ∑ n ∈ zQa P, f n
  let rem : ℕ → ℕ := fun x => ∑ n ∈ zQa (x % P), f n
  have hrem0 : ∀ x, 0 ≤ rem x := fun _ => zQbf _
  have hremS : ∀ x, rem x ≤ S := by
    intro x
    dsimp [rem, S]
    apply zQu
    · exact Finset.range_mono (Nat.mod_lt x hP).le
    · intro i hiP hir
      exact zQbf _
  have hremT : Tendsto (fun x : ℕ => (rem x : ℝ) / (x : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := (0 : ℝ)) (B := (S : ℝ))
    · exact zQaz.of_forall (fun x => by exact_mod_cast hrem0 x)
    · exact zQaz.of_forall (fun x => by exact_mod_cast hremS x)
    · exact tendsto_natCast_atTop_atTop
  have hq := (zZbx P hP).mul_const (S : ℝ)
  have hsum := hq.add hremT
  have hlim : (1 / (P : ℝ)) * (S : ℝ) + 0 = (S : ℝ) / (P : ℝ) := by ring
  rw [hlim] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hdecomp := zZbi f P x hf
  dsimp [S, rem] at hdecomp ⊢
  rw [hdecomp]
  norm_num only [zQbh, zQbx]
  field_simp

theorem zZbR
    (p : ℕ → Prop) [DecidablePred p]
    (h : (fun n : ℕ => (Nat.count p n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ)))
    (c : ℕ) :
    Tendsto (fun x : ℕ => (Nat.count p (x + c) : ℝ) / (x : ℝ))
      atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact zQaz.of_forall fun x => by
      have hnonneg : (0 : ℝ) ≤ (Nat.count p (x + c) : ℝ) / (x : ℝ) := by positivity
      linarith
  · intro b hb
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / b)
    have hNpos : 0 < N := by
      have htwo : (0 : ℝ) < 2 / b := by positivity
      exact_mod_cast (lt_trans htwo hN)
    obtain ⟨N0, hN0⟩ := zQbv.mp
      (zZU p h N hNpos)
    filter_upwards [eventually_ge_atTop (max N0 (max c 1))] with x hx
    have hxN0 : N0 ≤ x + c := le_trans (le_trans (zMm _ _) hx) (Nat.le_add_right x c)
    have hlin := hN0 (x + c) hxN0
    have hxc : x + c ≤ 2 * x := by
      have hcx : c ≤ x := le_trans (zMm c 1) (le_trans (zMn N0 _) hx)
      omega
    have hlinR : (N : ℝ) * (Nat.count p (x + c) : ℝ) ≤ 2 * (x : ℝ) := by
      exact_mod_cast hlin.trans hxc
    have hxpos : (0 : ℝ) < x := by
      have : 1 ≤ x := le_trans (zMn c 1) (le_trans (zMn N0 _) hx)
      exact_mod_cast this
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hNb : (2 : ℝ) < b * N := by
      have := hN
      rw [div_lt_iff₀ hb] at this
      nlinarith
    rw [div_lt_iff₀ hxpos]
    nlinarith

theorem zZT
    (f : ℕ → ℝ) (approx : ℕ → ℕ → ℝ)
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ H : ℕ,
      ∀ᶠ x : ℕ in atTop, |f x - approx H x| < ε)
    (hconv : ∀ H : ℕ, ∃ L : ℝ, Tendsto (approx H) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  have hcauchy : CauchySeq f := by
    rw [zQbA]
    intro ε hε
    obtain ⟨H, hH⟩ := hclose (ε / 4) (by positivity)
    obtain ⟨L, hL⟩ := hconv H
    have hLmetric := (Metric.tendsto_atTop.1 hL) (ε / 4) (by positivity)
    obtain ⟨Nclose, hNclose⟩ := zQbv.mp hH
    obtain ⟨Nlim, hNlim⟩ := hLmetric
    refine ⟨max Nclose Nlim, ?_⟩
    intro m hm n hn
    have hmclose := hNclose m (le_trans (zMm _ _) hm)
    have hnclose := hNclose n (le_trans (zMm _ _) hn)
    have hmlim := hNlim m (le_trans (zMn _ _) hm)
    have hnlim := hNlim n (le_trans (zMn _ _) hn)
    rw [zQbN] at hmlim hnlim ⊢
    have htri1 : |f m - f n| ≤
        |f m - approx H m| + |approx H m - L| + |L - f n| := by
      simpa only [zQbN] using
        dist_triangle4 (f m) (approx H m) L (f n)
    have htri2 : |L - f n| ≤
        |L - approx H n| + |approx H n - f n| := by
      simpa only [zQbN] using dist_triangle L (approx H n) (f n)
    have hmclose' : |f m - approx H m| < ε / 4 := hmclose
    have hnclose' : |approx H n - f n| < ε / 4 := by
      simpa [abs_sub_comm] using hnclose
    have hnlim' : |L - approx H n| < ε / 4 := by
      simpa [abs_sub_comm] using hnlim
    nlinarith
  exact cauchySeq_tendsto_of_complete hcauchy

theorem zZaF
    (S B : Finset ℕ) (f g : ℕ → ℕ) (K : ℕ)
    (hBS : B ⊆ S)
    (hf : ∀ n ∈ B, f n ≤ K) (hg : ∀ n ∈ B, g n ≤ K)
    (heq : ∀ n ∈ S, n ∉ B → f n = g n) :
    |((∑ n ∈ S, f n : ℕ) : ℝ) - ((∑ n ∈ S, g n : ℕ) : ℝ)| ≤
      (B.card : ℝ) * (K : ℝ) := by
  have hoff : (∑ n ∈ S \ B, f n) = ∑ n ∈ S \ B, g n := by
    apply zQaH rfl
    intro n hn
    exact heq n (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hn).2
  have hfs := Finset.sum_sdiff hBS (f := f)
  have hgs := Finset.sum_sdiff hBS (f := g)
  have hfb : ∑ n ∈ B, f n ≤ B.card * K := by
    calc
      ∑ n ∈ B, f n ≤ ∑ _n ∈ B, K := zQbu hf
      _ = B.card * K := by simp
  have hgb : ∑ n ∈ B, g n ≤ B.card * K := by
    calc
      ∑ n ∈ B, g n ≤ ∑ _n ∈ B, K := zQbu hg
      _ = B.card * K := by simp
  have hfbR : ((∑ n ∈ B, f n : ℕ) : ℝ) ≤ (B.card : ℝ) * K := by exact_mod_cast hfb
  have hgbR : ((∑ n ∈ B, g n : ℕ) : ℝ) ≤ (B.card : ℝ) * K := by exact_mod_cast hgb
  have hfsR : ((∑ n ∈ S \ B, f n : ℕ) : ℝ) +
      ((∑ n ∈ B, f n : ℕ) : ℝ) = ((∑ n ∈ S, f n : ℕ) : ℝ) := by
    exact_mod_cast hfs
  have hgsR : ((∑ n ∈ S \ B, g n : ℕ) : ℝ) +
      ((∑ n ∈ B, g n : ℕ) : ℝ) = ((∑ n ∈ S, g n : ℕ) : ℝ) := by
    exact_mod_cast hgs
  have hoffR : ((∑ n ∈ S \ B, f n : ℕ) : ℝ) =
      ((∑ n ∈ S \ B, g n : ℕ) : ℝ) := by exact_mod_cast hoff
  have heqR : ((∑ n ∈ S, f n : ℕ) : ℝ) - ((∑ n ∈ S, g n : ℕ) : ℝ) =
      ((∑ n ∈ B, f n : ℕ) : ℝ) - ((∑ n ∈ B, g n : ℕ) : ℝ) := by
    linarith
  rw [heqR, abs_le]
  have hfn : (0 : ℝ) ≤ ((∑ n ∈ B, f n : ℕ) : ℝ) := by positivity
  have hgn : (0 : ℝ) ≤ ((∑ n ∈ B, g n : ℕ) : ℝ) := by positivity
  constructor <;> linarith

noncomputable def zZw
    (p : ℕ → Prop) (H x : ℕ) : ℝ :=
  ((∑ n ∈ zQa x, zZb (zZE p) H n : ℕ) : ℝ) /
    (x : ℝ)

noncomputable def zZA
    (p : ℕ → Prop) (R H x : ℕ) : ℝ :=
  ((∑ n ∈ zQa x, zZb (zZg p R) H n : ℕ) : ℝ) /
    (x : ℝ)

noncomputable def zZaD
    (p : ℕ → Prop) (R H : ℕ) : ℝ :=
  let P := ((zQbF R).map (Nat.nth p)).prod
  ((∑ n ∈ zQa P,
      zZb (zZg p R) H n : ℕ) : ℝ) / (P : ℝ)

theorem zZax
    (p : ℕ → Prop)
    (hp : zQag {n | p n}) (hp2 : ∀ n, p n → 2 ≤ n)
    (R H : ℕ) :
    Tendsto (zZA p R H) atTop
      (𝓝 (zZaD p R H)) := by
  let P := ((zQbF R).map (Nat.nth p)).prod
  have hP : 0 < P := by
    apply List.prod_pos
    intro a ha
    rcases zQbT.mp ha with ⟨r, hr, rfl⟩
    have hh := hp2 _ (zQad hp r)
    exact lt_of_lt_of_le (by omega : 0 < 2) hh
  have hper := zZbs (zZg p R) H P
    (zZbc p R)
  change Tendsto (fun x : ℕ =>
      ((∑ n ∈ zQa x,
        zZb (zZg p R) H n : ℕ) : ℝ) / (x : ℝ))
    atTop (𝓝 (((∑ n ∈ zQa P,
      zZb (zZg p R) H n : ℕ) : ℝ) / (P : ℝ)))
  simpa only [zQai] using
    zZaZ
      (zZb (zZg p R) H) P hP hper

theorem zZam
    (p : ℕ → Prop)
    (hp : zQag {n | p n}) (R H x : ℕ) :
    |((∑ n ∈ zQa x,
        zZb (zZE p) H n : ℕ) : ℝ) -
      ((∑ n ∈ zQa x,
        zZb (zZg p R) H n : ℕ) : ℝ)| ≤
      ((zZal p R H x).card : ℝ) * (H ^ 3 : ℕ) := by
  classical
  apply zZaF
    (zQa x) (zZal p R H x)
  · exact zZbu p R H x
  · intro n hn
    exact zZav _ H n
  · intro n hn
    exact zZav _ H n
  · intro n hnx hgood
    apply zZar
    exact zZaW p hp R H x n
      (zQh.mp hnx) hgood

theorem zZQ
    (p : ℕ → Prop) [DecidablePred p]
    (hp : zQag {n | p n}) (hp2 : ∀ n, p n → 2 ≤ n)
    (hcount : (fun n : ℕ => (Nat.count p n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ)))
    (hsum : Summable fun r : ℕ => ((Nat.nth p r : ℝ)⁻¹))
    (H : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R, ∀ᶠ x : ℕ in atTop,
      |zZw p H x - zZA p R H x| < ε := by
  classical
  by_cases hH : H = 0
  · subst H
    refine ⟨0, zQaz.of_forall ?_⟩
    intro x
    simp [zZw, zZA,
      zZb, hε]
  · have hHpos : 0 < H := zQN hH
    let K : ℕ := (H + 1) * H ^ 3
    have hK : 0 < K := by dsimp [K]; positivity
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    let δ : ℝ := ε / (4 * (K : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have htailEv := zZV
      (fun r : ℕ => ((Nat.nth p r : ℝ)⁻¹)) hsum
      (fun r => inv_nonneg.mpr (by positivity)) δ hδ
    obtain ⟨R, htail, hR⟩ :=
      zQaz.exists (htailEv.and (eventually_ge_atTop 1))
    have hRpos : 0 < R := by omega
    have hMlim : Tendsto
        (fun x : ℕ => (((x + (H + 1) : ℕ) : ℝ) / (x : ℝ)))
        atTop (𝓝 1) := by
      have ht := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ)
        ((H + 1 : ℕ) : ℝ) 0 1 (d := 1) (by norm_num)
      simpa [zQbh, add_comm] using ht
    have hM2 : ∀ᶠ x : ℕ in atTop,
        (((x + (H + 1) : ℕ) : ℝ) / (x : ℝ)) < 2 :=
      (tendsto_order.1 hMlim).2 2 (by norm_num)
    have hClim := zZbR p hcount (H + 1)
    have hsmallPos : 0 < ε / (2 * (K : ℝ)) := by positivity
    have hCsmall : ∀ᶠ x : ℕ in atTop,
        (Nat.count p (x + (H + 1)) : ℝ) / (x : ℝ) <
          ε / (2 * (K : ℝ)) :=
      (tendsto_order.1 hClim).2 _ hsmallPos
    refine ⟨R, ?_⟩
    filter_upwards [hM2, hCsmall, eventually_ge_atTop 1] with x hxM hxC hx
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    let M : ℕ := x + H + 1
    have hMeq : M = x + (H + 1) := by dsimp [M]; omega
    have hbad := zZbY p R H x
    have hmis := zZbj p hp hp2 R M hRpos δ htail
    have hnum0 := zZam p hp R H x
    have hbadR : ((zZal p R H x).card : ℝ) ≤
        ((H + 1) : ℝ) * ((zZk p R M).card : ℝ) := by
      exact_mod_cast (by simpa [M] using hbad)
    have hnum :
        |((∑ n ∈ zQa x,
            zZb (zZE p) H n : ℕ) : ℝ) -
          ((∑ n ∈ zQa x,
            zZb (zZg p R) H n : ℕ) : ℝ)| ≤
        (K : ℝ) * ((M : ℝ) * δ + (Nat.count p M : ℝ)) := by
      calc
        _ ≤ ((zZal p R H x).card : ℝ) * (H ^ 3 : ℕ) := hnum0
        _ ≤ (((H + 1) : ℝ) * ((zZk p R M).card : ℝ)) *
              (H ^ 3 : ℕ) := by gcongr
        _ = (K : ℝ) * ((zZk p R M).card : ℝ) := by
          dsimp [K]
          norm_num only [zQbx, zQbh, zQaP, zQbR]
          ring
        _ ≤ (K : ℝ) * ((M : ℝ) * δ + (Nat.count p M : ℝ)) := by
          exact zMa hmis hKR.le
    change |(((∑ n ∈ zQa x,
        zZb (zZE p) H n : ℕ) : ℝ) / (x : ℝ)) -
      (((∑ n ∈ zQa x,
        zZb (zZg p R) H n : ℕ) : ℝ) / (x : ℝ))| < ε
    rw [← sub_div, abs_div, abs_of_pos hxR]
    calc
      _ ≤ ((K : ℝ) * ((M : ℝ) * δ + (Nat.count p M : ℝ))) / (x : ℝ) :=
        zMd hnum hxR.le
      _ = (K : ℝ) *
          ((((M : ℝ) / (x : ℝ)) * δ) +
            ((Nat.count p M : ℝ) / (x : ℝ))) := by field_simp
      _ < ε := by
        have hxM' : (M : ℝ) / (x : ℝ) < 2 := by simpa [hMeq] using hxM
        have hxC' : (Nat.count p M : ℝ) / (x : ℝ) <
            ε / (2 * (K : ℝ)) := by simpa [hMeq] using hxC
        have hpart1 : (K : ℝ) * (((M : ℝ) / (x : ℝ)) * δ) < ε / 2 := by
          have hm := mul_lt_mul_of_pos_right hxM' hδ
          dsimp [δ] at hm ⊢
          have hfour : (0 : ℝ) < 4 * K := by positivity
          calc
            (K : ℝ) * ((M : ℝ) / (x : ℝ) * (ε / (4 * K))) <
                (K : ℝ) * (2 * (ε / (4 * K))) :=
              mul_lt_mul_of_pos_left hm hKR
            _ = ε / 2 := by field_simp; ring
        have hpart2 : (K : ℝ) * ((Nat.count p M : ℝ) / (x : ℝ)) < ε / 2 := by
          calc
            _ < (K : ℝ) * (ε / (2 * (K : ℝ))) :=
              mul_lt_mul_of_pos_left hxC' hKR
            _ = ε / 2 := by field_simp
        nlinarith

theorem zZan
    (p : ℕ → Prop) [DecidablePred p]
    (hp : zQag {n | p n}) (hp2 : ∀ n, p n → 2 ≤ n)
    (hcount : (fun n : ℕ => (Nat.count p n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ)))
    (hsum : Summable fun r : ℕ => ((Nat.nth p r : ℝ)⁻¹))
    (H : ℕ) :
    ∃ L : ℝ, Tendsto (zZw p H) atTop (𝓝 L) := by
  apply zZT
    (zZw p H)
    (fun R => zZA p R H)
  · intro ε hε
    exact zZQ
      p hp hp2 hcount hsum H ε hε
  · intro R
    exact ⟨zZaD p R H,
      zZax p hp hp2 R H⟩

theorem zZaA (a : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, (n + 1) ^ 2 ≤ a n) :
    Summable (fun n : ℕ => ((a n : ℝ)⁻¹)) := by
  have hs : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
    have hζ : Summable (fun n : ℕ => (((n : ℝ) ^ 2)⁻¹)) :=
      Real.summable_nat_pow_inv.mpr (by omega)
    simpa [Function.comp_def, zQbh, zQaP] using
      hζ.comp_injective Nat.succ_injective
  apply Summable.of_norm_bounded_eventually_nat hs
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (zQg _))]
  have ha : 0 < (a n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (n + 1) ^ 2) hn)
  have hb : 0 < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
  rw [inv_le_inv₀ ha hb]
  exact_mod_cast hn

theorem zZZ (p : ℕ → Prop) [DecidablePred p]
    (hp : zQag {n | p n})
    (hcount : (fun x : ℕ => (Nat.count p x : ℝ)) =o[atTop]
      (fun x : ℕ => Real.sqrt (x : ℝ))) :
    Summable (fun n : ℕ => ((Nat.nth p n : ℝ)⁻¹)) := by
  apply zZaA
  have ht : Tendsto (Nat.nth p) atTop atTop :=
    (Nat.nth_injective hp).nat_tendsto_atTop
  have hb := hcount.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hbc : ∀ᶠ n in atTop,
      ‖(Nat.count p (Nat.nth p n) : ℝ)‖ ≤
        (1 / 2 : ℝ) * ‖Real.sqrt (Nat.nth p n : ℝ)‖ := ht.eventually hb
  filter_upwards [hbc, eventually_ge_atTop 1] with n hn hnpos
  rw [Nat.count_nth_of_infinite hp n] at hn
  have hnreal : (n : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (Nat.nth p n : ℝ) := by
    simpa only [zQbr, zQbc,
      zMh (show (0 : ℝ) ≤ (n : ℝ) by positivity),
      zMh (zQav _)] using hn
  have hsqrt : (2 : ℝ) * n ≤ Real.sqrt (Nat.nth p n : ℝ) := by
    linarith
  have hsquare : ((2 : ℝ) * n) ^ 2 ≤ (Nat.nth p n : ℝ) := by
    calc
      ((2 : ℝ) * n) ^ 2 ≤ (Real.sqrt (Nat.nth p n : ℝ)) ^ 2 :=
        (sq_le_sq₀ (by positivity) (zQav _)).2 hsqrt
      _ = (Nat.nth p n : ℝ) := Real.sq_sqrt (zQg _)
  have hcast : ((((n + 1) ^ 2 : ℕ) : ℝ)) ≤ (Nat.nth p n : ℝ) := by
    have hncast : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    norm_num at hsquare ⊢
    nlinarith
  exact_mod_cast hcast

def zZq (A : Set ℕ) (n : ℕ) : Prop := n ∈ A ∧ 2 ≤ n

noncomputable instance restrictedForbiddenDecidable (A : Set ℕ) :
    DecidablePred (zZq A) := Classical.decPred _

theorem zZaB (A : Set ℕ) (x : ℕ) :
    Nat.count (zZq A) x ≤
      ((zQd 1 x).filter (· ∈ A)).card := by
  rw [Nat.count_eq_card_filter_range]
  apply zQi
  intro n hn
  have hnr := zQh.mp (zQr.mp hn).1
  have hnp := (zQr.mp hn).2
  apply zQr.mpr
  exact ⟨zQf.mpr ⟨le_trans (by omega : 1 ≤ 2) hnp.2, hnr.le⟩, hnp.1⟩

theorem zZbl
    (A : Set ℕ)
    (hA : (fun x : ℕ => (((zQd 1 x).filter (· ∈ A)).card : ℝ))
      =o[atTop] (fun x : ℕ => Real.sqrt (x : ℝ))) :
    (fun x : ℕ => (Nat.count (zZq A) x : ℝ))
      =o[atTop] (fun x : ℕ => Real.sqrt (x : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hb := hA.bound hc
  filter_upwards [hb] with x hx
  have hleR : (Nat.count (zZq A) x : ℝ) ≤
      (((zQd 1 x).filter (· ∈ A)).card : ℝ) := by
    exact_mod_cast zZaB A x
  have hx' : (((zQd 1 x).filter (· ∈ A)).card : ℝ) ≤
      c * Real.sqrt (x : ℝ) := by
    simpa only [zQbr, zQbc,
      zMh (show (0 : ℝ) ≤
        (((zQd 1 x).filter (· ∈ A)).card : ℝ) by positivity),
      zMh (zQav _)] using hx
  simpa only [zQbr, zQbc,
    zMh (show (0 : ℝ) ≤ (Nat.count (zZq A) x : ℝ) by positivity),
    zMh (zQav _)] using hleR.trans hx'

theorem zZba (A : Set ℕ) (hA : A.Infinite) :
    zQag {n | zZq A n} := by
  by_contra hnot
  rw [Set.not_infinite] at hnot
  have hsub : A ⊆ {n | zZq A n} ∪ Set.Iio 2 := by
    intro n hn
    by_cases hn2 : 2 ≤ n
    · exact Set.mem_union_left _ ⟨hn, hn2⟩
    · apply Set.mem_union_right
      change n < 2
      omega
  exact hA ((hnot.union (Set.finite_Iio 2)).subset hsub)
end zZbw
open Filter Finset Asymptotics
namespace zZaS
private def A : Set ℕ := {n | ∃ p, Nat.Prime p ∧ n=p^2}

private theorem card_le (N : ℕ) [DecidablePred (· ∈ A)] :
    ((Icc 1 N).filter (· ∈ A)).card ≤ N.sqrt.primeCounting := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply le_trans (b := ((Nat.primesLE N.sqrt).image (·^2)).card) _ (card_image_le)
  apply card_le_card
  intro w hw
  obtain ⟨hI,p,hp,rfl⟩ := zMj.mp hw
  exact mem_image.mpr ⟨p,Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (mem_Icc.mp hI).2,hp⟩,rfl⟩

open Classical in
private theorem thin : (fun x : ℕ => (((Icc 1 x).filter (· ∈ A)).card : ℝ))
    =o[atTop] (fun x : ℕ => Real.sqrt (x:ℝ)) := by
  have htop : Tendsto (fun N : ℕ => Real.sqrt (N:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [htop.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one),
    (Real.tendsto_log_atTop.comp htop).eventually_ge_atTop ((Real.log 4+1)/c),
    htop.eventually_gt_atTop 1] with N h hlog hpos
  simp only [Real.nat_floor_real_sqrt_eq_nat_sqrt] at h
  simp only [zQbc,Nat.abs_cast,
    zMh (zQav _)]
  apply (show ((((Icc 1 N).filter (· ∈ A)).card : ℕ):ℝ) ≤ N.sqrt.primeCounting by exact_mod_cast card_le N).trans
  apply h.trans
  apply (div_le_iff₀ (Real.log_pos hpos)).mpr
  have h1 : Real.log 4+1 ≤ Real.log (Real.sqrt N) * c := (div_le_iff₀ hc).mp hlog
  nlinarith [zMq (sub_nonneg.mpr h1) (zQav (N:ℝ))]


end zZaS
namespace zZbr
open Filter Finset Erdos145 zZbw
open scoped Topology
private lemma zZbX (K : ℕ) : ∃ L : ℝ, Tendsto (fun x : ℝ => 1/x *
  ∑ n ∈ (A x).filter (fun n => s (n+1) - s n < K), ((s (n+1) - s n : ℕ) : ℝ)^2) atTop (𝓝 L) := by
  classical
  let P := zZq zZaS.A
  have hinf : zZaS.A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (a+1)
    exact ⟨p^2,⟨p,hprime,rfl⟩,by nlinarith [hprime.two_le]⟩
  have hP : zQag {n | P n} := zZba _ hinf
  have hthin := zZbl _ zZaS.thin
  have hsum := zZZ P hP hthin
  obtain ⟨L,hL⟩ := zZan P hP (fun n hn => hn.2) hthin hsum K
  have heq : zZE P = Squarefree := by
    funext n
    apply propext
    constructor
    · intro hn
      apply zQT.mpr
      intro p hp hdiv
      exact hn.2 (p^2) ⟨⟨p,hp,rfl⟩, by nlinarith [hp.two_le]⟩ (by simpa [pow_two] using hdiv)
    · intro hn
      refine ⟨zQN hn.ne_zero,?_⟩
      rintro a ⟨⟨p,hp,rfl⟩,_⟩ hd
      exact zQT.mp hn p hp (by simpa [pow_two] using hd)
  let F (N : ℕ) : ℝ :=
    (∑ i ∈ (range (Nat.count Squarefree N)).filter (fun i => s (i+1)-s i < K),
      ((s (i+1)-s i : ℕ) : ℝ)^2) / N
  have hF : Tendsto F atTop (𝓝 L) := by
    apply hL.congr'
    filter_upwards with N
    rw [zZw,heq,zZaH Squarefree zQac K N]
    simp [F,s]
  let b (x : ℝ) := ⌊x⌋₊ + 1
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun x => Nat.le_succ ⌊x⌋₊) tendsto_nat_floor_atTop
  have hratio : Tendsto (fun x : ℝ => (b x : ℝ)/x) atTop (𝓝 1) := by
    have hh := (tendsto_nat_floor_div_atTop (R := ℝ)).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [b,add_div,one_div] using hh
  refine ⟨L, ?_⟩
  have hh := ((hF.comp hb).mul hratio)
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards with x
  have hr : A x = range (Nat.count Squarefree (b x)) := by
    ext i
    simp only [A, mem_preimage, mem_Icc, zQbf, true_and, mem_range]
    rw [zQaS zQac]
    exact Nat.lt_succ_iff.symm
  rw [hr]
  have hx : (b x : ℝ) ≠ 0 := by dsimp [b]; positivity
  simp only [Function.comp_apply,F]
  field_simp
private lemma zZcB (k : ℕ) :
    ∃ d : ℝ, Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => s (n+1) - s n = k).card) atTop (𝓝 d) := by
  classical
  let g (n : ℕ) := s (n+1) - s n
  have hpos (n : ℕ) : 0 < g n := zQbs ((zQau zQac) (zQbM n))
  rcases k.eq_zero_or_pos with rfl|hk
  · refine ⟨0, ?_⟩
    have he (x : ℝ) : ((A x).filter fun n => g n = 0) = ∅ := by
      ext n
      simp [(hpos n).ne']
    change Tendsto (fun x : ℝ => 1/x * ((A x).filter fun n => g n = 0).card) _ _
    simp [he]
  obtain ⟨u,hu⟩ := zZbX (k+1)
  obtain ⟨v,hv⟩ := zZbX k
  refine ⟨(u-v)/(k:ℝ)^2, ((hu.sub hv).div_const ((k:ℝ)^2)).congr' ?_⟩
  filter_upwards with x
  let D := A x
  have split : (D.filter (fun n => g n < k)) ∪ (D.filter (fun n => g n = k)) =
      D.filter (fun n => g n < k+1) := by
    ext n
    by_cases hn : n ∈ D <;> simp [hn] <;> omega
  have dis : Disjoint (D.filter (fun n => g n < k)) (D.filter (fun n => g n = k)) := by
    apply zQt.mpr
    intro n hn hn'
    exact (zMj.mp hn).2.ne (zMj.mp hn').2
  have eqs : (∑ n ∈ D.filter (fun n => g n=k), (g n : ℝ)^2) =
      ((D.filter fun n => g n=k).card : ℝ)*(k:ℝ)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply zMi rfl
    exact fun n hn => by rw [(zMj.mp hn).2]
  change (1/x * (∑ n ∈ D.filter (fun n => g n < k+1), (g n:ℝ)^2) -
    1/x * (∑ n ∈ D.filter (fun n => g n < k), (g n:ℝ)^2))/(k:ℝ)^2 = _
  rw [← split, sum_union dis, eqs]
  change _ = 1/x * ((D.filter fun n => g n=k).card : ℝ)
  field_simp <;> ring

end zZbr

theorem result : OMA.zZd.H1 := by
  exact zZbr.zZcB

end Child0
-- Adapted from proofs/Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.lean.
namespace Child1

/-!
# Step Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2

Combines H1 and H2 of reduction Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.
-/

/- Inlined Reduction Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1 -/
namespace OMA.zZc
open Finset Filter Erdos145
open scoped Topology

def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ x : ℝ, 1 ≤ x → ∀ k : ℕ,
    2^k * ((A x).filter (fun n => Nat.log 2 (s (n+1)-s n) = k)).card ≤ 4 * (bad x k).card

def H2 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ r : ℝ, 0 < r → r < 8/3 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ((2:ℝ)^r)^k * ((bad x k).card : ℝ) ≤ C*x

theorem main : H1 → H2 → OMA.zZd.H2 := by
  classical
  intro packing estimate q hq hlim
  let r := (max 0 (q-1) + 8/3)/2
  have r0 : 0 < r := by dsimp [r]; linarith [zMm (0:ℝ) (q-1)]
  have rt : r < 8/3 := by dsimp [r]; rw [max_def]; split <;> linarith
  have qr : q < 1+r := by dsimp [r]; linarith [zMn (0:ℝ) (q-1)]
  obtain ⟨C,hC,hb⟩ := estimate r r0 rt
  let d := (2:ℝ)^q / (2*2^r)
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have d1 : d < 1 := by
    dsimp [d]
    rw [div_lt_one (by positivity)]
    simpa [Real.rpow_add (by norm_num : (0:ℝ)<2)] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) qr
  refine ⟨4*C*2^q*(1-d)⁻¹,?_⟩
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with x hx xpos
  have xp : 0<x := by linarith
  let g (n : ℕ) := s (n+1) - s n
  let bin (n : ℕ) := Nat.log 2 (g n)
  let T := (A x).image bin
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  have block (k : ℕ) :
      (∑ n ∈ (A x).filter (fun n => bin n=k), (g n:ℝ)^q) ≤ (4*C*x*2^q)*d^k := by
    let S := (A x).filter (fun n => bin n=k)
    have pack : (2:ℝ)^k * S.card ≤ 4*(bad x k).card := by exact_mod_cast packing x xpos k
    have cnt : ((2:ℝ)^r)^k*((bad x k).card:ℝ) ≤ C*x := hx k
    have scaled : (2*(2:ℝ)^r)^k * S.card ≤ 4*C*x := by
      rw [mul_pow]
      have tmp := zMa pack (show 0 ≤ ((2:ℝ)^r)^k by positivity)
      linarith only [show ((2:ℝ)^r)^k*((2:ℝ)^k * S.card) ≤ ((2:ℝ)^r)^k*(4*(bad x k).card) from tmp,cnt]
    have bound : ∀ n ∈ S, (g n:ℝ)^q ≤ 2^q*((2:ℝ)^q)^k := by
      intro n hn
      have e : Nat.log 2 (g n)=k := (zMj.mp hn).2
      have upper := zQC (by decide : 1<2) (g n)
      rw [e,pow_succ] at upper
      have hu : (g n:ℝ) ≤ (2:ℝ)^k*2 := by exact_mod_cast upper.le
      apply (Real.rpow_le_rpow (by positivity) hu hq.le).trans_eq
      rw [Real.mul_rpow (by positivity) (by norm_num),← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (k:ℝ) q,Real.rpow_mul_natCast (by norm_num)]
      ring
    calc
      _ ≤ ∑ _n ∈ S, 2^q*((2:ℝ)^q)^k := zMl bound
      _ = S.card * (2^q*((2:ℝ)^q)^k) := by simp
      _ ≤ _ := by
        dsimp [d]
        rw [div_pow]
        rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
        convert zMb scaled (show 0 ≤ 2^q*((2:ℝ)^q)^k by positivity) using 1 <;> ring
  have total := zMl (s := T) (fun k _ => block k)
  rw [sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem bin hn),← mul_sum] at total
  have geom := (summable_geometric_of_lt_one d0 d1).sum_le_tsum T (fun i _ => zMr d0 i)
  rw [tsum_geometric_of_lt_one d0 d1] at geom
  change 1/x * (∑ n ∈ A x,(g n:ℝ)^q) ≤ _
  calc
    _ ≤ 1/x*((4*C*x*2^q)*(1-d)⁻¹) := by
      apply zMa _ (by positivity)
      exact total.trans (zMa geom (by positivity))
    _ = _ := by field_simp <;> ring

end OMA.zZc

/- Inlined Child 1 (H1) -/
open Erdos145 Finset

private lemma zZaY {n z : ℕ} (h : s n < z) (hs : Squarefree z) :
    s (n+1) ≤ z := by
  obtain ⟨i,hi⟩ := (Nat.subset_range_nth (p := Squarefree)) (show z ∈ Set.ofPred Squarefree from hs)
  change s i = z at hi
  have mono : StrictMono s := zQau zQac
  rw [← hi] at h ⊢
  exact mono.monotone (show n+1 ≤ i from mono.lt_iff_lt.mp h)

private lemma zZcx (n : ℕ) : s (n+1) ≤ 2*s n := by
  have h : Squarefree (s n) := zQad zQac n
  obtain ⟨p,hp,hn,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) h.ne_zero
  exact (zZaY hn hp.squarefree).trans hu

theorem zZcv : OMA.zZc.H1 := by
  classical
  intro x hx k
  let W := 2^k
  let m := (W+1)/2
  let G := (A x).filter fun n => Nat.log 2 (s (n+1)-s n) = k
  let B := (range (2*⌊x⌋₊+5)).filter fun v => ∀ j ∈ Ioo 0 (W/2), ¬ Squarefree (v+j)
  change W*G.card ≤ 4*B.card
  have mono : StrictMono s := zQau zQac
  have gap {n} (hn : n ∈ G) : W ≤ s (n+1)-s n := by
    have he := (zMj.mp hn).2
    have hp := zQbs (mono (zQbM n))
    simpa only [he] using zQK 2 hp.ne'
  have bound {n} (hn : n ∈ G) : s n ≤ ⌊x⌋₊ :=
    (mem_Icc.mp (mem_preimage.mp (zMj.mp hn).1)).2
  have endpos {n i} (hn : n ∈ G) (hi : i < m) : s n + i < s (n+1) := by
    have := gap hn
    have : 0 < W := pow_pos (by decide) _
    dsimp [m] at hi
    omega
  let f (u : ℕ × ℕ) := s u.1 + u.2
  have maps : Set.MapsTo f (G ×ˢ range m : Finset _) B := by
    rintro ⟨n,i⟩ hu
    obtain ⟨hn,hi⟩ := zMk.mp hu
    change n ∈ G at hn
    change i ∈ range m at hi
    have hi' := mem_range.mp hi
    have e := endpos hn hi'
    have ub := bound hn
    have dub := zZcx n
    apply zMj.mpr
    refine ⟨mem_range.mpr (by dsimp [f]; omega), ?_⟩
    intro j hj sq
    obtain ⟨hj1,hj2⟩ := mem_Ioo.mp hj
    change Squarefree (s n+i+j) at sq
    have := zZaY (n:=n) (z:=s n+i+j) (by omega) sq
    have := gap hn
    change i < (W+1)/2 at hi'
    omega
  have inj : Set.InjOn f (G ×ˢ range m : Finset _) := by
    rintro ⟨n,i⟩ hn ⟨t,j⟩ ht he
    obtain ⟨hn,hi⟩ := zMk.mp hn
    obtain ⟨ht,hj⟩ := zMk.mp ht
    change n ∈ G at hn
    change t ∈ G at ht
    change i ∈ range m at hi
    change j ∈ range m at hj
    dsimp [f] at he
    have ei := endpos hn (mem_range.mp hi)
    have ej := endpos ht (mem_range.mp hj)
    have nt : n = t := by
      rcases lt_trichotomy n t with h|h|h
      · have := mono.monotone (show n+1 ≤ t from h)
        omega
      · exact h
      · have := mono.monotone (show t+1 ≤ n from h)
        omega
    subst t
    exact Prod.ext rfl (by omega)
  have hc := card_le_card_of_injOn f maps inj
  simp only [card_product, card_range] at hc
  have hw : W ≤ 4*m := by dsimp [m]; omega
  calc
    W*G.card ≤ (4*m)*G.card := zQah _ hw
    _ = 4*(G.card*m) := by ring
    _ ≤ _ := zQE _ hc


/- Inlined Child 2 (H2) -/
namespace zZca
open Finset Filter Set
open scoped Topology
open Real (rpow_add rpow_mul rpow_natCast rpow_neg rpow_one one_le_rpow rpow_le_rpow rpow_le_rpow_of_exponent_le rpow_pos_of_pos rpow_nonneg mul_rpow div_rpow log_le_log log_pow log_rpow log_le_sub_one_of_pos log_two_gt_d9)
private abbrev E := ℝ
lemma zZR (P:Polynomial E) (n:ℕ):ContDiff E n (fun t=>P.eval t):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq =>
  simpa [Polynomial.eval_add] using hp.add hq
 | monomial m a =>
  simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow m)
lemma zZD :
  ∀ (k:ℕ) (xs:Fin (k+1)->E) (f:E->E),StrictMono xs → ContDiffOn E k f (Icc (xs 0) (xs (Fin.last k))) → (∀ i,f (xs i)=0) → ∃ ξ∈Icc (xs 0) (xs (Fin.last k)),(1<=k->ξ∈Ioo (xs 0) (xs (Fin.last k)))/\iteratedDeriv k f ξ=0:=by
 intro k
 induction k with
 | zero =>
  intro xs f _ _ h0;refine ⟨xs 0,⟨le_rfl,le_rfl⟩,fun h=>by omega,?_⟩;simpa [iteratedDeriv_zero] using h0 0
 | succ k ih =>
  intro xs f hmono hcd h0
  have hstep:∀ i:Fin (k+1),∃ y∈Ioo (xs i.castSucc) (xs i.succ),deriv f y=0:=by
   intro i;have hlt:xs i.castSucc < xs i.succ:=hmono Fin.castSucc_lt_succ
   have hsub:Icc (xs i.castSucc) (xs i.succ)⊆Icc (xs 0) (xs (Fin.last (k+1))):=by
    intro t ht;exact ⟨(hmono.monotone (Fin.zero_le _)).trans ht.1,ht.2.trans (hmono.monotone (Fin.le_last _))⟩
   have hcont:ContinuousOn f (Icc (xs i.castSucc) (xs i.succ)) :=(hcd.continuousOn).mono hsub;have heq:f (xs i.castSucc)=f (xs i.succ):=by rw [h0,h0]
   exact exists_deriv_eq_zero hlt hcont heq
  choose ys hys_mem hys_eq using hstep
  have hys_mono:StrictMono ys:=by
   intro i j hij;have h1:ys i < xs i.succ:=(hys_mem i).2;have h2:xs j.castSucc < ys j:=(hys_mem j).1
   have hle:i.succ<=j.castSucc:=by
    show (i:ℕ)+1<=(j:ℕ)
    exact hij
   exact lt_trans h1 (zMo (hmono.monotone hle) h2)
  have hsub_y:Icc (ys 0) (ys (Fin.last k))⊆Ioo (xs 0) (xs (Fin.last (k+1))):=by
   intro t ht;have hlo:xs 0 < ys 0:=(hys_mem 0).1;have hhi:ys (Fin.last k) < xs (Fin.last (k+1)):=by simpa [Fin.succ_last] using (hys_mem (Fin.last k)).2
   exact ⟨lt_of_lt_of_le hlo ht.1,zMo ht.2 hhi⟩
  have hcd_deriv:ContDiffOn E k (deriv f) (Icc (ys 0) (ys (Fin.last k))):=by
   have hcd_open:ContDiffOn E ((k+1:ℕ):WithTop ℕ∞) f (Ioo (xs 0) (xs (Fin.last (k+1)))) :=hcd.mono Ioo_subset_Icc_self;have hderiv_open:ContDiffOn E k (deriv f) (Ioo (xs 0) (xs (Fin.last (k+1)))) :=hcd_open.deriv_of_isOpen isOpen_Ioo (by norm_cast)
   exact hderiv_open.mono hsub_y
  obtain ⟨ξ,hξ_mem,_,hξ_eq⟩:=ih ys (deriv f) hys_mono hcd_deriv hys_eq;have hξ_ioo:ξ∈Ioo (xs 0) (xs (Fin.last (k+1))):=hsub_y hξ_mem;refine ⟨ξ,Ioo_subset_Icc_self hξ_ioo,fun _=>hξ_ioo,?_⟩;rw [iteratedDeriv_succ'];exact hξ_eq
noncomputable def zZm {k:ℕ} (xs ys:Fin (k+1)->E):E :=∑ j:Fin (k+1),ys j/∏ i∈zQj.erase j,(xs j-xs i)
noncomputable def zZu {k:ℕ} (xs ys:Fin (k+1)->E):Polynomial E := ∑ j:Fin (k+1),Polynomial.C (ys j/∏ i∈zQj.erase j,(xs j-xs i)) * ∏ i∈zQj.erase j,(Polynomial.X-Polynomial.C (xs i))
lemma zZS {k:ℕ} (xs ys:Fin (k+1)->E)
  (hinj:zQI xs) (m:Fin (k+1)) :
  (zZu xs ys).eval (xs m)=ys m:=by
 unfold zZu;rw [Polynomial.eval_finsetSum];rw [Finset.sum_eq_single m]
 ·
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod]
  have hne:(∏ i∈zQj.erase m,(xs m-xs i))≠0:=by
   apply zQaV.mpr;intro i hi;exact sub_ne_zero.mpr (fun h=>(zQaE hi) (hinj h).symm)
  have hprod:(∏ i∈zQj.erase m,(Polynomial.X-Polynomial.C (xs i)).eval (xs m)) = ∏ i∈zQj.erase m,(xs m-xs i):=by
   apply prod_congr rfl;intro i _;simp
  rw [hprod,div_mul_cancel₀ _ hne]
 ·
  intro j _ hjm;rw [Polynomial.eval_mul,Polynomial.eval_prod];have hm_mem:m∈zQj.erase j:=mem_erase.mpr ⟨hjm.symm,zQo _⟩
  have hzero:(∏ i∈zQj.erase j,(Polynomial.X-Polynomial.C (xs i)).eval (xs m))=0:=by
   apply Finset.prod_eq_zero hm_mem;simp
  rw [hzero,mul_zero]
 · intro hm;exact (hm (zQo m)).elim
lemma zZz {k:ℕ} (xs ys:Fin (k+1)->E) :
  (zZu xs ys).natDegree<=k:=by
 unfold zZu;apply (Polynomial.natDegree_sum_le _ _).trans;rw [Finset.fold_max_le];refine ⟨zQbf k,?_⟩;intro j _;apply (Polynomial.natDegree_mul_le).trans;rw [Polynomial.natDegree_C,zero_add];apply (Polynomial.natDegree_prod_le _ _).trans
 calc
  ∑ i∈zQj.erase j,(Polynomial.X-Polynomial.C (xs i)).natDegree
    ≤ ∑ _i∈zQj.erase j,1:=by
   apply zMl;intro i _;rw [Polynomial.natDegree_X_sub_C]
  _ = (zQj.erase j).card:=by simp
  _ = k:=by simp
lemma zZaK {k:ℕ} (xs ys:Fin (k+1)->E) :
  (zZu xs ys).coeff k=zZm xs ys:=by
 unfold zZu zZm;rw [Polynomial.finsetSum_coeff];apply zMi rfl;intro j _;rw [Polynomial.coeff_C_mul];let Pj:=∏ i∈zQj.erase j,(Polynomial.X-Polynomial.C (xs i))
 have hmonic:Pj.Monic :=Polynomial.monic_prod_of_monic _ _ (fun i _=>Polynomial.monic_X_sub_C _)
 have hdeg:Pj.natDegree=k:=by
  dsimp [Pj];rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _=>Polynomial.monic_X_sub_C _)];simp
 have hcoeff:Pj.coeff k=1:=by
  have hlead:Pj.coeff Pj.natDegree=1:=hmonic.leadingCoeff;rwa [hdeg] at hlead
 change (ys j/∏ i∈zQj.erase j,(xs j-xs i))*Pj.coeff k=_;rw [hcoeff,mul_one]
lemma zZW {k:ℕ} (xs ys:Fin (k+1)->E)
  (hinj:zQI xs) (P:Polynomial E)
  (hdeg:P.natDegree<=k) (heval:∀ i,P.eval (xs i)=ys i) :
  P=zZu xs ys:=by
 let Q:=P-zZu xs ys
 by_contra hne
 have hQne:Q≠0:=sub_ne_zero.mpr hne;have hQdeg:Q.natDegree<=k :=(Polynomial.natDegree_sub_le _ _).trans (max_le hdeg (zZz xs ys))
 have hroots:(zQj.image xs)⊆Q.roots.toFinset:=by
  intro x hx;rcases zQc.mp hx with ⟨i,_,rfl⟩;rw [Multiset.mem_toFinset,Polynomial.mem_roots hQne,Polynomial.IsRoot];simp [Q,heval i,zZS xs ys hinj i]
 have hcard1:(zQj.image xs).card=k+1:=by rw [zQl _ hinj,Finset.card_fin]
 have hcard2:Q.roots.toFinset.card<=Q.natDegree :=(Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q);have hle:=(zQi hroots).trans hcard2;omega
lemma zZx (P:Polynomial E) (k:ℕ) (hdeg:P.natDegree<=k) (x:E) :
  iteratedDeriv k (fun t=>P.eval t) x=(k.factorial:E)*P.coeff k:=by
 induction k generalizing P x with
 | zero =>
  rw [iteratedDeriv_zero,Nat.factorial_zero,zQaP,one_mul];rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)];simp
 | succ k ih =>
  rw [iteratedDeriv_succ']
  have hderiv_eq:deriv (fun t=>P.eval t)=fun t=>(Polynomial.derivative P).eval t:=by
   ext t;exact (P.hasDerivAt t).deriv
  rw [hderiv_eq]
  have hdeg':(Polynomial.derivative P).natDegree<=k:=by
   have:=Polynomial.natDegree_derivative_le P
   omega
  rw [ih (Polynomial.derivative P) hdeg' x,Polynomial.coeff_derivative];rw [Nat.factorial_succ];push_cast;ring
lemma zZp {k:ℕ} {f:E->E} {ξ:E}
  (hf:ContDiffAt E ((k+1:ℕ):WithTop ℕ∞) f ξ) :
  ContDiffAt E k (deriv f) ξ:=by
 obtain ⟨u,hu_mem,hcd_u⟩:=hf.contDiffOn (m:=k+1) le_rfl (by simp);obtain ⟨v,hv_sub,hv_open,hξ_v⟩:=mem_nhds_iff.mp hu_mem;have hcd_v:ContDiffOn E ((k+1:ℕ):WithTop ℕ∞) f v:=hcd_u.mono hv_sub
 have hd_v:ContDiffOn E k (deriv f) v:=hcd_v.deriv_of_isOpen hv_open (by norm_cast);exact hd_v.contDiffAt (hv_open.mem_nhds hξ_v)
lemma zZF {k:ℕ} {f g:E->E} {ξ:E}
  (hf:ContDiffAt E k f ξ) (hg:ContDiffAt E k g ξ) :
  iteratedDeriv k (fun t=>f t-g t) ξ=iteratedDeriv k f ξ-iteratedDeriv k g ξ:=by
 induction k generalizing f g ξ with
 | zero=>simp [iteratedDeriv_zero]
 | succ k ih =>
  rw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ']
  have hnhds:∀ᶠ t in 𝓝 ξ,deriv (fun s=>f s-g s) t=deriv f t-deriv g t:=by
   filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with t hft hgt
   have hfd:DifferentiableAt E f t:=hft.differentiableAt (by simp);have hgd:DifferentiableAt E g t:=hgt.differentiableAt (by simp);exact deriv_sub hfd hgd
  rw [zQbi.iteratedDeriv_eq k hnhds];exact ih (zZp hf) (zZp hg)
theorem zZt {k:ℕ} (hk:1<=k) (xs:Fin (k+1)->E) (f:E->E)
  (hmono:StrictMono xs)
  (hcd:ContDiffOn E k f (Icc (xs 0) (xs (Fin.last k)))) :
  ∃ ξ∈Ioo (xs 0) (xs (Fin.last k)),zZm xs (f ∘ xs)=iteratedDeriv k f ξ/(k.factorial:E):=by
 let P:=zZu xs (f ∘ xs);let F:=fun t=>f t-P.eval t;have hcdP:ContDiffOn E k (fun t=>P.eval t) (Icc (xs 0) (xs (Fin.last k))) :=(zZR P k).contDiffOn;have hcdF:ContDiffOn E k F (Icc (xs 0) (xs (Fin.last k))):=hcd.sub hcdP
 have hzeros:∀ i,F (xs i)=0:=by
  intro i;dsimp [F,P];rw [zZS xs (f ∘ xs) hmono.injective i];simp
 obtain ⟨ξ,_,hξ_ioo_fn,hξ_eq⟩:=zZD k xs F hmono hcdF hzeros;have hξ_ioo:ξ∈Ioo (xs 0) (xs (Fin.last k)):=hξ_ioo_fn hk;have hf_at:ContDiffAt E k f ξ :=hcd.contDiffAt (Icc_mem_nhds hξ_ioo.1 hξ_ioo.2)
 have hP_at:ContDiffAt E k (fun t=>P.eval t) ξ :=(zZR P k).contDiffAt;have hsub:=zZF hf_at hP_at;rw [hsub] at hξ_eq;have hP_der:=zZx P k (zZz xs (f ∘ xs)) ξ
 rw [zZaK] at hP_der;rw [hP_der] at hξ_eq;refine ⟨ξ,hξ_ioo,?_⟩;have hfac:(k.factorial:E)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k);field_simp [hfac];linarith
def zZi {k:ℕ} (xs:Fin (k+1)->ℤ):ℤ :=∏ i:Fin (k+1),∏ j∈zQj.filter (fun j=>i < j),(xs j-xs i)
def zZj {k:ℕ} (xs:Fin (k+1)->ℤ) (j:Fin (k+1)):ℤ := ∏ a∈zQj.erase j,∏ b∈(zQj.erase j).filter (fun b=>a < b),(xs b-xs a)
lemma zZbv {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs) :
  0 < zZi xs:=by
 unfold zZi;apply prod_pos;intro i _;apply prod_pos;intro j hj;exact sub_pos.mpr (hmono (zMj.mp hj).2)
lemma zZbV {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs)
  (j:Fin (k+1)) :
  0 < zZj xs j:=by
 unfold zZj;apply prod_pos;intro a _;apply prod_pos;intro b hb;exact sub_pos.mpr (hmono (zMj.mp hb).2)
lemma zZJ {k:ℕ} (xs:Fin (k+1)->ℤ) (j:Fin (k+1)) :
  ∃ s:ℤ,(s=1\/s=-1) ∧ zZi xs = s*(∏ i∈zQj.erase j,(xs j-xs i))*zZj xs j:=by
 let pairs:=(zQj:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)
 have hvand:zZi xs=∏ p∈pairs,(xs p.2-xs p.1):=by
  unfold zZi;rw [zQbo];refine zQaX (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [zQab,zQo,zMj,true_and] at hp;exact zMj.mpr ⟨zQo _,hp⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [zQab,zQo,zMj,true_and];exact (zMj.mp hp).2
  · intro p _;rfl
 have herase:zZj xs j = ∏ p∈pairs.filter (fun p=>p.1≠j/\p.2≠j),(xs p.2-xs p.1):=by
  unfold zZj;rw [zQbo];refine zQaX (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [zQab,mem_erase,zMj,zQo,and_true] at hp;exact zMj.mpr ⟨zMj.mpr ⟨zQo _,hp.2.2⟩,hp.1,hp.2.1⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;have hp1:=zMj.mp hp;have hp2:=zMj.mp hp1.1;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [zQab,mem_erase,zMj,zQo,and_true];exact ⟨hp1.2.1,hp1.2.2,hp2.2⟩
  · intro p _;rfl
 have hsplit:pairs = (pairs.filter (fun p=>p.1≠j/\p.2≠j)) ∪
   (pairs.filter (fun p=>p.1=j\/p.2=j)):=by
  ext p;simp only [zQbe,zMj];tauto
 have hdisj:Disjoint (pairs.filter (fun p=>p.1≠j/\p.2≠j))
   (pairs.filter (fun p=>p.1=j\/p.2=j)):=by
  rw [disjoint_filter];intro p _ h1 h2;tauto
 let P1:=pairs.filter (fun p=>p.2=j);let P2:=pairs.filter (fun p=>p.1=j)
 have hP12_eq:pairs.filter (fun p=>p.1=j\/p.2=j)=P1∪P2:=by
  ext p;simp only [P1,P2,zQbe,zMj];tauto
 have hP12_disj:Disjoint P1 P2:=by
  rw [disjoint_filter];intro p hp h2 h1;have hlt:=(zMj.mp hp).2;rw [h1,h2] at hlt;exact lt_irrefl _ hlt
 have hP1_prod:(∏ p∈P1,(xs p.2-xs p.1)) = ∏ i∈(zQj.erase j).filter (fun i=>i < j),(xs j-xs i):=by
  refine zQaX (fun p _=>p.1) ?_ ?_ ?_ ?_
  ·
   intro p hp;have hp':=zMj.mp hp;have hlt:=(zMj.mp hp'.1).2;rw [hp'.2] at hlt;exact zMj.mpr ⟨mem_erase.mpr ⟨ne_of_lt hlt,zQo _⟩,hlt⟩
  ·
   intro p₁ hp₁ p₂ hp₂ h;exact Prod.ext h ((zMj.mp hp₁).2.trans (zMj.mp hp₂).2.symm)
  ·
   intro i hi;have hi':=zMj.mp hi;refine ⟨(i,j),zMj.mpr ⟨zMj.mpr ⟨zQo _,hi'.2⟩,rfl⟩,rfl⟩
  ·
   intro p hp;rw [(zMj.mp hp).2]
 have hP2_prod:(∏ p∈P2,(xs p.2-xs p.1)) = (-1:ℤ)^((zQj.erase j).filter (fun i=>j < i)).card * ∏ i∈(zQj.erase j).filter (fun i=>j < i),(xs j-xs i):=by
  have hbij:(∏ p∈P2,(xs p.2-xs p.1)) = ∏ i∈(zQj.erase j).filter (fun i=>j < i),(xs i-xs j):=by
   refine zQaX (fun p _=>p.2) ?_ ?_ ?_ ?_
   ·
    intro p hp;have hp':=zMj.mp hp;have hlt:=(zMj.mp hp'.1).2;rw [hp'.2] at hlt;exact zMj.mpr ⟨mem_erase.mpr ⟨ne_of_gt hlt,zQo _⟩,hlt⟩
   ·
    intro p₁ hp₁ p₂ hp₂ h;exact Prod.ext ((zMj.mp hp₁).2.trans (zMj.mp hp₂).2.symm) h
   ·
    intro i hi;have hi':=zMj.mp hi;refine ⟨(j,i),zMj.mpr ⟨zMj.mpr ⟨zQo _,hi'.2⟩,rfl⟩,rfl⟩
   ·
    intro p hp;rw [(zMj.mp hp).2]
  rw [hbij];have hneg:∀ i,xs i-xs j=(-1:ℤ)*(xs j-xs i):=fun i=>by ring
  simp_rw [hneg,Finset.prod_mul_distrib,zQbK]
 have herase_split:(∏ i∈zQj.erase j,(xs j-xs i)) = (∏ i∈(zQj.erase j).filter (fun i=>i < j),(xs j-xs i)) * (∏ i∈(zQj.erase j).filter (fun i=>j < i),(xs j-xs i)):=by
  rw [← zQbJ]
  ·
   congr 1;ext i;simp only [zQbe,zMj,mem_erase,zQo,and_true];constructor
   ·
    intro hne;rcases lt_or_gt_of_ne hne with h | h
    · left;exact ⟨hne,h⟩
    · right;exact ⟨hne,h⟩
   · rintro (⟨hne,_⟩ | ⟨hne,_⟩) <;> exact hne
  ·
   rw [disjoint_filter];intro i _ h1 h2;exact lt_asymm h1 h2
 refine ⟨(-1:ℤ)^((zQj.erase j).filter (fun i=>j < i)).card,neg_one_pow_eq_or _ _,?_⟩;rw [hvand,hsplit,zQbJ hdisj,← herase,hP12_eq,zQbJ hP12_disj,hP1_prod,hP2_prod,herase_split];ring
private lemma zZco (k:ℕ) :
  ((zQj:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)).card = k*(k+1)/2:=by
 let pairs:=(zQj:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)
 have h1:pairs.card=∑ j:Fin (k+1),(j:ℕ):=by
  have:pairs=zQj.biUnion (fun j:Fin (k+1) =>
    (zQj.filter (fun i:Fin (k+1)=>i < j)).image (fun i=>(i,j))):=by
   ext ⟨a,b⟩;simp only [pairs,zMj,zQo,true_and,zQk,zQc];constructor
   · intro h;exact ⟨b,a,h,rfl⟩
   · rintro ⟨_,a',h,heq⟩;cases heq;exact h
  rw [this,card_biUnion]
  ·
   apply zMi rfl;intro j _;rw [zQl _ (fun a b h=>(Prod.mk.inj h).1)]
   trans (zQa (j:ℕ)).card
   ·
    refine zQbV (fun i _=>(i:ℕ)) ?_ ?_ ?_
    · intro i hi;exact zQh.mpr (zMj.mp hi).2
    · intro i₁ _ i₂ _ h;exact Fin.ext h
    ·
     intro m hm;have hm':=zQh.mp hm;refine ⟨⟨m,lt_trans hm' j.isLt⟩,zMj.mpr ⟨zQo _,hm'⟩,rfl⟩
   · exact card_range _
  ·
   intro j₁ _ j₂ _ hne;change Disjoint _ _;rw [zQt];intro p hp1 hp2;rcases zQc.mp hp1 with ⟨_,_,rfl⟩;rcases zQc.mp hp2 with ⟨_,_,heq⟩;exact hne (Prod.mk.inj heq).2.symm
 rw [h1,Fin.sum_univ_eq_sum_range (fun n=>n) (k+1),Finset.sum_range_id];simp [zQbP]
lemma zZaT {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs) :
  zZi xs<=(xs (Fin.last k)-xs 0)^(k*(k+1)/2):=by
 let pairs:=(zQj:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2)
 have hvand:zZi xs=∏ p∈pairs,(xs p.2-xs p.1):=by
  unfold zZi;rw [zQbo];refine zQaX (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [zQab,zQo,zMj,true_and] at hp;exact zMj.mpr ⟨zQo _,hp⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [zQab,zQo,zMj,true_and];exact (zMj.mp hp).2
  · intro p _;rfl
 have hcard:pairs.card=k*(k+1)/2:=zZco k;rw [hvand,← hcard,← zQbK];apply Finset.prod_le_prod
 ·
  intro p hp;exact le_of_lt (sub_pos.mpr (hmono (zMj.mp hp).2))
 ·
  intro p _;have h1:xs 0<=xs p.1:=hmono.monotone (Fin.zero_le _);have h2:xs p.2<=xs (Fin.last k):=hmono.monotone (Fin.le_last _);omega
lemma zZbE {k:ℕ} (xs:Fin (k+1)->ℤ) (hmono:StrictMono xs)
  (j:Fin (k+1)) :
  zZj xs j<=(xs (Fin.last k)-xs 0)^(k*(k-1)/2):=by
 let allp:=(zQj:Finset (Fin (k+1) × Fin (k+1))).filter (fun p=>p.1 < p.2);let pairs:=allp.filter (fun p=>p.1≠j/\p.2≠j)
 have herase:zZj xs j=∏ p∈pairs,(xs p.2-xs p.1):=by
  unfold zZj;rw [zQbo];refine zQaX (fun p _=>(p.1,p.2)) ?_ ?_ ?_ ?_
  ·
   intro p hp;simp only [zQab,mem_erase,zMj,zQo,and_true] at hp;exact zMj.mpr ⟨zMj.mpr ⟨zQo _,hp.2.2⟩,hp.1,hp.2.1⟩
  ·
   intro p₁ _ p₂ _ h;cases p₁;cases p₂;cases h;rfl
  ·
   intro p hp;have hp1:=zMj.mp hp;have hp2:=zMj.mp hp1.1;refine ⟨⟨p.1,p.2⟩,?_,rfl⟩;simp only [zQab,mem_erase,zMj,zQo,and_true];exact ⟨hp1.2.1,hp1.2.2,hp2.2⟩
  · intro p _;rfl
 have hcard:pairs.card=k*(k-1)/2:=by
  have hsplit:allp.card=pairs.card+(allp.filter (fun p=>p.1=j\/p.2=j)).card:=by
   rw [← Finset.card_union_of_disjoint]
   ·
    congr 1;ext p;simp only [pairs,zQbe,zMj];tauto
   · rw [disjoint_filter];intro p _ h1 h2;tauto
  have htouch:(allp.filter (fun p=>p.1=j\/p.2=j)).card=k:=by
   trans (zQj.erase j).card
   ·
    refine zQbV (fun p _=>if p.1=j then p.2 else p.1) ?_ ?_ ?_
    ·
     intro p hp;have hp1:=zMj.mp hp;have hlt:=(zMj.mp hp1.1).2;split_ifs with h
     · rw [h] at hlt;exact mem_erase.mpr ⟨ne_of_gt hlt,zQo _⟩
     ·
      rcases hp1.2 with h1 | h2
      · exact (h h1).elim
      · rw [h2] at hlt;exact mem_erase.mpr ⟨ne_of_lt hlt,zQo _⟩
    ·
     intro p₁ hp₁ p₂ hp₂ heq;have hlt1:=(zMj.mp (zMj.mp hp₁).1).2;have hlt2:=(zMj.mp (zMj.mp hp₂).1).2;have hor1:=(zMj.mp hp₁).2;have hor2:=(zMj.mp hp₂).2;split_ifs at heq with h1 h2 h2
     · exact Prod.ext (h1.trans h2.symm) heq
     ·
      rcases hor2 with h2' | h2'
      · exact (h2 h2').elim
      · rw [h1] at hlt1;rw [h2'] at hlt2;rw [heq] at hlt1;exact (lt_asymm hlt1 hlt2).elim
     ·
      rcases hor1 with h1' | h1'
      · exact (h1 h1').elim
      · rw [h1'] at hlt1;rw [h2] at hlt2;rw [← heq] at hlt2;exact (lt_asymm hlt1 hlt2).elim
     ·
      rcases hor1 with h1' | h1'
      · exact (h1 h1').elim
      ·
       rcases hor2 with h2' | h2'
       · exact (h2 h2').elim
       · exact Prod.ext heq (h1'.trans h2'.symm)
    ·
     intro i hi;have hne:=zQaE hi;rcases lt_or_gt_of_ne hne with hlt | hgt
     ·
      refine ⟨(i,j),zMj.mpr ⟨zMj.mpr ⟨zQo _,hlt⟩,Or.inr rfl⟩,?_⟩;simp [hne]
     ·
      refine ⟨(j,i),zMj.mpr ⟨zMj.mpr ⟨zQo _,hgt⟩,Or.inl rfl⟩,?_⟩;simp
   · simp
  have hall:allp.card=k*(k+1)/2:=zZco k
  cases k with
  | zero=>omega
  | succ k' =>
   have harith:(k'+1)*(k'+1+1)/2=(k'+1)*k'/2+(k'+1):=by
    have hmul:(k'+1)*(k'+1+1)=(k'+1)*k'+2*(k'+1):=by ring
    rw [hmul,Nat.add_mul_div_left _ _ (by decide:0 < 2)]
   simp only [zQao];omega
 rw [herase,← hcard,← zQbK];apply Finset.prod_le_prod
 ·
  intro p hp;exact le_of_lt (sub_pos.mpr (hmono (zMj.mp (zMj.mp hp).1).2))
 ·
  intro p _;have h1:xs 0<=xs p.1:=hmono.monotone (Fin.zero_le _);have h2:xs p.2<=xs (Fin.last k):=hmono.monotone (Fin.le_last _);omega
lemma zZau {k:ℕ} (xs ms:Fin (k+1)->ℤ)
  (hmono:StrictMono xs) :
  ∃ A:ℤ,(A:E)=(zZi xs:E) * zZm (fun i=>(xs i:E)) (fun i=>(ms i:E)):=by
 have hterm:∀ j:Fin (k+1),∃ t:ℤ,(t:E)=(zZi xs:E) * ((ms j:E)/∏ i∈zQj.erase j,((xs j:E)-(xs i:E))):=by
  intro j;obtain ⟨s,_,hs⟩:=zZJ xs j;refine ⟨s*ms j*zZj xs j,?_⟩
  have hne:(∏ i∈zQj.erase j,((xs j:E)-(xs i:E)))≠0:=by
   apply zQaV.mpr;intro i hi;have hne_i:xs j≠xs i:=fun h=>(zQaE hi) (hmono.injective h).symm;exact sub_ne_zero.mpr (by exact_mod_cast hne_i)
  have hcast:(zZi xs:E) = (s:E)*(∏ i∈zQj.erase j,((xs j:E)-(xs i:E))) * (zZj xs j:E):=by rw [hs];push_cast;rfl
  rw [hcast];field_simp [hne];push_cast;ring
 choose t ht using hterm
 refine ⟨∑ j,t j,?_⟩;unfold zZm;rw [zQz];push_cast;exact zMi rfl (fun j _=>ht j)
lemma zZaq {k:ℕ} (xs ms:Fin (k+1)->ℤ)
  (hmono:StrictMono xs) :
  ∃ Q:Polynomial ℤ,Polynomial.C (zZi xs:E) * zZu (fun i=>(xs i:E)) (fun i=>(ms i:E)) = Q.map (zQaM E):=by
 have hterm:∀ j:Fin (k+1),∃ Qj:Polynomial ℤ,Polynomial.C (zZi xs:E) * (Polynomial.C ((ms j:E)/∏ i∈zQj.erase j,((xs j:E)-(xs i:E))) * ∏ i∈zQj.erase j,(Polynomial.X-Polynomial.C (xs i:E))) = Qj.map (zQaM E):=by
  intro j;obtain ⟨s,_,hs⟩:=zZJ xs j;refine ⟨Polynomial.C (s*ms j*zZj xs j) * ∏ i∈zQj.erase j,(Polynomial.X-Polynomial.C (xs i)),?_⟩
  have hne:(∏ i∈zQj.erase j,((xs j:E)-(xs i:E)))≠0:=by
   apply zQaV.mpr;intro i hi;have hne_i:xs j≠xs i:=fun h=>(zQaE hi) (hmono.injective h).symm;exact sub_ne_zero.mpr (by exact_mod_cast hne_i)
  have hcast:(zZi xs:E) * ((ms j:E)/∏ i∈zQj.erase j,((xs j:E)-(xs i:E))) = ((s*ms j*zZj xs j:ℤ):E):=by
   have hc:(zZi xs:E) = (s:E)*(∏ i∈zQj.erase j,((xs j:E)-(xs i:E))) * (zZj xs j:E):=by rw [hs];push_cast;rfl
   rw [hc];field_simp [hne];push_cast;ring
  rw [← mul_assoc,← Polynomial.C_mul,hcast];simp [Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_sub]
 choose Qj hQj using hterm
 refine ⟨∑ j,Qj j,?_⟩;unfold zZu;rw [zQz,Polynomial.map_sum];exact zMi rfl (fun j _=>hQj j)
lemma zZL (g:E->E) :
  ∀ (m:ℕ) (x:E),iteratedDeriv m (fun t=>g (-t)) x=(-1:E)^m*iteratedDeriv m g (-x):=by
 intro m
 induction m with
 | zero=>intro x;simp [iteratedDeriv_zero]
 | succ m ih =>
  intro x;rw [iteratedDeriv_succ,iteratedDeriv_succ];have hfun:iteratedDeriv m (fun t=>g (-t))=fun t=>(-1:E)^m*iteratedDeriv m g (-t):=by ext t;exact ih t
  rw [hfun,deriv_const_mul_field];rw [deriv_comp_neg (iteratedDeriv m g) x];ring
lemma zZai {g:E->E} {a b M₄:E}
  (hcd:∀ t∈Icc a b,ContDiffAt E 4 g t)
  (hM4:∀ t∈Icc a b,|iteratedDeriv 4 g t| ≤ M₄)
  {x y:E} (hx:x∈Icc a b) (hy:y∈Icc a b) (hxy:x < y) :
  |g y-(g x+(y-x)*deriv g x+(y-x)^2/2*iteratedDeriv 2 g x + (y-x)^3/6*iteratedDeriv 3 g x)| ≤ M₄*(y-x)^4/24:=by
 have hsub:Icc x y⊆Icc a b:=fun t ht=>⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
 let φ:E->E:=fun t =>
  g y-(g t+(y-t)*deriv g t+(y-t)^2/2*iteratedDeriv 2 g t + (y-t)^3/6*iteratedDeriv 3 g t)
 let C:E:=φ x/(y-x)^4;let ψ:E->E:=fun t=>φ t-C*(y-t)^4
 have hder_ψ:∀ t∈Icc x y,HasDerivAt ψ (-(y-t)^3/6*iteratedDeriv 4 g t+4*C*(y-t)^3) t:=by
  intro t ht;have h4:ContDiffAt E 4 g t:=hcd t (hsub ht);have h3:ContDiffAt E 3 (deriv g) t:=zZp h4
  have h2:ContDiffAt E 2 (iteratedDeriv 2 g) t:=by
   have:=zZp h3
   rwa [show deriv (deriv g)=iteratedDeriv 2 g by rw [← iteratedDeriv_one (f:=g)];exact (iteratedDeriv_succ (n:=1)).symm] at this
  have h1:ContDiffAt E 1 (iteratedDeriv 3 g) t:=by
   have:=zZp h2
   rwa [show deriv (iteratedDeriv 2 g)=iteratedDeriv 3 g from
    (iteratedDeriv_succ (n:=2)).symm] at this
  have hd0:HasDerivAt g (deriv g t) t :=(h4.differentiableAt (by simp)).hasDerivAt
  have hd1:HasDerivAt (deriv g) (iteratedDeriv 2 g t) t:=by
   have:=(h3.differentiableAt (by simp)).hasDerivAt
   rwa [show deriv (deriv g) t=iteratedDeriv 2 g t by rw [← iteratedDeriv_one (f:=g)];exact congrFun (iteratedDeriv_succ (n:=1)).symm t] at this
  have hd2:HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g t) t:=by
   have:=(h2.differentiableAt (by simp)).hasDerivAt
   rwa [show deriv (iteratedDeriv 2 g) t=iteratedDeriv 3 g t from
    congrFun (iteratedDeriv_succ (n:=2)).symm t] at this
  have hd3:HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g t) t:=by
   have:=(h1.differentiableAt (by simp)).hasDerivAt
   rwa [show deriv (iteratedDeriv 3 g) t=iteratedDeriv 4 g t from
    congrFun (iteratedDeriv_succ (n:=3)).symm t] at this
  have hlin:HasDerivAt (fun s=>y-s) (-1) t:=by
   have h:=(hasDerivAt_id t).neg.const_add y;have hfn:(fun x=>y+(-id) x)=(fun s=>y-s):=by ext s;simp [sub_eq_add_neg]
   rwa [hfn] at h
  have hp2:HasDerivAt (fun s=>(y-s)^2/2) (-(y-t)) t:=by
   have h:=(hlin.pow 2).div_const 2;have hv:(↑(2:ℕ):E)*(y-t)^(2-1)*(-1)/2=-(y-t):=by push_cast;ring
   rwa [hv] at h
  have hp3:HasDerivAt (fun s=>(y-s)^3/6) (-(y-t)^2/2) t:=by
   have h:=(hlin.pow 3).div_const 6;have hv:(↑(3:ℕ):E)*(y-t)^(3-1)*(-1)/6=-(y-t)^2/2:=by push_cast;ring
   rwa [hv] at h
  have hp4:HasDerivAt (fun s=>C*(y-s)^4) (-4*C*(y-t)^3) t:=by
   have h:=(hlin.pow 4).const_mul C;have hv:C*((↑(4:ℕ):E)*(y-t)^(4-1)*(-1))=-4*C*(y-t)^3:=by push_cast;ring
   rwa [hv] at h
  have hφ:HasDerivAt φ (-(y-t)^3/6*iteratedDeriv 4 g t) t:=by
   have hsum:=((hd0.add (hlin.mul hd1)).add (hp2.mul hd2)).add (hp3.mul hd3);have hfull:=hsum.neg.const_add (g y)
   have hfull':HasDerivAt φ
     (-(deriv g t+(-1*deriv g t+(y-t)*iteratedDeriv 2 g t) + (-(y-t)*iteratedDeriv 2 g t+(y-t)^2/2*iteratedDeriv 3 g t) + (-(y-t)^2/2*iteratedDeriv 3 g t+(y-t)^3/6*iteratedDeriv 4 g t))) t :=
    hfull.congr_of_eventuallyEq (zQaz.of_forall fun s=>by simp only [φ,Pi.neg_apply,Pi.add_apply,Pi.mul_apply];ring)
   have hv:-(deriv g t+(-1*deriv g t+(y-t)*iteratedDeriv 2 g t) + (-(y-t)*iteratedDeriv 2 g t+(y-t)^2/2*iteratedDeriv 3 g t) + (-(y-t)^2/2*iteratedDeriv 3 g t+(y-t)^3/6*iteratedDeriv 4 g t)) = -(y-t)^3/6*iteratedDeriv 4 g t:=by ring
   rwa [hv] at hfull'
  have hfull:=hφ.sub hp4;have hfull':HasDerivAt ψ (-(y-t)^3/6*iteratedDeriv 4 g t - -4*C*(y-t)^3) t := hfull.congr_of_eventuallyEq (zQaz.of_forall fun s=>by simp only [ψ,Pi.sub_apply])
  have hv:-(y-t)^3/6*iteratedDeriv 4 g t - -4*C*(y-t)^3 = -(y-t)^3/6*iteratedDeriv 4 g t+4*C*(y-t)^3:=by ring
  rwa [hv] at hfull'
 have hcont:ContinuousOn ψ (Icc x y):=fun t ht=>(hder_ψ t ht).continuousAt.continuousWithinAt
 have hψ_x:ψ x=0:=by
  dsimp [ψ,C];have hne:(y-x)^4≠0:=pow_ne_zero 4 (sub_ne_zero.mpr hxy.ne');rw [div_mul_cancel₀ _ hne,sub_self]
 have hψ_y:ψ y=0:=by simp [ψ,φ]
 obtain ⟨ξ,hξ_ioo,hξ_eq⟩:=exists_deriv_eq_zero hxy hcont (hψ_x.trans hψ_y.symm);have hξ_icc:ξ∈Icc x y:=Ioo_subset_Icc_self hξ_ioo;have hderiv_at:deriv ψ ξ=-(y-ξ)^3/6*iteratedDeriv 4 g ξ+4*C*(y-ξ)^3 :=(hder_ψ ξ hξ_icc).deriv;rw [hderiv_at] at hξ_eq
 have hpos3:0 < (y-ξ)^3:=pow_pos (sub_pos.mpr hξ_ioo.2) 3
 have hC_eq:C=iteratedDeriv 4 g ξ/24:=by
  have hmul:(y-ξ)^3*(4*C-iteratedDeriv 4 g ξ/6)=0:=by linarith
  have hzero:=(mul_eq_zero.mp hmul).resolve_left hpos3.ne';linarith
 have hφ_eq:φ x=iteratedDeriv 4 g ξ*(y-x)^4/24:=by
  have hne:(y-x)^4≠0:=pow_ne_zero 4 (sub_ne_zero.mpr hxy.ne');have h1:φ x=C*(y-x)^4:=by dsimp [C];rw [div_mul_cancel₀ _ hne]
  rw [h1,hC_eq];ring
 change |φ x| ≤ M₄*(y-x)^4/24;rw [hφ_eq,abs_div,abs_mul,zMh (zMr (sub_pos.mpr hxy).le 4),abs_of_pos (by norm_num:(0:E) < 24)];have hM:=hM4 ξ (hsub hξ_icc);gcongr
lemma zZH {g:E->E} {a b M₄:E}
  (hcd:∀ t∈Icc a b,ContDiffAt E 4 g t)
  (hM4:∀ t∈Icc a b,|iteratedDeriv 4 g t| ≤ M₄)
  (_hM4_nonneg:0<=M₄)
  {x y:E} (hx:x∈Icc a b) (hy:y∈Icc a b) :
  |g y-(g x+(y-x)*deriv g x+(y-x)^2/2*iteratedDeriv 2 g x + (y-x)^3/6*iteratedDeriv 3 g x)| ≤ M₄ * |y-x| ^ 4/24:=by
 rcases lt_trichotomy x y with hlt | rfl | hgt
 ·
  have h:=zZai hcd hM4 hx hy hlt;rwa [abs_of_pos (sub_pos.mpr hlt)]
 · simp
 ·
  let g':E->E:=fun t=>g (-t)
  have hcd':∀ t∈Icc (-b) (-a),ContDiffAt E 4 g' t:=by
   intro t ht;have hnt:-t∈Icc a b:=⟨by linarith [ht.2],by linarith [ht.1]⟩;exact (hcd (-t) hnt).comp t contDiffAt_id.neg
  have hM4':∀ t∈Icc (-b) (-a),|iteratedDeriv 4 g' t| ≤ M₄:=by
   intro t ht;have hnt:-t∈Icc a b:=⟨by linarith [ht.2],by linarith [ht.1]⟩;have heq:=zZL g 4 t;change |iteratedDeriv 4 (fun s=>g (-s)) t| ≤ M₄;rw [heq];simpa using hM4 (-t) hnt
  have hx':-x∈Icc (-b) (-a):=⟨by linarith [hx.2],by linarith [hx.1]⟩;have hy':-y∈Icc (-b) (-a):=⟨by linarith [hy.2],by linarith [hy.1]⟩;have hlt':-x < -y:=neg_lt_neg hgt;have h:=zZai hcd' hM4' hx' hy' hlt'
  have hd1:deriv g' (-x)=-deriv g x:=by
   have:=zZL g 1 (-x)
   simpa [g',iteratedDeriv_one] using this
  have hd2:iteratedDeriv 2 g' (-x)=iteratedDeriv 2 g x:=by
   have:=zZL g 2 (-x)
   simpa [g'] using this
  have hd3:iteratedDeriv 3 g' (-x)=-iteratedDeriv 3 g x:=by
   have:=zZL g 3 (-x)
   have hpow:(-1:E)^3=-1:=by norm_num
   simp only [neg_neg,hpow,neg_one_mul] at this;exact this
  have hg_x:g' (-x)=g x:=by simp [g']
  have hg_y:g' (-y)=g y:=by simp [g']
  rw [hg_y,hg_x,hd1,hd2,hd3] at h;have habs:|y-x| = -y - -x:=by rw [abs_of_neg (sub_neg.mpr hgt)];ring
  rw [habs];convert h using 2;ring
theorem zZcr {g:E->E} {a L M₀ M₄:E}
  (hL:0 < L)
  (hcd:∀ t∈Icc a (a+L),ContDiffAt E 4 g t)
  (hM0:∀ t∈Icc a (a+L),|g t| ≤ M₀)
  (hM4:∀ t∈Icc a (a+L),|iteratedDeriv 4 g t| ≤ M₄)
  (hM0_nn:0<=M₀) (hM4_nn:0<=M₄)
  {x:E} (hx:x∈Icc a (a+L)) :
  |deriv g x| ≤ 100*(M₀/L+L^3*M₄) ∧
  |iteratedDeriv 2 g x| ≤ 1000*(M₀/L^2+L^2*M₄) ∧
  |iteratedDeriv 3 g x| ≤ 10000*(M₀/L^3+L*M₄):=by
 have hstep:∃ h:E,|h| = L/6 ∧ x+h∈Icc a (a+L)/\x+2*h∈Icc a (a+L)/\x+3*h∈Icc a (a+L):=by
  by_cases hmid:x<=a+L/2
  ·
    refine ⟨L/6,abs_of_pos (by positivity),?_,?_,?_⟩ <;> exact ⟨by linarith [hx.1],by linarith⟩
  ·
    refine ⟨-(L/6),by rw [abs_neg,abs_of_pos (by positivity)],?_,?_,?_⟩ <;> exact ⟨by linarith,by linarith [hx.2]⟩
 obtain ⟨h,habs_h,hx1,hx2,hx3⟩:=hstep;have hh_ne:h≠0:=by intro he;rw [he,abs_zero] at habs_h;linarith
 let d1:=h*deriv g x;let d2:=h^2*iteratedDeriv 2 g x;let d3:=h^3*iteratedDeriv 3 g x;let Δ1:=g (x+h)-g x;let Δ2:=g (x+2*h)-g x;let Δ3:=g (x+3*h)-g x;let R1:=Δ1-(d1+d2/2+d3/6);let R2:=Δ2-(2*d1+2*d2+4/3*d3);let R3:=Δ3-(3*d1+9/2*d2+9/2*d3)
 have hR1:|R1| ≤ M₄ * |h| ^ 4/24:=by
  have:=zZH hcd hM4 hM4_nn hx hx1
  have hsub:x+h-x=h:=by ring
  rw [hsub] at this;convert this using 2;dsimp [R1,Δ1,d1,d2,d3];ring
 have hR2:|R2| ≤ 16*(M₄ * |h| ^ 4)/24:=by
  have:=zZH hcd hM4 hM4_nn hx hx2
  have hsub:x+2*h-x=2*h:=by ring
  rw [hsub,abs_mul,abs_of_pos (by norm_num:(0:E) < 2)] at this;have hpow2:(2 * |h|)^4=16 * |h| ^ 4:=by ring
  rw [hpow2] at this
  calc
   |R2| ≤ M₄*(16 * |h| ^ 4)/24:=by convert this using 2;dsimp [R2,Δ2,d1,d2,d3];ring
   _ = 16*(M₄ * |h| ^ 4)/24:=by ring
 have hR3:|R3| ≤ 81*(M₄ * |h| ^ 4)/24:=by
  have:=zZH hcd hM4 hM4_nn hx hx3
  have hsub:x+3*h-x=3*h:=by ring
  rw [hsub,abs_mul,abs_of_pos (by norm_num:(0:E) < 3)] at this;have hpow3:(3 * |h|)^4=81 * |h| ^ 4:=by ring
  rw [hpow3] at this
  calc
   |R3| ≤ M₄*(81 * |h| ^ 4)/24:=by convert this using 2;dsimp [R3,Δ3,d1,d2,d3];ring
   _ = 81*(M₄ * |h| ^ 4)/24:=by ring
 have hΔ1:|Δ1| ≤ 2*M₀:=by dsimp [Δ1];linarith [abs_sub (g (x+h)) (g x),hM0 (x+h) hx1,hM0 x hx]
 have hΔ2:|Δ2| ≤ 2*M₀:=by dsimp [Δ2];linarith [abs_sub (g (x+2*h)) (g x),hM0 (x+2*h) hx2,hM0 x hx]
 have hΔ3:|Δ3| ≤ 2*M₀:=by dsimp [Δ3];linarith [abs_sub (g (x+3*h)) (g x),hM0 (x+3*h) hx3,hM0 x hx]
 have hid1:d1=3*Δ1-3/2*Δ2+1/3*Δ3-(3*R1-3/2*R2+1/3*R3):=by dsimp [R1,R2,R3];ring
 have hid2:d2=-5*Δ1+4*Δ2-Δ3-(-5*R1+4*R2-R3):=by dsimp [R1,R2,R3];ring
 have hid3:d3=3*Δ1-3*Δ2+Δ3-(3*R1-3*R2+R3):=by dsimp [R1,R2,R3];ring
 have hM4h_nn:0<=M₄ * |h| ^ 4:=zMq hM4_nn (zMr (abs_nonneg h) 4)
 have hbd1:|d1| ≤ 10*M₀+3*(M₄ * |h| ^ 4):=by
  rw [hid1]
  have htri:|3*Δ1-3/2*Δ2+1/3*Δ3-(3*R1-3/2*R2+1/3*R3)| ≤ 3 * |Δ1| + 3/2 * |Δ2| + 1/3 * |Δ3| + 3 * |R1| + 3/2 * |R2| + 1/3 * |R3|:=by
   have e1:=abs_sub (3*Δ1-3/2*Δ2+1/3*Δ3) (3*R1-3/2*R2+1/3*R3);have e2:=abs_add_le (3*Δ1-3/2*Δ2) (1/3*Δ3);have e3:=abs_sub (3*Δ1) (3/2*Δ2);have e4:=abs_add_le (3*R1-3/2*R2) (1/3*R3);have e5:=abs_sub (3*R1) (3/2*R2)
   simp only [abs_mul,abs_of_pos (by norm_num:(0:E) < 3),abs_of_pos (by norm_num:(0:E) < 3/2),abs_of_pos (by norm_num:(0:E) < 1/3)] at e2 e3 e4 e5;linarith
  linarith
 have hbd2:|d2| ≤ 20*M₀+7*(M₄ * |h| ^ 4):=by
  rw [hid2]
  have htri:|-5*Δ1+4*Δ2-Δ3-(-5*R1+4*R2-R3)| ≤ 5 * |Δ1| + 4 * |Δ2| + |Δ3| + 5 * |R1| + 4 * |R2| + |R3|:=by
   have e1:=abs_sub (-5*Δ1+4*Δ2-Δ3) (-5*R1+4*R2-R3);have e2:=abs_sub (-5*Δ1+4*Δ2) Δ3;have e3:=abs_add_le (-5*Δ1) (4*Δ2);have e4:=abs_sub (-5*R1+4*R2) R3;have e5:=abs_add_le (-5*R1) (4*R2)
   simp only [abs_mul,abs_neg,abs_of_pos (by norm_num:(0:E) < 5),abs_of_pos (by norm_num:(0:E) < 4)] at e3 e5;linarith
  linarith
 have hbd3:|d3| ≤ 14*M₀+6*(M₄ * |h| ^ 4):=by
  rw [hid3]
  have htri:|3*Δ1-3*Δ2+Δ3-(3*R1-3*R2+R3)| ≤ 3 * |Δ1| + 3 * |Δ2| + |Δ3| + 3 * |R1| + 3 * |R2| + |R3|:=by
   have e1:=abs_sub (3*Δ1-3*Δ2+Δ3) (3*R1-3*R2+R3);have e2:=abs_add_le (3*Δ1-3*Δ2) Δ3;have e3:=abs_sub (3*Δ1) (3*Δ2);have e4:=abs_add_le (3*R1-3*R2) R3;have e5:=abs_sub (3*R1) (3*R2);simp only [abs_mul,abs_of_pos (by norm_num:(0:E) < 3)] at e3 e5;linarith
  linarith
 have hpos_h:0 < |h|:=abs_pos.mpr hh_ne;refine ⟨?_,?_,?_⟩
 ·
  have h1:|h| * |deriv g x| ≤ 10*M₀+3*(M₄ * |h| ^ 4):=by simpa [d1,abs_mul] using hbd1
  rw [← le_div_iff₀' hpos_h] at h1
  calc
   |deriv g x| ≤ (10*M₀+3*(M₄ * |h| ^ 4)) / |h|:=h1
   _ = 10*(M₀ / |h|)+3*M₄ * |h| ^ 3:=by field_simp
   _ = 60*(M₀/L)+3/216*(L^3*M₄):=by rw [habs_h];ring
   _ <= 100*(M₀/L+L^3*M₄):=by
    have:0<=M₀/L:=zMp hM0_nn hL.le
    have:0<=L^3*M₄:=by positivity
    linarith
 ·
  have h2:|h| ^ 2 * |iteratedDeriv 2 g x| ≤ 20*M₀+7*(M₄ * |h| ^ 4):=by simpa [d2,abs_mul,abs_pow] using hbd2
  rw [← le_div_iff₀' (pow_pos hpos_h 2)] at h2
  calc
   |iteratedDeriv 2 g x| ≤ (20*M₀+7*(M₄ * |h| ^ 4)) / |h| ^ 2:=h2
   _ = 20*(M₀ / |h| ^ 2)+7*M₄ * |h| ^ 2:=by field_simp
   _ = 720*(M₀/L^2)+7/36*(L^2*M₄):=by rw [habs_h];ring
   _ <= 1000*(M₀/L^2+L^2*M₄):=by
    have:0<=M₀/L^2:=zMp hM0_nn (sq_nonneg L)
    have:0<=L^2*M₄:=by positivity
    linarith
 ·
  have h3:|h| ^ 3 * |iteratedDeriv 3 g x| ≤ 14*M₀+6*(M₄ * |h| ^ 4):=by simpa [d3,abs_mul,abs_pow] using hbd3
  rw [← le_div_iff₀' (pow_pos hpos_h 3)] at h3
  calc
   |iteratedDeriv 3 g x| ≤ (14*M₀+6*(M₄ * |h| ^ 4)) / |h| ^ 3:=h3
   _ = 14*(M₀ / |h| ^ 3)+6*M₄ * |h|:=by field_simp
   _ = 3024*(M₀/L^3)+L*M₄:=by rw [habs_h];ring
   _ <= 10000*(M₀/L^3+L*M₄):=by
    have:0<=M₀/L^3:=zMp hM0_nn (zMr hL.le 3)
    have:0<=L*M₄:=by positivity
    linarith
lemma zZO (c:E) (n:ℕ) {u:E} (hu:u≠0) :
  HasDerivAt (fun t:E=>c/t^n) (-(n:E)*c/u^(n+1)) u:=by
 have h1:HasDerivAt (fun t:E=>t^n) ((n:E)*u^(n-1)) u:=hasDerivAt_pow n u
 have h2:HasDerivAt (fun t:E=>c/t^n)
   ((0*u^n-c*((n:E)*u^(n-1)))/(u^n)^2) u :=
  (hasDerivAt_const u c).div h1 (pow_ne_zero n hu)
 convert h2 using 1
 cases n with
 | zero=>simp
 | succ k =>
  simp only [zQao];have hpow:u^(k+1)≠0:=pow_ne_zero _ hu;have hpow2:(u^(k+1))^2≠0:=pow_ne_zero _ hpow;field_simp [hu,hpow,hpow2];ring
lemma zZbf (c:E) (n:ℕ) (m:ℕ) {u:E} (hu:u≠0) :
  ContDiffAt E m (fun t:E=>c/t^n) u :=
 contDiffAt_const.div (contDiffAt_id.pow n) (pow_ne_zero n hu)
lemma zZbN (c:E) {u:E} (hu:0 < u) :
  deriv (fun t:E=>c/t^2) u=-2*c/u^3:=by
 simpa using (zZO c 2 hu.ne').deriv
lemma zZbM (c:E) {u:E} (hu:0 < u) :
  iteratedDeriv 2 (fun t:E=>c/t^2) u=6*c/u^4:=by
 rw [iteratedDeriv_succ,iteratedDeriv_one]
 have heq:(fun t=>deriv (fun s:E=>c/s^2) t) =ᶠ[𝓝 u] (fun t=>(-2*c)/t^3):=by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact zZbN c ht
 rw [zQbi.deriv_eq heq];have hd:=(zZO (-2*c) 3 hu.ne').deriv;convert hd using 1;ring
lemma zZaM (c:E) {u:E} (hu:0 < u) :
  iteratedDeriv 3 (fun t:E=>c/t^2) u=-24*c/u^5:=by
 rw [iteratedDeriv_succ]
 have heq:(fun t=>iteratedDeriv 2 (fun s:E=>c/s^2) t) =ᶠ[𝓝 u]
   (fun t=>(6*c)/t^4):=by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact zZbM c ht
 rw [zQbi.deriv_eq heq];have hd:=(zZO (6*c) 4 hu.ne').deriv;convert hd using 1;ring
lemma zZaL (c:E) {u:E} (hu:0 < u) :
  iteratedDeriv 4 (fun t:E=>c/t^2) u=120*c/u^6:=by
 rw [iteratedDeriv_succ]
 have heq:(fun t=>iteratedDeriv 3 (fun s:E=>c/s^2) t) =ᶠ[𝓝 u]
   (fun t=>(-24*c)/t^5):=by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact zZaM c ht
 rw [zQbi.deriv_eq heq];have hd:=(zZO (-24*c) 5 hu.ne').deriv;convert hd using 1;ring
section
open Classical
noncomputable def zZB (f:E->E) (M:ℕ) (δ:E):Finset ℤ := (zQd (M:ℤ) (2*(M:ℤ))).filter
  (fun n=>|f (n:E)-(round (f (n:E)):E)| < δ)
lemma zZbh {x:E} {m:ℤ} (h:|x-(m:E)| < 1/2) :
  round x=m:=by
 have h1:=abs_sub_round x
 have hdiff:|(round x:E)-(m:E)| < 1:=by
  calc
   |(round x:E)-(m:E)| = |(round x:E)-x+(x-(m:E))|:=by ring_nf
   _ <= |(round x:E)-x| + |x-(m:E)|:=abs_add_le _ _
   _ = |x-(round x:E)| + |x-(m:E)|:=by rw [abs_sub_comm]
   _ < 1/2+1/2:=by linarith
   _ = 1:=by norm_num
 have hint:|(round x-m:ℤ)| < 1:=by exact_mod_cast hdiff
 have:=abs_lt.mp hint
 omega
def zZat (P:Polynomial E):Prop :=∃ q:ℕ,0 < q/\∃ Q:Polynomial ℤ,Polynomial.C (q:E)*P=Q.map (zQaM E)
noncomputable def zZG (P:Polynomial E):ℕ:=by
 classical
 exact if h:zZat P then Nat.find h else 0
lemma zZck {P:Polynomial E} (h:zZat P):0 < zZG P:=by
 classical
 rw [zZG,dif_pos h];exact (Nat.find_spec h).1
lemma zZcw {P:Polynomial E} (h:zZat P) :
  ∃ Q:Polynomial ℤ,Polynomial.C (zZG P:E)*P=Q.map (zQaM E):=by
 classical
 rw [zZG,dif_pos h];exact (Nat.find_spec h).2
lemma zZcz {P:Polynomial E} {q:ℕ} (hq:0 < q)
  (hQ:∃ Q:Polynomial ℤ,Polynomial.C (q:E)*P=Q.map (zQaM E)) :
  zZG P<=q:=by
 classical
 have h:zZat P:=⟨q,hq,hQ⟩;rw [zZG,dif_pos h];exact Nat.find_min' h ⟨hq,hQ⟩
lemma zZay {P:Polynomial E} (h:zZat P)
  (n m:ℤ) (hne:P.eval (n:E)≠(m:E)) :
  1/(zZG P:E) ≤ |P.eval (n:E)-(m:E)|:=by
 obtain ⟨Q,hQ⟩:=zZcw h;have hq_pos:(0:E) < (zZG P:E):=by exact_mod_cast zZck h
 have heval:(zZG P:E)*P.eval (n:E)=((Q.eval n:ℤ):E):=by
  have h1:=congrArg (Polynomial.eval (zQaM E n)) hQ;rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map_apply] at h1;simpa using h1
 have hdiff_int:(zZG P:E)*(P.eval (n:E)-(m:E)) = ((Q.eval n-(zZG P:ℤ)*m:ℤ):E):=by push_cast;linarith
 have hint_ne:Q.eval n-(zZG P:ℤ)*m≠0:=by
  intro h0;apply hne;have hmul:(zZG P:E)*(P.eval (n:E)-(m:E))=0:=by rw [hdiff_int,h0,zQbk]
  have hsub:=(mul_eq_zero.mp hmul).resolve_left hq_pos.ne';linarith
 have habs_ge1:(1:E) ≤ |(zZG P:E)*(P.eval (n:E)-(m:E))|:=by
  rw [hdiff_int]
  have:(1:ℤ) ≤ |Q.eval n-(zZG P:ℤ)*m|:=zQap hint_ne
  exact_mod_cast this
 rw [abs_mul,abs_of_pos hq_pos] at habs_ge1;rw [div_le_iff₀ hq_pos];linarith
lemma zZC {P:Polynomial E} (hdeg:P.natDegree<=3)
  (xs ms:Fin 4->ℤ) (hmono:StrictMono xs)
  (heval:∀ i,P.eval (xs i:E)=(ms i:E)) :
  zZat P/\(zZG P:E)<=((xs 3-xs 0:ℤ):E)^6:=by
 have hinj:zQI (fun i=>(xs i:E)):=by
  intro i j h;exact hmono.injective (zQbE h)
 have hP:P=zZu (fun i=>(xs i:E)) (fun i=>(ms i:E)) :=zZW _ _ hinj P hdeg heval;obtain ⟨Q,hQ⟩:=zZaq xs ms hmono;have hv_pos:0 < zZi xs:=zZbv xs hmono
 let q:ℕ:=(zZi xs).toNat;have hq_eq:(q:ℤ)=zZi xs:=zQaR hv_pos.le;have hq_pos:0 < q:=by omega
 have hqR:(q:E)=(zZi xs:E):=by exact_mod_cast hq_eq
 have hQ':Polynomial.C (q:E)*P=Q.map (zQaM E):=by rw [hqR,hP];exact hQ
 have hhas:zZat P:=⟨q,hq_pos,Q,hQ'⟩;have hle:zZG P<=q:=zZcz hq_pos ⟨Q,hQ'⟩;have hv_le:zZi xs<=(xs 3-xs 0)^6:=by simpa using zZaT xs hmono
 refine ⟨hhas,?_⟩;have h1:(zZG P:E)<=(q:E):=by exact_mod_cast hle
 have h2:(q:E)<=((xs 3-xs 0:ℤ):E)^6:=by rw [hqR];exact_mod_cast hv_le
 exact h1.trans h2
lemma zZcs {f:E->E} {M:ℕ} {δ lam c:E}
  (hδ:0 < δ) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| ≤ c*lam)
  (xs:Fin 5->ℤ) (hmono:StrictMono xs)
  (hmem:∀ i,xs i∈zZB f M δ)
  (hnotcubic:zZm (fun i=>(xs i:E)) (fun i=>(round (f (xs i:E)):E))≠0) :
  min ((c*lam)^(-(1/10:E))) (δ^(-(1/6:E))/2)<=((xs 4-xs 0:ℤ):E):=by
 let ms:Fin 5->ℤ:=fun i=>round (f (xs i:E));let D:ℤ:=zZi xs;have hD_pos:0 < D:=zZbv xs hmono;have hDR_pos:(0:E) < (D:E):=by exact_mod_cast hD_pos
 obtain ⟨A,hA⟩:=zZau xs ms hmono
 have hA_ne:A≠0:=by
  intro h0;rw [h0,zQbk] at hA;exact hnotcubic ((mul_eq_zero.mp hA.symm).resolve_left hDR_pos.ne')
 have hA_ge1:(1:E) ≤ |(A:E)|:=by
  have:(1:ℤ) ≤ |A|:=zQap hA_ne
  exact_mod_cast this
 have hmonoR:StrictMono (fun i=>(xs i:E)):=fun i j h=>Int.cast_lt.mpr (hmono h)
 have hsub_M:Icc (xs 0:E) (xs 4:E)⊆Icc (M:E) (2*(M:E)):=by
  intro t ht;have h0:=zQf.mp (zMj.mp (hmem 0)).1;have h4:=zQf.mp (zMj.mp (hmem 4)).1;exact ⟨le_trans (by exact_mod_cast h0.1) ht.1,le_trans ht.2 (by exact_mod_cast h4.2)⟩
 have hcd_xs:ContDiffOn E 4 f (Icc (xs 0:E) (xs 4:E)) := fun t ht=>(hcd t (hsub_M ht)).contDiffWithinAt;obtain ⟨ξ,hξ_ioo,hξ_eq⟩ :=zZt (by decide:1<=4) (fun i=>(xs i:E)) f hmonoR hcd_xs
 have hξ_M:ξ∈Icc (M:E) (2*(M:E)):=hsub_M (Ioo_subset_Icc_self hξ_ioo);let err:Fin 5->E:=fun i=>f (xs i:E)-(ms i:E);have herr_lt:∀ i,|err i| < δ:=fun i=>(zMj.mp (hmem i)).2
 have hdd_split:zZm (fun i=>(xs i:E)) (fun i=>(ms i:E)) = zZm (fun i=>(xs i:E)) (f ∘ (fun i=>(xs i:E))) -
   zZm (fun i=>(xs i:E)) err:=by
  unfold zZm;rw [← Finset.sum_sub_distrib];apply zMi rfl;intro j _;dsimp [err];ring
 have h24A:24*(A:E)=(D:E)*iteratedDeriv 4 f ξ -
   24*((D:E)*zZm (fun i=>(xs i:E)) err):=by
  rw [hA,hdd_split,hξ_eq];have hfac:((4:ℕ).factorial:E)=24:=by norm_num [zQaJ]
  rw [hfac];ring
 let L:E:=((xs 4-xs 0:ℤ):E)
 have hL_pos:0 < L:=by
  have:xs 0 < xs 4:=hmono (by decide:(0:Fin 5) < 4)
  dsimp [L];exact_mod_cast sub_pos.mpr this
 have hD_le:(D:E)<=L^10:=by
  have:=zZaT xs hmono
  dsimp [D,L];exact_mod_cast this
 have herr_sum:|(D:E)*zZm (fun i=>(xs i:E)) err| ≤ 5*δ*L^6:=by
  unfold zZm;rw [zQz]
  calc
   |∑ j:Fin 5,(D:E)*(err j/∏ i∈zQj.erase j,((xs j:E)-(xs i:E)))|
     ≤ ∑ j:Fin 5,|(D:E)*(err j/∏ i∈zQj.erase j,((xs j:E)-(xs i:E)))| :=
    Finset.abs_sum_le_sum_abs _ _
   _ <= ∑ _j:Fin 5,(δ*L^6):=by
    apply zMl;intro j _;obtain ⟨s,hs_or,hs_eq⟩:=zZJ xs j
    have hne:(∏ i∈zQj.erase j,((xs j:E)-(xs i:E)))≠0:=by
     apply zQaV.mpr;intro i hi
     have:xs j≠xs i:=fun h=>(zQaE hi) (hmono.injective h).symm
     exact sub_ne_zero.mpr (by exact_mod_cast this)
    have hcast:(D:E)=(s:E)*(∏ i∈zQj.erase j,((xs j:E)-(xs i:E))) * (zZj xs j:E):=by dsimp [D];rw [hs_eq];push_cast;rfl
    have hterm_eq:(D:E)*(err j/∏ i∈zQj.erase j,((xs j:E)-(xs i:E))) = (s:E)*err j*(zZj xs j:E):=by rw [hcast];field_simp [hne]
    rw [hterm_eq,abs_mul,abs_mul];have hs1:|(s:E)| = 1:=by rcases hs_or with rfl | rfl <;> norm_num
    have he_pos:(0:E)<=(zZj xs j:E):=by exact_mod_cast (zZbV xs hmono j).le
    have he_le:(zZj xs j:E)<=L^6:=by
     have:=zZbE xs hmono j
     dsimp [L];exact_mod_cast this
    rw [hs1,one_mul,zMh he_pos];exact mul_le_mul (herr_lt j).le he_le he_pos hδ.le
   _ = 5*δ*L^6:=by simp;ring
 have h24_le:(24:E)<=c*lam*L^10+120*δ*L^6:=by
  have h1:(24:E) ≤ |24*(A:E)|:=by rw [abs_mul,abs_of_pos (by norm_num:(0:E) < 24)];linarith
  have h2:|24*(A:E)| ≤ |(D:E)*iteratedDeriv 4 f ξ| + 24 * |(D:E)*zZm (fun i=>(xs i:E)) err|:=by
   rw [h24A]
   have:=abs_sub ((D:E)*iteratedDeriv 4 f ξ)
    (24*((D:E)*zZm (fun i=>(xs i:E)) err))
   rw [abs_mul (24:E),abs_of_pos (by norm_num:(0:E) < 24)] at this;exact this
  have h3:|(D:E)*iteratedDeriv 4 f ξ| ≤ c*lam*L^10:=by
   rw [abs_mul,abs_of_pos hDR_pos]
   calc
    (D:E) * |iteratedDeriv 4 f ξ| ≤ L^10*(c*lam) :=mul_le_mul hD_le (hder ξ hξ_M) (abs_nonneg _) (zMr hL_pos.le 10)
    _ = c*lam*L^10:=by ring
  linarith
 have hcl_pos:0 < c*lam:=by positivity
 by_cases hcase:(12:E)<=c*lam*L^10
 ·
  apply le_trans (min_le_left _ _);have hpow:(c*lam)⁻¹<=L^10:=by rw [inv_le_iff_one_le_mul₀' hcl_pos];linarith
  have hrp:=rpow_le_rpow (by positivity) hpow (by norm_num:(0:E)<=1/10);rw [zQbj hcl_pos.le,← rpow_neg hcl_pos.le] at hrp;rw [← zMf L 10,← rpow_mul hL_pos.le] at hrp;norm_num at hrp;exact hrp
 ·
  push Not at hcase
  apply le_trans (min_le_right _ _);have h12:(12:E)<=120*δ*L^6:=by linarith
  have hpow:(64*δ)⁻¹<=L^6:=by rw [inv_le_iff_one_le_mul₀' (by positivity)];linarith
  have hrp:=rpow_le_rpow (by positivity) hpow (by norm_num:(0:E)<=1/6)
  have h64:((64*δ)⁻¹)^(1/6:E)=δ^(-(1/6:E))/2:=by
   rw [zQbj (by positivity),mul_rpow (by norm_num) hδ.le,mul_inv,← rpow_neg hδ.le]
   have h26:(64:E)^(1/6:E)=2:=by
    have h64_eq:(64:E)=(2:E)^(6:E):=by norm_num
    rw [h64_eq,← rpow_mul (by norm_num:(0:E)<=2)];norm_num
   rw [h26];ring
  rw [h64,← zMf L 6,← rpow_mul hL_pos.le] at hrp;norm_num at hrp;exact hrp
lemma zZbq {f:E->E} {M:ℕ} {δ lam:E}
  (hlam:0 < lam)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam ≤ |iteratedDeriv 4 f t|)
  {P:Polynomial E} (hdeg:P.natDegree<=3)
  {r:ℕ} (b:Fin r->ℤ) (hb_mono:StrictMono b)
  (hb_mem:∀ i,b i∈zZB f M δ)
  (hb_P:∀ i,P.eval (b i:E)=(round (f (b i:E)):E)) :
  ((zQj:Finset (Fin (r-1))).filter (fun (i:Fin (r-1)) =>
   ∃ x∈Ioo (b ⟨i.1,by omega⟩:E) (b ⟨i.1+1,by omega⟩:E),δ < |f x-P.eval x|)).card<=3:=by
 classical
 let B:=(zQj:Finset (Fin (r-1))).filter (fun (i:Fin (r-1)) =>
  ∃ x∈Ioo (b ⟨i.1,by omega⟩:E) (b ⟨i.1+1,by omega⟩:E),δ < |f x-P.eval x|)
 change B.card<=3
 by_contra hgt
 have hge4:4<=B.card:=by omega
 let emb:=B.orderEmbOfFin rfl;let idx:Fin 4->Fin (r-1):=fun m=>emb ⟨m.1,lt_of_lt_of_le m.2 hge4⟩;have hidx_mono:StrictMono idx:=fun i j hij=>emb.strictMono (by exact hij);have hidx_mem:∀ m:Fin 4,idx m∈B:=fun m=>zQb B rfl _
 let g:E->E:=fun x=>f x-P.eval x
 have hcd_g:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 g t:=fun t ht =>
  (hcd t ht).sub (zZR P 4).contDiffAt
 have hex_stat:∀ m:Fin 4,∃ y∈Ioo (b ⟨(idx m).1,by omega⟩:E) (b ⟨(idx m).1+1,by omega⟩:E),deriv g y=0:=by
  intro m;let i0:Fin r:=⟨(idx m).1,by omega⟩;let i1:Fin r:=⟨(idx m).1+1,by omega⟩;have hlt:(b i0:E) < (b i1:E):=by exact_mod_cast hb_mono (Fin.mk_lt_mk.mpr (zQbM (idx m).1))
  have hsub:Icc (b i0:E) (b i1:E)⊆Icc (M:E) (2*(M:E)):=by
   intro t ht;have h0:=zQf.mp (zMj.mp (hb_mem i0)).1;have h1:=zQf.mp (zMj.mp (hb_mem i1)).1;exact ⟨le_trans (by exact_mod_cast h0.1) ht.1,le_trans ht.2 (by exact_mod_cast h1.2)⟩
  have hcont:ContinuousOn g (Icc (b i0:E) (b i1:E)) := fun t ht=>(hcd_g t (hsub ht)).continuousAt.continuousWithinAt;have hg0:|g (b i0:E)| < δ:=by dsimp [g];rw [hb_P i0];exact (zMj.mp (hb_mem i0)).2
  have hg1:|g (b i1:E)| < δ:=by dsimp [g];rw [hb_P i1];exact (zMj.mp (hb_mem i1)).2
  obtain ⟨x0,hx0_ioo,hx0_gt⟩:=(zMj.mp (hidx_mem m)).2;rcases lt_or_ge (g x0) 0 with hneg | hnn
  ·
   obtain ⟨y,hy_icc,hy_min⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt.le) hcont
   have hy_lt:g y < -δ:=by
    have hle:g y<=g x0:=hy_min (Ioo_subset_Icc_self hx0_ioo);have hgx:-g x0 > δ:=by rwa [abs_of_neg hneg] at hx0_gt
    linarith
   have hy_ne0:y≠(b i0:E):=by intro he;rw [he] at hy_lt;linarith [(abs_lt.mp hg0).1]
   have hy_ne1:y≠(b i1:E):=by intro he;rw [he] at hy_lt;linarith [(abs_lt.mp hg1).1]
   have hy_ioo:y∈Ioo (b i0:E) (b i1:E) :=⟨lt_of_le_of_ne hy_icc.1 hy_ne0.symm,lt_of_le_of_ne hy_icc.2 hy_ne1⟩;have hloc:IsLocalMin g y:=hy_min.isLocalMin (Icc_mem_nhds hy_ioo.1 hy_ioo.2);exact ⟨y,hy_ioo,hloc.deriv_eq_zero⟩
  ·
   obtain ⟨y,hy_icc,hy_max⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le) hcont
   have hy_gt:δ < g y:=by
    have hle:g x0<=g y:=hy_max (Ioo_subset_Icc_self hx0_ioo);have hgx:g x0 > δ:=by rwa [zMh hnn] at hx0_gt
    linarith
   have hy_ne0:y≠(b i0:E):=by intro he;rw [he] at hy_gt;linarith [(abs_lt.mp hg0).2]
   have hy_ne1:y≠(b i1:E):=by intro he;rw [he] at hy_gt;linarith [(abs_lt.mp hg1).2]
   have hy_ioo:y∈Ioo (b i0:E) (b i1:E) :=⟨lt_of_le_of_ne hy_icc.1 hy_ne0.symm,lt_of_le_of_ne hy_icc.2 hy_ne1⟩;have hloc:IsLocalMax g y:=hy_max.isLocalMax (Icc_mem_nhds hy_ioo.1 hy_ioo.2);exact ⟨y,hy_ioo,hloc.deriv_eq_zero⟩
 choose ys hys_ioo hys_eq using hex_stat
 have hys_mono:StrictMono ys:=by
  intro m1 m2 hlt;have hidx_lt:(idx m1).1 < (idx m2).1:=hidx_mono hlt;have h1:ys m1 < (b ⟨(idx m1).1+1,by omega⟩:E):=(hys_ioo m1).2;have h2:(b ⟨(idx m2).1,by omega⟩:E) < ys m2:=(hys_ioo m2).1
  have hle:(b ⟨(idx m1).1+1,by omega⟩:E)<=(b ⟨(idx m2).1,by omega⟩:E):=by
   have hf:(⟨(idx m1).1+1,by omega⟩:Fin r)<=⟨(idx m2).1,by omega⟩:=by show (idx m1).1+1<=(idx m2).1;omega
   exact_mod_cast hb_mono.monotone hf
  linarith
 have hsub_y:Icc (ys 0) (ys 3)⊆Icc (M:E) (2*(M:E)):=by
  intro t ht;have hlo1:(M:E)<=(b ⟨(idx 0).1,by omega⟩:E):=by exact_mod_cast (zQf.mp (zMj.mp (hb_mem _)).1).1
  have hhi1:(b ⟨(idx 3).1+1,by omega⟩:E)<=2*(M:E):=by exact_mod_cast (zQf.mp (zMj.mp (hb_mem _)).1).2
  exact ⟨le_trans (hlo1.trans (hys_ioo 0).1.le) ht.1,le_trans ht.2 ((hys_ioo 3).2.le.trans hhi1)⟩
 have hcd_dg:ContDiffOn E 3 (deriv g) (Icc (ys 0) (ys 3)):=by
  intro t ht;have h4:ContDiffAt E 4 g t:=hcd_g t (hsub_y ht);exact (zZp h4).contDiffWithinAt
 obtain ⟨ξ,hξ_mem,_,hξ_eq⟩ :=zZD 3 ys (deriv g) hys_mono hcd_dg hys_eq;have hξ_M:ξ∈Icc (M:E) (2*(M:E)):=hsub_y hξ_mem;have h4_eq:iteratedDeriv 4 g ξ=0:=by rw [iteratedDeriv_succ'];exact hξ_eq
 have hsub_4:=zZF (hcd ξ hξ_M) (zZR P 4).contDiffAt
 have hP4:iteratedDeriv 4 (fun t=>P.eval t) ξ=0:=by
  rw [zZx P 4 (by omega) ξ];have hc4:P.coeff 4=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega);rw [hc4,mul_zero]
 have hf4_zero:iteratedDeriv 4 f ξ=0:=by
  change iteratedDeriv 4 (fun t=>f t-P.eval t) ξ=0 at h4_eq;rw [hsub_4,hP4,sub_zero] at h4_eq;exact h4_eq
 have hlo:=hder_lo ξ hξ_M;rw [hf4_zero,abs_zero] at hlo;linarith
structure zZl (f:E->E) (M:ℕ) (δ:E) where
 pts:Finset ℤ
 poly:Polynomial E
 hsub:pts⊆zZB f M δ
 hdeg:poly.natDegree<=3
 hcard:5<=pts.card
 heval:∀ n∈pts,poly.eval (n:E)=(round (f (n:E)):E)
 hclose:∀ x∈Icc ((pts.min' (zQar.mp (by omega)):ℤ):E)
   ((pts.max' (zQar.mp (by omega)):ℤ):E),
  |f x-poly.eval x| ≤ δ
lemma zZl.nonempty {f M δ} (A:zZl f M δ):A.pts.Nonempty :=zQar.mp (by have:=A.hcard;omega)
noncomputable def zZl.lo {f M δ} (A:zZl f M δ):ℤ :=A.pts.min' A.nonempty
noncomputable def zZl.hi {f M δ} (A:zZl f M δ):ℤ :=A.pts.max' A.nonempty
noncomputable def zZl.len {f M δ} (A:zZl f M δ):E :=((A.hi-A.lo:ℤ):E)
lemma zZl.len_ge_four {f M δ} (A:zZl f M δ):(4:E)<=A.len:=by
 have hsub:A.pts⊆zQd A.lo A.hi:=fun n hn =>
  zQf.mpr ⟨zQR _ _ hn,zQaf _ _ hn⟩
 have hc:=zQi hsub;rw [zQbD] at hc;have h5:=A.hcard;dsimp [zZl.len]
 have:(4:ℤ)<=A.hi-A.lo:=by omega
 exact_mod_cast this
lemma zZl.hasIntDenom {f M δ} (A:zZl f M δ):zZat A.poly:=by
 let emb:=A.pts.orderEmbOfFin rfl;let xs:Fin 4->ℤ:=fun i=>emb ⟨i.1,lt_of_lt_of_le i.2 (by have:=A.hcard;omega)⟩;have hmono:StrictMono xs:=fun i j h=>emb.strictMono h;let ms:Fin 4->ℤ:=fun i=>round (f (xs i:E))
 have hev:∀ i,A.poly.eval (xs i:E)=(ms i:E):=fun i =>
  A.heval (xs i) (zQb A.pts rfl _)
 exact (zZC A.hdeg xs ms hmono hev).1
noncomputable def zZl.denom {f M δ} (A:zZl f M δ):ℕ :=zZG A.poly
lemma zZl.denom_pos {f M δ} (A:zZl f M δ):0 < A.denom :=zZck A.hasIntDenom
lemma zZl.len_le {f:E->E} {M:ℕ} {δ lam:E}
  (hδ:0 < δ) (hlam:0 < lam)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam ≤ |iteratedDeriv 4 f t|)
  (A:zZl f M δ) :
  A.len<=8*(δ/lam)^(1/4:E):=by
 have hL_pos:0 < A.len:=lt_of_lt_of_le (by norm_num) A.len_ge_four;let α:Fin 5->E:=fun j=>(A.lo:E)+(j:E)*(A.len/4)
 have hα_mono:StrictMono α:=by
  intro i j hij;dsimp [α];have hijR:(i:E) < (j:E):=by exact_mod_cast hij
  nlinarith
 have hα_0:α 0=(A.lo:E):=by simp [α]
 have hα_4:α 4=(A.hi:E):=by dsimp [α,zZl.len];push_cast;ring
 have hα_mem:∀ j:Fin 5,α j∈Icc (A.lo:E) (A.hi:E):=by
  intro j;rw [← hα_0,← hα_4];exact ⟨hα_mono.monotone (Fin.zero_le j),hα_mono.monotone (Fin.le_last j)⟩
 have hsub_M:Icc (α 0) (α 4)⊆Icc (M:E) (2*(M:E)):=by
  rw [hα_0,hα_4];intro t ht;have hlo_m:=zQf.mp (zMj.mp (A.hsub (zQaC A.pts A.nonempty))).1;have hhi_m:=zQf.mp (zMj.mp (A.hsub (zQaj A.pts A.nonempty))).1
  exact ⟨le_trans (by exact_mod_cast hlo_m.1) ht.1,le_trans ht.2 (by exact_mod_cast hhi_m.2)⟩
 let g:E->E:=fun t=>f t-A.poly.eval t
 have hcd_g:ContDiffOn E 4 g (Icc (α 0) (α 4)):=fun t ht =>
  ((hcd t (hsub_M ht)).sub (zZR A.poly 4).contDiffAt).contDiffWithinAt
 obtain ⟨ξ,hξ_ioo,hξ_eq⟩ :=zZt (by decide:1<=4) α g hα_mono hcd_g;have hξ_M:ξ∈Icc (M:E) (2*(M:E)):=hsub_M (Ioo_subset_Icc_self hξ_ioo)
 have hder4_g:iteratedDeriv 4 g ξ=iteratedDeriv 4 f ξ:=by
  have hsub:=zZF (hcd ξ hξ_M) (zZR A.poly 4).contDiffAt
  have hP4:iteratedDeriv 4 (fun t=>A.poly.eval t) ξ=0:=by
   rw [zZx A.poly 4 (by have:=A.hdeg;omega) ξ];have hc4:A.poly.coeff 4=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by have:=A.hdeg;omega);rw [hc4,mul_zero]
  change iteratedDeriv 4 (fun t=>f t-A.poly.eval t) ξ=iteratedDeriv 4 f ξ;rw [hsub,hP4,sub_zero]
 have hlo_dd:lam/24 ≤ |zZm α (g ∘ α)|:=by
  rw [hξ_eq,hder4_g];have hfac:((4:ℕ).factorial:E)=24:=by norm_num [zQaJ]
  rw [hfac,abs_div,abs_of_pos (by norm_num:(0:E) < 24)];exact zMd (hder_lo ξ hξ_M) (by norm_num)
 have hup_dd:|zZm α (g ∘ α)| ≤ (8/A.len)^4*δ/24:=by
  unfold zZm
  have hprod_eq:∀ j:Fin 5,
    |∏ i∈zQj.erase j,(α j-α i)| = (A.len/4)^4*((j.1.factorial*(4-j.1).factorial:ℕ):E):=by
   intro j
   fin_cases j
   ·
    change |∏ i∈(zQj:Finset (Fin 5)).erase 0,(α 0-α i)| = _;have he:(zQj:Finset (Fin 5)).erase 0=({1,2,3,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [zQJ,zQO,zQat,zQaw,Fin.reduceEq,or_self,not_false_eq_true,α,zQaJ]
    have:|((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(0:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |24*(A.len/4)^4|:=by congr 1;norm_num;ring
    rw [this,abs_of_pos (by positivity)];push_cast;ring
   ·
    change |∏ i∈(zQj:Finset (Fin 5)).erase 1,(α 1-α i)| = _;have he:(zQj:Finset (Fin 5)).erase 1=({0,2,3,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [zQJ,zQO,zQat,zQaw,Fin.reduceEq,or_self,not_false_eq_true,α,zQaJ]
    have:|((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(1:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |-(6*(A.len/4)^4)|:=by congr 1;norm_num;ring
    rw [this,abs_neg,abs_of_pos (by positivity)];push_cast;ring
   ·
    change |∏ i∈(zQj:Finset (Fin 5)).erase 2,(α 2-α i)| = _;have he:(zQj:Finset (Fin 5)).erase 2=({0,1,3,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [zQJ,zQO,zQat,zQaw,Fin.reduceEq,or_self,not_false_eq_true,α,zQaJ]
    have:|((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(2:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |4*(A.len/4)^4|:=by congr 1;norm_num;ring
    rw [this,abs_of_pos (by positivity)];push_cast;ring
   ·
    change |∏ i∈(zQj:Finset (Fin 5)).erase 3,(α 3-α i)| = _;have he:(zQj:Finset (Fin 5)).erase 3=({0,1,2,4}:Finset (Fin 5)):=by decide
    rw [he];simp only [zQJ,zQO,zQat,zQaw,Fin.reduceEq,or_self,not_false_eq_true,α,zQaJ]
    have:|((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(3:Fin 5)*(A.len/4)-((A.lo:E)+↑(4:Fin 5)*(A.len/4)))))| =
      |-(6*(A.len/4)^4)|:=by congr 1;norm_num;ring
    rw [this,abs_neg,abs_of_pos (by positivity)];push_cast;ring
   ·
    change |∏ i∈(zQj:Finset (Fin 5)).erase 4,(α 4-α i)| = _;have he:(zQj:Finset (Fin 5)).erase 4=({0,1,2,3}:Finset (Fin 5)):=by decide
    rw [he];simp only [zQJ,zQO,zQat,zQaw,Fin.reduceEq,or_self,not_false_eq_true,α,zQaJ]
    have:|((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(0:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(1:Fin 5)*(A.len/4))) * (((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(2:Fin 5)*(A.len/4))) * ((A.lo:E)+↑(4:Fin 5)*(A.len/4)-((A.lo:E)+↑(3:Fin 5)*(A.len/4)))))| =
      |24*(A.len/4)^4|:=by congr 1;norm_num;ring
    rw [this,abs_of_pos (by positivity)];push_cast;ring
  calc
   |∑ j:Fin 5,g (α j)/∏ i∈zQj.erase j,(α j-α i)|
     ≤ ∑ j:Fin 5,|g (α j)/∏ i∈zQj.erase j,(α j-α i)| :=
    Finset.abs_sum_le_sum_abs _ _
   _ <= ∑ j:Fin 5,δ/((A.len/4)^4*((j.1.factorial*(4-j.1).factorial:ℕ):E)):=by
    apply zMl;intro j _;rw [abs_div,hprod_eq j];have hg_le:|g (α j)| ≤ δ:=A.hclose (α j) (hα_mem j);exact zMd hg_le (by positivity)
   _ = (8/A.len)^4*δ/24:=by
    simp [Fin.sum_univ_five,zQaJ];field_simp [hL_pos.ne'];ring
 have hpow4:A.len^4<=8^4*(δ/lam):=by
  have h1:lam/24<=(8/A.len)^4*δ/24:=hlo_dd.trans hup_dd
  have h2:lam<=8^4*δ/A.len^4:=by
   have:(8/A.len)^4*δ=8^4*δ/A.len^4:=by ring
   linarith
  rw [le_div_iff₀ (pow_pos hL_pos 4)] at h2;rw [← mul_div_assoc,le_div_iff₀ hlam];linarith
 have hrp:=rpow_le_rpow (zMr hL_pos.le 4) hpow4 (by norm_num:(0:E)<=1/4);rw [← zMf A.len 4,← rpow_mul hL_pos.le] at hrp;rw [mul_rpow (by positivity) (by positivity)] at hrp
 have h8:((8:E)^4)^(1/4:E)=8:=by
  rw [← zMf (8:E) 4,← rpow_mul (by norm_num:(0:E)<=8)];norm_num
 rw [h8] at hrp;norm_num at hrp;exact hrp
lemma zZl.card_le {f:E->E} {M:ℕ} {δ:E} (A:zZl f M δ) :
  (A.pts.card:E)<=8*A.len*(A.denom:E)^(-(1/6:E)):=by
 let emb:=A.pts.orderEmbOfFin rfl;let k:=A.pts.card;have hq_pos:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
 have hstep:∀ i:ℕ,(hi:i+3 < k) → (A.denom:E)^(1/6:E)<=((emb ⟨i+3,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
  intro i hi;let xs:Fin 4->ℤ:=fun j=>emb ⟨i+j.1,by omega⟩;have hmono:StrictMono xs:=fun a b hab=>emb.strictMono (by show i+a.1 < i+b.1;omega);let ms:Fin 4->ℤ:=fun j=>round (f (xs j:E))
  have hev:∀ j,A.poly.eval (xs j:E)=(ms j:E):=fun j =>
   A.heval (xs j) (zQb A.pts rfl _)
  have hle:=(zZC A.hdeg xs ms hmono hev).2
  have hpos_d:(0:E)<=((xs 3-xs 0:ℤ):E):=by
   have:xs 0 < xs 3:=hmono (by decide:(0:Fin 4) < 3)
   exact_mod_cast (sub_pos.mpr this).le
  have hrp:=rpow_le_rpow hq_pos.le hle (by norm_num:(0:E)<=1/6);rw [← zMf _ 6,← rpow_mul hpos_d] at hrp;norm_num at hrp;simpa [xs,zZl.denom] using hrp
 let m:ℕ:=(k-1)/3;have hm_pos:1<=m:=by have:=A.hcard;dsimp [m,k];omega
 have hsum_le:(m:E)*(A.denom:E)^(1/6:E)<=A.len:=by
  let term:ℕ->E:=fun j =>
   if hj:3*(j+1) < k then
    ((emb ⟨3*(j+1),hj⟩-emb ⟨3*j,by omega⟩:ℤ):E)
   else 0
  have htele:∀ n:ℕ,(hn:n<=m) → ∑ j∈zQa n,term j = ((emb ⟨3*n,by dsimp [m,k] at *;omega⟩-emb ⟨0,by have:=A.hcard;omega⟩:ℤ):E):=by
   intro n hn
   induction n with
   | zero=>simp
   | succ n ih =>
    rw [sum_range_succ,ih (by omega)];have hlt:3*(n+1) < k:=by dsimp [m,k] at *;omega
    simp only [term,hlt,↓reduceDIte];push_cast;ring
  have hsum_ge:(m:E)*(A.denom:E)^(1/6:E)<=∑ j∈zQa m,term j:=by
   calc
    (m:E)*(A.denom:E)^(1/6:E)=∑ _j∈zQa m,(A.denom:E)^(1/6:E):=by simp
    _ <= ∑ j∈zQa m,term j:=by
     apply zMl;intro j hj;have hj':=zQh.mp hj;have hlt:3*(j+1) < k:=by dsimp [m,k] at *;omega
     simp only [term,hlt,↓reduceDIte];have h:=hstep (3*j) (by omega);simpa [Nat.mul_add,Nat.add_assoc] using h
  have hle_len:((emb ⟨3*m,by dsimp [m,k];omega⟩ -
    emb ⟨0,by have:=A.hcard;omega⟩:ℤ):E)<=A.len:=by
   have h1:A.lo<=emb ⟨0,by have:=A.hcard;omega⟩ :=zQR _ _ (zQb A.pts rfl _);have h2:emb ⟨3*m,by dsimp [m,k];omega⟩<=A.hi :=zQaf _ _ (zQb A.pts rfl _);dsimp [zZl.len]
   have:emb ⟨3*m,by dsimp [m,k];omega⟩-emb ⟨0,by have:=A.hcard;omega⟩<=A.hi-A.lo:=by omega
   exact_mod_cast this
  exact hsum_ge.trans ((htele m le_rfl).le.trans hle_len)
 have hk_le:(k:E)<=8*(m:E):=by
  have:k<=8*m:=by dsimp [m,k];omega
  exact_mod_cast this
 have hqp:(0:E) < (A.denom:E)^(1/6:E):=rpow_pos_of_pos hq_pos _;rw [rpow_neg hq_pos.le,← div_eq_mul_inv,le_div_iff₀ hqp]
 calc
  (A.pts.card:E)*(A.denom:E)^(1/6:E)
    ≤ (8*(m:E))*(A.denom:E)^(1/6:E) :=
   zMb hk_le hqp.le
  _ = 8*((m:E)*(A.denom:E)^(1/6:E)):=by ring
  _ <= 8*A.len:=zMa hsum_le (by norm_num)
set_option maxHeartbeats 400000 in
lemma zZl.dist_gt_of_not_on_poly {f:E->E} {M:ℕ} {δ lam c:E}
  (hδ:0 < δ) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam ≤ |iteratedDeriv 4 f t|)
  (hder_hi:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| ≤ c*lam)
  (A:zZl f M δ)
  (hq_small:(10^9*c)*(A.denom:E)*δ<=1)
  {n n0:ℤ} (hn:n∈zZB f M δ) (hn0:n0∈A.pts)
  (hnot:A.poly.eval (n:E)≠(round (f (n:E)):E)) :
  A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < |(n:E)-(n0:E)|:=by
 have hL_pos:0 < A.len:=lt_of_lt_of_le (by norm_num) A.len_ge_four;have hq_pos:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
 have ha4_pos:(0:E) < 10^9*c:=by positivity
 let g:E->E:=fun t=>f t-A.poly.eval t
 have hcd_g:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 g t:=fun t ht =>
  (hcd t ht).sub (zZR A.poly 4).contDiffAt
 have hder4_g:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 g t| ≤ c*lam:=by
  intro t ht;have hsub:=zZF (hcd t ht) (zZR A.poly 4).contDiffAt
  have hP4:iteratedDeriv 4 (fun s=>A.poly.eval s) t=0:=by
   rw [zZx A.poly 4 (by have:=A.hdeg;omega) t];have hc4:A.poly.coeff 4=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by have:=A.hdeg;omega);rw [hc4,mul_zero]
  change |iteratedDeriv 4 (fun s=>f s-A.poly.eval s) t| ≤ c*lam;rw [hsub,hP4,sub_zero];exact hder_hi t ht
 have hgn_diff:1/(3*(A.denom:E)) ≤ |g (n:E)-g (n0:E)|:=by
  have h1:=zZay A.hasIntDenom n (round (f (n:E))) hnot;have h2:|f (n:E)-(round (f (n:E)):E)| < δ:=(zMj.mp hn).2;have h3:|g (n0:E)| < δ:=by dsimp [g];rw [A.heval n0 hn0];exact (zMj.mp (A.hsub hn0)).2
  have htri1:|A.poly.eval (n:E)-(round (f (n:E)):E)| ≤
    |g (n:E)| + |f (n:E)-(round (f (n:E)):E)|:=by
   have:A.poly.eval (n:E)-(round (f (n:E)):E) = -g (n:E)+(f (n:E)-(round (f (n:E)):E)):=by dsimp [g];ring
   rw [this]
   calc
    |-g (n:E)+(f (n:E)-(round (f (n:E)):E))|
        ≤ |-g (n:E)| + |f (n:E)-(round (f (n:E)):E)|:=abs_add_le _ _
    _ = |g (n:E)| + |f (n:E)-(round (f (n:E)):E)|:=by rw [abs_neg]
  have htri2:|g (n:E)| ≤ |g (n:E)-g (n0:E)| + |g (n0:E)|:=by
   have:g (n:E)=(g (n:E)-g (n0:E))+g (n0:E):=by ring
   conv_lhs=>rw [this]
   exact abs_add_le _ _
  have hq3:2*δ<=2/(3*(A.denom:E)):=by
   rw [le_div_iff₀ (by positivity)];nlinarith
  have hq_split:1/(A.denom:E)=1/(3*(A.denom:E))+2/(3*(A.denom:E)):=by ring
  change 1/(A.denom:E) ≤ |A.poly.eval (n:E)-(round (f (n:E)):E)| at h1;linarith
 have hcl_bd:c*lam<=4096*c*δ/A.len^4:=by
  have hL_le:=A.len_le hδ hlam hcd hder_lo;have hpow4:A.len^4<=(8*(δ/lam)^(1/4:E))^4 :=pow_le_pow_left₀ hL_pos.le hL_le 4
  have h84:(8*(δ/lam)^(1/4:E))^4=4096*(δ/lam):=by
   rw [mul_pow,← zMf ((δ/lam)^(1/4:E)) 4,← rpow_mul (by positivity)];norm_num
  rw [h84,← mul_div_assoc] at hpow4;rw [le_div_iff₀ (pow_pos hL_pos 4)];have h1:A.len^4*lam<=4096*δ:=(le_div_iff₀ hlam).mp hpow4;nlinarith
 have hhi_eq:(A.lo:E)+A.len=(A.hi:E):=by dsimp [zZl.len];push_cast;ring
 have hsub_A:Icc (A.lo:E) ((A.lo:E)+A.len)⊆Icc (M:E) (2*(M:E)):=by
  rw [hhi_eq];intro t ht;have hlo_m:=zQf.mp (zMj.mp (A.hsub (zQaC A.pts A.nonempty))).1;have hhi_m:=zQf.mp (zMj.mp (A.hsub (zQaj A.pts A.nonempty))).1
  exact ⟨le_trans (by exact_mod_cast hlo_m.1) ht.1,le_trans ht.2 (by exact_mod_cast hhi_m.2)⟩
 have hn0_A:(n0:E)∈Icc (A.lo:E) ((A.lo:E)+A.len):=by
  rw [hhi_eq];exact ⟨by exact_mod_cast zQR A.pts n0 hn0,by exact_mod_cast zQaf A.pts n0 hn0⟩
 have hM0_A:∀ t∈Icc (A.lo:E) ((A.lo:E)+A.len),|g t| ≤ δ:=by
  intro t ht;rw [hhi_eq] at ht;exact A.hclose t ht
 obtain ⟨hd1,hd2,hd3⟩:=zZcr hL_pos
  (fun t ht=>hcd_g t (hsub_A ht)) hM0_A (fun t ht=>hder4_g t (hsub_A ht))
  hδ.le (by positivity) hn0_A
 have hn_M:(n:E)∈Icc (M:E) (2*(M:E)):=by
  have h:=zQf.mp (zMj.mp hn).1;exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
 have hn0_M:(n0:E)∈Icc (M:E) (2*(M:E)):=hsub_A hn0_A;have htay:=zZH hcd_g hder4_g (by positivity) hn0_M hn_M;let d:E:=|(n:E)-(n0:E)|;let u:E:=d/A.len;have hu_nn:0<=u:=by positivity
 have hd_eq:d=u*A.len:=by dsimp [u];field_simp [hL_pos.ne']
 have hgn_up:|g (n:E)-g (n0:E)| ≤ 2*10^7*c*δ*(u+u^2+u^3+u^4):=by
  have htri:|g (n:E)-g (n0:E)| ≤ d * |deriv g (n0:E)| + d^2/2 * |iteratedDeriv 2 g (n0:E)| + d^3/6 * |iteratedDeriv 3 g (n0:E)| + c*lam*d^4/24:=by
   have hre:g (n:E)-g (n0:E) = (g (n:E)-(g (n0:E)+((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E))) + (((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E)):=by ring
   rw [hre]
   have e1:=abs_add_le
    (g (n:E)-(g (n0:E)+((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E)))
    (((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E) + ((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E))
   have e2:=abs_add_le
    (((n:E)-(n0:E))*deriv g (n0:E) + ((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E))
    (((n:E)-(n0:E))^3/6*iteratedDeriv 3 g (n0:E))
   have e3:=abs_add_le
    (((n:E)-(n0:E))*deriv g (n0:E))
    (((n:E)-(n0:E))^2/2*iteratedDeriv 2 g (n0:E))
   simp only [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num:(0:E) < 2),abs_of_pos (by norm_num:(0:E) < 6)] at e2 e3;dsimp [d] at htay ⊢;linarith
  have hL3cl:A.len^3*(c*lam)<=4096*c*δ/A.len:=by
   calc
    A.len^3*(c*lam)<=A.len^3*(4096*c*δ/A.len^4) :=zMa hcl_bd (zMr hL_pos.le 3)
    _ = 4096*c*δ/A.len:=by field_simp [hL_pos.ne']
  have hL2cl:A.len^2*(c*lam)<=4096*c*δ/A.len^2:=by
   calc
    A.len^2*(c*lam)<=A.len^2*(4096*c*δ/A.len^4) :=zMa hcl_bd (sq_nonneg A.len)
    _ = 4096*c*δ/A.len^2:=by field_simp [hL_pos.ne']
  have hL1cl:A.len*(c*lam)<=4096*c*δ/A.len^3:=by
   calc
    A.len*(c*lam)<=A.len*(4096*c*δ/A.len^4) :=zMa hcl_bd hL_pos.le
    _ = 4096*c*δ/A.len^3:=by field_simp [hL_pos.ne']
  have ht1:d * |deriv g (n0:E)| ≤ 500000*c*δ*u:=by
   have h1:|deriv g (n0:E)| ≤ 100*(δ/A.len+4096*c*δ/A.len):=by linarith
   have h2:d * |deriv g (n0:E)| ≤ (u*A.len)*(100*(δ/A.len+4096*c*δ/A.len)):=by rw [← hd_eq];exact zMa h1 (abs_nonneg _)
   have h3:(u*A.len)*(100*(δ/A.len+4096*c*δ/A.len)) = 100*(1+4096*c)*δ*u:=by field_simp [hL_pos.ne']
   rw [h3] at h2;have h4:100*(1+4096*c)<=500000*c:=by linarith
   have h5:100*(1+4096*c)*(δ*u)<=500000*c*(δ*u) :=zMb h4 (zMq hδ.le hu_nn);linarith
  have ht2:d^2/2 * |iteratedDeriv 2 g (n0:E)| ≤ 3*10^6*c*δ*u^2:=by
   have h1:|iteratedDeriv 2 g (n0:E)| ≤ 1000*(δ/A.len^2+4096*c*δ/A.len^2):=by linarith
   have h2:d^2/2 * |iteratedDeriv 2 g (n0:E)| ≤ ((u*A.len)^2/2)*(1000*(δ/A.len^2+4096*c*δ/A.len^2)):=by rw [← hd_eq];exact zMa h1 (by positivity)
   have h3:((u*A.len)^2/2)*(1000*(δ/A.len^2+4096*c*δ/A.len^2)) = 500*(1+4096*c)*δ*u^2:=by field_simp [hL_pos.ne'];ring
   rw [h3] at h2;have h4:500*(1+4096*c)<=3*10^6*c:=by linarith
   have h5:500*(1+4096*c)*(δ*u^2)<=3*10^6*c*(δ*u^2) :=zMb h4 (zMq hδ.le (sq_nonneg u));linarith
  have ht3:d^3/6 * |iteratedDeriv 3 g (n0:E)| ≤ 10^7*c*δ*u^3:=by
   have h1:|iteratedDeriv 3 g (n0:E)| ≤ 10000*(δ/A.len^3+4096*c*δ/A.len^3):=by linarith
   have h2:d^3/6 * |iteratedDeriv 3 g (n0:E)| ≤ ((u*A.len)^3/6)*(10000*(δ/A.len^3+4096*c*δ/A.len^3)):=by rw [← hd_eq];exact zMa h1 (by positivity)
   have h3:((u*A.len)^3/6)*(10000*(δ/A.len^3+4096*c*δ/A.len^3)) = (10000/6)*(1+4096*c)*δ*u^3:=by field_simp [hL_pos.ne']
   rw [h3] at h2;have h4:(10000/6:E)*(1+4096*c)<=10^7*c:=by linarith
   have h5:(10000/6:E)*(1+4096*c)*(δ*u^3)<=10^7*c*(δ*u^3) :=zMb h4 (zMq hδ.le (zMr hu_nn 3));linarith
  have ht4:c*lam*d^4/24<=10^4*c*δ*u^4:=by
   have h2:c*lam*d^4/24<=(4096*c*δ/A.len^4)*(u*A.len)^4/24:=by rw [← hd_eq];gcongr
   have h3:(4096*c*δ/A.len^4)*(u*A.len)^4/24=(4096/24)*c*δ*u^4:=by field_simp [hL_pos.ne']
   rw [h3] at h2;have h4:(4096/24:E)*(c*δ*u^4)<=10^4*(c*δ*u^4) :=zMb (by norm_num) (by positivity);linarith
  have hcd_nn:0<=c*δ:=by positivity
  have h1:500000*(c*δ*u)<=2*10^7*(c*δ*u) :=zMb (by norm_num) (zMq hcd_nn hu_nn);have h2:3*10^6*(c*δ*u^2)<=2*10^7*(c*δ*u^2) :=zMb (by norm_num) (zMq hcd_nn (sq_nonneg u))
  have h3:10^7*(c*δ*u^3)<=2*10^7*(c*δ*u^3) :=zMb (by norm_num) (zMq hcd_nn (zMr hu_nn 3));have h4:10^4*(c*δ*u^4)<=2*10^7*(c*δ*u^4) :=zMb (by norm_num) (zMq hcd_nn (zMr hu_nn 4));linarith
 have hu_comb:1 < (10^9*c)*(A.denom:E)*δ*max u (u^4):=by
  have hsum_le:u+u^2+u^3+u^4<=4*max u (u^4):=by
   by_cases hu1:u<=1
   ·
    have h2:u^2<=u:=by nlinarith
    have h3:u^3<=u:=by nlinarith
    have h4:u^4<=u:=by nlinarith
    linarith [zMm u (u^4)]
   ·
    push Not at hu1
    have h12:u<=u^2:=by nlinarith
    have h23:u^2<=u^3:=by nlinarith
    have h34:u^3<=u^4:=by nlinarith
    linarith [zMn u (u^4)]
  have hstep1:1/(3*(A.denom:E))<=8*10^7*c*δ*max u (u^4):=by
   have h1:=hgn_diff.trans hgn_up
   have:2*10^7*c*δ*(u+u^2+u^3+u^4) ≤ 2*10^7*c*δ*(4*max u (u^4)) :=zMa hsum_le (by positivity)
   linarith
  have hstep2:1<=24*10^7*c*(A.denom:E)*δ*max u (u^4):=by
   have hm:=(div_le_iff₀ (by positivity:(0:E) < 3*(A.denom:E))).mp hstep1;linarith
  have hmax_pos:0 < max u (u^4):=by
   by_contra hle
   push Not at hle
   have:24*10^7*c*(A.denom:E)*δ*max u (u^4)<=0 :=mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
   linarith
  have hcqδ:0 < c*(A.denom:E)*δ*max u (u^4):=by positivity
  linarith
 have hmax_gt1:1 < max u (u^4):=by
  have hnn:0<=max u (u^4):=le_trans hu_nn (zMm _ _);nlinarith
 have hu_gt1:1 < u:=by
  by_contra hle
  push Not at hle
  have h2:u^2<=1:=by nlinarith
  have h4:u^4<=1:=by nlinarith
  have:max u (u^4)<=1:=max_le hle h4
  linarith
 have hmax_eq:max u (u^4)=u^4:=by
  apply max_eq_right;have h12:u<=u^2:=by nlinarith
  have h24:u^2<=u^4:=by nlinarith
  linarith
 rw [hmax_eq] at hu_comb;have hprod_pos:0 < (10^9*c)*(A.denom:E)*δ:=by positivity
 have hinv_lt:((10^9*c)*(A.denom:E)*δ)⁻¹ < u^4:=by rw [inv_lt_iff_one_lt_mul₀' hprod_pos];exact hu_comb
 have hrp:=Real.rpow_lt_rpow (by positivity) hinv_lt (by norm_num:(0:E) < 1/4);rw [zQbj hprod_pos.le,← rpow_neg hprod_pos.le] at hrp;rw [← zMf u 4,← rpow_mul hu_nn] at hrp;norm_num at hrp;change A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < d
 rw [hd_eq];nlinarith
lemma zZaa {P Q:Polynomial E} (hP:P.natDegree<=3)
  (hQ:Q.natDegree<=3) (hne:P≠Q) (S:Finset ℤ) :
  (S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).card<=3:=by
 let R:=P-Q;have hR_ne:R≠0:=sub_ne_zero.mpr hne;have hR_deg:R.natDegree<=3:=(Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
 have hsub:((S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).image (fun n:ℤ=>(n:E))).val ⊆
   R.roots:=by
  intro x hx;rw [Finset.mem_val,zQc] at hx;rcases hx with ⟨n,hn,rfl⟩;rw [Polynomial.mem_roots hR_ne,Polynomial.IsRoot.def,Polynomial.eval_sub,(zMj.mp hn).2,sub_self]
 have hcard_img:((S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).image (fun n:ℤ=>(n:E))).card = (S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).card :=zQl _ zQbE
 have hle_roots:((S.filter (fun (n:ℤ)=>P.eval (n:E)=Q.eval (n:E))).image (fun n:ℤ=>(n:E))).card ≤ R.roots.card:=by simpa [Finset.card] using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
 have hroots_deg:R.roots.card<=R.natDegree:=Polynomial.card_roots' R;omega
lemma zZl.order_and_sep {f:E->E} {M:ℕ} {δ lam c:E}
  (hδ:0 < δ) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam ≤ |iteratedDeriv 4 f t|)
  (hder_hi:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| ≤ c*lam)
  (A B:zZl f M δ)
  (hAq:(10^9*c)*(A.denom:E)*δ<=1)
  (hBq:(10^9*c)*(B.denom:E)*δ<=1)
  (hne:A.poly≠B.poly) :
  (A.lo < B.lo/\A.hi < B.hi ∧ A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < ((B.hi-A.hi:ℤ):E)) ∨
  (B.lo < A.lo/\B.hi < A.hi ∧ B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) < ((A.hi-B.hi:ℤ):E)):=by
 have hexA:∃ nA∈A.pts,B.poly.eval (nA:E)≠(round (f (nA:E)):E):=by
  by_contra hall
  push Not at hall
  have hle:=zZaa A.hdeg B.hdeg hne A.pts
  have heq:A.pts.filter (fun (n:ℤ)=>A.poly.eval (n:E)=B.poly.eval (n:E))=A.pts:=by
   ext n;simp only [zMj,and_iff_left_iff_imp];intro hn;rw [A.heval n hn,hall n hn]
  rw [heq] at hle
  have:=A.hcard;omega
 have hexB:∃ nB∈B.pts,A.poly.eval (nB:E)≠(round (f (nB:E)):E):=by
  by_contra hall
  push Not at hall
  have hle:=zZaa B.hdeg A.hdeg hne.symm B.pts
  have heq:B.pts.filter (fun (n:ℤ)=>B.poly.eval (n:E)=A.poly.eval (n:E))=B.pts:=by
   ext n;simp only [zMj,and_iff_left_iff_imp];intro hn;rw [B.heval n hn,hall n hn]
  rw [heq] at hle
  have:=B.hcard;omega
 obtain ⟨nA,hnA_mem,hnA_not⟩:=hexA;obtain ⟨nB,hnB_mem,hnB_not⟩:=hexB
 have hprodA_pos:0 < (10^9*c)*(A.denom:E)*δ:=by
  have:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
  positivity
 have hprodB_pos:0 < (10^9*c)*(B.denom:E)*δ:=by
  have:(0:E) < (B.denom:E):=by exact_mod_cast B.denom_pos
  positivity
 have hge1_A:(1:E)<=((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)):=by
  rw [rpow_neg hprodA_pos.le]
  have hle1:((10^9*c)*(A.denom:E)*δ)^(1/4:E)<=1:=by
   calc
    ((10^9*c)*(A.denom:E)*δ)^(1/4:E)<=(1:E)^(1/4:E) :=rpow_le_rpow hprodA_pos.le hAq (by norm_num)
    _ = 1:=zQbY _
  exact one_le_inv₀ (rpow_pos_of_pos hprodA_pos _) |>.mpr hle1
 have hge1_B:(1:E)<=((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)):=by
  rw [rpow_neg hprodB_pos.le]
  have hle1:((10^9*c)*(B.denom:E)*δ)^(1/4:E)<=1:=by
   calc
    ((10^9*c)*(B.denom:E)*δ)^(1/4:E)<=(1:E)^(1/4:E) :=rpow_le_rpow hprodB_pos.le hBq (by norm_num)
    _ = 1:=zQbY _
  exact one_le_inv₀ (rpow_pos_of_pos hprodB_pos _) |>.mpr hle1
 have hLA_pos:0 < A.len:=lt_of_lt_of_le (by norm_num) A.len_ge_four;have hLB_pos:0 < B.len:=lt_of_lt_of_le (by norm_num) B.len_ge_four
 have hB_out:nB < A.lo\/A.hi < nB:=by
  by_contra hmid
  push Not at hmid
  have hd:A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < |(nB:E)-(A.lo:E)| := A.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hAq
    (B.hsub hnB_mem) (zQaC A.pts A.nonempty) hnB_not
  have hle_len:|(nB:E)-(A.lo:E)| ≤ A.len:=by
   rw [zMh (by exact_mod_cast sub_nonneg.mpr hmid.1)];dsimp [zZl.len];exact_mod_cast (sub_le_sub_right hmid.2 A.lo)
  have:A.len<=A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) :=le_mul_of_one_le_right hLA_pos.le hge1_A
  linarith
 have hA_out:nA < B.lo\/B.hi < nA:=by
  by_contra hmid
  push Not at hmid
  have hd:B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) < |(nA:E)-(B.lo:E)| := B.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hBq
    (A.hsub hnA_mem) (zQaC B.pts B.nonempty) hnA_not
  have hle_len:|(nA:E)-(B.lo:E)| ≤ B.len:=by
   rw [zMh (by exact_mod_cast sub_nonneg.mpr hmid.1)];dsimp [zZl.len];exact_mod_cast (sub_le_sub_right hmid.2 B.lo)
  have:B.len<=B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) :=le_mul_of_one_le_right hLB_pos.le hge1_B
  linarith
 have hnA_lo:A.lo<=nA:=zQR _ _ hnA_mem;have hnA_hi:nA<=A.hi:=zQaf _ _ hnA_mem;have hnB_lo:B.lo<=nB:=zQR _ _ hnB_mem;have hnB_hi:nB<=B.hi:=zQaf _ _ hnB_mem;rcases hB_out with hBn_lt | hBn_gt
 ·
  have hBlo_lt:B.lo < A.lo:=zMo hnB_lo hBn_lt
  have hAn_gt:B.hi < nA:=by
   rcases hA_out with h | h
   · omega
   · exact h
  have hBhi_lt:B.hi < A.hi:=lt_of_lt_of_le hAn_gt hnA_hi;right;refine ⟨hBlo_lt,hBhi_lt,?_⟩
  have hd:B.len*((10^9*c)*(B.denom:E)*δ)^(-(1/4:E)) < |(nA:E)-(B.hi:E)| := B.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hBq
    (A.hsub hnA_mem) (zQaj B.pts B.nonempty) hnA_not
  have hdiff:|(nA:E)-(B.hi:E)| ≤ ((A.hi-B.hi:ℤ):E):=by
   rw [abs_of_pos (by exact_mod_cast sub_pos.mpr hAn_gt)];exact_mod_cast sub_le_sub_right hnA_hi B.hi
  linarith
 ·
  have hAhi_lt:A.hi < B.hi:=lt_of_lt_of_le hBn_gt hnB_hi
  have hAn_lt:nA < B.lo:=by
   rcases hA_out with h | h
   · exact h
   · omega
  have hAlo_lt:A.lo < B.lo:=zMo hnA_lo hAn_lt;left;refine ⟨hAlo_lt,hAhi_lt,?_⟩
  have hd:A.len*((10^9*c)*(A.denom:E)*δ)^(-(1/4:E)) < |(nB:E)-(A.hi:E)| := A.dist_gt_of_not_on_poly hδ hlam hc hcd hder_lo hder_hi hAq
    (B.hsub hnB_mem) (zQaj A.pts A.nonempty) hnB_not
  have hdiff:|(nB:E)-(A.hi:E)| ≤ ((B.hi-A.hi:ℤ):E):=by
   rw [abs_of_pos (by exact_mod_cast sub_pos.mpr hBn_gt)];exact_mod_cast sub_le_sub_right hnB_hi A.hi
  linarith
lemma zZaP {f:E->E} {M:ℕ} {δ lam:E}
  (hlam:0 < lam)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam ≤ |iteratedDeriv 4 f t|)
  {P:Polynomial E} (hdeg:P.natDegree<=3)
  (hcard17:17<=((zZB f M δ).filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card) :
  ∃ A:zZl f M δ,A.poly=P ∧ ((zZB f M δ).filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card<=4*A.pts.card:=by
 classical
 let SP:=(zZB f M δ).filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E));let r:=SP.card;let emb:=SP.orderEmbOfFin rfl
 let B:Finset (Fin (r-1)):=zQj.filter (fun i =>
  ∃ x∈Ioo (emb ⟨i.1,by omega⟩:E) (emb ⟨i.1+1,by omega⟩:E),δ < |f x-P.eval x|)
 have hB_le:B.card<=3:=zZbq hlam hcd hder_lo hdeg emb emb.strictMono
  (fun i=>(zMj.mp (zQb SP rfl i)).1)
  (fun i=>(zMj.mp (zQb SP rfl i)).2)
 let cuts:Finset ℕ:=({0,r}:Finset ℕ)∪B.image (fun i=>i.1+1);have h0_mem:0∈cuts:=zQY _ (by simp);have hr_mem:r∈cuts:=zQY _ (by simp)
 have hcuts_le_r:∀ c∈cuts,c<=r:=by
  intro c hc;rcases zQbe.mp hc with h | h
  ·
   simp only [zQat,zQaw] at h;rcases h with rfl | rfl <;> omega
  ·
   rcases zQc.mp h with ⟨i,_,rfl⟩;omega
 have hcuts_card_le:cuts.card<=5:=by
  calc
   cuts.card<=({0,r}:Finset ℕ).card+(B.image (fun i=>i.1+1)).card:=zQaq _ _
   _ <= 2+B.card:=Nat.add_le_add Finset.card_le_two card_image_le
   _ <= 5:=by omega
 have hr_ge17:17<=r:=hcard17
 have hcuts_card_ge:2<=cuts.card:=by
  have hsub:({0,r}:Finset ℕ)⊆cuts:=Finset.subset_union_left;have hr_ne:(0:ℕ)≠r:=by omega
  have h2:({0,r}:Finset ℕ).card=2:=Finset.card_pair hr_ne;exact h2 ▸ zQi hsub
 let m:=cuts.card-1;have hm_pos:1<=m:=by omega
 have hm_le:m<=4:=by omega
 let cEmb:=cuts.orderEmbOfFin rfl
 have hc0:cEmb ⟨0,by omega⟩=0:=by
  have h0_in:(0:ℕ)∈Set.range cEmb:=by
   rw [zQas cuts rfl];exact h0_mem
  rcases h0_in with ⟨j,hj⟩;have hle:cEmb ⟨0,by omega⟩<=cEmb j:=cEmb.monotone (Fin.mk_le_mk.mpr (zQbf j.1));omega
 have hcm:cEmb ⟨m,by omega⟩=r:=by
  have hmem:=zQb cuts rfl ⟨m,by omega⟩;have hle:cEmb ⟨m,by omega⟩<=r:=hcuts_le_r _ hmem
  have hr_in:r∈Set.range cEmb:=by
   rw [zQas cuts rfl];exact hr_mem
  rcases hr_in with ⟨j,hj⟩
  have hge:cEmb j<=cEmb ⟨m,by omega⟩:=cEmb.monotone (show j<=⟨m,by omega⟩ by
   have:=j.2;exact Fin.mk_le_mk.mpr (by omega))
  omega
 let gap:ℕ->ℕ:=fun j=>if hj:j < m then cEmb ⟨j+1,by omega⟩-cEmb ⟨j,by omega⟩ else 0
 have hsum_gaps:∑ j∈zQa m,gap j=r:=by
  have htele:∀ k:ℕ,(hk:k<=m) → ∑ j∈zQa k,gap j=cEmb ⟨k,by omega⟩-cEmb ⟨0,by omega⟩:=by
   intro k hk
   induction k with
   | zero=>simp
   | succ k ih =>
    rw [sum_range_succ,ih (by omega)];have hk_lt:k < m:=by omega
    have hgap_eq:gap k=cEmb ⟨k+1,by omega⟩-cEmb ⟨k,by omega⟩:=dif_pos hk_lt;rw [hgap_eq];have h1:cEmb ⟨0,by omega⟩<=cEmb ⟨k,by omega⟩ :=cEmb.monotone (show (⟨0,_⟩:Fin cuts.card)<=⟨k,_⟩ by simp)
    have h2:cEmb ⟨k,by omega⟩<=cEmb ⟨k+1,by omega⟩ :=cEmb.monotone (show (⟨k,_⟩:Fin cuts.card)<=⟨k+1,_⟩ by simp);omega
  rw [htele m le_rfl,hc0,hcm,zQbO]
 obtain ⟨j0,hj0_mem,hj0_max⟩:=Finset.exists_max_image (zQa m)
  gap (Finset.nonempty_range_iff.mpr (by omega))
 have hj0_lt:j0 < m:=zQh.mp hj0_mem;let L:=cEmb ⟨j0+1,by omega⟩-cEmb ⟨j0,by omega⟩;have hL_eq:gap j0=L:=dif_pos hj0_lt
 have hr_le_4L:r<=4*L:=by
  calc
   r=∑ j∈zQa m,gap j:=hsum_gaps.symm
   _ <= ∑ _j∈zQa m,L:=by
    apply zMl;intro j hj;have h:=hj0_max j hj;rwa [hL_eq] at h
   _ = m*L:=by simp
   _ <= 4*L:=zQah L hm_le
 have hL_ge5:5<=L:=by omega
 let loIdx:=cEmb ⟨j0,by omega⟩;let hiIdx:=cEmb ⟨j0+1,by omega⟩;have hlo_lt_hi:loIdx < hiIdx:=cEmb.strictMono (show (⟨j0,_⟩:Fin cuts.card) < ⟨j0+1,_⟩ by simp);have hhi_le_r:hiIdx<=r:=hcuts_le_r _ (zQb cuts rfl _)
 let idxSet:Finset (Fin r):=zQj.filter (fun i=>loIdx<=i.1/\i.1 < hiIdx);let pts:Finset ℤ:=idxSet.image emb
 have hpts_card:pts.card=L:=by
  rw [zQl _ emb.injective]
  have hbij:idxSet.card=(zQx loIdx hiIdx).card:=by
   apply zQbV (fun i _=>i.1)
   ·
    intro i hi;simp only [idxSet,zMj,zQo,true_and] at hi;exact zQe.mpr hi
   · intro i1 _ i2 _ h;exact Fin.ext h
   ·
    intro k hk;rw [zQe] at hk;exact ⟨⟨k,by omega⟩,by simp [idxSet,hk.1,hk.2],rfl⟩
  rw [hbij,zQbC]
 have hpts_sub:pts⊆zZB f M δ:=by
  intro n hn;rcases zQc.mp hn with ⟨i,_,rfl⟩;exact (zMj.mp (zQb SP rfl i)).1
 have hpts_eval:∀ n∈pts,P.eval (n:E)=(round (f (n:E)):E):=by
  intro n hn;rcases zQc.mp hn with ⟨i,_,rfl⟩;exact (zMj.mp (zQb SP rfl i)).2
 have hno_break:∀ i:ℕ,(hi1:loIdx<=i)->(hi2:i+1 < hiIdx) → ∀ x∈Ioo (emb ⟨i,by omega⟩:E) (emb ⟨i+1,by omega⟩:E),|f x-P.eval x| ≤ δ:=by
  intro i hi1 hi2 x hx
  by_contra hgt
  push Not at hgt
  have hiB:(⟨i,by omega⟩:Fin (r-1))∈B:=by
   simp only [B,zMj,zQo,true_and];exact ⟨x,hx,hgt⟩
  have hcut:i+1∈cuts:=zQW _ (zQc.mpr ⟨⟨i,by omega⟩,hiB,rfl⟩)
  have hex:∃ t:Fin cuts.card,cEmb t=i+1:=by
   have hmem:i+1∈Set.range cEmb:=by
    rw [zQas cuts rfl];exact hcut
   rcases hmem with ⟨t,ht⟩;exact ⟨t,ht⟩
  obtain ⟨t,ht⟩:=hex
  have ht_gt:(⟨j0,by omega⟩:Fin cuts.card) < t:=by
   by_contra hle;push Not at hle
   have:=cEmb.monotone hle;omega
  have ht_lt:t < (⟨j0+1,by omega⟩:Fin cuts.card):=by
   by_contra hle;push Not at hle
   have:=cEmb.monotone hle;omega
  have h1:j0 < t.1:=ht_gt;have h2:t.1 < j0+1:=ht_lt;omega
 have hpts_ne:pts.Nonempty:=zQar.mp (by omega)
 have hmin_eq:pts.min' hpts_ne=emb ⟨loIdx,by omega⟩:=by
  apply le_antisymm
  ·
    exact zQR pts _ (zQc.mpr ⟨⟨loIdx,by omega⟩,
    by simp [idxSet,hlo_lt_hi],rfl⟩)
  ·
   apply Finset.le_min';intro y hy;rcases zQc.mp hy with ⟨i,hi,rfl⟩;simp only [idxSet,zMj,zQo,true_and] at hi;exact emb.monotone (show (⟨loIdx,_⟩:Fin r)<=i from hi.1)
 have hmax_eq:pts.max' hpts_ne=emb ⟨hiIdx-1,by omega⟩:=by
  apply le_antisymm
  ·
   apply Finset.max'_le;intro y hy;rcases zQc.mp hy with ⟨i,hi,rfl⟩;simp only [idxSet,zMj,zQo,true_and] at hi;exact emb.monotone (show i<=(⟨hiIdx-1,_⟩:Fin r) by show i.1<=hiIdx-1;omega)
  ·
    exact zQaf pts _ (zQc.mpr ⟨⟨hiIdx-1,by omega⟩,
    by simp [idxSet];omega,rfl⟩)
 have hclose:∀ x∈Icc ((pts.min' (zQar.mp (by omega)):ℤ):E)
      ((pts.max' (zQar.mp (by omega)):ℤ):E),
   |f x-P.eval x| ≤ δ:=by
  intro x hx;rw [hmin_eq,hmax_eq] at hx
  by_cases hhit:∃ k:ℕ,∃ hk:k < r,loIdx<=k/\k < hiIdx/\x=(emb ⟨k,hk⟩:E)
  ·
   rcases hhit with ⟨k,hk,h1,h2,rfl⟩;have hmem:=zQb SP rfl ⟨k,hk⟩;have hfl:=zMj.mp hmem;rw [hfl.2];exact (zMj.mp hfl.1).2.le
  ·
   let K:=(zQx loIdx hiIdx).filter (fun k =>
    if hk:k < r then (emb ⟨k,hk⟩:E)<=x else False)
   have hlo_K:loIdx∈K:=by
    simp only [K,zMj,zQe];exact ⟨⟨le_rfl,hlo_lt_hi⟩,by simp [show loIdx < r by omega,hx.1]⟩
   let k0:=K.max' ⟨loIdx,hlo_K⟩;have hk0_K:k0∈K:=zQaj K ⟨loIdx,hlo_K⟩;simp only [K,zMj,zQe] at hk0_K;have hk0_r:k0 < r:=by omega
   have hk0_le:(emb ⟨k0,hk0_r⟩:E)<=x:=by simpa [hk0_r] using hk0_K.2
   have hk0_lt:(emb ⟨k0,hk0_r⟩:E) < x :=lt_of_le_of_ne hk0_le (fun he=>hhit ⟨k0,hk0_r,hk0_K.1.1,hk0_K.1.2,he.symm⟩)
   have hk0_lt_last:k0+1 < hiIdx:=by
    by_contra hge
    have hk0_eq:k0=hiIdx-1:=by omega
    have heq_emb:emb ⟨k0,hk0_r⟩=emb ⟨hiIdx-1,by omega⟩:=by congr 1;exact Fin.ext hk0_eq
    rw [heq_emb] at hk0_lt;linarith [hx.2]
   have hx_lt_next:x < (emb ⟨k0+1,by omega⟩:E):=by
    by_contra hle
    push Not at hle
    have hmem_next:k0+1∈K:=by
     simp only [K,zMj,zQe];exact ⟨⟨by omega,hk0_lt_last⟩,by simp [show k0+1 < r by omega,hle]⟩
    have:=zQaf K (k0+1) hmem_next
    omega
   exact hno_break k0 hk0_K.1.1 hk0_lt_last x ⟨hk0_lt,hx_lt_next⟩
 refine ⟨⟨pts,P,hpts_sub,hdeg,by omega,hpts_eval,hclose⟩,rfl,?_⟩;simpa [SP,hpts_card] using hr_le_4L
set_option maxHeartbeats 800000 in
theorem zZct {f:E->E} {M:ℕ} {δ lam c:E}
  (_hM:1<=M) (hδ:0 < δ) (_hδ_le:δ<=1/4) (hlam:0 < lam) (hc:1<=c)
  (hcd:∀ t∈Icc (M:E) (2*(M:E)),ContDiffAt E 4 f t)
  (hder_lo:∀ t∈Icc (M:E) (2*(M:E)),lam ≤ |iteratedDeriv 4 f t|)
  (hder_hi:∀ t∈Icc (M:E) (2*(M:E)),|iteratedDeriv 4 f t| ≤ c*lam) :
  ((zZB f M δ).card:E) ≤ 2000*c * ((M:E)*lam^(1/10:E) + (M:E)*δ^(1/6:E) + (δ/lam)^(1/4:E)+1):=by
 classical
 let S:Finset ℤ:=zZB f M δ;let a4:E:=10^9*c;have ha4_pos:0 < a4:=by positivity
 let mkPoly:Finset ℤ->Polynomial E:=fun T =>
  if h:T.card=4 then
   let e:=T.orderEmbOfFin h
   zZu (fun i=>(e i:E)) (fun i=>(round (f (e i:E)):E))
  else 0
 let candPolys:Finset (Polynomial E):=(S.powersetCard 4).image mkPoly
 let goodPolys:Finset (Polynomial E):=candPolys.filter (fun P =>
  P.natDegree<=3 ∧
  17<=(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card ∧
  zZat P/\a4*(zZG P:E)*δ<=1)
 have hmem_cand:∀ P:Polynomial E,P.natDegree<=3 → 4<=(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card->P∈candPolys:=by
  intro P hdeg h4;let SP:Finset ℤ:=S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E));obtain ⟨T,hT_sub,hT_card⟩:=Finset.exists_subset_card_eq h4;have hT_S:T⊆S:=hT_sub.trans (zQaN _ _)
  refine zQc.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨hT_S,hT_card⟩,?_⟩;simp only [mkPoly,hT_card,↓reduceDIte];let e:=T.orderEmbOfFin hT_card
  have hinj:zQI (fun i:Fin 4=>(e i:E)):=by
   intro i j hij;exact e.injective (zQbE hij)
  have hev:∀ i:Fin 4,P.eval (e i:E)=(round (f (e i:E)):E):=fun i =>
   (zMj.mp (hT_sub (zQb T hT_card i))).2
  exact (zZW _ _ hinj P hdeg hev).symm
 let S0:Finset ℤ:=S.filter (fun (n:ℤ)=>∃ P∈goodPolys,P.eval (n:E)=(round (f (n:E)):E));let T0:Finset ℤ:=S.filter (fun (n:ℤ)=>¬ ∃ P∈goodPolys,P.eval (n:E)=(round (f (n:E)):E));have hS_split:S.card=S0.card+T0.card:=(zQaI _).symm
 have ha4_rpow:a4^(1/6:E)<=32*c:=by
  have h1:a4^(1/6:E)=(10^9:E)^(1/6:E)*c^(1/6:E):=by dsimp [a4];exact mul_rpow (by positivity) (by linarith)
  rw [h1]
  have h10:(10^9:E)^(1/6:E)<=32:=by
   have hle:(10^9:E)<=(32:E)^(6:ℕ):=by norm_num
   have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/6);rw [← zMf (32:E) 6,← rpow_mul (by norm_num)] at hrp;have h6:((6:ℕ):E)*(1/6:E)=1:=by norm_num
   rw [h6,rpow_one] at hrp;exact hrp
  have hc16:c^(1/6:E)<=c:=by
   calc
    c^(1/6:E)<=c^(1:E):=zMe hc (by norm_num)
    _ = c:=rpow_one c
  exact mul_le_mul h10 hc16 (rpow_nonneg (by linarith) _) (by norm_num)
 have hcl_rpow:(c*lam)^(1/10:E)<=c*lam^(1/10:E):=by
  rw [mul_rpow (by linarith) hlam.le]
  have hc10:c^(1/10:E)<=c:=by
   calc
    c^(1/10:E)<=c^(1:E):=zMe hc (by norm_num)
    _ = c:=rpow_one c
  exact zMb hc10 (rpow_nonneg hlam.le _)
 have hS0_bound:(S0.card:E)<=32*a4^(1/6:E)*(M:E)*δ^(1/6:E) + 256*(δ/lam)^(1/4:E):=by
  have hex_arc:∀ P:Polynomial E,P∈goodPolys → ∃ A:zZl f M δ,A.poly=P ∧ (S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card<=4*A.pts.card:=by
   intro P hP;have hfl:=(zMj.mp hP).2;exact zZaP hlam hcd hder_lo hfl.1 hfl.2.1
  choose arc harc_poly harc_card using hex_arc
  have hS0_sum:(S0.card:E)<=4*∑ P∈goodPolys.attach,((arc P.1 P.2).pts.card:E):=by
   have hsub:S0⊆goodPolys.biUnion (fun P=>S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))):=by
    intro n hn;rcases zMj.mp hn with ⟨hnS,P,hP,hev⟩;exact zQk.mpr ⟨P,hP,zMj.mpr ⟨hnS,hev⟩⟩
   have h1:S0.card<=∑ P∈goodPolys,(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card :=(zQi hsub).trans zQD
   have h2:∑ P∈goodPolys,(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card = ∑ P∈goodPolys.attach,(S.filter (fun (n:ℤ)=>P.1.eval (n:E)=(round (f (n:E)):E))).card :=(Finset.sum_attach goodPolys _).symm
   have h3:∑ P∈goodPolys.attach,(S.filter (fun (n:ℤ)=>P.1.eval (n:E)=(round (f (n:E)):E))).card ≤ ∑ P∈goodPolys.attach,4*(arc P.1 P.2).pts.card :=zMl (fun P _=>harc_card P.1 P.2);rw [← zQz] at h3
   have hnat:S0.card<=4*∑ P∈goodPolys.attach,(arc P.1 P.2).pts.card:=h1.trans (h2 ▸ h3);exact_mod_cast hnat
  let loMap:{P // P∈goodPolys}->ℤ:=fun P=>(arc P.1 P.2).lo
  have hlo_inj:zQI loMap:=by
   intro P1 P2 heq
   by_contra hne
   have hpoly_ne:(arc P1.1 P1.2).poly≠(arc P2.1 P2.2).poly:=by rw [harc_poly P1.1 P1.2,harc_poly P2.1 P2.2];exact Subtype.coe_ne_coe.mpr hne
   have hq1:a4*((arc P1.1 P1.2).denom:E)*δ<=1:=by dsimp [zZl.denom];rw [harc_poly];exact (zMj.mp P1.2).2.2.2.2
   have hq2:a4*((arc P2.1 P2.2).denom:E)*δ<=1:=by dsimp [zZl.denom];rw [harc_poly];exact (zMj.mp P2.2).2.2.2.2
   dsimp [loMap] at heq
   rcases zZl.order_and_sep hδ hlam hc hcd hder_lo hder_hi (arc P1.1 P1.2) (arc P2.1 P2.2)
      hq1 hq2 hpoly_ne with ⟨hlt,_,_⟩ | ⟨hlt,_,_⟩ <;> omega
  let loSet:Finset ℤ:=goodPolys.attach.image loMap;let m:=loSet.card
  by_cases hm0:m=0
  ·
   have hempty:goodPolys.attach=∅:=by rw [Finset.card_eq_zero,Finset.image_eq_empty] at hm0;exact hm0
   rw [hempty,zQaG,mul_zero] at hS0_sum;exact hS0_sum.trans (by positivity)
  ·
   have hm_pos:0 < m:=zQN hm0;let emb:=loSet.orderEmbOfFin rfl
   have hrec:∀ i:Fin m,∃ P:{P // P∈goodPolys},loMap P=emb i:=by
    intro i;have hmem:=zQb loSet rfl i;rcases zQc.mp hmem with ⟨P,_,hP⟩;exact ⟨P,hP⟩
   choose Pseq hPseq using hrec
   have hPseq_inj:zQI Pseq:=by
    intro i j h
    have:emb i=emb j:=by rw [← hPseq i,← hPseq j,h]
    exact emb.injective this
   have hsum_eq:∑ P∈goodPolys.attach,((arc P.1 P.2).pts.card:E) = ∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E):=by
    symm
    apply Finset.sum_nbij Pseq
    · intro i _;exact Finset.mem_attach _ _
    · intro i _ j _ h;exact hPseq_inj h
    ·
      intro P _;have hmem:loMap P∈(loSet:Set ℤ):=zQc.mpr ⟨P,Finset.mem_attach _ _,rfl⟩;rw [← zQas loSet rfl] at hmem;rcases Set.mem_range.mp hmem with ⟨i,hi⟩;exact ⟨i,zQo _,hlo_inj ((hPseq i).trans hi)⟩
    · intro _ _;rfl
   have hstep:∀ i:ℕ,(hi:i+1 < m) → ((arc (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2).pts.card:E) ≤ 8*a4^(1/6:E)*δ^(1/6:E) * (((arc (Pseq ⟨i+1,hi⟩).1 (Pseq ⟨i+1,hi⟩).2).hi -
          (arc (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2).hi:ℤ):E):=by
    intro i hi;set A:=arc (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2;set B:=arc (Pseq ⟨i+1,hi⟩).1 (Pseq ⟨i+1,hi⟩).2
    have hlo_lt:A.lo < B.lo:=by
      change loMap (Pseq ⟨i,by omega⟩) < loMap (Pseq ⟨i+1,hi⟩);rw [hPseq,hPseq];exact emb.strictMono (by show i < i+1;omega)
    have hpoly_ne:A.poly≠B.poly:=by
      intro heq
      have hP_eq:Pseq ⟨i,by omega⟩=Pseq ⟨i+1,hi⟩:=by
       apply Subtype.ext;rw [← harc_poly (Pseq ⟨i,by omega⟩).1 (Pseq ⟨i,by omega⟩).2,← harc_poly (Pseq ⟨i+1,hi⟩).1 (Pseq ⟨i+1,hi⟩).2];exact heq
      have:=hPseq_inj hP_eq
      simp at this
    have hqA:a4*(A.denom:E)*δ<=1:=by dsimp [A,zZl.denom];rw [harc_poly];exact (zMj.mp (Pseq ⟨i,by omega⟩).2).2.2.2.2
    have hqB:a4*(B.denom:E)*δ<=1:=by dsimp [B,zZl.denom];rw [harc_poly];exact (zMj.mp (Pseq ⟨i+1,hi⟩).2).2.2.2.2
    have hsep:A.len*(a4*(A.denom:E)*δ)^(-(1/4:E)) < ((B.hi-A.hi:ℤ):E):=by
      rcases zZl.order_and_sep hδ hlam hc hcd hder_lo hder_hi A B hqA hqB hpoly_ne with
       ⟨_,_,h⟩ | ⟨hcontra,_,_⟩
      · exact h
      · omega
    have hcardA:=A.card_le;have hqA_pos:(0:E) < (A.denom:E):=by exact_mod_cast A.denom_pos
    have hLA_pos:0 < A.len:=lt_of_lt_of_le (by norm_num) A.len_ge_four
    have hq_exp:(A.denom:E)^(-(1/6:E)) ≤ a4^(1/6:E)*δ^(1/6:E)*(a4*(A.denom:E)*δ)^(-(1/4:E)):=by
      have haδ_pos:0 < a4*δ:=by positivity
      have hq_le_inv:(A.denom:E)<=(a4*δ)⁻¹:=by rw [← one_div,le_div_iff₀ haδ_pos];linarith
      have hq12:(A.denom:E)^(1/12:E)<=(a4*δ)^(-(1/12:E)):=by
       have h:=rpow_le_rpow hqA_pos.le hq_le_inv (by norm_num:(0:E)<=1/12);rwa [zQbj haδ_pos.le,← rpow_neg haδ_pos.le] at h
      have hsplit:(A.denom:E)^(-(1/6:E)) = (A.denom:E)^(-(1/4:E))*(A.denom:E)^(1/12:E):=by rw [← zMg hqA_pos];norm_num
      have hrhs:a4^(1/6:E)*δ^(1/6:E)*(a4*(A.denom:E)*δ)^(-(1/4:E)) = (A.denom:E)^(-(1/4:E))*(a4*δ)^(-(1/12:E)):=by
       have hmul:a4*(A.denom:E)*δ=(a4*δ)*(A.denom:E):=by ring
       rw [hmul,mul_rpow haδ_pos.le hqA_pos.le,← mul_rpow ha4_pos.le hδ.le]
       calc
         (a4*δ)^(1/6:E)*((a4*δ)^(-(1/4:E))*(A.denom:E)^(-(1/4:E)))
           = (A.denom:E)^(-(1/4:E))*((a4*δ)^(1/6:E)*(a4*δ)^(-(1/4:E))):=by ring
         _ = (A.denom:E)^(-(1/4:E))*(a4*δ)^(-(1/12:E)):=by rw [← zMg haδ_pos];norm_num
      rw [hsplit,hrhs];exact zMa hq12 (rpow_nonneg hqA_pos.le _)
    have hstep1:8*A.len*(A.denom:E)^(-(1/6:E)) ≤ 8*a4^(1/6:E)*δ^(1/6:E)*(A.len*(a4*(A.denom:E)*δ)^(-(1/4:E))):=by
      have:=zMa hq_exp (zMq (by norm_num:(0:E)<=8) hLA_pos.le)
      linarith
    have hstep2:8*a4^(1/6:E)*δ^(1/6:E)*(A.len*(a4*(A.denom:E)*δ)^(-(1/4:E))) ≤ 8*a4^(1/6:E)*δ^(1/6:E)*((B.hi-A.hi:ℤ):E) := zMa hsep.le (zMq (zMq (by norm_num) (rpow_nonneg ha4_pos.le _))
       (rpow_nonneg hδ.le _))
    exact hcardA.trans (hstep1.trans hstep2)
   let cardAt:ℕ->E:=fun i =>
    if h:i < m then ((arc (Pseq ⟨i,h⟩).1 (Pseq ⟨i,h⟩).2).pts.card:E) else 0
   let hiAt:ℕ->ℤ:=fun i =>
    if h:i < m then (arc (Pseq ⟨i,h⟩).1 (Pseq ⟨i,h⟩).2).hi else 0
   have hsplit_sum:∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E) = (∑ i∈zQa (m-1),cardAt i)+cardAt (m-1):=by
    have h1:∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E) = ∑ i∈zQa m,cardAt i:=by
      have h1a:∑ i:Fin m,((arc (Pseq i).1 (Pseq i).2).pts.card:E) = ∑ i:Fin m,cardAt i.1:=by
       apply zMi rfl;intro i _;dsimp only [cardAt];rw [dif_pos i.2]
      rw [h1a];exact Fin.sum_univ_eq_sum_range cardAt m
    rw [h1];have hm_eq:m=(m-1)+1:=by omega
    conv_lhs=>rw [hm_eq,sum_range_succ]
   have hfirst:(∑ i∈zQa (m-1),cardAt i) ≤ 8*a4^(1/6:E)*(M:E)*δ^(1/6:E):=by
    have htele:∑ i∈zQa (m-1),((hiAt (i+1)-hiAt i:ℤ):E) = ((hiAt (m-1)-hiAt 0:ℤ):E):=by
      have hgen:∀ k:ℕ,∑ i∈zQa k,((hiAt (i+1)-hiAt i:ℤ):E) = ((hiAt k-hiAt 0:ℤ):E):=by
       intro k
       induction k with
       | zero=>simp
       | succ k ih =>
         rw [sum_range_succ,ih];push_cast;ring
      exact hgen (m-1)
    have hspan:((hiAt (m-1)-hiAt 0:ℤ):E)<=(M:E):=by
      have hm1:m-1 < m:=by omega
      have hhi_m:=(zQf.mp (zMj.mp
       ((arc (Pseq ⟨m-1,hm1⟩).1 (Pseq ⟨m-1,hm1⟩).2).hsub
         (zQaj _ (arc _ _).nonempty))).1).2
      have hlo_m:=(zQf.mp (zMj.mp
       ((arc (Pseq ⟨0,hm_pos⟩).1 (Pseq ⟨0,hm_pos⟩).2).hsub
         (zQaj _ (arc _ _).nonempty))).1).1
      have hhi_eq:hiAt (m-1)=(arc (Pseq ⟨m-1,hm1⟩).1 (Pseq ⟨m-1,hm1⟩).2).hi :=dif_pos hm1;have hlo_eq:hiAt 0=(arc (Pseq ⟨0,hm_pos⟩).1 (Pseq ⟨0,hm_pos⟩).2).hi :=dif_pos hm_pos
      have:hiAt (m-1)-hiAt 0<=(M:ℤ):=by
       rw [hhi_eq,hlo_eq];dsimp [zZl.hi];omega
      exact_mod_cast this
    calc
      ∑ i∈zQa (m-1),cardAt i
         ≤ ∑ i∈zQa (m-1),(8*a4^(1/6:E)*δ^(1/6:E)*((hiAt (i+1)-hiAt i:ℤ):E)):=by
       apply zMl;intro i hi;have hi_lt:i < m-1:=zQh.mp hi;have hi1:i < m:=by omega
       have hi2:i+1 < m:=by omega
       simp only [cardAt,hiAt,hi1,hi2,↓reduceDIte];exact hstep i hi2
      _ = 8*a4^(1/6:E)*δ^(1/6:E) * ∑ i∈zQa (m-1),((hiAt (i+1)-hiAt i:ℤ):E):=by rw [← zQz]
      _ = 8*a4^(1/6:E)*δ^(1/6:E)*((hiAt (m-1)-hiAt 0:ℤ):E):=by rw [htele]
      _ <= 8*a4^(1/6:E)*δ^(1/6:E)*(M:E) :=zMa hspan (by positivity)
      _ = 8*a4^(1/6:E)*(M:E)*δ^(1/6:E):=by ring
   have hlast_arc:∀ (A:zZl f M δ),(A.pts.card:E)<=64*(δ/lam)^(1/4:E):=by
    intro A;have hcA:=A.card_le;have hlenA:=A.len_le hδ hlam hcd hder_lo;have hq_ge1:(1:E)<=(A.denom:E):=by exact_mod_cast A.denom_pos
    have hq_le1:(A.denom:E)^(-(1/6:E))<=1:=by
      rw [rpow_neg (by linarith)];exact inv_le_one_of_one_le₀ (one_le_rpow hq_ge1 (by norm_num))
    have hLA_pos:0 < A.len:=lt_of_lt_of_le (by norm_num) A.len_ge_four
    calc
      (A.pts.card:E)<=8*A.len*(A.denom:E)^(-(1/6:E)):=hcA
      _ <= 8*A.len*1:=zMa hq_le1 (zMq (by norm_num) hLA_pos.le)
      _ = 8*A.len:=mul_one _
      _ <= 8*(8*(δ/lam)^(1/4:E)):=zMa hlenA (by norm_num)
      _ = 64*(δ/lam)^(1/4:E):=by ring
   have hlast:cardAt (m-1)<=64*(δ/lam)^(1/4:E):=by
    have hm1:m-1 < m:=by omega
    dsimp only [cardAt];rw [dif_pos hm1];exact hlast_arc (arc (Pseq ⟨m-1,hm1⟩).1 (Pseq ⟨m-1,hm1⟩).2)
   rw [hsum_eq,hsplit_sum] at hS0_sum;linarith
 have hT0_bound:(T0.card:E)<=16*(M:E)*(c*lam)^(1/10:E) + 16*a4^(1/6:E)*(M:E)*δ^(1/6:E)+16:=by
  let t:=T0.card;let emb:=T0.orderEmbOfFin rfl;let sep:E:=min ((c*lam)^(-(1/10:E))) (a4^(-(1/6:E))*δ^(-(1/6:E)))
  have hsep_pos:0 < sep:=lt_min (rpow_pos_of_pos (by positivity) _)
   (mul_pos (rpow_pos_of_pos ha4_pos _) (rpow_pos_of_pos hδ _))
  have hstep16:∀ i:ℕ,(hi:i+16 < t) → sep<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
   intro i hi;let xs4:Fin 4->ℤ:=fun j=>emb ⟨i+j.1,by omega⟩;have hmono4:StrictMono xs4:=fun a b hab=>emb.strictMono (by show i+a.1 < i+b.1;omega);let ms4:Fin 4->ℤ:=fun j=>round (f (xs4 j:E));let P:=zZu (fun j=>(xs4 j:E)) (fun j=>(ms4 j:E))
   have hinj4:zQI (fun j=>(xs4 j:E)):=fun a b h =>
    hmono4.injective (by dsimp only at h;exact_mod_cast h)
   have hP_deg:P.natDegree<=3:=zZz _ _
   have hP_eval4:∀ j:Fin 4,P.eval (xs4 j:E)=(ms4 j:E):=fun j =>
    zZS _ _ hinj4 j
   by_cases hall:∀ j:Fin 17,P.eval (emb ⟨i+j.1,by omega⟩:E) = (round (f (emb ⟨i+j.1,by omega⟩:E)):E)
   ·
    have h17_sub:(zQj.image (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩)) ⊆
       S.filter (fun n=>P.eval (n:E)=(round (f (n:E)):E)):=by
      intro n hn;rcases zQc.mp hn with ⟨j,_,rfl⟩
      exact zMj.mpr
       ⟨(zMj.mp (zQb T0 rfl ⟨i+j.1,by omega⟩)).1,hall j⟩
    have hcard17:17<=(S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card:=by
      have hinj17:zQI (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩):=by
       intro a b h;have:=emb.injective h;ext;simp at this;omega
      have h17:(zQj.image (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩)).card=17:=by rw [zQl _ hinj17,Finset.card_fin]
      calc
       17=(zQj.image (fun j:Fin 17=>emb ⟨i+j.1,by omega⟩)).card:=h17.symm
       _ <= (S.filter (fun (n:ℤ)=>P.eval (n:E)=(round (f (n:E)):E))).card :=zQi h17_sub
    obtain ⟨hhas,hq_le⟩:=zZC hP_deg xs4 ms4 hmono4 hP_eval4
    have hnot_good:P ∉ goodPolys:=by
      intro hPin
      have hT0_mem:=(zMj.mp (zQb T0 rfl ⟨i,by omega⟩)).2;exact hT0_mem ⟨P,hPin,by simpa [xs4,ms4] using hP_eval4 0⟩
    have hq_gt:1 < a4*(zZG P:E)*δ:=by
      by_contra hle
      push Not at hle
      exact hnot_good (zMj.mpr ⟨hmem_cand P hP_deg (by omega),hP_deg,hcard17,hhas,hle⟩)
    have hspan_ge:((xs4 3-xs4 0:ℤ):E)<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
      have h1:xs4 3<=emb ⟨i+16,hi⟩:=emb.monotone (by show i+3<=i+16;omega);have h2:xs4 0=emb ⟨i,by omega⟩:=rfl;exact_mod_cast sub_le_sub_right h1 _
    have hpos_d:(0:E)<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
      have:emb ⟨i,by omega⟩ < emb ⟨i+16,hi⟩:=emb.strictMono (by show i < i+16;omega)
      exact_mod_cast (sub_pos.mpr this).le
    have hpos_3:(0:E)<=((xs4 3-xs4 0:ℤ):E):=by
      have:xs4 0 < xs4 3:=hmono4 (by decide:(0:Fin 4) < 3)
      exact_mod_cast (sub_pos.mpr this).le
    have hinv_le:(a4*δ)⁻¹<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E)^6:=by
      have h1:(a4*δ)⁻¹ < (zZG P:E):=by rw [inv_lt_iff_one_lt_mul₀' (by positivity)];linarith
      have h2:((xs4 3-xs4 0:ℤ):E)^6<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E)^6 :=pow_le_pow_left₀ hpos_3 hspan_ge 6;linarith
    have hrp:=rpow_le_rpow (by positivity) hinv_le (by norm_num:(0:E)<=1/6);rw [zQbj (by positivity),mul_rpow ha4_pos.le hδ.le,mul_inv,← rpow_neg ha4_pos.le,← rpow_neg hδ.le,← zMf _ 6,← rpow_mul hpos_d] at hrp;norm_num at hrp;push_cast
    exact (min_le_right _ _).trans hrp
   ·
    push Not at hall
    obtain ⟨j0,hj0_ne⟩:=hall
    have hj0_ge4:4<=j0.1:=by
      by_contra hlt
      have:=hP_eval4 ⟨j0.1,by omega⟩
      exact hj0_ne (by simpa [xs4,ms4] using this)
    let xs5:Fin 5->ℤ:=fun k =>
      if hk:k.1 < 4 then emb ⟨i+k.1,by omega⟩ else emb ⟨i+j0.1,by omega⟩
    have hmono5:StrictMono xs5:=by
      intro a b hab
      by_cases ha:a.1 < 4 <;> by_cases hb:b.1 < 4
      · simp only [xs5,ha,hb,↓reduceDIte];exact emb.strictMono (by show i+a.1 < i+b.1;omega)
      · simp only [xs5,ha,hb,↓reduceDIte];exact emb.strictMono (by show i+a.1 < i+j0.1;omega)
      · omega
      · omega
    have hmem5:∀ k:Fin 5,xs5 k∈zZB f M δ:=by
      intro k
      by_cases hk:k.1 < 4
      ·
       simp only [xs5,hk,↓reduceDIte];exact (zMj.mp (zQb T0 rfl ⟨i+k.1,by omega⟩)).1
      ·
       simp only [xs5,hk,↓reduceDIte];exact (zMj.mp (zQb T0 rfl ⟨i+j0.1,by omega⟩)).1
    have hnotcubic:zZm (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))≠0:=by
      intro hdd0;let Q:=zZu (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))
      have hinj5:zQI (fun k=>(xs5 k:E)):=fun a b h =>
       hmono5.injective (by dsimp only at h;exact_mod_cast h)
      have hQ_deg4:Q.natDegree<=4:=zZz _ _;have hQ_c4:Q.coeff 4=0:=by rw [zZaK _ _];exact hdd0
      have hQ_deg3:Q.natDegree<=3:=by
       by_contra hgt
       have h4eq:Q.natDegree=4:=by omega
       have hlc:Q.leadingCoeff=0:=by rw [Polynomial.leadingCoeff,h4eq];exact hQ_c4
       have hQ0:Q=0:=Polynomial.leadingCoeff_eq_zero.mp hlc;rw [hQ0,Polynomial.natDegree_zero] at h4eq;omega
      have hQ_eval4:∀ j:Fin 4,Q.eval (xs4 j:E)=(ms4 j:E):=by
       intro j
       have h:=zZS (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))
         hinj5 ⟨j.1,by omega⟩
       simpa [Q,xs5,xs4,ms4,j.2] using h
      have hQP:Q=P:=zZW _ _ hinj4 Q hQ_deg3 hQ_eval4
      have hQ4:=zZS (fun k=>(xs5 k:E)) (fun k=>(round (f (xs5 k:E)):E))
       hinj5 ⟨4,by omega⟩
      change Q.eval (xs5 ⟨4,by omega⟩:E)=(round (f (xs5 ⟨4,by omega⟩:E)):E) at hQ4;rw [hQP] at hQ4;exact hj0_ne (by simpa [xs5] using hQ4)
    have hminor:=zZcs hδ hlam hc hcd hder_hi xs5 hmono5 hmem5 hnotcubic
    have hspan_le:((xs5 4-xs5 0:ℤ):E)<=((emb ⟨i+16,hi⟩-emb ⟨i,by omega⟩:ℤ):E):=by
      have h1:xs5 4<=emb ⟨i+16,hi⟩:=by
       dsimp only [xs5];rw [dif_neg (by norm_num)];exact emb.monotone (by show i+j0.1<=i+16;omega)
      have h2:xs5 0=emb ⟨i,by omega⟩:=by simp [xs5]
      rw [h2];exact_mod_cast sub_le_sub_right h1 _
    have ha4_half:a4^(-(1/6:E))*δ^(-(1/6:E))<=δ^(-(1/6:E))/2:=by
      have ha4_64:(64:E)<=a4:=by dsimp [a4];linarith
      have hrp:=rpow_le_rpow (by norm_num) ha4_64 (by norm_num:(0:E)<=1/6)
      have h64:(64:E)^(1/6:E)=2:=by
       have:(64:E)=(2:E)^(6:E):=by norm_num
       rw [this,← rpow_mul (by norm_num)];norm_num
      rw [h64] at hrp
      have hinv:a4^(-(1/6:E))<=1/2:=by
       rw [rpow_neg ha4_pos.le,one_div];simpa [one_div] using inv_anti₀ (by norm_num) hrp
      have hδp:0<=δ^(-(1/6:E)):=rpow_nonneg hδ.le _;nlinarith
    have hsep_le:sep<=min ((c*lam)^(-(1/10:E))) (δ^(-(1/6:E))/2) :=le_min (min_le_left _ _) ((min_le_right _ _).trans ha4_half);exact hsep_le.trans (hminor.trans hspan_le)
  by_cases ht0:t=0
  · rw [show T0.card=0 from ht0,zQal];positivity
  ·
   let q16:ℕ:=(t-1)/16;let embAt:ℕ->ℤ:=fun j=>if hj:j < t then emb ⟨j,hj⟩ else 0
   have hq16_sep:(q16:E)*sep<=(M:E):=by
    have htele:∑ j∈zQa q16,((embAt (16*(j+1))-embAt (16*j):ℤ):E) = ((embAt (16*q16)-embAt 0:ℤ):E):=by
      have hgen:∀ k:ℕ,∑ j∈zQa k,((embAt (16*(j+1))-embAt (16*j):ℤ):E) = ((embAt (16*k)-embAt 0:ℤ):E):=by
       intro k
       induction k with
       | zero=>simp
       | succ k ih =>
         rw [sum_range_succ,ih];push_cast;ring
      exact hgen q16
    have hspan:((embAt (16*q16)-embAt 0:ℤ):E)<=(M:E):=by
      have hq_lt:16*q16 < t:=by dsimp [q16,t];omega
      have h0_lt:0 < t:=by omega
      have hhi:=(zQf.mp (zMj.mp
       (zMj.mp (zQb T0 rfl ⟨16*q16,hq_lt⟩)).1).1).2
      have hlo:=(zQf.mp (zMj.mp
       (zMj.mp (zQb T0 rfl ⟨0,h0_lt⟩)).1).1).1
      have h1:embAt (16*q16)=emb ⟨16*q16,hq_lt⟩:=dif_pos hq_lt;have h2:embAt 0=emb ⟨0,h0_lt⟩:=dif_pos h0_lt;have hle:embAt (16*q16)-embAt 0<=(M:ℤ):=by rw [h1,h2];dsimp [emb];omega
      exact_mod_cast hle
    calc
      (q16:E)*sep=∑ _j∈zQa q16,sep:=by simp
      _ <= ∑ j∈zQa q16,((embAt (16*(j+1))-embAt (16*j):ℤ):E):=by
       apply zMl;intro j hj;have hj':=zQh.mp hj;have h1:16*j+16 < t:=by dsimp [q16,t] at hj' ⊢;omega
       have h2:16*j < t:=by omega
       have h3:16*(j+1)=16*j+16:=by ring
       have hstep:=hstep16 (16*j) h1;have he1:embAt (16*(j+1))=emb ⟨16*j+16,h1⟩:=by rw [h3];exact dif_pos h1
       have he2:embAt (16*j)=emb ⟨16*j,h2⟩:=dif_pos h2;rw [he1,he2];exact hstep
      _ = ((embAt (16*q16)-embAt 0:ℤ):E):=htele
      _ <= (M:E):=hspan
   have hq16_le:(q16:E)<=(M:E)*(c*lam)^(1/10:E) + a4^(1/6:E)*(M:E)*δ^(1/6:E):=by
    have hinv:sep⁻¹<=(c*lam)^(1/10:E)+a4^(1/6:E)*δ^(1/6:E):=by
      rcases min_cases ((c*lam)^(-(1/10:E))) (a4^(-(1/6:E))*δ^(-(1/6:E))) with
       ⟨hmin,_⟩ | ⟨hmin,_⟩
      ·
       rw [show sep=(c*lam)^(-(1/10:E)) from hmin,rpow_neg (by positivity),inv_inv];linarith [zMq (rpow_nonneg ha4_pos.le (1/6:E)) (rpow_nonneg hδ.le (1/6:E))]
      ·
       rw [show sep=a4^(-(1/6:E))*δ^(-(1/6:E)) from hmin,mul_inv,rpow_neg ha4_pos.le,rpow_neg hδ.le,inv_inv,inv_inv];linarith [rpow_nonneg (by positivity:(0:E)<=c*lam) (1/10:E)]
    have h1:(q16:E)<=(M:E)*sep⁻¹:=by rw [← div_eq_mul_inv,le_div_iff₀ hsep_pos];exact hq16_sep
    have h2:(M:E)*sep⁻¹<=(M:E)*((c*lam)^(1/10:E)+a4^(1/6:E)*δ^(1/6:E)) :=zMa hinv (zQg M);linarith
   have ht_le:(T0.card:E)<=16*(q16:E)+16:=by
    have:t<=16*q16+16:=by dsimp [q16,t];omega
    exact_mod_cast this
   linarith
 have hS_cast:(S.card:E)=(S0.card:E)+(T0.card:E):=by exact_mod_cast hS_split
 have hM_nn:(0:E)<=(M:E):=zQg M;have hδ16_nn:0<=δ^(1/6:E):=rpow_nonneg hδ.le _;have hlam10_nn:0<=lam^(1/10:E):=rpow_nonneg hlam.le _;have hdl_nn:0<=(δ/lam)^(1/4:E):=rpow_nonneg (by positivity) _
 have ht1:16*(M:E)*(c*lam)^(1/10:E)<=16*c*((M:E)*lam^(1/10:E)):=by
  have:=zMa hcl_rpow (zMq (by norm_num:(0:E)<=16) hM_nn)
  linarith
 have ht2:48*a4^(1/6:E)*(M:E)*δ^(1/6:E) ≤ 1536*c*((M:E)*δ^(1/6:E)):=by
  have:=zMb ha4_rpow (zMq hM_nn hδ16_nn)
  linarith
 have hS_sum:(S.card:E)<=16*c*((M:E)*lam^(1/10:E)) + 1536*c*((M:E)*δ^(1/6:E))+256*(δ/lam)^(1/4:E)+16:=by linarith
 have hc_pos:0<=c:=by linarith
 nlinarith [zMq hc_pos (zMq hM_nn hlam10_nn),zMq hc_pos (zMq hM_nn hδ16_nn),zMq hc_pos hdl_nn]
theorem zZbz {v D H:ℕ} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hH_le:4*H<=D^2) :
  (((zQd (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
    ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))).card:E) ≤
   3*10^5 * ((v:E)^(1/10:E)*(D:E)^(2/5:E) + (D:E)^(2/3:E)*(H:E)^(1/6:E) + (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)+1):=by
 classical
 let f:E->E:=fun u=>(v:E)/u^2;let δ:E:=(H:E)/(D:E)^2;let lam:E:=120*(v:E)/(2*(D:E))^6;let c:E:=64;have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 have hδ:0 < δ:=by positivity
 have hδ_le:δ<=1/4:=by
  dsimp [δ];rw [div_le_div_iff₀ (sq_pos_of_pos hDR) (by norm_num)]
  have:4*(H:E)<=(D:E)^2:=by exact_mod_cast hH_le
  linarith
 have hlam:0 < lam:=by positivity
 have hcd:∀ t∈Icc (D:E) (2*(D:E)),ContDiffAt E 4 f t:=by
  intro t ht;have ht_ne:t≠0:=by linarith [ht.1]
  exact zZbf (v:E) 2 4 ht_ne
 have hder_lo:∀ t∈Icc (D:E) (2*(D:E)),lam ≤ |iteratedDeriv 4 f t|:=by
  intro t ht;have ht_pos:0 < t:=lt_of_lt_of_le hDR ht.1;rw [zZaL (v:E) ht_pos,abs_of_pos (by positivity)];dsimp [lam];exact zMc (by positivity) (pow_pos ht_pos 6) (pow_le_pow_left₀ ht_pos.le ht.2 6)
 have hder_hi:∀ t∈Icc (D:E) (2*(D:E)),|iteratedDeriv 4 f t| ≤ c*lam:=by
  intro t ht;have ht_pos:0 < t:=lt_of_lt_of_le hDR ht.1;rw [zZaL (v:E) ht_pos,abs_of_pos (by positivity)];have hcl:c*lam=120*(v:E)/(D:E)^6:=by dsimp [c,lam];field_simp [hDR.ne'];ring
  rw [hcl];exact zMc (by positivity) (pow_pos hDR 6) (pow_le_pow_left₀ hDR.le ht.1 6)
 have hsub:(zQd (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
    ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))⊆zZB f D δ:=by
  intro d hd;rcases zMj.mp hd with ⟨hd_icc,m,hm⟩;refine zMj.mpr ⟨hd_icc,?_⟩;have hd_ge:(D:E)<=(d:E):=by exact_mod_cast (zQf.mp hd_icc).1
  have hd_pos:(0:E) < (d:E):=lt_of_lt_of_le hDR hd_ge
  have hdiff:|f (d:E)-(m:E)| < δ:=by
   have heq:f (d:E)-(m:E)=((v:E)-(m:E)*(d:E)^2)/(d:E)^2:=by dsimp [f];field_simp [hd_pos.ne']
   rw [heq,abs_div,abs_of_pos (sq_pos_of_pos hd_pos)]
   calc
    |((v:E)-(m:E)*(d:E)^2)| / (d:E)^2
       < (H:E)/(d:E)^2:=div_lt_div_of_pos_right hm (sq_pos_of_pos hd_pos)
    _ <= (H:E)/(D:E)^2:=zMc hHR.le (sq_pos_of_pos hDR)
       (pow_le_pow_left₀ hDR.le hd_ge 2)
  have hrm:round (f (d:E))=m:=zZbh (lt_of_lt_of_le hdiff (by linarith));rwa [hrm]
 have hcard_le:(((zQd (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
    ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))).card:E) ≤
   ((zZB f D δ).card:E):=by exact_mod_cast zQi hsub
 have hHS:=zZct hD hδ hδ_le hlam (by norm_num:(1:E)<=c) hcd hder_lo hder_hi
 have ht1:(D:E)*lam^(1/10:E)<=2*(v:E)^(1/10:E)*(D:E)^(2/5:E):=by
  have hlam_eq:lam=(120/64:E)*((v:E)/(D:E)^6):=by dsimp [lam];ring
  rw [hlam_eq,mul_rpow (by positivity) (by positivity),div_rpow hvR.le (by positivity),← zMf (D:E) 6,← rpow_mul hDR.le]
  have hconst:(120/64:E)^(1/10:E)<=2:=by
   calc
    (120/64:E)^(1/10:E)<=(2:E)^(1/10:E) :=rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ <= (2:E)^(1:E):=zMe (by norm_num) (by norm_num)
    _ = 2:=rpow_one 2
  have hDpow:(D:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E))) = (v:E)^(1/10:E)*(D:E)^(2/5:E):=by
   have h1:(D:E)/(D:E)^((6:E)*(1/10:E))=(D:E)^(2/5:E):=by
    rw [div_eq_mul_inv,← rpow_neg hDR.le]
    conv_lhs=>arg 1;rw [← rpow_one (D:E)]
    rw [← zMg hDR];norm_num
   calc
    (D:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E)))
       = (v:E)^(1/10:E)*((D:E)/(D:E)^((6:E)*(1/10:E))):=by ring
    _ = (v:E)^(1/10:E)*(D:E)^(2/5:E):=by rw [h1]
  calc
   (D:E)*((120/64:E)^(1/10:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E))))
      = (120/64:E)^(1/10:E)*((D:E)*((v:E)^(1/10:E)/(D:E)^((6:E)*(1/10:E)))):=by ring
   _ = (120/64:E)^(1/10:E)*((v:E)^(1/10:E)*(D:E)^(2/5:E)):=by rw [hDpow]
   _ <= 2*((v:E)^(1/10:E)*(D:E)^(2/5:E)) :=zMb hconst (by positivity)
   _ = 2*(v:E)^(1/10:E)*(D:E)^(2/5:E):=by ring
 have ht2:(D:E)*δ^(1/6:E)=(D:E)^(2/3:E)*(H:E)^(1/6:E):=by
  dsimp [δ];rw [div_rpow hHR.le (by positivity),← zMf (D:E) 2,← rpow_mul hDR.le]
  have h1:(D:E)/(D:E)^((2:E)*(1/6:E))=(D:E)^(2/3:E):=by
   rw [div_eq_mul_inv,← rpow_neg hDR.le]
   conv_lhs=>arg 1;rw [← rpow_one (D:E)]
   rw [← zMg hDR];norm_num
  calc
   (D:E)*((H:E)^(1/6:E)/(D:E)^((2:E)*(1/6:E)))
      = ((D:E)/(D:E)^((2:E)*(1/6:E)))*(H:E)^(1/6:E):=by ring
   _ = (D:E)^(2/3:E)*(H:E)^(1/6:E):=by rw [h1]
 have ht3:(δ/lam)^(1/4:E)<=(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=by
  have hdl:δ/lam=(64/120:E)*((H:E)*(D:E)^4/(v:E)):=by dsimp [δ,lam];field_simp [hDR.ne',hvR.ne'];ring
  rw [hdl,mul_rpow (by positivity) (by positivity),div_rpow (by positivity) hvR.le,mul_rpow hHR.le (by positivity),← zMf (D:E) 4,← rpow_mul hDR.le];norm_num
  have hconst:(8/15:E)^(1/4:E)<=1:=by
   calc
    (8/15:E)^(1/4:E)<=(1:E)^(1/4:E) :=rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 1:=zQbY _
  have hterm_nn:0<=(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=by positivity
  calc
   (8/15:E)^(1/4:E)*((H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E))
      ≤ 1*((H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)) :=
    zMb hconst hterm_nn
   _ = (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=one_mul _
 have hconst_le:2000*c*((D:E)*lam^(1/10:E)+(D:E)*δ^(1/6:E) + (δ/lam)^(1/4:E)+1) ≤ 3*10^5*((v:E)^(1/10:E)*(D:E)^(2/5:E) + (D:E)^(2/3:E)*(H:E)^(1/6:E) + (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)+1):=by
  have hvD_nn:0<=(v:E)^(1/10:E)*(D:E)^(2/5:E):=by positivity
  have hDH_nn:0<=(D:E)^(2/3:E)*(H:E)^(1/6:E):=by positivity
  have hHDv_nn:0<=(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E):=by positivity
  dsimp [c];linarith
 exact hcard_le.trans (hHS.trans hconst_le)
end
lemma zZby (S:Finset ℕ) (hS:∀ p∈S,Nat.Prime p) :
  ∑ p∈S,(1:E)/(p:E)^2 < 1/2:=by
 let S_small:=S.filter (fun p=>p<=7);let S_big:=S.filter (fun p=>7 < p)
 have hsplit:∑ p∈S,(1:E)/(p:E)^2 = (∑ p∈S_small,(1:E)/(p:E)^2)+(∑ p∈S_big,(1:E)/(p:E)^2):=by
  rw [← zQA S (fun p=>p<=7)];congr 1;apply zMi _ (fun _ _=>rfl);ext p;simp [S_big]
 have hsmall_sub:S_small⊆({2,3,5,7}:Finset ℕ):=by
  intro p hp;have hfl:=zMj.mp hp;have hpr:=hS p hfl.1;have hle:=hfl.2
  interval_cases p <;> first | decide | (exfalso;revert hpr;decide)
 have hsmall_le:∑ p∈S_small,(1:E)/(p:E)^2 ≤ 1/4+1/9+1/25+1/49:=by
  calc
   ∑ p∈S_small,(1:E)/(p:E)^2
     ≤ ∑ p∈({2,3,5,7}:Finset ℕ),(1:E)/(p:E)^2 :=
    zQu hsmall_sub (fun _ _ _=>by positivity)
   _ = 1/4+1/9+1/25+1/49:=by norm_num
 have hbig_le:∑ p∈S_big,(1:E)/(p:E)^2<=1/14:=by
  by_cases hne:S_big.Nonempty
  ·
   let N:=S_big.max' hne;let odds:Finset ℕ:=(zQd 4 (N/2)).image (fun k=>2*k+1)
   have hbig_sub:S_big⊆odds:=by
    intro p hp;have hfl:=zMj.mp hp;have hpr:=hS p hfl.1
    have hodd:p % 2=1:=by
     rcases hpr.eq_two_or_odd with rfl | h
     · omega
     · exact h
    have hleN:p<=N:=zQaf S_big p hp;refine zQc.mpr ⟨p/2,zQf.mpr ⟨by omega,by omega⟩,by omega⟩
   have hsum1:∑ p∈S_big,(1:E)/(p:E)^2<=∑ p∈odds,(1:E)/(p:E)^2 :=zQu hbig_sub (fun _ _ _=>by positivity);have hinj:zQI (fun k:ℕ=>2*k+1):=fun a b h=>by dsimp only at h;omega
   have hsum2:∑ p∈odds,(1:E)/(p:E)^2 = ∑ k∈zQd 4 (N/2),(1:E)/((2*k+1:ℕ):E)^2 :=zQbd (fun a _ b _ h=>hinj h)
   have htele_step:∀ k∈zQd 4 (N/2),(1:E)/((2*k+1:ℕ):E)^2 ≤ (1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)):=by
    intro k hk;have hk4:(4:E)<=(k:E):=by exact_mod_cast (zQf.mp hk).1
    have h1:(0:E) < 2*(k:E)-1:=by linarith
    have h2:(0:E) < 2*(k:E)+1:=by linarith
    have hrhs:(1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)) = 1/((2*(k:E)-1)*(2*(k:E)+1)):=by field_simp [h1.ne',h2.ne'];ring
    rw [hrhs];push_cast;exact zMc (by norm_num) (by positivity) (by nlinarith)
   have htele_sum:∀ m:ℕ,4<=m → ∑ k∈zQd 4 m,(1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)) = (1/2:E)*(1/7-1/(2*(m:E)+1)):=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>norm_num
    | succ n hn ih =>
     have hIcc:zQd 4 (n+1)=insert (n+1) (zQd 4 n):=by ext x;simp only [zQf,zQat];omega
     rw [hIcc,Finset.sum_insert (by simp),ih];push_cast;ring
   have hN4:4<=N/2:=by
    rcases hne with ⟨p,hp⟩;have hle:=zQaf S_big p hp;have hgt:=(zMj.mp hp).2;omega
   have hsum3:∑ k∈zQd 4 (N/2),(1:E)/((2*k+1:ℕ):E)^2 ≤ (1/2:E)*(1/7-1/(2*((N/2:ℕ):E)+1)):=by
    calc
     _ <= ∑ k∈zQd 4 (N/2),(1/2:E)*(1/(2*(k:E)-1)-1/(2*(k:E)+1)) :=zMl htele_step
     _ = (1/2:E)*(1/7-1/(2*((N/2:ℕ):E)+1)):=htele_sum (N/2) hN4
   have hpos_last:(0:E)<=1/(2*((N/2:ℕ):E)+1):=by positivity
   linarith
  ·
   rw [zQq.mp hne,zQaG];norm_num
 linarith
lemma zZaJ (v H d:ℕ) (hd:0 < d) :
  (((zQs 0 H).filter (fun j=>d∣v+j)).card:E)<=(H:E)/(d:E)+1:=by
 let S:=(zQs 0 H).filter (fun j=>d∣v+j)
 by_cases hne:S.Nonempty
 ·
  let j0:=S.min' hne;have hj0_mem:j0∈S:=zQaC S hne;have hj0_dvd:d∣v+j0:=(zMj.mp hj0_mem).2;let f:ℕ->ℕ:=fun j=>(j-j0)/d
  have hf_inj:Set.InjOn f S:=by
   intro a ha b hb heq;have ha_ge:j0<=a:=zQR S a ha;have hb_ge:j0<=b:=zQR S b hb
   have ha_dvd:d∣a-j0:=by
    have h1:d∣v+a:=(zMj.mp ha).2
    have:v+a=(v+j0)+(a-j0):=by omega
    exact (zQae hj0_dvd).mp (this ▸ h1)
   have hb_dvd:d∣b-j0:=by
    have h1:d∣v+b:=(zMj.mp hb).2
    have:v+b=(v+j0)+(b-j0):=by omega
    exact (zQae hj0_dvd).mp (this ▸ h1)
   have h1:d*f a=a-j0:=zQn ha_dvd;have h2:d*f b=b-j0:=zQn hb_dvd;rw [heq] at h1;omega
  have hf_sub:S.image f⊆zQa (H/d+1):=by
   intro y hy;rcases zQc.mp hy with ⟨j,hj,rfl⟩;have hj_lt:j < H:=(zQp.mp (zMj.mp hj).1).2;rw [zQh]
   have:(j-j0)/d<=H/d:=zQbz (by omega)
   dsimp [f];omega
  have hcard:S.card<=H/d+1:=by
   calc
    S.card=(S.image f).card:=(zQy.mpr hf_inj).symm
    _ <= (zQa (H/d+1)).card:=zQi hf_sub
    _ = H/d+1:=card_range _
  have hdR:(0:E) < (d:E):=by exact_mod_cast hd
  have hdiv:((H/d:ℕ):E)<=(H:E)/(d:E):=by
   rw [le_div_iff₀ hdR];exact_mod_cast zQaA H d
  have hcast:(S.card:E)<=((H/d:ℕ):E)+1:=by exact_mod_cast hcard
  linarith
 ·
  change (S.card:E)<=(H:E)/(d:E)+1;rw [zQq.mp hne,zQV,zQal];positivity
lemma zZab (v H:ℕ) (hH:16<=H) :
  (((zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)).card:E) <
   (3/4:E)*(H:E):=by
 let P:=(zQa (H/4)).filter Nat.Prime
 have hsub:(zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j) ⊆
   P.biUnion (fun p=>(zQs 0 H).filter (fun j=>p^2∣v+j)):=by
  intro j hj;rcases zMj.mp hj with ⟨hjIoo,p,hp_lt,hp_pr,hp_dvd⟩;exact zQk.mpr ⟨p,zMj.mpr ⟨zQh.mpr hp_lt,hp_pr⟩,zMj.mpr ⟨hjIoo,hp_dvd⟩⟩
 have h1:(((zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)).card:E) ≤ ∑ p∈P,(((zQs 0 H).filter (fun j=>p^2∣v+j)).card:E):=by
  have hnat:=(zQi hsub).trans zQD;exact_mod_cast hnat
 have h2:∑ p∈P,(((zQs 0 H).filter (fun j=>p^2∣v+j)).card:E) ≤ ∑ p∈P,((H:E)/(p:E)^2+1):=by
  apply zMl;intro p hp;have hp_pos:0 < p^2:=pow_pos (zMj.mp hp).2.pos 2;have h:=zZaJ v H (p^2) hp_pos;simpa [zQbR] using h
 have h3:∑ p∈P,((H:E)/(p:E)^2+1) = (H:E)*(∑ p∈P,(1:E)/(p:E)^2)+(P.card:E):=by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,zQz];congr 1;apply zMi rfl;intro p _;ring
 have hsum_half:∑ p∈P,(1:E)/(p:E)^2 < 1/2 :=zZby P (fun p hp=>(zMj.mp hp).2)
 have hP_card:(P.card:E)<=(H:E)/4:=by
  have hnat:P.card<=H/4:=by
   calc
    P.card<=(zQa (H/4)).card:=zQm _ _
    _ = H/4:=card_range _
  have hdiv:((H/4:ℕ):E)<=(H:E)/4:=by
   rw [le_div_iff₀ (by norm_num:(0:E) < 4)];exact_mod_cast zQaA H 4
  exact (by exact_mod_cast hnat:(P.card:E)<=((H/4:ℕ):E)).trans hdiv
 have hH_pos:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
 have hmul:(H:E)*(∑ p∈P,(1:E)/(p:E)^2) < (H:E)*(1/2) :=mul_lt_mul_of_pos_left hsum_half hH_pos;linarith
lemma zZbd (v H:ℕ) (hH:16<=H) (hvH:v+H<=(H/4)^2) :
  ∃ j∈zQs 0 H,Squarefree (v+j):=by
 by_contra hnone
 push Not at hnone
 have hcover:zQs 0 H ⊆
   (zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j):=by
  intro j hj;refine zMj.mpr ⟨hj,?_⟩;have hj_pos:0 < j:=(zQp.mp hj).1;have hj_lt:j < H:=(zQp.mp hj).2;have hnsq:=hnone j hj;rw [zQT] at hnsq
  push Not at hnsq
  obtain ⟨p,hp_pr,hp_dvd⟩:=hnsq;have hp_sq_dvd:p^2∣v+j:=by simpa [sq] using hp_dvd
  have hp_le:p^2<=v+j:=zQM (by omega) hp_sq_dvd
  have hp_lt:p < H/4:=by
   by_contra hge
   have:(H/4)^2<=p^2:=zQB (by omega) 2
   omega
  exact ⟨p,hp_lt,hp_pr,hp_sq_dvd⟩
 have hcard_le:((zQs 0 H).card:E) ≤ (((zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)).card:E):=by exact_mod_cast zQi hcover
 have hIoo_card:((zQs 0 H).card:E)=(H:E)-1:=by
  rw [zQbB,zQbO]
  have:(1:ℕ)<=H:=by omega
  rw [zQaB this,zQaP]
 have hlt:=zZab v H hH;have hHR:(16:E)<=(H:E):=by exact_mod_cast hH
 linarith
def zZe (v H D:ℕ):Finset ℕ :=(zQx D (2*D)).filter (fun p=>Nat.Prime p/\∃ j∈zQs 0 H,p^2∣v+j)
lemma zZaO (v H D:ℕ) (hDH:H<=D^2) :
  ((zQs 0 H).filter (fun j=>∃ p∈zQx D (2*D),Nat.Prime p/\p^2∣v+j)).card ≤ (zZe v H D).card:=by
 classical
 let J:=(zQs 0 H).filter (fun j=>∃ p∈zQx D (2*D),Nat.Prime p/\p^2∣v+j)
 have hex:∀ j∈J,∃ p∈zZe v H D,p^2∣v+j:=by
  intro j hj;rcases zMj.mp hj with ⟨hjIoo,p,hpIco,hpPr,hpDvd⟩;exact ⟨p,zMj.mpr ⟨hpIco,hpPr,j,hjIoo,hpDvd⟩,hpDvd⟩
 let g:ℕ->ℕ:=fun j=>if h:j∈J then Classical.choose (hex j h) else 0
 have hg_mem:∀ j∈J,g j∈zZe v H D:=by
  intro j hj;simp only [g,hj,↓reduceDIte];exact (Classical.choose_spec (hex j hj)).1
 have hg_dvd:∀ j∈J,(g j)^2∣v+j:=by
  intro j hj;simp only [g,hj,↓reduceDIte];exact (Classical.choose_spec (hex j hj)).2
 have hg_inj:Set.InjOn g J:=by
  intro a ha b hb heq;set p:=g a;have hp_mem:p∈zZe v H D:=hg_mem a ha;have hp_ge:D<=p:=(zQe.mp (zMj.mp hp_mem).1).1;have hp_sq_ge:H<=p^2:=hDH.trans (zQB hp_ge 2);have ha_dvd:p^2∣v+a:=hg_dvd a ha
  have hb_dvd:p^2∣v+b:=heq ▸ hg_dvd b hb;have ha_Ioo:=zQp.mp (zMj.mp ha).1;have hb_Ioo:=zQp.mp (zMj.mp hb).1;rcases le_total a b with hab | hba
  ·
   have hsub:p^2∣b-a:=by
    have:v+b=(v+a)+(b-a):=by omega
    exact (zQae ha_dvd).mp (this ▸ hb_dvd)
   have hlt:b-a < p^2:=by omega
   have h0:b-a=0:=by
    by_contra hne
    exact not_le_of_gt hlt (zQM (zQN hne) hsub)
   omega
  ·
   have hsub:p^2∣a-b:=by
    have:v+a=(v+b)+(a-b):=by omega
    exact (zQae hb_dvd).mp (this ▸ ha_dvd)
   have hlt:a-b < p^2:=by omega
   have h0:a-b=0:=by
    by_contra hne
    exact not_le_of_gt hlt (zQM (zQN hne) hsub)
   omega
 calc
  J.card=(J.image g).card:=(zQy.mpr hg_inj).symm
  _ <= (zZe v H D).card:=zQi (Finset.image_subset_iff.mpr hg_mem)
lemma zZaw {v H D:ℕ} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hH_le:4*H<=D^2) :
  ((zZe v H D).card:E) ≤ 3*10^5 * ((v:E)^(1/10:E)*(D:E)^(2/5:E) + (D:E)^(2/3:E)*(H:E)^(1/6:E) + (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)+1):=by
 classical
 let target:=(zQd (D:ℤ) (2*(D:ℤ))).filter (fun (d:ℤ) =>
  ∃ m:ℤ,|((v:E)-(m:E)*(d:E)^2)| < (H:E))
 have hsub:(zZe v H D).image (fun p:ℕ=>(p:ℤ))⊆target:=by
  intro d hd;rcases zQc.mp hd with ⟨p,hp,rfl⟩;rcases zMj.mp hp with ⟨hpIco,_,j,hjIoo,m,hm⟩;have hp_bounds:=zQe.mp hpIco;have hj_bounds:=zQp.mp hjIoo
  refine zMj.mpr ⟨zQf.mpr ⟨by omega,by omega⟩,(m:ℤ),?_⟩
  have heq:(v:E)-(m:E)*(p:E)^2=-(j:E):=by
   have:(v:E)+(j:E)=(p:E)^2*(m:E):=by exact_mod_cast hm
   linarith
  push_cast;rw [heq,abs_neg,abs_of_pos (by exact_mod_cast hj_bounds.1)];exact_mod_cast hj_bounds.2
 have hcard:((zZe v H D).card:E)<=(target.card:E):=by
  have h1:(zZe v H D).card=((zZe v H D).image (fun p:ℕ=>(p:ℤ))).card :=(zQl _ Nat.cast_injective).symm;exact_mod_cast h1 ▸ zQi hsub
 exact hcard.trans (zZbz hv hD hH hH_le)
lemma zZbe (p a:E) (hp:p≠0) (hpa:p+a≠0) :
  -(2*p-a)/p^2+(2*p+3*a)/(p+a)^2=a^3/(p^2*(p+a)^2):=by
 field_simp [hp,hpa];ring
lemma zZbB {v H D:ℕ} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hHD:14*H < D) (hvD:8*(v+H) < D^3) :
  ((zZe v H D).card:E)<=(2*(v:E)/(D:E))^(1/3:E)+1:=by
 let S:=zZe v H D;let t:=S.card
 by_cases ht:t<=1
 ·
  have:(S.card:E)<=1:=by exact_mod_cast ht
  linarith [rpow_nonneg (by positivity:(0:E)<=2*(v:E)/(D:E)) (1/3:E)]
 ·
  let emb:=S.orderEmbOfFin rfl;have hvR:(0:E) < (v:E):=by exact_mod_cast hv
  have hDR:(0:E) < (D:E):=by exact_mod_cast hD
  have hgap:∀ i:ℕ,(hi:i+1 < t) → ((D:E)^4/(2*(v:E)))^(1/3:E) ≤ ((emb ⟨i+1,hi⟩:E)-(emb ⟨i,by omega⟩:E)):=by
   intro i hi;set p1:ℕ:=emb ⟨i,by omega⟩;set p2:ℕ:=emb ⟨i+1,hi⟩;have hp1_mem:p1∈S:=zQb S rfl ⟨i,by omega⟩;have hp2_mem:p2∈S:=zQb S rfl ⟨i+1,hi⟩;have hp1_lt:p1 < p2:=emb.strictMono (by show i < i+1;omega);set a:ℕ:=p2-p1
   have ha_pos:0 < a:=by omega
   have hp2_eq:p2=p1+a:=by omega
   rcases zMj.mp hp1_mem with ⟨hp1_ico,hp1_pr,j1,hj1_ioo,m1,hm1⟩;rcases zMj.mp hp2_mem with ⟨hp2_ico,_,j2,hj2_ioo,m2,hm2⟩;have hp1_ge:D<=p1:=(zQe.mp hp1_ico).1;have hp2_lt:p2 < 2*D:=(zQe.mp hp2_ico).2
   have ha_lt_p1:a < p1:=by omega
   let I:ℤ:=-((2*(p1:ℤ)-(a:ℤ))*(m1:ℤ))+(2*(p1:ℤ)+3*(a:ℤ))*(m2:ℤ)
   have hI_ne:I≠0:=by
    intro hI0
    have hdvd_Z:(p1:ℤ)∣(a:ℤ)*((m1:ℤ)+3*(m2:ℤ)):=by
     refine ⟨2*((m1:ℤ)-(m2:ℤ)),?_⟩;dsimp [I] at hI0;linarith
    have hdvd_N:p1∣a*(m1+3*m2):=by
     have:((p1:ℕ):ℤ)∣((a*(m1+3*m2):ℕ):ℤ):=by push_cast;exact hdvd_Z
     exact zQbZ.mp this
    rcases hp1_pr.dvd_mul.mp hdvd_N with hpa | hpm
    · exact not_le_of_gt ha_lt_p1 (zQM ha_pos hpa)
    ·
     have hm1_pos:0 < m1:=by
      by_contra h0;simp only [Nat.not_lt,Nat.le_zero] at h0
      rw [h0,mul_zero] at hm1;have:=(zQp.mp hj1_ioo).1;omega
     have hm1_le:m1*D^2<=v+H:=by
      calc
       m1*D^2<=m1*p1^2:=zQE m1 (zQB hp1_ge 2)
       _ = p1^2*m1:=mul_comm _ _
       _ = v+j1:=hm1.symm
       _ <= v+H:=by have:=(zQp.mp hj1_ioo).2;omega
     have hm2_le:m2*D^2<=v+H:=by
      calc
       m2*D^2<=m2*p2^2:=zQE m2 (zQB (by omega) 2)
       _ = p2^2*m2:=mul_comm _ _
       _ = v+j2:=hm2.symm
       _ <= v+H:=by have:=(zQp.mp hj2_ioo).2;omega
     have hsum_lt:m1+3*m2 < p1:=by
      have hmul:(m1+3*m2)*D^2<=4*(v+H):=by nlinarith
      have hltD:(m1+3*m2)*D^2 < D*D^2:=by
       calc
        (m1+3*m2)*D^2<=4*(v+H):=hmul
        _ < D^3:=by omega
        _ = D*D^2:=by ring
      have hlt1:m1+3*m2 < D:=Nat.lt_of_mul_lt_mul_right hltD;omega
     exact not_le_of_gt hsum_lt (zQM (by omega) hpm)
   have hI_ge1:(1:E) ≤ |(I:E)|:=by
    have:(1:ℤ) ≤ |I|:=zQap hI_ne
    exact_mod_cast this
   have hp1R_pos:(0:E) < (p1:E):=by exact_mod_cast (show 0 < p1 by omega)
   have hp2R_pos:(0:E) < (p2:E):=by exact_mod_cast (show 0 < p2 by omega)
   have hp2R_eq:(p2:E)=(p1:E)+(a:E):=by exact_mod_cast hp2_eq
   have hm1R:(m1:E)=((v:E)+(j1:E))/(p1:E)^2:=by
    have h:(v:E)+(j1:E)=(p1:E)^2*(m1:E):=by exact_mod_cast hm1
    field_simp [hp1R_pos.ne'];linarith
   have hm2R:(m2:E)=((v:E)+(j2:E))/((p1:E)+(a:E))^2:=by
    have h:(v:E)+(j2:E)=((p1:E)+(a:E))^2*(m2:E):=by rw [← hp2R_eq];exact_mod_cast hm2
    field_simp [(hp2R_eq ▸ hp2R_pos).ne'];linarith
   have hI_decomp:(I:E) = (v:E)*(a:E)^3/((p1:E)^2*((p1:E)+(a:E))^2) + (-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2 + (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2):=by
    have hcastI:(I:E)=-(2*(p1:E)-(a:E))*(m1:E) + (2*(p1:E)+3*(a:E))*(m2:E):=by dsimp [I];push_cast;ring
    rw [hcastI,hm1R,hm2R];have hid:=zZbe (p1:E) (a:E) hp1R_pos.ne' (hp2R_eq ▸ hp2R_pos).ne';have hmul:=congrArg (fun z=>(v:E)*z) hid;ring_nf at hmul ⊢;linarith
   have hmain_le:|(v:E)*(a:E)^3/((p1:E)^2*((p1:E)+(a:E))^2)| ≤ (v:E)*(a:E)^3/(D:E)^4:=by
    rw [zMh (by positivity)];have hp1D:(D:E)<=(p1:E):=by exact_mod_cast hp1_ge
    have hp2D:(D:E)<=(p1:E)+(a:E):=by rw [← hp2R_eq];exact_mod_cast (show D<=p2 by omega)
    have hden:(D:E)^4<=(p1:E)^2*((p1:E)+(a:E))^2:=by
     calc
      (D:E)^4=(D:E)^2*(D:E)^2:=by ring
      _ <= (p1:E)^2*((p1:E)+(a:E))^2 :=mul_le_mul (pow_le_pow_left₀ hDR.le hp1D 2) (pow_le_pow_left₀ hDR.le hp2D 2) (by positivity) (by positivity)
    exact zMc (by positivity) (pow_pos hDR 4) hden
   have herr_lt:|-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2 + (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2| < 1/2:=by
    have hp1D:(D:E)<=(p1:E):=by exact_mod_cast hp1_ge
    have ha_le:(a:E)<=(p1:E):=by exact_mod_cast ha_lt_p1.le
    have hj1_le:(j1:E)<=(H:E):=by exact_mod_cast (zQp.mp hj1_ioo).2.le
    have hj2_le:(j2:E)<=(H:E):=by exact_mod_cast (zQp.mp hj2_ioo).2.le
    have ht1:|-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2| ≤ 2*(H:E)/(D:E):=by
     rw [abs_div,abs_mul,abs_neg,zMh (by linarith),zMh (zQg j1),abs_of_pos (sq_pos_of_pos hp1R_pos)]
     calc
      (2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2
        ≤ (2*(p1:E))*(H:E)/(p1:E)^2:=by
       apply zMd _ (sq_nonneg _);exact mul_le_mul (by linarith [(zQg a:(0:E)<=(a:E))]) hj1_le (zQg j1) (by positivity)
      _ = 2*(H:E)/(p1:E):=by field_simp [hp1R_pos.ne']
      _ <= 2*(H:E)/(D:E):=zMc (by positivity) hDR hp1D
    have ht2:|(2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2| ≤ 5*(H:E)/(D:E):=by
     rw [abs_div,abs_mul,zMh (by positivity),zMh (zQg j2),abs_of_pos (sq_pos_of_pos (by positivity))]
     calc
      (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2
        ≤ (5*(p1:E))*(H:E)/(p1:E)^2:=by
       have hnum:(2*(p1:E)+3*(a:E))*(j2:E)<=(5*(p1:E))*(H:E) :=mul_le_mul (by linarith) hj2_le (zQg j2) (by positivity);have hden:(p1:E)^2<=((p1:E)+(a:E))^2 :=pow_le_pow_left₀ hp1R_pos.le (by linarith [(zQg a:(0:E)<=(a:E))]) 2
       calc
        (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2
          ≤ (5*(p1:E))*(H:E)/((p1:E)+(a:E))^2 :=
         zMd hnum (by positivity)
        _ <= (5*(p1:E))*(H:E)/(p1:E)^2 :=zMc (by positivity) (sq_pos_of_pos hp1R_pos) hden
      _ = 5*(H:E)/(p1:E):=by field_simp [hp1R_pos.ne']
      _ <= 5*(H:E)/(D:E):=zMc (by positivity) hDR hp1D
    have h7HD:7*(H:E)/(D:E) < 1/2:=by
     rw [div_lt_div_iff₀ hDR (by norm_num)]
     have:14*(H:E) < (D:E):=by exact_mod_cast hHD
     linarith
    calc
     _ <= |-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2| +
       |(2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2|:=abs_add_le _ _
     _ <= 2*(H:E)/(D:E)+5*(H:E)/(D:E):=add_le_add ht1 ht2
     _ = 7*(H:E)/(D:E):=by ring
     _ < 1/2:=h7HD
   have hmain_ge:1/2<=(v:E)*(a:E)^3/(D:E)^4:=by
    have htri:|(I:E)| ≤ |(v:E)*(a:E)^3/((p1:E)^2*((p1:E)+(a:E))^2)| +
      |-(2*(p1:E)-(a:E))*(j1:E)/(p1:E)^2 + (2*(p1:E)+3*(a:E))*(j2:E)/((p1:E)+(a:E))^2|:=by
     rw [hI_decomp];exact abs_add_le _ _
    linarith
   have ha3:(D:E)^4/(2*(v:E))<=(a:E)^3:=by
    rw [div_le_iff₀ (by positivity)];have h1:=(le_div_iff₀ (pow_pos hDR 4)).mp hmain_ge;linarith
   have hrp:=rpow_le_rpow (by positivity) ha3 (by norm_num:(0:E)<=1/3);rw [← zMf (a:E) 3,← rpow_mul (zQg a)] at hrp;norm_num at hrp;have hdiff:(p2:E)-(p1:E)=(a:E):=by rw [hp2R_eq];ring
   rwa [hdiff]
  let eAt:ℕ->E:=fun i=>if hi:i < t then (emb ⟨i,hi⟩:E) else 0
  have htele:∑ i∈zQa (t-1),(eAt (i+1)-eAt i)=eAt (t-1)-eAt 0:=by
   have hgen:∀ k:ℕ,∑ i∈zQa k,(eAt (i+1)-eAt i)=eAt k-eAt 0:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>rw [sum_range_succ,ih];ring
   exact hgen (t-1)
  have hspan:eAt (t-1)-eAt 0<=(D:E):=by
   have h1:t-1 < t:=by omega
   have h0:0 < t:=by omega
   have hhi:=(zQe.mp (zMj.mp (zQb S rfl ⟨t-1,h1⟩)).1).2;have hlo:=(zQe.mp (zMj.mp (zQb S rfl ⟨0,h0⟩)).1).1;have hhiR:(emb ⟨t-1,h1⟩:E)<=2*(D:E):=by exact_mod_cast hhi.le
   have hloR:(D:E)<=(emb ⟨0,h0⟩:E):=by exact_mod_cast hlo
   rw [show eAt (t-1)=(emb ⟨t-1,h1⟩:E) from dif_pos h1,show eAt 0=(emb ⟨0,h0⟩:E) from dif_pos h0];linarith
  have hprod:((t-1:ℕ):E)*((D:E)^4/(2*(v:E)))^(1/3:E)<=(D:E):=by
   calc
    ((t-1:ℕ):E)*((D:E)^4/(2*(v:E)))^(1/3:E)
      = ∑ _i∈zQa (t-1),((D:E)^4/(2*(v:E)))^(1/3:E):=by simp
    _ <= ∑ i∈zQa (t-1),(eAt (i+1)-eAt i):=by
     apply zMl;intro i hi;have hi_lt:i+1 < t:=by have:=zQh.mp hi;omega
     have hi0:i < t:=by omega
     rw [show eAt (i+1)=(emb ⟨i+1,hi_lt⟩:E) from dif_pos hi_lt,show eAt i=(emb ⟨i,hi0⟩:E) from dif_pos hi0];exact hgap i hi_lt
    _ = eAt (t-1)-eAt 0:=htele
    _ <= (D:E):=hspan
  have hstep_pos:0 < ((D:E)^4/(2*(v:E)))^(1/3:E):=rpow_pos_of_pos (by positivity) _;have ht1_le:((t-1:ℕ):E)<=(D:E)/((D:E)^4/(2*(v:E)))^(1/3:E) :=(le_div_iff₀ hstep_pos).mpr hprod
  have hsimp:(D:E)/((D:E)^4/(2*(v:E)))^(1/3:E) = (2*(v:E)/(D:E))^(1/3:E):=by
   rw [div_rpow (by positivity) (by positivity),div_rpow (by positivity) hDR.le,← zMf (D:E) 4,← rpow_mul hDR.le]
   have hD_pow:(D:E)^(1/3:E)*(D:E)=(D:E)^(((4:ℕ):E)*(1/3:E)):=by
    conv_lhs=>arg 2;rw [← rpow_one (D:E)]
    rw [← zMg hDR];push_cast;norm_num
   field_simp [(rpow_pos_of_pos (by positivity:(0:E) < 2*(v:E)) (1/3:E)).ne',(rpow_pos_of_pos hDR (1/3:E)).ne',(rpow_pos_of_pos hDR (((4:ℕ):E)*(1/3:E))).ne']
   calc
    (D:E)*(D:E)^(1/3:E)=(D:E)^(1/3:E)*(D:E):=mul_comm _ _
    _ = (D:E)^(((4:ℕ):E)*(1/3:E)):=hD_pow
    _ = (D:E)^((4:E)/3):=by push_cast;congr 1;ring
  rw [hsimp] at ht1_le
  have ht_eq:(S.card:E)=((t-1:ℕ):E)+1:=by
   have h1:1<=t:=by omega
   change (t:E)=((t-1:ℕ):E)+1;rw [zQaB h1,zQaP];ring
  linarith
lemma zZbS (d a b:E) (hd:d≠0) (hda:d+a≠0) (hdb:d+b≠0) :
  (b-a)/d^2-b/(d+a)^2+a/(d+b)^2 = a*b*(b-a)*(3*d^2+2*d*(a+b)+a*b) / (d^2*(d+a)^2*(d+b)^2):=by
 field_simp [hd,hda,hdb];ring
lemma zZbU (d0 a b:E) (f:E->E)
  (ha:a≠0) (hb:b≠0) (hba:b-a≠0) (hbpa:b+a≠0) :
  a*b*(b-a)*(b+a) * zZm ![d0,d0+a,d0+b,d0+b+a] (f ∘ ![d0,d0+a,d0+b,d0+b+a]) = -(b-a)*f d0+(b+a)*f (d0+a)-(b+a)*f (d0+b)+(b-a)*f (d0+b+a):=by
 let xs:Fin 4->E:=![d0,d0+a,d0+b,d0+b+a];change a*b*(b-a)*(b+a)*zZm xs (f ∘ xs)=_;unfold zZm;rw [Fin.sum_univ_four];have he0:(zQj.erase (0:Fin 4))={1,2,3}:=by decide
 have he1:(zQj.erase (1:Fin 4))={0,2,3}:=by decide
 have he2:(zQj.erase (2:Fin 4))={0,1,3}:=by decide
 have he3:(zQj.erase (3:Fin 4))={0,1,2}:=by decide
 rw [he0,he1,he2,he3];have hp0:∏ i∈({1,2,3}:Finset (Fin 4)),(xs 0-xs i) = (xs 0-xs 1)*((xs 0-xs 2)*(xs 0-xs 3)):=by rw [zQJ (by decide),zQJ (by decide),zQO]
 have hp1:∏ i∈({0,2,3}:Finset (Fin 4)),(xs 1-xs i) = (xs 1-xs 0)*((xs 1-xs 2)*(xs 1-xs 3)):=by rw [zQJ (by decide),zQJ (by decide),zQO]
 have hp2:∏ i∈({0,1,3}:Finset (Fin 4)),(xs 2-xs i) = (xs 2-xs 0)*((xs 2-xs 1)*(xs 2-xs 3)):=by rw [zQJ (by decide),zQJ (by decide),zQO]
 have hp3:∏ i∈({0,1,2}:Finset (Fin 4)),(xs 3-xs i) = (xs 3-xs 0)*((xs 3-xs 1)*(xs 3-xs 2)):=by rw [zQJ (by decide),zQJ (by decide),zQO]
 rw [hp0,hp1,hp2,hp3];have h0:xs 0=d0:=rfl;have h1:xs 1=d0+a:=rfl;have h2:xs 2=d0+b:=rfl;have h3:xs 3=d0+b+a:=rfl;simp only [Function.comp_apply,h0,h1,h2,h3];have hne1:d0-(d0+a)≠0:=by intro h;apply ha;linarith
 have hne2:d0-(d0+b)≠0:=by intro h;apply hb;linarith
 have hne3:d0-(d0+b+a)≠0:=by intro h;apply hbpa;linarith
 have hne4:d0+a-d0≠0:=by intro h;apply ha;linarith
 have hne5:d0+a-(d0+b)≠0:=by intro h;apply hba;linarith
 have hne6:d0+a-(d0+b+a)≠0:=by intro h;apply hb;linarith
 have hne7:d0+b-d0≠0:=by intro h;apply hb;linarith
 have hne8:d0+b-(d0+a)≠0:=by intro h;apply hba;linarith
 have hne9:d0+b-(d0+b+a)≠0:=by intro h;apply ha;linarith
 have hne10:d0+b+a-d0≠0:=by intro h;apply hbpa;linarith
 have hne11:d0+b+a-(d0+a)≠0:=by intro h;apply hb;linarith
 have hne12:d0+b+a-(d0+b)≠0:=by intro h;apply ha;linarith
 field_simp [hne1,hne2,hne3,hne4,hne5,hne6,hne7,hne8,hne9,hne10,hne11,hne12];ring
set_option maxHeartbeats 1200000 in
lemma zZaR {v H D:ℕ} (d0 d1 d2:ℕ)
  (hv:1<=v) (hD:1<=D) (hH:1<=H) (hHD2:256*H*D^2 < 3*v)
  (hd0:d0∈zZe v H D) (hd1:d1∈zZe v H D)
  (hd2:d2∈zZe v H D) (h01:d0 < d1) (h12:d1 < d2) :
  ((D:E)^4/(22*(v:E)))^(1/3:E)<=(d2:E)-(d0:E):=by
 have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 rcases (zMj.mp hd0).2.2 with ⟨j0,hj0_ioo,m0,hm0⟩;rcases (zMj.mp hd1).2.2 with ⟨j1,hj1_ioo,m1,hm1⟩;rcases (zMj.mp hd2).2.2 with ⟨j2,hj2_ioo,m2,hm2⟩;set a:ℕ:=d1-d0;set b:ℕ:=d2-d0;have ha_pos:1<=a:=by omega
 have hba_pos:1<=b-a:=by omega
 have hd1_eq:d1=d0+a:=by omega
 have hd2_eq:d2=d0+b:=by omega
 have hd0_lo:D<=d0:=(zQe.mp (zMj.mp hd0).1).1;have hd2_hi:d2 < 2*D:=(zQe.mp (zMj.mp hd2).1).2;let A2:ℤ:=((b-a:ℕ):ℤ)*(m0:ℤ)-(b:ℤ)*(m1:ℤ)+(a:ℤ)*(m2:ℤ);have hd0R:(0:E) < (d0:E):=by exact_mod_cast (show 0 < d0 by omega)
 have hd1R:(0:E) < (d1:E):=by exact_mod_cast (show 0 < d1 by omega)
 have hd2R:(0:E) < (d2:E):=by exact_mod_cast (show 0 < d2 by omega)
 have hm0_eq:(m0:E)=((v:E)+(j0:E))/(d0:E)^2:=by
  have h:(v:E)+(j0:E)=(d0:E)^2*(m0:E):=by exact_mod_cast hm0
  field_simp [hd0R.ne'];linarith
 have hm1_eq:(m1:E)=((v:E)+(j1:E))/(d1:E)^2:=by
  have h:(v:E)+(j1:E)=(d1:E)^2*(m1:E):=by exact_mod_cast hm1
  field_simp [hd1R.ne'];linarith
 have hm2_eq:(m2:E)=((v:E)+(j2:E))/(d2:E)^2:=by
  have h:(v:E)+(j2:E)=(d2:E)^2*(m2:E):=by exact_mod_cast hm2
  field_simp [hd2R.ne'];linarith
 have hd1R_eq:(d1:E)=(d0:E)+(a:E):=by exact_mod_cast hd1_eq
 have hd2R_eq:(d2:E)=(d0:E)+(b:E):=by exact_mod_cast hd2_eq
 have hbaR_eq:((b-a:ℕ):E)=(b:E)-(a:E):=by rw [zQaB (by omega)]
 let main2:E:=(v:E)*((a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) / ((d0:E)^2*(d1:E)^2*(d2:E)^2))
 let err2:E:=((b:E)-(a:E))*(j0:E)/(d0:E)^2 -
   (b:E)*(j1:E)/(d1:E)^2+(a:E)*(j2:E)/(d2:E)^2
 have hA2_eq:(A2:E)=main2+err2:=by
  have hcast:(A2:E)=((b:E)-(a:E))*(m0:E)-(b:E)*(m1:E)+(a:E)*(m2:E):=by dsimp [A2];push_cast;rw [hbaR_eq]
  rw [hcast,hm0_eq,hm1_eq,hm2_eq];have hid:=zZbS (d0:E) (a:E) (b:E) hd0R.ne' (hd1R_eq ▸ hd1R).ne' (hd2R_eq ▸ hd2R).ne';rw [← hd1R_eq,← hd2R_eq] at hid
  have hsplit:((b:E)-(a:E))*(((v:E)+(j0:E))/(d0:E)^2) -
    (b:E)*(((v:E)+(j1:E))/(d1:E)^2) +
    (a:E)*(((v:E)+(j2:E))/(d2:E)^2) =
    (v:E)*(((b:E)-(a:E))/(d0:E)^2-(b:E)/(d1:E)^2+(a:E)/(d2:E)^2)+err2:=by
   dsimp [err2];ring
  rw [hsplit,hid]
 have hd0_ge:(D:E)<=(d0:E):=by exact_mod_cast hd0_lo
 have hd1_ge:(D:E)<=(d1:E):=by exact_mod_cast (show D<=d1 by omega)
 have hd2_ge:(D:E)<=(d2:E):=by exact_mod_cast (show D<=d2 by omega)
 have hd0_le:(d0:E)<=2*(D:E):=by exact_mod_cast (show d0<=2*D by omega)
 have hd1_le:(d1:E)<=2*(D:E):=by exact_mod_cast (show d1<=2*D by omega)
 have hd2_le:(d2:E)<=2*(D:E):=by exact_mod_cast hd2_hi.le
 have ha_le:(a:E)<=(D:E):=by exact_mod_cast (show a<=D by omega)
 have hb_le:(b:E)<=(D:E):=by exact_mod_cast (show b<=D by omega)
 have ha_ge1:(1:E)<=(a:E):=by exact_mod_cast ha_pos
 have hba_ge1:(1:E)<=(b:E)-(a:E):=by rw [← hbaR_eq];exact_mod_cast hba_pos
 have hba_nn:(0:E)<=(b:E)-(a:E):=by linarith
 have hmain_lo:3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4)<=main2:=by
  dsimp [main2]
  have hnum:3*(D:E)^2<=3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E):=by
   nlinarith [sq_nonneg ((d0:E)-(D:E)),zMq hd0R.le (by positivity:(0:E)<=(a:E)+(b:E)),zMq (zQg a:(0:E)<=(a:E)) (zQg b:(0:E)<=(b:E))]
  have hden:(d0:E)^2*(d1:E)^2*(d2:E)^2<=64*(D:E)^6:=by
   have h0:(d0:E)^2<=4*(D:E)^2:=by nlinarith
   have h1:(d1:E)^2<=4*(D:E)^2:=by nlinarith
   have h2:(d2:E)^2<=4*(D:E)^2:=by nlinarith
   have h01:(d0:E)^2*(d1:E)^2<=16*(D:E)^4:=by
    calc
     (d0:E)^2*(d1:E)^2<=(4*(D:E)^2)*(4*(D:E)^2) :=mul_le_mul h0 h1 (sq_nonneg _) (by positivity)
     _ = 16*(D:E)^4:=by ring
   calc
    (d0:E)^2*(d1:E)^2*(d2:E)^2<=(16*(D:E)^4)*(4*(D:E)^2) :=mul_le_mul h01 h2 (sq_nonneg _) (by positivity)
    _ = 64*(D:E)^6:=by ring
  have h1:3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4) = (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(3*(D:E)^2)/(64*(D:E)^6)):=by field_simp [hDR.ne']
  rw [h1]
  conv_rhs=>rw [← mul_div_assoc]
  rw [le_div_iff₀ (by positivity)];have hfac_nn:0<=(v:E)*((a:E)*(b:E)*((b:E)-(a:E))):=by positivity
  calc
   (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(3*(D:E)^2)/(64*(D:E)^6)) * ((d0:E)^2*(d1:E)^2*(d2:E)^2)
     ≤ (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(3*(D:E)^2)/(64*(D:E)^6)) * (64*(D:E)^6):=zMa hden (by positivity)
   _ = (v:E)*((a:E)*(b:E)*((b:E)-(a:E)))*(3*(D:E)^2):=by field_simp [hDR.ne']
   _ <= (v:E)*((a:E)*(b:E)*((b:E)-(a:E))) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) :=zMa hnum hfac_nn
   _ = (v:E)*((a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E))):=by ring
 have hmain_hi:main2<=21*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by
  dsimp [main2]
  have hnum:3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)<=21*(D:E)^2:=by
   have h0:(d0:E)^2<=4*(D:E)^2:=by nlinarith
   have h1:2*(d0:E)*((a:E)+(b:E))<=8*(D:E)^2:=by nlinarith
   have h2:(a:E)*(b:E)<=(D:E)^2:=by nlinarith
   linarith
  have hden:(D:E)^6<=(d0:E)^2*(d1:E)^2*(d2:E)^2:=by
   have h0:(D:E)^2<=(d0:E)^2:=pow_le_pow_left₀ hDR.le hd0_ge 2;have h1:(D:E)^2<=(d1:E)^2:=pow_le_pow_left₀ hDR.le hd1_ge 2;have h2:(D:E)^2<=(d2:E)^2:=pow_le_pow_left₀ hDR.le hd2_ge 2
   have h01:(D:E)^4<=(d0:E)^2*(d1:E)^2:=by
    calc
     (D:E)^4=(D:E)^2*(D:E)^2:=by ring
     _ <= (d0:E)^2*(d1:E)^2:=mul_le_mul h0 h1 (by positivity) (by positivity)
   calc
    (D:E)^6=(D:E)^4*(D:E)^2:=by ring
    _ <= (d0:E)^2*(d1:E)^2*(d2:E)^2:=mul_le_mul h01 h2 (by positivity) (by positivity)
  calc
   (v:E)*((a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) / ((d0:E)^2*(d1:E)^2*(d2:E)^2))
     ≤ (v:E)*((a:E)*(b:E)*((b:E)-(a:E))*(21*(D:E)^2)/(D:E)^6):=by
    have hdiv:(a:E)*(b:E)*((b:E)-(a:E)) * (3*(d0:E)^2+2*(d0:E)*((a:E)+(b:E))+(a:E)*(b:E)) / ((d0:E)^2*(d1:E)^2*(d2:E)^2) ≤ (a:E)*(b:E)*((b:E)-(a:E))*(21*(D:E)^2)/(D:E)^6:=by
     calc
      _ <= (a:E)*(b:E)*((b:E)-(a:E))*(21*(D:E)^2) / ((d0:E)^2*(d1:E)^2*(d2:E)^2):=by
       apply zMd _ (by positivity);exact zMa hnum (by positivity)
      _ <= _:=zMc (by positivity) (pow_pos hDR 6) hden
    exact zMa hdiv hvR.le
   _ = 21*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by field_simp [hDR.ne']
 have herr_le:|err2| ≤ 2*(b:E)*(H:E)/(D:E)^2:=by
  dsimp [err2];have hj0:(j0:E)<=(H:E):=by exact_mod_cast (zQp.mp hj0_ioo).2.le
  have hj1:(j1:E)<=(H:E):=by exact_mod_cast (zQp.mp hj1_ioo).2.le
  have hj2:(j2:E)<=(H:E):=by exact_mod_cast (zQp.mp hj2_ioo).2.le
  have ht0:|((b:E)-(a:E))*(j0:E)/(d0:E)^2| ≤ ((b:E)-(a:E))*(H:E)/(D:E)^2:=by
   rw [zMh (by positivity)]
   exact div_le_div₀ (by positivity)
    (zMa hj0 hba_nn) (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le hd0_ge 2)
  have ht1:|(b:E)*(j1:E)/(d1:E)^2| ≤ (b:E)*(H:E)/(D:E)^2:=by
   rw [zMh (by positivity)]
   exact div_le_div₀ (by positivity) (zMa hj1 (zQg b))
    (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le hd1_ge 2)
  have ht2:|(a:E)*(j2:E)/(d2:E)^2| ≤ (a:E)*(H:E)/(D:E)^2:=by
   rw [zMh (by positivity)]
   exact div_le_div₀ (by positivity) (zMa hj2 (zQg a))
    (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le hd2_ge 2)
  have htri1:=abs_add_le (((b:E)-(a:E))*(j0:E)/(d0:E)^2 -
    (b:E)*(j1:E)/(d1:E)^2) ((a:E)*(j2:E)/(d2:E)^2)
  have htri2:=abs_sub (((b:E)-(a:E))*(j0:E)/(d0:E)^2)
    ((b:E)*(j1:E)/(d1:E)^2)
  have hsum:((b:E)-(a:E))*(H:E)/(D:E)^2+(b:E)*(H:E)/(D:E)^2 + (a:E)*(H:E)/(D:E)^2=2*(b:E)*(H:E)/(D:E)^2:=by ring
  linarith
 have herr_lt_half:2*(b:E)*(H:E)/(D:E)^2 <
   (1/2:E)*(3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4)):=by
  have h1:256*(H:E)*(D:E)^2 < 3*(v:E):=by exact_mod_cast hHD2
  have h2:1<=(a:E)*((b:E)-(a:E)):=by nlinarith
  have h3:256*(H:E)*(D:E)^2 < 3*(v:E)*(a:E)*((b:E)-(a:E)):=by nlinarith
  have hb_pos:(0:E) < (b:E):=by exact_mod_cast (show 0 < b by omega)
  rw [div_lt_iff₀ (sq_pos_of_pos hDR)];have hrhs:(1/2:E)*(3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4))*(D:E)^2 = 3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(128*(D:E)^2):=by field_simp [hDR.ne'];ring
  rw [hrhs,lt_div_iff₀ (by positivity)];have h4:=mul_lt_mul_of_pos_right h3 hb_pos;linarith
 have hA2_pos:(0:E) < (A2:E):=by
  have:=(abs_le.mp herr_le).1
  have hM_nn:(0:E)<=3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4):=by positivity
  linarith
 have hA2_ge1:(1:E)<=(A2:E):=by
  have:(0:ℤ) < A2:=by exact_mod_cast hA2_pos
  exact_mod_cast (show (1:ℤ)<=A2 by omega)
 have hA2_up:(A2:E)<=22*(v:E)*(b:E)^3/(D:E)^4:=by
  have herr_le_main:|err2| ≤ (v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by
   have hnn:(0:E)<=(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by positivity
   have hrat:(1/2:E)*(3*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(64*(D:E)^4)) = (3/128:E)*((v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4):=by ring
   linarith
  have hle1:(A2:E)<=22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=by
   have h21:21*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4 = 21*((v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4):=by ring
   have h22:22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4 = 22*((v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4):=by ring
   have:=(abs_le.mp herr_le_main).2
   linarith
  have hab_le:(a:E)*(b:E)*((b:E)-(a:E))<=(b:E)^3:=by
   have ha_lt_b:(a:E)<=(b:E):=by exact_mod_cast (show a<=b by omega)
   have hba_le_b:(b:E)-(a:E)<=(b:E):=by linarith [(zQg a:(0:E)<=(a:E))]
   calc
    (a:E)*(b:E)*((b:E)-(a:E))
      ≤ (b:E)*(b:E)*(b:E):=by
     have h1:(a:E)*(b:E)<=(b:E)*(b:E):=zMb ha_lt_b (zQg b);exact mul_le_mul h1 hba_le_b hba_nn (by positivity)
    _ = (b:E)^3:=by ring
  calc
   (A2:E)<=22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))/(D:E)^4:=hle1
   _ <= 22*(v:E)*(b:E)^3/(D:E)^4:=by
    apply zMd _ (zMr hDR.le 4);have hmul:=zMa hab_le (by positivity:(0:E)<=22*(v:E));have hL:22*(v:E)*(a:E)*(b:E)*((b:E)-(a:E)) = 22*(v:E)*((a:E)*(b:E)*((b:E)-(a:E))):=by ring
    linarith
 have hb3:(D:E)^4/(22*(v:E))<=(b:E)^3:=by
  rw [div_le_iff₀ (by positivity)]
  have:=(le_div_iff₀ (pow_pos hDR 4)).mp (hA2_ge1.trans hA2_up)
  linarith
 have hrp:=rpow_le_rpow (by positivity) hb3 (by norm_num:(0:E)<=1/3);rw [← zMf (b:E) 3,← rpow_mul (zQg b)] at hrp;norm_num at hrp;have hdiff:(d2:E)-(d0:E)=(b:E):=by rw [hd2R_eq];ring
 rwa [hdiff]
set_option maxHeartbeats 800000 in
lemma zZaQ {v H D d0 a b:ℕ}
  (hv:1<=v) (hD:1<=D) (hH:1<=H) (hHD:704*H < D)
  (ha_pos:0 < a) (hb_ge2a:2*a<=b)
  (ha_lb:(1/22:E)<=(v:E)*(a:E)^3/(D:E)^4)
  (hd0_S:d0∈zZe v H D) (hd0a_S:d0+a∈zZe v H D)
  (hd2_S:d0+b∈zZe v H D) (hd2a_S:d0+b+a∈zZe v H D) :
  ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E)<=(b:E):=by
 have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 have haR_pos:(0:E) < (a:E):=by exact_mod_cast ha_pos
 rcases (zMj.mp hd0_S).2.2 with ⟨j0,hj0_ioo,m0,hm0⟩;rcases (zMj.mp hd0a_S).2.2 with ⟨j1,hj1_ioo,m1,hm1⟩;rcases (zMj.mp hd2_S).2.2 with ⟨j2,hj2_ioo,m2,hm2⟩;rcases (zMj.mp hd2a_S).2.2 with ⟨j3,hj3_ioo,m3,hm3⟩
 let xs:Fin 4->E:=![((d0:ℕ):E),((d0+a:ℕ):E),((d0+b:ℕ):E),((d0+b+a:ℕ):E)]
 have hxs_mono:StrictMono xs:=by
  intro u w huw
  fin_cases u <;> fin_cases w <;> simp_all [xs] <;> norm_cast <;> omega
 have hd0_lo:D<=d0:=(zQe.mp (zMj.mp hd0_S).1).1;have hd2a_hi:d0+b+a < 2*D:=(zQe.mp (zMj.mp hd2a_S).1).2;let f:E->E:=fun u=>(v:E)/u^2;have hxs0:xs 0=(d0:E):=rfl;have hxs3:xs (Fin.last 3)=((d0+b+a:ℕ):E):=rfl
 have hcd_f:ContDiffOn E 3 f (Icc (xs 0) (xs 3)):=by
  intro u hu;have hu_pos:0 < u:=lt_of_lt_of_le (by rw [hxs0];exact_mod_cast (show 0 < d0 by omega)) hu.1;exact (zZbf (v:E) 2 3 hu_pos.ne').contDiffWithinAt
 obtain ⟨ξ,hξ_ioo,hξ_eq⟩ :=zZt (by decide:1<=3) xs f hxs_mono hcd_f;have hξ_lo:(D:E)<=ξ:=le_trans (by rw [hxs0];exact_mod_cast hd0_lo) hξ_ioo.1.le
 have hξ_hi:ξ<=2*(D:E):=le_trans hξ_ioo.2.le (by rw [hxs3];exact_mod_cast hd2a_hi.le);have hξ_pos:0 < ξ:=lt_of_lt_of_le hDR hξ_lo;have hder3:iteratedDeriv 3 f ξ=-24*(v:E)/ξ^5 :=zZaM (v:E) hξ_pos
 have hdd_val:zZm xs (f ∘ xs)=-4*(v:E)/ξ^5:=by
  rw [hξ_eq,hder3];have hfac:((3:ℕ).factorial:E)=6:=by norm_num [zQaJ]
  rw [hfac];ring
 have haR_ne:(a:E)≠0:=haR_pos.ne';have hbR_pos:(0:E) < (b:E):=by exact_mod_cast (show 0 < b by omega)
 have hbaR_pos:(0:E) < (b:E)-(a:E):=by
  have:(2:E)*(a:E)<=(b:E):=by exact_mod_cast hb_ge2a
  linarith
 have hbpaR_pos:(0:E) < (b:E)+(a:E):=by positivity
 let A3:ℤ:=-(((b-a:ℕ):ℤ)*(m0:ℤ)) + ((b+a:ℕ):ℤ)*(m1:ℤ) -
   ((b+a:ℕ):ℤ)*(m2:ℤ) +
   ((b-a:ℕ):ℤ)*(m3:ℤ)
 have hm_eq:∀ d j m:ℕ,D<=d->v+j=d^2*m->(m:E)=f (d:E)+(j:E)/(d:E)^2:=by
  intro d j m hd hvm;have hd_pos:(0:E) < (d:E):=by exact_mod_cast (show 0 < d by omega)
  have h:(v:E)+(j:E)=(d:E)^2*(m:E):=by exact_mod_cast hvm
  dsimp [f];field_simp [hd_pos.ne'];linarith
 have hdd_expand:(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) * zZm xs (f ∘ xs) = -((b:E)-(a:E))*f (d0:E)+((b:E)+(a:E))*f ((d0+a:ℕ):E) -
   ((b:E)+(a:E))*f ((d0+b:ℕ):E)+((b:E)-(a:E))*f ((d0+b+a:ℕ):E):=by
  have hxs_eq:xs=![(d0:E),(d0:E)+(a:E),(d0:E)+(b:E),(d0:E)+(b:E)+(a:E)]:=by ext j;fin_cases j <;> simp [xs,zQbh]
  rw [hxs_eq]
  simpa only [zQbh] using zZbU (d0:E) (a:E) (b:E) f
   haR_ne hbR_pos.ne' hbaR_pos.ne' hbpaR_pos.ne'
 let err3:E:=-((b:E)-(a:E))*(j0:E)/(d0:E)^2 + ((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2 -
   ((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2 +
   ((b:E)-(a:E))*(j3:E)/((d0+b+a:ℕ):E)^2
 have hA3_eq:(A3:E) = -4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))/ξ^5+err3:=by
  have hcast:(A3:E)=-((b:E)-(a:E))*(m0:E) + ((b:E)+(a:E))*(m1:E) -
     ((b:E)+(a:E))*(m2:E) +
     ((b:E)-(a:E))*(m3:E):=by
   dsimp [A3];push_cast;rw [zQaB (by omega)];ring
  rw [hcast,hm_eq d0 j0 m0 hd0_lo hm0,hm_eq (d0+a) j1 m1 (by omega) hm1,hm_eq (d0+b) j2 m2 (by omega) hm2,hm_eq (d0+b+a) j3 m3 (by omega) hm3];have hmul:=congrArg (fun z=>(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))*z) hdd_val;rw [hdd_expand] at hmul
  have h_alg:-((b:E)-(a:E))*(f (d0:E)+(j0:E)/(d0:E)^2) + ((b:E)+(a:E))*(f ((d0+a:ℕ):E)+(j1:E)/((d0+a:ℕ):E)^2) -
     ((b:E)+(a:E))*(f ((d0+b:ℕ):E)+(j2:E)/((d0+b:ℕ):E)^2) +
     ((b:E)-(a:E))*(f ((d0+b+a:ℕ):E)+(j3:E)/((d0+b+a:ℕ):E)^2) =
     (-((b:E)-(a:E))*f (d0:E)+((b:E)+(a:E))*f ((d0+a:ℕ):E) -
      ((b:E)+(a:E))*f ((d0+b:ℕ):E)+((b:E)-(a:E))*f ((d0+b+a:ℕ):E))+err3:=by
   dsimp [err3];ring
  rw [h_alg,hmul];ring
 have herr3_le:|err3| ≤ 4*(b:E)*(H:E)/(D:E)^2:=by
  have hterm:∀ d j:ℕ,D<=d->j∈zQs 0 H->(j:E)/(d:E)^2<=(H:E)/(D:E)^2:=by
   intro d j hd hj;have hjR:(j:E)<=(H:E):=by exact_mod_cast (zQp.mp hj).2.le
   have hdg:(D:E)<=(d:E):=by exact_mod_cast hd
   exact div_le_div₀ hHR.le hjR (sq_pos_of_pos hDR) (pow_le_pow_left₀ hDR.le hdg 2)
  dsimp [err3]
  have e1:=abs_add_le
   (-((b:E)-(a:E))*(j0:E)/(d0:E)^2 + ((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2 -
    ((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2)
   (((b:E)-(a:E))*(j3:E)/((d0+b+a:ℕ):E)^2)
  have e2:=abs_sub
   (-((b:E)-(a:E))*(j0:E)/(d0:E)^2 + ((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2)
   (((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2)
  have e3:=abs_add_le
   (-((b:E)-(a:E))*(j0:E)/(d0:E)^2)
   (((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2)
  have t0:|-((b:E)-(a:E))*(j0:E)/(d0:E)^2| ≤ ((b:E)-(a:E))*((H:E)/(D:E)^2):=by
   rw [show -((b:E)-(a:E))*(j0:E)/(d0:E)^2=-(((b:E)-(a:E))*((j0:E)/(d0:E)^2)) by ring,abs_neg,zMh (by positivity)];exact zMa (hterm d0 j0 hd0_lo hj0_ioo) hbaR_pos.le
  have t1:|((b:E)+(a:E))*(j1:E)/((d0+a:ℕ):E)^2| ≤ ((b:E)+(a:E))*((H:E)/(D:E)^2):=by
   rw [mul_div_assoc,zMh (by positivity)];exact zMa (hterm (d0+a) j1 (by omega) hj1_ioo) hbpaR_pos.le
  have t2:|((b:E)+(a:E))*(j2:E)/((d0+b:ℕ):E)^2| ≤ ((b:E)+(a:E))*((H:E)/(D:E)^2):=by
   rw [mul_div_assoc,zMh (by positivity)];exact zMa (hterm (d0+b) j2 (by omega) hj2_ioo) hbpaR_pos.le
  have t3:|((b:E)-(a:E))*(j3:E)/((d0+b+a:ℕ):E)^2| ≤ ((b:E)-(a:E))*((H:E)/(D:E)^2):=by
   rw [mul_div_assoc,zMh (by positivity)];exact zMa (hterm (d0+b+a) j3 (by omega) hj3_ioo) hbaR_pos.le
  have hsum:((b:E)-(a:E))*((H:E)/(D:E)^2)+((b:E)+(a:E))*((H:E)/(D:E)^2) + ((b:E)+(a:E))*((H:E)/(D:E)^2)+((b:E)-(a:E))*((H:E)/(D:E)^2) = 4*(b:E)*(H:E)/(D:E)^2:=by ring
  linarith
 let main3:E:=4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))/ξ^5
 have hmain3_lo:(v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)<=main3:=by
  have hba_half:(b:E)/2<=(b:E)-(a:E):=by
   have:2*(a:E)<=(b:E):=by exact_mod_cast hb_ge2a
   linarith
  have hnum:2*(v:E)*(a:E)*(b:E)^3 ≤ 4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)):=by
   have h1:(b:E)^2/2<=((b:E)-(a:E))*((b:E)+(a:E)):=by
     calc
       (b:E)^2/2=((b:E)/2)*(b:E):=by ring
       _ <= ((b:E)-(a:E))*((b:E)+(a:E)) :=mul_le_mul hba_half (by linarith) hbR_pos.le hbaR_pos.le
   have h2:=zMa h1 (by positivity:(0:E)<=4*(v:E)*(a:E)*(b:E));have hL:4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) = 4*(v:E)*(a:E)*(b:E)*(((b:E)-(a:E))*((b:E)+(a:E))):=by ring
   have hR:4*(v:E)*(a:E)*(b:E)*((b:E)^2/2)=2*(v:E)*(a:E)*(b:E)^3:=by ring
   linarith
  have hden:ξ^5<=32*(D:E)^5:=by
   calc
     ξ^5<=(2*(D:E))^5:=pow_le_pow_left₀ hξ_pos.le hξ_hi 5
     _ = 32*(D:E)^5:=by ring
  calc
   (v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)
       = 2*(v:E)*(a:E)*(b:E)^3/(32*(D:E)^5):=by ring
   _ <= 4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E))/(32*(D:E)^5) :=zMd hnum (by positivity)
   _ <= main3:=zMc (by positivity) (pow_pos hξ_pos 5) hden
 have hmain3_hi:main3<=8*(v:E)*(a:E)*(b:E)^3/(D:E)^5:=by
  have hnum:4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) ≤ 8*(v:E)*(a:E)*(b:E)^3:=by
   have h1:((b:E)-(a:E))*((b:E)+(a:E))<=2*(b:E)^2:=by
     have:(a:E)<=(b:E):=by exact_mod_cast (show a<=b by omega)
     nlinarith
   have h2:=zMa h1 (by positivity:(0:E)<=4*(v:E)*(a:E)*(b:E));have hL:4*(v:E)*(a:E)*(b:E)*((b:E)-(a:E))*((b:E)+(a:E)) = 4*(v:E)*(a:E)*(b:E)*(((b:E)-(a:E))*((b:E)+(a:E))):=by ring
   have hR:4*(v:E)*(a:E)*(b:E)*(2*(b:E)^2)=8*(v:E)*(a:E)*(b:E)^3:=by ring
   linarith
  have hden:(D:E)^5<=ξ^5:=pow_le_pow_left₀ hDR.le hξ_lo 5
  calc
   main3<=8*(v:E)*(a:E)*(b:E)^3/ξ^5 :=zMd hnum (zMr hξ_pos.le 5)
   _ <= 8*(v:E)*(a:E)*(b:E)^3/(D:E)^5 :=zMc (by positivity) (pow_pos hDR 5) hden
 have herr3_lt_half:4*(b:E)*(H:E)/(D:E)^2 <
   (1/2:E)*((v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)):=by
  have h1:4*(a:E)^3<=(a:E)*(b:E)^2:=by
   have h2a:2*(a:E)<=(b:E):=by exact_mod_cast hb_ge2a
   have hsq:4*(a:E)^2<=(b:E)^2:=by nlinarith
   calc
     4*(a:E)^3=(a:E)*(4*(a:E)^2):=by ring
     _ <= (a:E)*(b:E)^2:=zMa hsq haR_pos.le
  have h2:(D:E)^4<=22*(v:E)*(a:E)^3:=by
   have:=(div_le_div_iff₀ (by norm_num) (pow_pos hDR 4)).mp ha_lb
   linarith
  have h3:2*(D:E)^4<=11*(v:E)*(a:E)*(b:E)^2:=by nlinarith
  have h4:704*(H:E) < (D:E):=by exact_mod_cast hHD
  have h5:1408*(H:E)*(D:E)^4 < 11*(v:E)*(a:E)*(b:E)^2*(D:E):=by
   have:1408*(H:E)*(D:E)^4 < 2*(D:E)^4*(D:E):=by nlinarith [pow_pos hDR 4]
   nlinarith
  have h6:128*(H:E)*(D:E)^3 < (v:E)*(a:E)*(b:E)^2:=by
   have h5':11*(128*(H:E)*(D:E)^3)*(D:E) < 11*((v:E)*(a:E)*(b:E)^2)*(D:E):=by linarith
   nlinarith
  rw [div_lt_iff₀ (sq_pos_of_pos hDR)];have hrhs:(1/2:E)*((v:E)*(a:E)*(b:E)^3/(16*(D:E)^5))*(D:E)^2 = (v:E)*(a:E)*(b:E)^3/(32*(D:E)^3):=by field_simp [hDR.ne'];ring
  rw [hrhs,lt_div_iff₀ (by positivity)];have h7:=mul_lt_mul_of_pos_right h6 hbR_pos;linarith
 have hA3_neg:(A3:E) < 0:=by
  have h1:(A3:E)=-main3+err3:=by rw [hA3_eq];dsimp [main3];ring
  have h2:=(abs_le.mp herr3_le).2;have hM_nn:(0:E)<=(v:E)*(a:E)*(b:E)^3/(16*(D:E)^5):=by positivity
  linarith
 have hA3_ge1:(1:E) ≤ |(A3:E)|:=by
  have hne:A3≠0:=by
   intro h0;rw [h0,zQbk] at hA3_neg;linarith
  have:(1:ℤ) ≤ |A3|:=zQap hne
  exact_mod_cast this
 have hA3_up:|(A3:E)| ≤ 9*(v:E)*(a:E)*(b:E)^3/(D:E)^5:=by
  have h1:(A3:E)=-main3+err3:=by rw [hA3_eq];dsimp [main3];ring
  have htri:|(A3:E)| ≤ main3 + |err3|:=by
   rw [h1]
   calc
     |-main3+err3| ≤ |-main3| + |err3|:=abs_add_le _ _
     _ = main3 + |err3|:=by rw [abs_neg,zMh (by dsimp [main3];positivity)]
  have herr_le1:|err3| ≤ (v:E)*(a:E)*(b:E)^3/(D:E)^5:=by
   have hnn:(0:E)<=(v:E)*(a:E)*(b:E)^3/(D:E)^5:=by positivity
   have hrat:(1/2:E)*((v:E)*(a:E)*(b:E)^3/(16*(D:E)^5)) = (1/32:E)*((v:E)*(a:E)*(b:E)^3/(D:E)^5):=by ring
   linarith
  have h8:8*(v:E)*(a:E)*(b:E)^3/(D:E)^5 = 8*((v:E)*(a:E)*(b:E)^3/(D:E)^5):=by ring
  have h9:9*(v:E)*(a:E)*(b:E)^3/(D:E)^5 = 9*((v:E)*(a:E)*(b:E)^3/(D:E)^5):=by ring
  linarith
 have hb3:(D:E)^5/(9*(v:E)*(a:E))<=(b:E)^3:=by
  rw [div_le_iff₀ (by positivity)]
  have:=(le_div_iff₀ (pow_pos hDR 5)).mp (hA3_ge1.trans hA3_up)
  linarith
 have hrp:=rpow_le_rpow (by positivity) hb3 (by norm_num:(0:E)<=1/3);rw [← zMf (b:E) 3,← rpow_mul (zQg b)] at hrp;norm_num at hrp;exact hrp
set_option maxHeartbeats 1200000 in
lemma zZbI {v H D a:ℕ} {S' Ga:Finset ℕ}
  (hv:1<=v) (hD:1<=D) (hH:1<=H) (hHD:704*H < D) (ha_pos:0 < a)
  (hS'_sub:S'⊆zZe v H D)
  (hS'_gap:∀ d1 d2:ℕ,d1∈S'->d2∈S'->d1 < d2 → ((D:E)^4/(22*(v:E)))^(1/3:E)<=(d2:E)-(d1:E))
  (hGa_mem:∀ d∈Ga,d∈S'/\d+a∈S'/\∀ d'∈S',d < d'->d+a<=d') :
  (Ga.card:E) ≤ 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E):=by
 classical
 have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 have haR_pos:(0:E) < (a:E):=by exact_mod_cast ha_pos
 by_cases hGa:Ga.Nonempty
 ·
  let S:=zZe v H D
  have hex_jm:∀ d∈S,∃ j m:ℕ,j∈zQs 0 H/\v+j=d^2*m:=by
   intro d hd;rcases (zMj.mp hd).2.2 with ⟨j,hj,m,hm⟩;exact ⟨j,m,hj,hm⟩
  let jOf:ℕ->ℕ:=fun d=>if h:d∈S then Classical.choose (hex_jm d h) else 0;let mOf:ℕ->ℕ:=fun d=>if h:d∈S then Classical.choose (Classical.choose_spec (hex_jm d h)) else 0
  have hjm_spec:∀ d∈S,jOf d∈zQs 0 H/\v+jOf d=d^2*mOf d:=by
   intro d hd;simp only [jOf,mOf,hd,↓reduceDIte];exact Classical.choose_spec (Classical.choose_spec (hex_jm d hd))
  have ha_lb:(1/22:E)<=(v:E)*(a:E)^3/(D:E)^4:=by
   rcases hGa with ⟨d0,hd0⟩;have hspec:=hGa_mem d0 hd0;have hg:=hS'_gap d0 (d0+a) hspec.1 hspec.2.1 (by omega);have hdiff:((d0+a:ℕ):E)-(d0:E)=(a:E):=by push_cast;ring
   rw [hdiff] at hg;have hpow:=pow_le_pow_left₀ (by positivity) hg 3;rw [← zMf _ 3,← rpow_mul (by positivity)] at hpow;norm_num at hpow;rw [div_le_iff₀ (by positivity)] at hpow;rw [div_le_div_iff₀ (by norm_num) (pow_pos hDR 4)];linarith
  let Ia:ℕ->ℤ:=fun d =>
   -((2*(d:ℤ)-(a:ℤ))*(mOf d:ℤ))+(2*(d:ℤ)+3*(a:ℤ))*(mOf (d+a):ℤ)
  have hIa_decomp:∀ d∈Ga,
    |(Ia d:E)-(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2)| ≤ 7*(H:E)/(D:E):=by
   intro d hd;have hsp:=hGa_mem d hd;have hdS:d∈S:=hS'_sub hsp.1;have hdaS:d+a∈S:=hS'_sub hsp.2.1;have hd_lo:D<=d:=(zQe.mp (zMj.mp hdS).1).1;have hda_hi:d+a < 2*D:=(zQe.mp (zMj.mp hdaS).1).2
   have hd_pos:(0:E) < (d:E):=by exact_mod_cast (show 0 < d by omega)
   have hda_pos:(0:E) < (d:E)+(a:E):=by positivity
   have hm1:(mOf d:E)=((v:E)+(jOf d:E))/(d:E)^2:=by
    have h:(v:E)+(jOf d:E)=(d:E)^2*(mOf d:E):=by exact_mod_cast (hjm_spec d hdS).2
    field_simp [hd_pos.ne'];linarith
   have hm2:(mOf (d+a):E)=((v:E)+(jOf (d+a):E))/((d:E)+(a:E))^2:=by
    have h:(v:E)+(jOf (d+a):E)=((d:E)+(a:E))^2*(mOf (d+a):E):=by
     have:=(hjm_spec (d+a) hdaS).2
     exact_mod_cast this
    field_simp [hda_pos.ne'];linarith
   have hdiff_eq:(Ia d:E)-(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2) = -(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2 + (2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2:=by
    have hcast:(Ia d:E)=-(2*(d:E)-(a:E))*(mOf d:E) + (2*(d:E)+3*(a:E))*(mOf (d+a):E):=by dsimp [Ia];push_cast;ring
    rw [hcast,hm1,hm2];have hid:=zZbe (d:E) (a:E) hd_pos.ne' hda_pos.ne'
    have hsplit:-(2*(d:E)-(a:E))*(((v:E)+(jOf d:E))/(d:E)^2) + (2*(d:E)+3*(a:E))*(((v:E)+(jOf (d+a):E))/((d:E)+(a:E))^2) = (v:E)*(-(2*(d:E)-(a:E))/(d:E)^2 + (2*(d:E)+3*(a:E))/((d:E)+(a:E))^2) + (-(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2 + (2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2):=by ring
    rw [hsplit,hid];ring
   rw [hdiff_eq];have hdD:(D:E)<=(d:E):=by exact_mod_cast hd_lo
   have ha_le:(a:E)<=(d:E):=by exact_mod_cast (show a<=d by omega)
   have hj1:(jOf d:E)<=(H:E):=by exact_mod_cast (zQp.mp (hjm_spec d hdS).1).2.le
   have hj2:(jOf (d+a):E)<=(H:E):=by exact_mod_cast (zQp.mp (hjm_spec (d+a) hdaS).1).2.le
   have ht1:|-(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2| ≤ 2*(H:E)/(D:E):=by
    rw [abs_div,abs_mul,abs_neg,zMh (by linarith),zMh (zQg _),abs_of_pos (sq_pos_of_pos hd_pos)]
    calc
     (2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2
        ≤ (2*(d:E))*(H:E)/(d:E)^2:=by
      apply zMd _ (sq_nonneg _);exact mul_le_mul (by linarith) hj1 (zQg _) (by positivity)
     _ = 2*(H:E)/(d:E):=by field_simp [hd_pos.ne']
     _ <= 2*(H:E)/(D:E):=zMc (by positivity) hDR hdD
   have ht2:|(2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2| ≤ 5*(H:E)/(D:E):=by
    rw [abs_div,abs_mul,zMh (by positivity),zMh (zQg _),abs_of_pos (sq_pos_of_pos hda_pos)]
    calc
     (2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2
        ≤ (5*(d:E))*(H:E)/(d:E)^2:=by
      have hnum:(2*(d:E)+3*(a:E))*(jOf (d+a):E)<=(5*(d:E))*(H:E) :=mul_le_mul (by linarith) hj2 (zQg _) (by positivity);have hden:(d:E)^2<=((d:E)+(a:E))^2:=pow_le_pow_left₀ hd_pos.le (by linarith) 2
      calc
        _ <= (5*(d:E))*(H:E)/((d:E)+(a:E))^2:=zMd hnum (by positivity)
        _ <= _:=zMc (by positivity) (sq_pos_of_pos hd_pos) hden
     _ = 5*(H:E)/(d:E):=by field_simp [hd_pos.ne']
     _ <= 5*(H:E)/(D:E):=zMc (by positivity) hDR hdD
   calc
    _ <= |-(2*(d:E)-(a:E))*(jOf d:E)/(d:E)^2| +
      |(2*(d:E)+3*(a:E))*(jOf (d+a):E)/((d:E)+(a:E))^2|:=abs_add_le _ _
    _ <= 2*(H:E)/(D:E)+5*(H:E)/(D:E):=add_le_add ht1 ht2
    _ = 7*(H:E)/(D:E):=by ring
  let R_set:Finset ℤ:=Ga.image Ia
  have hR_card:(R_set.card:E)<=45*(v:E)*(a:E)^3/(D:E)^4:=by
   have hsub:R_set⊆zQd 0 (⌊(v:E)*(a:E)^3/(D:E)^4⌋+1):=by
    intro r hr;rcases zQc.mp hr with ⟨d,hd,rfl⟩;have hdec:=hIa_decomp d hd;have h7HD:7*(H:E)/(D:E) < 1:=by rw [div_lt_one hDR];exact_mod_cast (show 7*H < D by omega)
    have hdS:d∈S:=hS'_sub (hGa_mem d hd).1;have hd_lo:(D:E)<=(d:E):=by exact_mod_cast (zQe.mp (zMj.mp hdS).1).1
    have hmain_nn:0<=(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2):=by positivity
    have hmain_le:(v:E)*(a:E)^3/((d:E)^2*((d:E)+(a:E))^2) ≤ (v:E)*(a:E)^3/(D:E)^4:=by
     have hden:(D:E)^4<=(d:E)^2*((d:E)+(a:E))^2:=by
      have h1:(D:E)^2<=(d:E)^2:=pow_le_pow_left₀ hDR.le hd_lo 2;have h2:(D:E)^2<=((d:E)+(a:E))^2:=pow_le_pow_left₀ hDR.le (by linarith) 2
      calc
        (D:E)^4=(D:E)^2*(D:E)^2:=by ring
        _ <= (d:E)^2*((d:E)+(a:E))^2:=mul_le_mul h1 h2 (by positivity) (by positivity)
     exact zMc (by positivity) (pow_pos hDR 4) hden
    have hlo_R:(-1:E) < (Ia d:E):=by linarith [(abs_le.mp hdec).1]
    have hhi_R:(Ia d:E) < (v:E)*(a:E)^3/(D:E)^4+1:=by linarith [(abs_le.mp hdec).2]
    refine zQf.mpr ⟨?_,?_⟩
    ·
     have:(-1:ℤ) < Ia d:=by exact_mod_cast hlo_R
     omega
    ·
     have hfl:=Int.lt_floor_add_one ((v:E)*(a:E)^3/(D:E)^4);have hlt:(Ia d:E) < ((⌊(v:E)*(a:E)^3/(D:E)^4⌋+2:ℤ):E):=by push_cast;linarith
     have:Ia d < ⌊(v:E)*(a:E)^3/(D:E)^4⌋+2:=by exact_mod_cast hlt
     omega
   have h1:R_set.card<=(zQd (0:ℤ) (⌊(v:E)*(a:E)^3/(D:E)^4⌋+1)).card :=zQi hsub;rw [zQbD] at h1;have hfl_nn:(0:ℤ)<=⌊(v:E)*(a:E)^3/(D:E)^4⌋ :=Int.floor_nonneg.mpr (by positivity)
   have hcast:(R_set.card:E)<=(⌊(v:E)*(a:E)^3/(D:E)^4⌋:E)+2:=by
    have h2:(R_set.card:ℤ)<=⌊(v:E)*(a:E)^3/(D:E)^4⌋+2:=by omega
    exact_mod_cast h2
   have hfl_le:(⌊(v:E)*(a:E)^3/(D:E)^4⌋:E)<=(v:E)*(a:E)^3/(D:E)^4 :=zQaZ _;have h45:45*(v:E)*(a:E)^3/(D:E)^4 = 45*((v:E)*(a:E)^3/(D:E)^4):=by ring
   linarith
  have hfib_le:∀ r0∈R_set,((Ga.filter (fun d=>Ia d=r0)).card:E) ≤ 2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by
   intro r0 _;let F:=Ga.filter (fun d=>Ia d=r0);let k:=F.card
   by_cases hk:k<=2
   ·
    have:(F.card:E)<=2:=by exact_mod_cast hk
    linarith [show (0:E)<=4000*(H:E)*(D:E)^(7/3:E) / ((v:E)^(2/3:E)*(a:E)^(8/3:E)) by positivity]
   ·
    let fEmb:=F.orderEmbOfFin rfl
    have hspan_F:(fEmb ⟨k-1,by omega⟩:E)-(fEmb ⟨0,by omega⟩:E) ≤ 896*(H:E)*(D:E)^4/((v:E)*(a:E)^3):=by
     set d1:=fEmb ⟨0,by omega⟩;set d2:=fEmb ⟨k-1,by omega⟩;have hd1_F:d1∈F:=zQb F rfl _;have hd2_F:d2∈F:=zQb F rfl _;have hd1_G:d1∈Ga:=(zMj.mp hd1_F).1;have hd2_G:d2∈Ga:=(zMj.mp hd2_F).1
     have hI_eq:(Ia d1:E)=(Ia d2:E):=by rw [(zMj.mp hd1_F).2,(zMj.mp hd2_F).2]
     have hd1_lt:d1 < d2:=fEmb.strictMono (by show 0 < k-1;omega);have hdec1:=hIa_decomp d1 hd1_G;have hdec2:=hIa_decomp d2 hd2_G
     have hdiff_main:(v:E)*(a:E)^3 * (1/((d1:E)^2*((d1:E)+(a:E))^2) -
         1/((d2:E)^2*((d2:E)+(a:E))^2))<=14*(H:E)/(D:E):=by
      have h1:=(abs_le.mp hdec1).1;have h2:=(abs_le.mp hdec2).2
      have hdist:(v:E)*(a:E)^3 * (1/((d1:E)^2*((d1:E)+(a:E))^2) -
           1/((d2:E)^2*((d2:E)+(a:E))^2)) =
          (v:E)*(a:E)^3/((d1:E)^2*((d1:E)+(a:E))^2) -
          (v:E)*(a:E)^3/((d2:E)^2*((d2:E)+(a:E))^2):=by ring
      have h14:14*(H:E)/(D:E)=2*(7*(H:E)/(D:E)):=by ring
      linarith
     have hd1_lo:(D:E)<=(d1:E):=by exact_mod_cast (zQe.mp (zMj.mp (hS'_sub (hGa_mem d1 hd1_G).1)).1).1
     have hd2_lo:(D:E)<=(d2:E):=by exact_mod_cast (zQe.mp (zMj.mp (hS'_sub (hGa_mem d2 hd2_G).1)).1).1
     have hd1_pos:(0:E) < (d1:E):=lt_of_lt_of_le hDR hd1_lo;have hd2_pos:(0:E) < (d2:E):=lt_of_lt_of_le hDR hd2_lo;have hd1a_hi:(d1:E)+(a:E)<=2*(D:E):=by exact_mod_cast (zQe.mp (zMj.mp (hS'_sub (hGa_mem d1 hd1_G).2.1)).1).2.le
     have hd2a_hi:(d2:E)+(a:E)<=2*(D:E):=by exact_mod_cast (zQe.mp (zMj.mp (hS'_sub (hGa_mem d2 hd2_G).2.1)).1).2.le
     have hd1_hi:(d1:E)<=2*(D:E):=by linarith
     have hd2_hi:(d2:E)<=2*(D:E):=by linarith
     have hdiff_pos:0 < (d2:E)-(d1:E):=sub_pos.mpr (by exact_mod_cast hd1_lt)
     have hinv_lb:((d2:E)-(d1:E))/(64*(D:E)^5) ≤ 1/((d1:E)^2*((d1:E)+(a:E))^2) -
        1/((d2:E)^2*((d2:E)+(a:E))^2):=by
      have hrw:1/((d1:E)^2*((d1:E)+(a:E))^2) -
          1/((d2:E)^2*((d2:E)+(a:E))^2) =
          ((d2:E)-(d1:E))*((d2:E)+(d1:E)+(a:E)) *
          ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))) /
          (((d1:E)^2*((d1:E)+(a:E))^2)*((d2:E)^2*((d2:E)+(a:E))^2)):=by
        field_simp [hd1_pos.ne',hd2_pos.ne',(by positivity:(d1:E)+(a:E)≠0),(by positivity:(d2:E)+(a:E)≠0)];ring
      rw [hrw]
      have hnum_lb:4*(D:E)^3*((d2:E)-(d1:E)) ≤ ((d2:E)-(d1:E))*((d2:E)+(d1:E)+(a:E)) * ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))):=by
        have h1:2*(D:E)<=(d2:E)+(d1:E)+(a:E):=by linarith
        have h2:2*(D:E)^2<=(d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E)):=by nlinarith
        have h3:4*(D:E)^3<=((d2:E)+(d1:E)+(a:E)) * ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))):=by
          calc
            4*(D:E)^3=(2*(D:E))*(2*(D:E)^2):=by ring
            _ <= _:=mul_le_mul h1 h2 (by positivity) (by positivity)
        nlinarith
      have hden_ub:((d1:E)^2*((d1:E)+(a:E))^2) * ((d2:E)^2*((d2:E)+(a:E))^2)<=256*(D:E)^8:=by
        have h1:(d1:E)^2<=4*(D:E)^2:=by nlinarith
        have h2:((d1:E)+(a:E))^2<=4*(D:E)^2:=by nlinarith
        have h3:(d2:E)^2<=4*(D:E)^2:=by nlinarith
        have h4:((d2:E)+(a:E))^2<=4*(D:E)^2:=by nlinarith
        have h12:(d1:E)^2*((d1:E)+(a:E))^2<=16*(D:E)^4:=by
          calc
            _ <= (4*(D:E)^2)*(4*(D:E)^2):=mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 16*(D:E)^4:=by ring
        have h34:(d2:E)^2*((d2:E)+(a:E))^2<=16*(D:E)^4:=by
          calc
            _ <= (4*(D:E)^2)*(4*(D:E)^2):=mul_le_mul h3 h4 (by positivity) (by positivity)
            _ = 16*(D:E)^4:=by ring
        calc
          _ <= (16*(D:E)^4)*(16*(D:E)^4):=mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = 256*(D:E)^8:=by ring
      calc
        ((d2:E)-(d1:E))/(64*(D:E)^5)
            = 4*(D:E)^3*((d2:E)-(d1:E))/(256*(D:E)^8):=by
          field_simp [hDR.ne'];ring
        _ <= ((d2:E)-(d1:E))*((d2:E)+(d1:E)+(a:E)) * ((d2:E)*((d2:E)+(a:E))+(d1:E)*((d1:E)+(a:E))) / (256*(D:E)^8):=zMd hnum_lb (by positivity)
        _ <= _:=zMc (by positivity) (by positivity) hden_ub
     have hcomb:(v:E)*(a:E)^3*(((d2:E)-(d1:E))/(64*(D:E)^5)) ≤ 14*(H:E)/(D:E) :=(zMa hinv_lb (by positivity)).trans hdiff_main
     rw [le_div_iff₀ (by positivity)];have h1:=(le_div_iff₀ hDR).mp hcomb;have h2:(v:E)*(a:E)^3*(((d2:E)-(d1:E))/(64*(D:E)^5))*(D:E) = ((d2:E)-(d1:E))*((v:E)*(a:E)^3)/(64*(D:E)^4):=by field_simp [hDR.ne']
     rw [h2,div_le_iff₀ (by positivity)] at h1;linarith
    have hstep_F:∀ i:ℕ,(hi:i+2 < k) → ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) ≤ (fEmb ⟨i+2,hi⟩:E)-(fEmb ⟨i,by omega⟩:E):=by
     intro i hi;set d0:=fEmb ⟨i,by omega⟩;set d_mid:=fEmb ⟨i+1,by omega⟩;set d2:=fEmb ⟨i+2,hi⟩;have hd0_G:d0∈Ga:=(zMj.mp (zQb F rfl ⟨i,by omega⟩)).1
     have hdmid_G:d_mid∈Ga:=(zMj.mp (zQb F rfl ⟨i+1,by omega⟩)).1;have hd2_G:d2∈Ga:=(zMj.mp (zQb F rfl ⟨i+2,hi⟩)).1;have h0m:d0 < d_mid:=fEmb.strictMono (by show i < i+1;omega)
     have hm2:d_mid < d2:=fEmb.strictMono (by show i+1 < i+2;omega);have h0m_ge:d0+a<=d_mid:=(hGa_mem d0 hd0_G).2.2 d_mid (hGa_mem d_mid hdmid_G).1 h0m;have hm2_ge:d_mid+a<=d2:=(hGa_mem d_mid hdmid_G).2.2 d2 (hGa_mem d2 hd2_G).1 hm2;set b:ℕ:=d2-d0
     have hb_ge2a:2*a<=b:=by omega
     have hd2_eq:d2=d0+b:=by omega
     have hstep:=zZaQ hv hD hH hHD ha_pos hb_ge2a ha_lb
      (hS'_sub (hGa_mem d0 hd0_G).1) (hS'_sub (hGa_mem d0 hd0_G).2.1)
      (hd2_eq ▸ hS'_sub (hGa_mem d2 hd2_G).1) (hd2_eq ▸ hS'_sub (hGa_mem d2 hd2_G).2.1)
     have hdiff:(d2:E)-(d0:E)=(b:E):=by rw [hd2_eq];push_cast;ring
     rwa [hdiff]
    let q2:ℕ:=(k-1)/2
    have hq2_sep:(q2:E)*((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) ≤ 896*(H:E)*(D:E)^4/((v:E)*(a:E)^3):=by
     let fStep:ℕ->E:=fun j =>
      if h:2*(j+1) < k then
        (fEmb ⟨2*(j+1),h⟩:E)-(fEmb ⟨2*j,by omega⟩:E)
      else 0
     have htele:∑ j∈zQa q2,fStep j = (fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=by
      have hgen:∀ n:ℕ,(hn:n<=q2) → ∑ j∈zQa n,fStep j = (fEmb ⟨2*n,by dsimp [q2,k] at *;omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=by
        intro n hn;induction n with
        | zero=>simp
        | succ n ih =>
          rw [sum_range_succ,ih (by omega)];have hn':2*(n+1) < k:=by dsimp [q2,k] at hn ⊢;omega
          simp only [fStep,hn',↓reduceDIte];ring
      exact hgen q2 le_rfl
     have hle_span:(fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)-(fEmb ⟨0,by omega⟩:E) ≤ (fEmb ⟨k-1,by omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=by
      have:fEmb ⟨2*q2,by dsimp [q2,k];omega⟩<=fEmb ⟨k-1,by omega⟩ :=fEmb.monotone (by show 2*q2<=k-1;dsimp [q2,k];omega)
      linarith [show (fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)<=(fEmb ⟨k-1,by omega⟩:E) by exact_mod_cast this]
     calc
      (q2:E)*((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E)
          = ∑ _j∈zQa q2,((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E):=by simp
      _ <= ∑ j∈zQa q2,fStep j:=by
        apply zMl;intro j hj;have hj':=zQh.mp hj;have hlt:2*(j+1) < k:=by dsimp [q2,k] at hj' ⊢;omega
        have h:=hstep_F (2*j) (by omega)
        have heq:fStep j=(fEmb ⟨2*j+2,by omega⟩:E)-(fEmb ⟨2*j,by omega⟩:E):=by
          simp only [fStep,hlt,↓reduceDIte];have hfin:(⟨2*(j+1),hlt⟩:Fin k)=⟨2*j+2,by omega⟩:=Fin.ext (by dsimp;omega);rw [hfin]
        rw [heq];exact h
      _ = (fEmb ⟨2*q2,by dsimp [q2,k];omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=htele
      _ <= (fEmb ⟨k-1,by omega⟩:E)-(fEmb ⟨0,by omega⟩:E):=hle_span
      _ <= 896*(H:E)*(D:E)^4/((v:E)*(a:E)^3):=hspan_F
    have hstep_pos:0 < ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) :=rpow_pos_of_pos (by positivity) _;have hq2_le:(q2:E)<=(896*(H:E)*(D:E)^4/((v:E)*(a:E)^3)) / ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) :=(le_div_iff₀ hstep_pos).mpr hq2_sep
    have hsimp:(896*(H:E)*(D:E)^4/((v:E)*(a:E)^3)) / ((D:E)^5/(9*(v:E)*(a:E)))^(1/3:E) ≤ 2000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by
     rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) haR_pos.le,mul_rpow (by norm_num) hvR.le,← zMf (D:E) 5,← rpow_mul hDR.le,Nat.cast_ofNat]
     have h9:(9:E)^(1/3:E)<=2000/896:=by
      have hle:(9:E)<=(2000/896:E)^3:=by norm_num
      have hrp:=rpow_le_rpow (by norm_num) hle (by norm_num:(0:E)<=1/3);rw [← zMf (2000/896:E) 3,← rpow_mul (by norm_num)] at hrp;norm_num at hrp ⊢;exact hrp
     have hD_id:(D:E)^4/(D:E)^((5:E)*(1/3:E))=(D:E)^(7/3:E):=by
      rw [div_eq_mul_inv,← zMf (D:E) 4,← rpow_neg hDR.le,← zMg hDR];norm_num
     have hv_id:(v:E)^(1/3:E)/(v:E)=1/(v:E)^(2/3:E):=by
      rw [div_eq_mul_inv]
      conv_rhs=>rw [one_div,← rpow_neg hvR.le]
      conv_lhs=>arg 2;arg 1;rw [← rpow_one (v:E)]
      rw [← rpow_neg hvR.le,← zMg hvR];norm_num
     have ha_id:(a:E)^(1/3:E)/(a:E)^3=1/(a:E)^(8/3:E):=by
      rw [div_eq_mul_inv,← zMf (a:E) 3,← rpow_neg haR_pos.le,← zMg haR_pos]
      conv_rhs=>rw [one_div,← rpow_neg haR_pos.le]
      norm_num
     have hre:(896*(H:E)*(D:E)^4/((v:E)*(a:E)^3)) / ((D:E)^((5:E)*(1/3:E))/((9:E)^(1/3:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E))) = (896*(9:E)^(1/3:E))*(H:E)*((D:E)^4/(D:E)^((5:E)*(1/3:E))) * ((v:E)^(1/3:E)/(v:E))*((a:E)^(1/3:E)/(a:E)^3):=by
      field_simp [hvR.ne',haR_pos.ne',(rpow_pos_of_pos hDR ((5:E)*(1/3:E))).ne',(rpow_pos_of_pos (by norm_num:(0:E) < 9) (1/3:E)).ne',(rpow_pos_of_pos hvR (1/3:E)).ne',(rpow_pos_of_pos haR_pos (1/3:E)).ne']
     rw [hre,hD_id,hv_id,ha_id];have h896:896*(9:E)^(1/3:E)<=2000:=by linarith
     have hfac:(H:E)*(D:E)^(7/3:E)*(1/(v:E)^(2/3:E))*(1/(a:E)^(8/3:E)) = (H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by ring
     calc
      896*(9:E)^(1/3:E)*(H:E)*(D:E)^(7/3:E) * (1/(v:E)^(2/3:E))*(1/(a:E)^(8/3:E))
          = (896*(9:E)^(1/3:E)) * ((H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))):=by
        rw [← hfac];ring
      _ <= 2000*((H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) :=zMb h896 (by positivity)
      _ = _:=by ring
    have hk_le:(F.card:E)<=2*(q2:E)+2:=by
     have:k<=2*q2+2:=by dsimp [q2,k];omega
     exact_mod_cast this
    have h2k:2*(2000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) = 4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E)):=by ring
    linarith
  have hGa_part:Ga.card=∑ r0∈R_set,(Ga.filter (fun d=>Ia d=r0)).card:=by
   rw [← card_biUnion]
   ·
    congr 1;ext d;simp only [zQk,zMj,R_set,zQc];constructor
    · intro hd;exact ⟨Ia d,⟨d,hd,rfl⟩,hd,rfl⟩
    · rintro ⟨_,_,hd,_⟩;exact hd
   ·
    intro r1 _ r2 _ hne;dsimp only [zQQ];rw [zQt];intro d h1 h2;exact hne ((zMj.mp h1).2.symm.trans (zMj.mp h2).2)
  have hGa_cast:(Ga.card:E)<=(R_set.card:E) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))):=by
   rw [hGa_part,zQai]
   calc
    _ <= ∑ _r0∈R_set,(2+4000*(H:E)*(D:E)^(7/3:E) / ((v:E)^(2/3:E)*(a:E)^(8/3:E))):=zMl hfib_le
    _ = _:=by simp only [sum_const,nsmul_eq_mul]
  have hprod_le:(R_set.card:E) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) ≤ (45*(v:E)*(a:E)^3/(D:E)^4) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) :=zMb hR_card (by positivity)
  have hprod_eq:(45*(v:E)*(a:E)^3/(D:E)^4) * (2+4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) = 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E):=by
   have hv13:(v:E)/(v:E)^(2/3:E)=(v:E)^(1/3:E):=by
    rw [div_eq_mul_inv,← rpow_neg hvR.le]
    conv_lhs=>arg 1;rw [← rpow_one (v:E)]
    rw [← zMg hvR];norm_num
   have ha13:(a:E)^3/(a:E)^(8/3:E)=(a:E)^(1/3:E):=by
    rw [div_eq_mul_inv,← zMf (a:E) 3,← rpow_neg haR_pos.le,← zMg haR_pos];norm_num
   have hD53:(D:E)^(7/3:E)/(D:E)^4=1/(D:E)^(5/3:E):=by
    rw [div_eq_mul_inv,one_div,← zMf (D:E) 4,← rpow_neg hDR.le,← rpow_neg hDR.le,← zMg hDR];norm_num
   have h1:(45*(v:E)*(a:E)^3/(D:E)^4) * (4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))) = 180000*(H:E)*((v:E)/(v:E)^(2/3:E))*((a:E)^3/(a:E)^(8/3:E)) * ((D:E)^(7/3:E)/(D:E)^4):=by ring
   calc
    _ = 90*(v:E)*(a:E)^3/(D:E)^4 + (45*(v:E)*(a:E)^3/(D:E)^4) * (4000*(H:E)*(D:E)^(7/3:E)/((v:E)^(2/3:E)*(a:E)^(8/3:E))):=by ring
    _ = 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)*(1/(D:E)^(5/3:E)):=by rw [h1,hv13,ha13,hD53]
    _ = _:=by ring
  linarith
 ·
  rw [zQq.mp hGa,zQV,zQal];positivity
lemma zZbC {v H D:ℕ} {U:E} (hv:1<=v) (hD:1<=D) (hH:1<=H)
  (hU:1<=U) (hHD:704*H < D) (hHD2:256*H*D^2 < 3*v) :
  ((zZe v H D).card:E) ≤ 2*(H:E)/U + 4000*(v:E)*U^4/(H:E)^4 + 4*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))+4:=by
 classical
 let S:=zZe v H D;let t:=S.card;have hvR:(0:E) < (v:E):=by exact_mod_cast hv
 have hDR:(0:E) < (D:E):=by exact_mod_cast hD
 have hHR:(0:E) < (H:E):=by exact_mod_cast hH
 by_cases ht:t<=4
 ·
  have:(S.card:E)<=4:=by exact_mod_cast ht
  linarith [show (0:E)<=2*(H:E)/U+4000*(v:E)*U^4/(H:E)^4 + 4*10^5*(v:E)^(1/3:E)*U^(4/3:E) / ((H:E)^(1/3:E)*(D:E)^(1/3:E)) by positivity]
 ·
  let emb:=S.orderEmbOfFin rfl;let t':ℕ:=(t+1)/2;let S':Finset ℕ:=(zQa t').image (fun k=>if h:2*k < t then emb ⟨2*k,h⟩ else 0)
  have ht'_card:S'.card=t':=by
   rw [Finset.card_image_of_injOn]
   · exact card_range t'
   ·
    intro a ha b hb heq;have ha':2*a < t:=by have:=zQh.mp ha;dsimp [t'] at this;omega
    have hb':2*b < t:=by have:=zQh.mp hb;dsimp [t'] at this;omega
    simp only [ha',hb',↓reduceDIte] at heq
    have:=emb.injective heq
    simp at this;omega
  have hS_le_2S':S.card<=2*S'.card:=by rw [ht'_card];dsimp [t',t];omega
  have hS'_sub:S'⊆S:=by
   intro d hd;rcases zQc.mp hd with ⟨k,hk,rfl⟩;have hk':2*k < t:=by have:=zQh.mp hk;dsimp [t'] at this;omega
   simp only [hk',↓reduceDIte];exact zQb S rfl _
  have hS'_gap:∀ d1 d2:ℕ,d1∈S'->d2∈S'->d1 < d2 → ((D:E)^4/(22*(v:E)))^(1/3:E)<=((d2:E)-(d1:E)):=by
   intro d1 d2 hd1 hd2 hlt;rcases zQc.mp hd1 with ⟨k1,hk1,rfl⟩;rcases zQc.mp hd2 with ⟨k2,hk2,rfl⟩;have hk1':2*k1 < t:=by have:=zQh.mp hk1;dsimp [t'] at this;omega
   have hk2':2*k2 < t:=by have:=zQh.mp hk2;dsimp [t'] at this;omega
   simp only [hk1',hk2',↓reduceDIte] at hlt ⊢
   have hk12:k1 < k2:=by
    by_contra hge
    have:emb ⟨2*k2,hk2'⟩<=emb ⟨2*k1,hk1'⟩:=emb.monotone (by show 2*k2<=2*k1;omega)
    omega
   exact zZaR (emb ⟨2*k1,hk1'⟩) (emb ⟨2*k1+1,by omega⟩) (emb ⟨2*k2,hk2'⟩)
    hv hD hH hHD2
    (zQb S rfl _) (zQb S rfl _) (zQb S rfl _)
    (emb.strictMono (by show 2*k1 < 2*k1+1;omega))
    (emb.strictMono (by show 2*k1+1 < 2*k2;omega))
  let emb':=S'.orderEmbOfFin ht'_card;let A_max:E:=(D:E)*U/(H:E)
  let bigIdx:=(zQa (t'-1)).filter (fun i =>
   if h:i+1 < t' then A_max < ((emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩:ℕ):E) else False)
  let smallIdx:=(zQa (t'-1)).filter (fun i =>
   if h:i+1 < t' then ((emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩:ℕ):E)<=A_max else False)
  have hidx_split:t'-1=bigIdx.card+smallIdx.card:=by
   have h:=(zQaI (s:=zQa (t'-1))
    (p:=fun i=>if h:i+1 < t' then A_max < ((emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩:ℕ):E) else False)).symm
   rw [card_range] at h;rw [h];congr 1;apply congrArg Finset.card;ext i;simp only [zMj,zQh,smallIdx];constructor <;> rintro ⟨hi,hp⟩ <;> refine ⟨hi,?_⟩
   · simp only [show i+1 < t' by omega,↓reduceDIte] at hp ⊢;linarith
   · simp only [show i+1 < t' by omega,↓reduceDIte] at hp ⊢;linarith
  have hbig_le:(bigIdx.card:E)<=(H:E)/U:=by
   have hA_pos:0 < A_max:=by positivity
   have hsum_big:(bigIdx.card:E)*A_max<=(D:E):=by
    let stepDiff:ℕ->E:=fun i =>
     if h:i+1 < t' then (emb' ⟨i+1,h⟩:E)-(emb' ⟨i,by omega⟩:E) else 0
    have htele:∑ i∈zQa (t'-1),stepDiff i = (emb' ⟨t'-1,by omega⟩:E)-(emb' ⟨0,by omega⟩:E):=by
     have hgen:∀ k:ℕ,(hk:k<=t'-1) → ∑ i∈zQa k,stepDiff i = (emb' ⟨k,by omega⟩:E)-(emb' ⟨0,by omega⟩:E):=by
      intro k hk;induction k with
      | zero=>simp
      | succ k ih =>
       rw [sum_range_succ,ih (by omega)];have hk':k+1 < t':=by omega
       simp only [stepDiff,hk',↓reduceDIte];ring
     exact hgen (t'-1) le_rfl
    have hspan:(emb' ⟨t'-1,by omega⟩:E)-(emb' ⟨0,by omega⟩:E)<=(D:E):=by
     have hhi:=(zQe.mp (zMj.mp (hS'_sub (zQb S' ht'_card ⟨t'-1,by omega⟩))).1).2;have hlo:=(zQe.mp (zMj.mp (hS'_sub (zQb S' ht'_card ⟨0,by omega⟩))).1).1
     have hhiR:(emb' ⟨t'-1,by omega⟩:E)<=2*(D:E):=by exact_mod_cast hhi.le
     have hloR:(D:E)<=(emb' ⟨0,by omega⟩:E):=by exact_mod_cast hlo
     linarith
    calc
     (bigIdx.card:E)*A_max=∑ _i∈bigIdx,A_max:=by simp
     _ <= ∑ i∈bigIdx,stepDiff i:=by
      apply zMl;intro i hi;have hfl:=zMj.mp hi;have hi_lt:i+1 < t':=by have:=zQh.mp hfl.1;omega
      have hlt:A_max < ((emb' ⟨i+1,hi_lt⟩-emb' ⟨i,by omega⟩:ℕ):E):=by simpa [hi_lt] using hfl.2
      have hmono:emb' ⟨i,by omega⟩<=emb' ⟨i+1,hi_lt⟩:=emb'.monotone (by show i<=i+1;omega);rw [zQaB hmono] at hlt;simpa [stepDiff,hi_lt] using hlt.le
     _ <= ∑ i∈zQa (t'-1),stepDiff i:=by
      apply zQu (zQaN _ _);intro i _ _;dsimp [stepDiff];split_ifs with h
      ·
       have:emb' ⟨i,by omega⟩<=emb' ⟨i+1,h⟩:=emb'.monotone (by show i<=i+1;omega)
       linarith [show (emb' ⟨i,by omega⟩:E)<=(emb' ⟨i+1,h⟩:E) by exact_mod_cast this]
      · rfl
     _ <= (D:E):=htele ▸ hspan
   have h1:(bigIdx.card:E)<=(D:E)/A_max:=(le_div_iff₀ hA_pos).mpr hsum_big;have h2:(D:E)/A_max=(H:E)/U:=by dsimp [A_max];field_simp [hHR.ne',(by linarith:U≠0),hDR.ne']
   linarith
  let gapOf:ℕ->ℕ:=fun i=>if h:i+1 < t' then emb' ⟨i+1,h⟩-emb' ⟨i,by omega⟩ else 0;let A_nat:ℕ:=⌊A_max⌋₊
  let G:ℕ->Finset ℕ:=fun a =>
   (smallIdx.filter (fun i=>gapOf i=a)).image (fun i=>if h:i < t' then emb' ⟨i,h⟩ else 0)
  have hsmall_sum:(smallIdx.card:E)<=∑ a∈zQd 1 A_nat,((G a).card:E):=by
   have hpart:smallIdx.card=∑ a∈zQd 1 A_nat,(smallIdx.filter (fun i=>gapOf i=a)).card:=by
    rw [← card_biUnion]
    ·
     congr 1;ext i;simp only [zQk,zMj,zQf];constructor
     ·
      intro hi;have hfl:=zMj.mp hi;have hi_lt:i+1 < t':=by have:=zQh.mp hfl.1;omega
      have hga_pos:1<=gapOf i:=by
       simp only [gapOf,hi_lt,↓reduceDIte]
       have:=emb'.strictMono (show (⟨i,by omega⟩:Fin t') < ⟨i+1,hi_lt⟩ by simp)
       omega
      have hga_le:gapOf i<=A_nat:=by
       have hle:(gapOf i:E)<=A_max:=by simpa [gapOf,hi_lt] using hfl.2
       exact zQbQ hle
      exact ⟨gapOf i,⟨hga_pos,hga_le⟩,hi,rfl⟩
     · rintro ⟨_,_,hi,_⟩;exact hi
    ·
     intro a _ b _ hab;dsimp only [zQQ];rw [zQt];intro i hi1 hi2;exact hab ((zMj.mp hi1).2.symm.trans (zMj.mp hi2).2)
   have hcard_G:∀ a,(G a).card=(smallIdx.filter (fun i=>gapOf i=a)).card:=by
    intro a;apply Finset.card_image_of_injOn;intro i1 hi1 i2 hi2 heq
    have h1:i1 < t':=by
     have:=zQh.mp (zMj.mp (zMj.mp hi1).1).1;omega
    have h2:i2 < t':=by
     have:=zQh.mp (zMj.mp (zMj.mp hi2).1).1;omega
    simp only [h1,h2,↓reduceDIte] at heq
    have:=emb'.injective heq;simpa using this
   rw [hpart,zQai];apply zMl;intro a _;rw [hcard_G a]
  have hG_bound:∀ a∈zQd 1 A_nat,((G a).card:E) ≤ 90*(v:E)*(a:E)^3/(D:E)^4 + 180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E):=by
   intro a ha;have ha_pos:0 < a:=(zQf.mp ha).1
   have hGa_mem:∀ d∈G a,d∈S'/\d+a∈S' ∧ ∀ d'∈S',d < d'->d+a<=d':=by
    intro d hd;rcases zQc.mp hd with ⟨i,hi,rfl⟩;have hfl1:=zMj.mp hi;have hfl2:=zMj.mp hfl1.1;have hi_lt:i+1 < t':=by have:=zQh.mp hfl2.1;omega
    have hi_lt':i < t':=by omega
    have hga:emb' ⟨i+1,hi_lt⟩-emb' ⟨i,hi_lt'⟩=a:=by simpa [gapOf,hi_lt] using hfl1.2
    have hlt:emb' ⟨i,hi_lt'⟩ < emb' ⟨i+1,hi_lt⟩:=emb'.strictMono (by show i < i+1;omega);have hadd:emb' ⟨i,hi_lt'⟩+a=emb' ⟨i+1,hi_lt⟩:=by omega
    simp only [hi_lt',↓reduceDIte];refine ⟨zQb S' ht'_card _,hadd ▸ zQb S' ht'_card _,?_⟩;intro d' hd' hgt;have hd'_mem:d'∈Set.range emb':=by rw [zQas];exact hd'
    rcases hd'_mem with ⟨k,rfl⟩
    have hik:i < k.1:=by
     by_contra hle;have:=emb'.monotone (show k<=⟨i,hi_lt'⟩ by show k.1<=i;omega);omega
    have hk_ge:emb' ⟨i+1,hi_lt⟩<=emb' k:=emb'.monotone (by show i+1<=k.1;omega);omega
   exact zZbI hv hD hH hHD ha_pos hS'_sub hS'_gap hGa_mem
  have hA_nat_le:(A_nat:E)<=A_max:=zQbw (by positivity)
  have hsmall_le:(smallIdx.card:E) ≤ 2000*(v:E)*U^4/(H:E)^4 + 2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
   have h1:∑ a∈zQd 1 A_nat,((G a).card:E) ≤ (∑ a∈zQd 1 A_nat,(90*(v:E)*(a:E)^3/(D:E)^4)) + (∑ a∈zQd 1 A_nat,(180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E))):=by
    rw [← sum_add_distrib];exact zMl hG_bound
   have hsum1:∑ a∈zQd 1 A_nat,(90*(v:E)*(a:E)^3/(D:E)^4) ≤ 2000*(v:E)*U^4/(H:E)^4:=by
    calc
     _ <= ∑ _a∈zQd 1 A_nat,(90*(v:E)*A_max^3/(D:E)^4):=by
      apply zMl;intro a ha;have ha_le:(a:E)<=A_max:=le_trans (by exact_mod_cast (zQf.mp ha).2) hA_nat_le;gcongr
     _ = ((zQd 1 A_nat).card:E)*(90*(v:E)*A_max^3/(D:E)^4):=by simp
     _ <= A_max*(90*(v:E)*A_max^3/(D:E)^4):=by
      rw [zQaY];simp only [zQao];exact zMb hA_nat_le (by positivity)
     _ = 90*(v:E)*U^4/(H:E)^4:=by dsimp [A_max];field_simp [hDR.ne',hHR.ne']
     _ <= 2000*(v:E)*U^4/(H:E)^4:=by
      have h90:90*(v:E)*U^4/(H:E)^4=90*((v:E)*U^4/(H:E)^4):=by ring
      have h2k:2000*(v:E)*U^4/(H:E)^4=2000*((v:E)*U^4/(H:E)^4):=by ring
      have:0<=(v:E)*U^4/(H:E)^4:=by positivity
      linarith
   have hsum2:∑ a∈zQd 1 A_nat,(180000*(H:E)*(v:E)^(1/3:E)*(a:E)^(1/3:E)/(D:E)^(5/3:E)) ≤ 2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
    calc
     _ <= ∑ _a∈zQd 1 A_nat,(180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E)):=by
      apply zMl;intro a ha;have ha_le:(a:E)<=A_max:=le_trans (by exact_mod_cast (zQf.mp ha).2) hA_nat_le;have hrp:(a:E)^(1/3:E)<=A_max^(1/3:E) :=rpow_le_rpow (zQg a) ha_le (by norm_num);gcongr
     _ = ((zQd 1 A_nat).card:E) * (180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E)):=by simp
     _ <= A_max*(180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E)):=by
      rw [zQaY];simp only [zQao];exact zMb hA_nat_le (by positivity)
     _ = 180000*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
      have hA_pos:0 < A_max:=by positivity
      have hA43:A_max*A_max^(1/3:E)=A_max^(4/3:E):=by
       conv_lhs=>arg 1;rw [← rpow_one A_max]
       rw [← zMg hA_pos];norm_num
      have hA_exp:A_max^(4/3:E) = (D:E)^(4/3:E)*U^(4/3:E)/(H:E)^(4/3:E):=by
       dsimp [A_max];rw [div_rpow (by positivity) hHR.le,mul_rpow hDR.le (by linarith)]
      have hH13:(H:E)/(H:E)^(4/3:E)=1/(H:E)^(1/3:E):=by
       rw [div_eq_mul_inv,one_div,← rpow_neg hHR.le,← rpow_neg hHR.le]
       conv_lhs=>arg 1;rw [← rpow_one (H:E)]
       rw [← zMg hHR];norm_num
      have hD13:(D:E)^(4/3:E)/(D:E)^(5/3:E)=1/(D:E)^(1/3:E):=by
       rw [div_eq_mul_inv,one_div,← rpow_neg hDR.le,← rpow_neg hDR.le,← zMg hDR];norm_num
      calc
       A_max*(180000*(H:E)*(v:E)^(1/3:E)*A_max^(1/3:E)/(D:E)^(5/3:E))
         = 180000*(H:E)*(v:E)^(1/3:E)*(A_max*A_max^(1/3:E))/(D:E)^(5/3:E):=by ring
       _ = 180000*(v:E)^(1/3:E)*U^(4/3:E) * ((H:E)/(H:E)^(4/3:E))*((D:E)^(4/3:E)/(D:E)^(5/3:E)):=by rw [hA43,hA_exp];ring
       _ = 180000*(v:E)^(1/3:E)*U^(4/3:E) * (1/(H:E)^(1/3:E))*(1/(D:E)^(1/3:E)):=by rw [hH13,hD13]
       _ = _:=by ring
     _ <= 2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by
      have h18:180000*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)) = 180000*((v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))):=by ring
      have h20:2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)) = 200000*((v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))):=by ring
      have:0<=(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by positivity
      linarith
   linarith
  have hS_final:(S.card:E)<=2*((bigIdx.card:E)+(smallIdx.card:E)+1):=by
   have h1:t'<=bigIdx.card+smallIdx.card+1:=by omega
   have h2:S.card<=2*(bigIdx.card+smallIdx.card+1):=by
    have:=hS_le_2S';rw [ht'_card] at this;omega
   exact_mod_cast h2
  have h2H:2*((H:E)/U)=2*(H:E)/U:=by ring
  have h2_1:2*(2000*(v:E)*U^4/(H:E)^4)=4000*(v:E)*U^4/(H:E)^4:=by ring
  have h2_2:2*(2*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E))) = 4*10^5*(v:E)^(1/3:E)*U^(4/3:E)/((H:E)^(1/3:E)*(D:E)^(1/3:E)):=by ring
  linarith
lemma zZaI (C δ:E) (hδ:0 < δ) :
  ∃ N₀:ℕ,1<=N₀/\∀ n:ℕ,N₀<=n->C<=(n:E)^δ:=by
 let M:E:=max C 1;have hM:1<=M:=zMn _ _;let N₀:ℕ:=⌈M^(1/δ)⌉₊+1;refine ⟨N₀,by omega,?_⟩;intro n hn
 have hnM:M^(1/δ)<=(n:E):=by
  have h1:M^(1/δ)<=(⌈M^(1/δ)⌉₊:E):=zQax _;have h2:(⌈M^(1/δ)⌉₊:E)<=(n:E):=by exact_mod_cast (show ⌈M^(1/δ)⌉₊<=n by omega)
  exact h1.trans h2
 have hrp:=rpow_le_rpow (by positivity) hnM hδ.le;rw [← rpow_mul (by linarith),one_div_mul_cancel hδ.ne',rpow_one] at hrp;exact (zMm C 1).trans hrp
lemma zZbP (δ:E) (hδ:0 < δ) :
  ∃ N₀:ℕ,2<=N₀/\∀ n:ℕ,N₀<=n->((Nat.log 2 (2*n)+2:ℕ):E)<=(n:E)^δ:=by
 have hc_pos:0 < δ/2*Real.log 2:=mul_pos (half_pos hδ) (Real.log_pos (by norm_num));obtain ⟨N1,_,hN1⟩:=zZaI (2^(δ/2)/(δ/2*Real.log 2)+2) (δ/2) (half_pos hδ);refine ⟨max N1 2,zMn _ _,?_⟩;intro n hn
 have hn1:N1<=n:=le_trans (zMm _ _) hn;have hn_pos:(0:E) < (n:E):=by exact_mod_cast (show 0 < n by omega)
 have h2k:(2:E)^(Nat.log 2 (2*n))<=2*(n:E):=by exact_mod_cast zQK 2 (by omega:2*n≠0)
 have hlog_le:(Nat.log 2 (2*n):E)*(δ/2*Real.log 2)<=(2*(n:E))^(δ/2):=by
  have h1:(Nat.log 2 (2*n):E)*(δ/2*Real.log 2) ≤ Real.exp ((Nat.log 2 (2*n):E)*(δ/2*Real.log 2)):=by linarith [Real.add_one_le_exp ((Nat.log 2 (2*n):E)*(δ/2*Real.log 2))]
  have h2:Real.exp ((Nat.log 2 (2*n):E)*(δ/2*Real.log 2)) = ((2:E)^(Nat.log 2 (2*n)))^(δ/2):=by rw [Real.rpow_def_of_pos (by positivity),log_pow];congr 1;ring
  have h3:((2:E)^(Nat.log 2 (2*n)))^(δ/2)<=(2*(n:E))^(δ/2) :=rpow_le_rpow (by positivity) h2k (half_pos hδ).le;exact h1.trans (h2 ▸ h3)
 have hdiv:(Nat.log 2 (2*n):E)<=(2^(δ/2)/(δ/2*Real.log 2))*(n:E)^(δ/2):=by
  rw [mul_rpow (by norm_num) hn_pos.le] at hlog_le;rw [div_mul_eq_mul_div,le_div_iff₀ hc_pos];linarith
 have hn_half_ge1:(1:E)<=(n:E)^(δ/2) :=one_le_rpow (by exact_mod_cast (show 1<=n by omega)) (half_pos hδ).le;have hN1_bd:=hN1 n hn1;have hsplit:(n:E)^δ=(n:E)^(δ/2)*(n:E)^(δ/2):=by rw [← zMg hn_pos];congr 1;ring
 push_cast
 calc
  (Nat.log 2 (2*n):E)+2
    ≤ (2^(δ/2)/(δ/2*Real.log 2))*(n:E)^(δ/2)+2*(n:E)^(δ/2):=by linarith
  _ = (2^(δ/2)/(δ/2*Real.log 2)+2)*(n:E)^(δ/2):=by ring
  _ <= (n:E)^(δ/2)*(n:E)^(δ/2) :=zMb hN1_bd (rpow_nonneg hn_pos.le _)
  _ = (n:E)^δ:=hsplit.symm
set_option maxHeartbeats 1600000 in
theorem zZbO {ε:E} (hε:0 < ε) (hε_le:ε<=1/1000) :
  ∃ V₀:ℕ,1000<=V₀/\∀ v:ℕ,V₀<=v → ∃ j∈zQs 0 ⌈(v:E)^(1/5+ε)⌉₊,Squarefree (v+j):=by
 obtain ⟨N_log,_,hN_log⟩:=zZbP (ε/10) (by linarith);obtain ⟨N_c1,_,hN_c1⟩:=zZaI (10^8:E) (ε/10) (by linarith);obtain ⟨N_c2,_,hN_c2⟩:=zZaI (10^8:E) (1/100:E) (by norm_num)
 let V₀:ℕ:=max 1000 (max N_log (max N_c1 N_c2));refine ⟨V₀,zMm _ _,?_⟩;intro v hv;have hv_1000:1000<=v:=le_trans (zMm _ _) hv;have hv_log:N_log<=v:=le_trans (le_trans (zMm _ _) (zMn _ _)) hv
 have hv_c1:N_c1<=v:=le_trans (le_trans (zMm _ _) (le_trans (zMn _ _) (zMn _ _))) hv;have hv_c2:N_c2<=v:=le_trans (le_trans (zMn _ _) (le_trans (zMn _ _) (zMn _ _))) hv
 have hvR:(0:E) < (v:E):=by exact_mod_cast (show 0 < v by omega)
 have hv_ge1:(1:E)<=(v:E):=by exact_mod_cast (show 1<=v by omega)
 have hv_c1_bd:(10^8:E)<=(v:E)^(ε/10):=hN_c1 v hv_c1;have hv_c2_bd:(10^8:E)<=(v:E)^(1/100:E):=hN_c2 v hv_c2;set H:ℕ:=⌈(v:E)^(1/5+ε)⌉₊;have hH_lo:(v:E)^(1/5+ε)<=(H:E):=zQax _
 have hH_ge_100:(10^8:E)<=(H:E):=by
  have h1:(v:E)^(1/100:E)<=(v:E)^(1/5+ε) :=zMe hv_ge1 (by linarith);linarith
 have hH_100:10^8<=H:=by exact_mod_cast hH_ge_100
 have hH_hi:(H:E)<=2*(v:E)^(1/5+ε):=by
  have h1:(H:E) < (v:E)^(1/5+ε)+1:=zQbg (by positivity);have h2:(1:E)<=(v:E)^(1/5+ε):=one_le_rpow hv_ge1 (by linarith);linarith
 let K:ℕ:=Nat.log 2 (2*v)+2;have hK_le:(K:E)<=(v:E)^(ε/10):=hN_log v hv_log;have hK_pos:(0:E) < (K:E):=by exact_mod_cast (show 0 < K by dsimp [K];omega)
 let D_of:ℕ->ℕ:=fun t=>(H/4)*2^t
 have hdyad_bound:∀ D:ℕ,H/4<=D->D^2 < 2*v → ((zZe v H D).card:E)<=(H:E)/(8*(K:E)):=by
  intro D hD_lo hD_hi;have hD_ge1:1<=D:=by omega
  have hDR:(0:E) < (D:E):=by exact_mod_cast hD_ge1
  have hDR_lo:(H:E)/8<=(D:E):=by
   have:H<=4*D+3:=by omega
   have h1:(H:E)<=4*(D:E)+3:=by exact_mod_cast this
   linarith
  have hDR_hi:(D:E)<=2*(v:E)^(1/2:E):=by
   have h1:(D:E)^2<=4*(v:E):=by
    have:(D:E)^2 < 2*(v:E):=by exact_mod_cast hD_hi
    linarith
   have hrp:=rpow_le_rpow (sq_nonneg _) h1 (by norm_num:(0:E)<=1/2);rw [← zMf (D:E) 2,← rpow_mul hDR.le,mul_rpow (by norm_num) hvR.le] at hrp;norm_num at hrp;exact hrp
  have hTarget_lb:(v:E)^(1/5+9*ε/10)/8<=(H:E)/(8*(K:E)):=by
   have h1:(v:E)^(1/5+ε)/(v:E)^(ε/10)=(v:E)^(1/5+9*ε/10):=by rw [div_eq_mul_inv,← rpow_neg hvR.le,← zMg hvR];congr 1;ring
   rw [← h1];have h2:(v:E)^(1/5+ε)/(v:E)^(ε/10)<=(H:E)/(K:E) :=div_le_div₀ (by positivity) hH_lo hK_pos hK_le;have h3:(H:E)/(8*(K:E))=((H:E)/(K:E))/8:=by ring
   rw [h3];linarith
  have hTarget_32:(v:E)^(1/5+9*ε/10)/32<=(H:E)/(32*(K:E)):=by
   have:(H:E)/(32*(K:E))=((H:E)/(8*(K:E)))/4:=by ring
   linarith
  by_cases hA:(D:E)<=(v:E)^(1/4:E)
  ·
   have h4H:4*H<=D^2:=by
    have h1:(H/4)^2<=D^2:=zQB hD_lo 2;have h2:H<=4*(H/4)+3:=by omega
    have h3:4*H<=(H/4)^2:=by nlinarith
    omega
   have hHS:=zZaw (show 1<=v by omega) hD_ge1 (show 1<=H by omega) h4H
   have ht1:(v:E)^(1/10:E)*(D:E)^(2/5:E)<=(v:E)^(1/5:E):=by
    have h1:(D:E)^(2/5:E)<=((v:E)^(1/4:E))^(2/5:E) :=rpow_le_rpow hDR.le hA (by norm_num);rw [← rpow_mul hvR.le] at h1
    calc
     (v:E)^(1/10:E)*(D:E)^(2/5:E)
       ≤ (v:E)^(1/10:E)*(v:E)^((1/4:E)*(2/5:E)) :=
      zMa h1 (by positivity)
     _ = (v:E)^(1/5:E):=by rw [← zMg hvR];congr 1;norm_num
   have ht2:(D:E)^(2/3:E)*(H:E)^(1/6:E)<=2*(v:E)^(1/5+ε/6):=by
    have h1:(D:E)^(2/3:E)<=(v:E)^(1/6:E):=by
     have h:=rpow_le_rpow hDR.le hA (by norm_num:(0:E)<=2/3);rw [← rpow_mul hvR.le] at h;norm_num at h;exact h
    have h2:(H:E)^(1/6:E)<=2*(v:E)^((1/5+ε)/6):=by
     have h:=rpow_le_rpow (zQg H) hH_hi (by norm_num:(0:E)<=1/6);rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hvR.le] at h
     have h216:(2:E)^(1/6:E)<=2:=by
      calc
       (2:E)^(1/6:E)<=(2:E)^(1:E):=zMe (by norm_num) (by norm_num)
       _ = 2:=rpow_one 2
     calc
      (H:E)^(1/6:E)<=(2:E)^(1/6:E)*(v:E)^((1/5+ε)*(1/6:E)):=h
      _ <= 2*(v:E)^((1/5+ε)/6):=by
       rw [show (1/5+ε)*(1/6:E)=(1/5+ε)/6 by ring];exact zMb h216 (by positivity)
    calc
     (D:E)^(2/3:E)*(H:E)^(1/6:E)
       ≤ (v:E)^(1/6:E)*(2*(v:E)^((1/5+ε)/6)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
     _ = 2*((v:E)^(1/6:E)*(v:E)^((1/5+ε)/6)):=by ring
     _ = 2*(v:E)^(1/5+ε/6):=by rw [← zMg hvR];congr 1;ring
   have ht3:(H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)<=2*(v:E)^(1/5+ε/6):=by
    have h1:(D:E)/(v:E)^(1/4:E)<=1:=(div_le_one (by positivity)).mpr hA
    have h2:(H:E)^(1/4:E)<=2*(v:E)^((1/5+ε)/4):=by
     have h:=rpow_le_rpow (zQg H) hH_hi (by norm_num:(0:E)<=1/4);rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hvR.le] at h
     have h214:(2:E)^(1/4:E)<=2:=by
      calc
       (2:E)^(1/4:E)<=(2:E)^(1:E):=zMe (by norm_num) (by norm_num)
       _ = 2:=rpow_one 2
     calc
      (H:E)^(1/4:E)<=(2:E)^(1/4:E)*(v:E)^((1/5+ε)*(1/4:E)):=h
      _ <= 2*(v:E)^((1/5+ε)/4):=by
       rw [show (1/5+ε)*(1/4:E)=(1/5+ε)/4 by ring];exact zMb h214 (by positivity)
    have h3:(v:E)^((1/5+ε)/4)<=(v:E)^(1/5+ε/6) :=zMe hv_ge1 (by linarith)
    calc
     (H:E)^(1/4:E)*(D:E)/(v:E)^(1/4:E)
       = (H:E)^(1/4:E)*((D:E)/(v:E)^(1/4:E)):=by ring
     _ <= (H:E)^(1/4:E)*1:=zMa h1 (by positivity)
     _ = (H:E)^(1/4:E):=mul_one _
     _ <= 2*(v:E)^(1/5+ε/6):=by linarith
   have ht4:(1:E)<=(v:E)^(1/5+ε/6):=one_le_rpow hv_ge1 (by linarith);have ht1':(v:E)^(1/5:E)<=(v:E)^(1/5+ε/6) :=zMe hv_ge1 (by linarith);have htot:((zZe v H D).card:E)<=18*10^5*(v:E)^(1/5+ε/6):=by linarith
   have hgap_exp:8*(18*10^5:E)<=(v:E)^(9*ε/10-ε/6):=by
    have h1:(v:E)^(ε/10)<=(v:E)^(9*ε/10-ε/6) :=zMe hv_ge1 (by linarith);linarith
   have hfinal:18*10^5*(v:E)^(1/5+ε/6)<=(v:E)^(1/5+9*ε/10)/8:=by
    rw [le_div_iff₀ (by norm_num)]
    calc
     18*10^5*(v:E)^(1/5+ε/6)*8
       = (8*(18*10^5:E))*(v:E)^(1/5+ε/6):=by ring
     _ <= (v:E)^(9*ε/10-ε/6)*(v:E)^(1/5+ε/6) :=zMb hgap_exp (by positivity)
     _ = (v:E)^(1/5+9*ε/10):=by rw [← zMg hvR];congr 1;ring
   exact htot.trans (hfinal.trans hTarget_lb)
  ·
   push Not at hA
   by_cases hB:(D:E)<=(v:E)^(2/5-ε)
   ·
    have hHD:704*H < D:=by
     have h1:(704:E)*(H:E)<=1408*(v:E)^(1/5+ε):=by linarith
     have h2:(1408:E)<=(v:E)^(1/100:E):=by linarith
     have h3:(v:E)^(1/100:E)<=(v:E)^(1/20-ε) :=zMe hv_ge1 (by linarith)
     have h4:1408*(v:E)^(1/5+ε) < (v:E)^(1/4:E):=by
      have hmul:(1408:E)*(v:E)^(1/5+ε)<=(v:E)^(1/20-ε)*(v:E)^(1/5+ε) :=zMb (h2.trans h3) (by positivity);have heq:(v:E)^(1/20-ε)*(v:E)^(1/5+ε)=(v:E)^(1/4:E):=by rw [← zMg hvR];congr 1;ring
      have hstrict:(1408:E) < (v:E)^(1/20-ε):=by linarith
      calc
       1408*(v:E)^(1/5+ε) < (v:E)^(1/20-ε)*(v:E)^(1/5+ε) :=mul_lt_mul_of_pos_right hstrict (by positivity)
       _ = (v:E)^(1/4:E):=heq
     have:(704*(H:E)) < (D:E):=by linarith
     exact_mod_cast this
    have hHD2:256*H*D^2 < 3*v:=by
     have h1:256*(H:E)*(D:E)^2<=512*(v:E)^(1-ε):=by
      have hD2:(D:E)^2<=(v:E)^(4/5-2*ε):=by
       have h:=pow_le_pow_left₀ hDR.le hB 2;rw [← zMf ((v:E)^(2/5-ε)) 2,← rpow_mul hvR.le] at h;exact h.trans_eq (by congr 1;push_cast;ring)
      calc
       256*(H:E)*(D:E)^2<=256*(2*(v:E)^(1/5+ε))*(v:E)^(4/5-2*ε):=by
        have:=mul_le_mul hH_hi hD2 (sq_nonneg _) (by positivity)
        linarith
       _ = 512*((v:E)^(1/5+ε)*(v:E)^(4/5-2*ε)):=by ring
       _ = 512*(v:E)^(1-ε):=by rw [← zMg hvR];congr 1;ring
     have h512:(512:E) < 3*(v:E)^ε:=by
      have:(v:E)^(ε/10)<=(v:E)^ε:=zMe hv_ge1 (by linarith)
      linarith
     have h2:512*(v:E)^(1-ε) < 3*(v:E):=by
      calc
       512*(v:E)^(1-ε) < (3*(v:E)^ε)*(v:E)^(1-ε) :=mul_lt_mul_of_pos_right h512 (by positivity)
       _ = 3*((v:E)^ε*(v:E)^(1-ε)):=by ring
       _ = 3*(v:E):=by rw [← zMg hvR];simp
     have:(256*(H:E)*(D:E)^2) < 3*(v:E):=zMo h1 h2
     exact_mod_cast this
    let U:E:=(v:E)^(ε/2);have hU_ge1:1<=U:=one_le_rpow hv_ge1 (by linarith);have hRB:=zZbC (show 1<=v by omega) hD_ge1 (show 1<=H by omega) hU_ge1 hHD hHD2
    have hterm1:2*(H:E)/U<=(H:E)/(32*(K:E)):=by
     have h64K:64*(K:E)<=U:=by
      have h1:(v:E)^(ε/10)*(v:E)^(ε/10)<=(v:E)^(ε/2):=by
       rw [← zMg hvR];exact zMe hv_ge1 (by linarith)
      have h2:64*(K:E)<=(v:E)^(ε/10)*(v:E)^(ε/10) :=mul_le_mul (by linarith) hK_le hK_pos.le (by positivity);exact h2.trans h1
     have hU_pos:0 < U:=by positivity
     rw [div_le_div_iff₀ hU_pos (by positivity)];nlinarith [zMq (zQg H) (by linarith:(0:E)<=U-64*(K:E))]
    have hterm2:4000*(v:E)*U^4/(H:E)^4<=(H:E)/(32*(K:E)):=by
     have hU4:U^4=(v:E)^(2*ε):=by dsimp [U];rw [← zMf _ 4,← rpow_mul hvR.le];congr 1;ring
     have hH4:(v:E)^(4/5+4*ε)<=(H:E)^4:=by
      have h:=pow_le_pow_left₀ (by positivity) hH_lo 4;rw [← zMf ((v:E)^(1/5+ε)) 4,← rpow_mul hvR.le] at h;exact (by congr 1;push_cast;ring:(v:E)^(4/5+4*ε)=_).trans_le h
     have hle1:4000*(v:E)*U^4/(H:E)^4<=4000*(v:E)^(1/5-2*ε):=by
      rw [hU4]
      calc
       4000*(v:E)*(v:E)^(2*ε)/(H:E)^4
         ≤ 4000*(v:E)*(v:E)^(2*ε)/(v:E)^(4/5+4*ε) :=
        zMc (by positivity) (by positivity) hH4
       _ = 4000*((v:E)^(1:E)*(v:E)^(2*ε)*((v:E)^(4/5+4*ε))⁻¹):=by rw [rpow_one];ring
       _ = 4000*(v:E)^(1/5-2*ε):=by rw [← rpow_neg hvR.le,← zMg hvR,← zMg hvR];congr 2;ring
     have hle2:4000*(v:E)^(1/5-2*ε)<=(v:E)^(1/5+9*ε/10)/32:=by
      rw [le_div_iff₀ (by norm_num)]
      have h1:(32*4000:E)<=(v:E)^(29*ε/10):=by
       have:(v:E)^(ε/10)<=(v:E)^(29*ε/10) :=zMe hv_ge1 (by linarith)
       linarith
      calc
       4000*(v:E)^(1/5-2*ε)*32=(32*4000:E)*(v:E)^(1/5-2*ε):=by ring
       _ <= (v:E)^(29*ε/10)*(v:E)^(1/5-2*ε) :=zMb h1 (by positivity)
       _ = (v:E)^(1/5+9*ε/10):=by rw [← zMg hvR];congr 1;ring
     linarith
    have hterm3:4*10^5*(v:E)^(1/3:E)*U^(4/3:E) / ((H:E)^(1/3:E)*(D:E)^(1/3:E))<=(H:E)/(32*(K:E)):=by
     have hU43:U^(4/3:E)=(v:E)^(2*ε/3):=by dsimp [U];rw [← rpow_mul hvR.le];congr 1;ring
     have hH13:(v:E)^((1/5+ε)/3)<=(H:E)^(1/3:E):=by
      have h:=rpow_le_rpow (by positivity) hH_lo (by norm_num:(0:E)<=1/3);rw [← rpow_mul hvR.le] at h;convert h using 2;ring
     have hD13:(v:E)^(1/12:E)<=(D:E)^(1/3:E):=by
      have h:=rpow_le_rpow (by positivity) hA.le (by norm_num:(0:E)<=1/3);rw [← rpow_mul hvR.le] at h;norm_num at h;exact h
     have hle1:4*10^5*(v:E)^(1/3:E)*U^(4/3:E) / ((H:E)^(1/3:E)*(D:E)^(1/3:E)) ≤ 4*10^5*(v:E)^(11/60+ε/3):=by
      rw [hU43]
      calc
       _ <= 4*10^5*(v:E)^(1/3:E)*(v:E)^(2*ε/3) / ((v:E)^((1/5+ε)/3)*(v:E)^(1/12:E)) := zMc (by positivity) (by positivity)
         (mul_le_mul hH13 hD13 (by positivity) (by positivity))
       _ = 4*10^5*((v:E)^(1/3:E)*(v:E)^(2*ε/3) * (((v:E)^((1/5+ε)/3))⁻¹*((v:E)^(1/12:E))⁻¹)):=by rw [div_eq_mul_inv,mul_inv];ring
       _ = 4*10^5*(v:E)^(11/60+ε/3):=by
        rw [← rpow_neg hvR.le,← rpow_neg hvR.le,← zMg hvR,← zMg hvR,← zMg hvR];congr 2;ring
     have hle2:4*10^5*(v:E)^(11/60+ε/3)<=(v:E)^(1/5+9*ε/10)/32:=by
      rw [le_div_iff₀ (by norm_num)]
      have h1:(32*(4*10^5):E)<=(v:E)^(1/60+17*ε/30):=by
       have:(v:E)^(1/100:E)<=(v:E)^(1/60+17*ε/30) :=zMe hv_ge1 (by linarith)
       linarith
      calc
       4*10^5*(v:E)^(11/60+ε/3)*32
         = (32*(4*10^5):E)*(v:E)^(11/60+ε/3):=by ring
       _ <= (v:E)^(1/60+17*ε/30)*(v:E)^(11/60+ε/3) :=zMb h1 (by positivity)
       _ = (v:E)^(1/5+9*ε/10):=by rw [← zMg hvR];congr 1;ring
     linarith
    have hterm4:(4:E)<=(H:E)/(32*(K:E)):=by
     have:(v:E)^(1/100:E)<=(v:E)^(1/5+9*ε/10) :=zMe hv_ge1 (by linarith)
     linarith
    have h4x:4*((H:E)/(32*(K:E)))=(H:E)/(8*(K:E)):=by ring
    linarith
   ·
    push Not at hB
    have hHD:14*H < D:=by
     have h1:14*(H:E)<=28*(v:E)^(1/5+ε):=by linarith
     have h2:(28:E) < (v:E)^(1/5-2*ε):=by
      have:(v:E)^(1/100:E)<=(v:E)^(1/5-2*ε) :=zMe hv_ge1 (by linarith)
      linarith
     have h3:28*(v:E)^(1/5+ε) < (v:E)^(2/5-ε):=by
      calc
       28*(v:E)^(1/5+ε) < (v:E)^(1/5-2*ε)*(v:E)^(1/5+ε) :=mul_lt_mul_of_pos_right h2 (by positivity)
       _ = (v:E)^(2/5-ε):=by rw [← zMg hvR];congr 1;ring
     have:14*(H:E) < (D:E):=by linarith
     exact_mod_cast this
    have hvD:8*(v+H) < D^3:=by
     have hH_le_v:(H:E)<=(v:E):=by
      have:(v:E)^(1/5+ε)<=(v:E)^(1/2:E) :=zMe hv_ge1 (by linarith)
      have:(2:E)<=(v:E)^(1/2:E):=by
       have h:=zMe hv_ge1 (show (1/100:E)<=1/2 by norm_num);linarith
      have hv2:(v:E)^(1/2:E)*(v:E)^(1/2:E)=(v:E):=by rw [← zMg hvR];norm_num
      nlinarith
     have h1:8*((v:E)+(H:E))<=16*(v:E):=by linarith
     have h2:(16:E) < (v:E)^(1/5-3*ε):=by
      have:(v:E)^(1/100:E)<=(v:E)^(1/5-3*ε) :=zMe hv_ge1 (by linarith)
      linarith
     have h3:16*(v:E) < (v:E)^(6/5-3*ε):=by
      calc
       16*(v:E) < (v:E)^(1/5-3*ε)*(v:E):=mul_lt_mul_of_pos_right h2 hvR
       _ = (v:E)^(6/5-3*ε):=by
        conv_lhs=>arg 2;rw [← rpow_one (v:E)]
        rw [← zMg hvR];congr 1;ring
     have h4:(v:E)^(6/5-3*ε) < (D:E)^3:=by
      have h:=pow_lt_pow_left₀ hB (by positivity) (by norm_num:3≠0);rw [← zMf _ 3,← rpow_mul hvR.le] at h;exact (by congr 1;push_cast;ring:(v:E)^(6/5-3*ε)=_).trans_lt h
     have:8*((v:E)+(H:E)) < (D:E)^3:=by linarith
     exact_mod_cast this
    have hRC:=zZbB (show 1<=v by omega) hD_ge1 (show 1<=H by omega) hHD hvD
    have hle1:(2*(v:E)/(D:E))^(1/3:E)<=2*(v:E)^(1/5+ε/3):=by
     have h1:2*(v:E)/(D:E)<=2*(v:E)^(3/5+ε):=by
      calc
       2*(v:E)/(D:E)<=2*(v:E)/(v:E)^(2/5-ε) :=zMc (by positivity) (by positivity) hB.le
       _ = 2*((v:E)^(1:E)*((v:E)^(2/5-ε))⁻¹):=by rw [rpow_one];ring
       _ = 2*(v:E)^(3/5+ε):=by rw [← rpow_neg hvR.le,← zMg hvR];congr 2;ring
     have hrp:=rpow_le_rpow (by positivity) h1 (by norm_num:(0:E)<=1/3);rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hvR.le] at hrp
     have h213:(2:E)^(1/3:E)<=2:=by
      calc
       (2:E)^(1/3:E)<=(2:E)^(1:E):=zMe (by norm_num) (by norm_num)
       _ = 2:=rpow_one 2
     calc
      (2*(v:E)/(D:E))^(1/3:E)<=(2:E)^(1/3:E)*(v:E)^((3/5+ε)*(1/3:E)):=hrp
      _ <= 2*(v:E)^(1/5+ε/3):=by
       rw [show (3/5+ε)*(1/3:E)=1/5+ε/3 by ring];exact zMb h213 (by positivity)
    have hle2:2*(v:E)^(1/5+ε/3)+1<=(v:E)^(1/5+9*ε/10)/8:=by
     have h1:(1:E)<=(v:E)^(1/5+ε/3):=one_le_rpow hv_ge1 (by linarith)
     have h2:(24:E)<=(v:E)^(17*ε/30):=by
      have:(v:E)^(ε/10)<=(v:E)^(17*ε/30) :=zMe hv_ge1 (by linarith)
      linarith
     rw [le_div_iff₀ (by norm_num)]
     calc
      (2*(v:E)^(1/5+ε/3)+1)*8<=24*(v:E)^(1/5+ε/3):=by linarith
      _ <= (v:E)^(17*ε/30)*(v:E)^(1/5+ε/3) :=zMb h2 (by positivity)
      _ = (v:E)^(1/5+9*ε/10):=by rw [← zMg hvR];congr 1;ring
    linarith
 by_contra hnone
 push Not at hnone
 have hH_le_v:H<=v:=by
  have h1:(v:E)^(1/5+ε)<=(v:E)^(1/2:E) :=zMe hv_ge1 (by linarith)
  have h2:(2:E)<=(v:E)^(1/2:E):=by
   have:=zMe hv_ge1 (show (1/100:E)<=1/2 by norm_num)
   linarith
  have h3:(v:E)^(1/2:E)*(v:E)^(1/2:E)=(v:E):=by rw [← zMg hvR];norm_num
  have:(H:E)<=(v:E):=by nlinarith
  exact_mod_cast this
 let Jsmall:=(zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)
 let Jdyad:ℕ->Finset ℕ:=fun t =>
  (zQs 0 H).filter (fun j=>∃ p∈zQx (D_of t) (2*D_of t),Nat.Prime p/\p^2∣v+j)
 let Tgood:=(zQa K).filter (fun t=>(D_of t)^2 < 2*v)
 have hcover:zQs 0 H⊆Jsmall∪Tgood.biUnion Jdyad:=by
  intro j hj;have hj_ioo:=zQp.mp hj;have hnsq:=hnone j hj;rw [zQT] at hnsq
  push Not at hnsq
  obtain ⟨p,hp_pr,hp_dvd⟩:=hnsq;have hp_sq_dvd:p^2∣v+j:=by simpa [sq] using hp_dvd
  have hp_sq_lt:p^2 < 2*v:=by
   have h1:p^2<=v+j:=zQM (by omega) hp_sq_dvd;omega
  by_cases hp_sm:p < H/4
  · exact zQY _ (zMj.mpr ⟨hj,p,hp_sm,hp_pr,hp_sq_dvd⟩)
  ·
   apply zQW;have hq_pos:1<=p/(H/4):=Nat.div_pos (by omega) (by omega);let t:=Nat.log 2 (p/(H/4));have ht_lo:2^t<=p/(H/4):=zQK 2 (by omega);have ht_hi:p/(H/4) < 2^(t+1):=zQC (by norm_num) _
   have hD_le_p:D_of t<=p:=by
    dsimp [D_of]
    calc
     (H/4)*2^t<=(H/4)*(p/(H/4)):=zQE _ ht_lo
     _ <= p:=zQbb p (H/4)
   have hp_lt_2D:p < 2*D_of t:=by
    dsimp [D_of]
    have h1:p < (H/4)*(p/(H/4)+1):=by
     have:=zQbU p (H/4)
     have:=Nat.mod_lt p (show 0 < H/4 by omega)
     nlinarith
    have h2:p/(H/4)+1<=2^(t+1):=ht_hi;have h3:(H/4)*2^(t+1)=2*((H/4)*2^t):=by rw [pow_succ];ring
    calc
     p < (H/4)*(p/(H/4)+1):=h1
     _ <= (H/4)*2^(t+1):=zQE _ h2
     _ = 2*((H/4)*2^t):=h3
   have ht_lt_K:t < K:=by
    have hle_2v:p/(H/4)<=2*v:=by
     have hp_le:p<=2*v:=by nlinarith
     exact le_trans (Nat.div_le_self p (H/4)) hp_le
    have hlog_le:t<=Nat.log 2 (2*v):=zQan hle_2v;dsimp [K];omega
   have hD_sq_lt:(D_of t)^2 < 2*v:=zMo (zQB hD_le_p 2) hp_sq_lt;exact zQk.mpr ⟨t,zMj.mpr ⟨zQh.mpr ht_lt_K,hD_sq_lt⟩,zMj.mpr ⟨hj,p,zQe.mpr ⟨hD_le_p,hp_lt_2D⟩,hp_pr,hp_sq_dvd⟩⟩
 have hcard_union:((zQs 0 H).card:E) ≤ (Jsmall.card:E)+∑ t∈Tgood,((Jdyad t).card:E):=by
  have h1:(zQs 0 H).card<=Jsmall.card+(Tgood.biUnion Jdyad).card :=(zQi hcover).trans (zQaq _ _);have h2:(Tgood.biUnion Jdyad).card<=∑ t∈Tgood,(Jdyad t).card:=zQD
  exact_mod_cast h1.trans (zQaQ h2 _)
 have hsmall_lt:(Jsmall.card:E) < (3/4:E)*(H:E):=zZab v H (by omega)
 have hdyad_sum:∑ t∈Tgood,((Jdyad t).card:E)<=(H:E)/8:=by
  calc
   ∑ t∈Tgood,((Jdyad t).card:E)<=∑ t∈Tgood,((zZe v H (D_of t)).card:E):=by
    apply zMl;intro t _
    have hDH:H<=(D_of t)^2:=by
     have h1:H/4<=D_of t:=by dsimp [D_of];exact zQaT _ (pow_pos (by norm_num) t)
     have h2:H<=4*(H/4)+3:=by omega
     have h3:(H/4)^2<=(D_of t)^2:=zQB h1 2;nlinarith
    exact_mod_cast zZaO v H (D_of t) hDH
   _ <= ∑ _t∈Tgood,((H:E)/(8*(K:E))):=by
    apply zMl;intro t ht;have hD_lo:H/4<=D_of t:=by dsimp [D_of];exact zQaT _ (pow_pos (by norm_num) t)
    exact hdyad_bound (D_of t) hD_lo (zMj.mp ht).2
   _ = (Tgood.card:E)*((H:E)/(8*(K:E))):=by simp
   _ <= (K:E)*((H:E)/(8*(K:E))):=by
    have hle:Tgood.card<=K:=(zQm _ _).trans (card_range K).le;exact zMb (by exact_mod_cast hle) (by positivity)
   _ = (H:E)/8:=by field_simp [hK_pos.ne']
 have hIoo:((zQs 0 H).card:E)=(H:E)-1:=by rw [zQbB,zQbO,zQaB (by omega:1<=H),zQaP]
 linarith
theorem zZae {ε:E} (hε:0 < ε) (hε_le:ε<=1/1000) :
  ∃ N₀:ℕ,1000<=N₀/\∀ N:ℕ,N₀<=N->∀ v H:ℕ,v < N → (N:E)^(1/5+ε)<=(H:E) → ∃ j∈zQs 0 H,Squarefree (v+j):=by
 obtain ⟨V₀,hV₀_ge,hnear⟩:=zZbO hε hε_le;let N₀:ℕ:=(16*V₀)^5
 refine ⟨N₀,by
  dsimp [N₀]
  exact le_trans hV₀_ge (le_trans (by omega:V₀<=16*V₀) (Nat.le_self_pow (by norm_num) _)),?_⟩
 intro N hN v H hvN hH_ge;have hN_pos:(0:E) < (N:E):=by exact_mod_cast (show 0 < N by dsimp [N₀] at hN;nlinarith)
 by_cases hv:V₀<=v
 ·
  obtain ⟨j,hj,hsq⟩:=hnear v hv
  have hceil_le:⌈(v:E)^(1/5+ε)⌉₊<=H:=by
   apply Nat.ceil_le.mpr;have h1:(v:E)^(1/5+ε)<=(N:E)^(1/5+ε) :=rpow_le_rpow (zQg v) (by exact_mod_cast hvN.le) (by linarith);exact h1.trans hH_ge
  have hj_H:j∈zQs 0 H:=by
   rcases zQp.mp hj with ⟨h1,h2⟩;exact zQp.mpr ⟨h1,lt_of_lt_of_le h2 hceil_le⟩
  exact ⟨j,hj_H,hsq⟩
 ·
  let M:ℕ:=16*V₀
  have hM_le_H:M<=H:=by
   have h1:(M:E)^5<=(N:E):=by exact_mod_cast hN
   have hrp:=rpow_le_rpow (by positivity) h1 (by norm_num:(0:E)<=1/5);rw [← zMf (M:E) 5,← rpow_mul (zQg M)] at hrp;norm_num at hrp
   have h2:(N:E)^(1/5:E)<=(N:E)^(1/5+ε) := zMe (by exact_mod_cast (show 1<=N by dsimp [N₀] at hN;nlinarith))
     (by linarith)
   have:(M:E)<=(H:E):=hrp.trans (h2.trans hH_ge)
   exact_mod_cast this
  have hvM:v+M<=(M/4)^2:=by
   have hM4:M/4=4*V₀:=by dsimp [M];omega
   rw [hM4];dsimp [M];nlinarith
  obtain ⟨j,hj,hsq⟩:=zZbd v M (by dsimp [M];omega) hvM
  have hj_H:j∈zQs 0 H:=by
   rcases zQp.mp hj with ⟨h1,h2⟩;exact zQp.mpr ⟨h1,lt_of_lt_of_le h2 hM_le_H⟩
  exact ⟨j,hj_H,hsq⟩
lemma zZP (a b:ℤ) (hb:0 < b) :
  ∃ q:ℤ,|(q:E)*(b:E)-(a:E)| ≤ (b:E)/2:=by
 let r:ℤ:=a % b;let d:ℤ:=a/b;have hdiv:b*d+r=a:=Int.mul_ediv_add_emod a b;have hr0:0<=r:=Int.emod_nonneg a (ne_of_gt hb);have hrb:r < b:=Int.emod_lt_of_pos a hb
 by_cases hhalf:2*r<=b
 ·
  refine ⟨d,?_⟩
  have heq:(d:E)*(b:E)-(a:E)=-(r:E):=by
   have:(b:E)*(d:E)+(r:E)=(a:E):=by exact_mod_cast hdiv
   linarith
  rw [heq,abs_neg,zMh (by exact_mod_cast hr0)];have h2:2*(r:E)<=(b:E):=by exact_mod_cast hhalf
  linarith
 ·
  refine ⟨d+1,?_⟩
  have heq:((d+1:ℤ):E)*(b:E)-(a:E)=(b:E)-(r:E):=by
   have:(b:E)*(d:E)+(r:E)=(a:E):=by exact_mod_cast hdiv
   push_cast;linarith
  have hrbR:(r:E) < (b:E):=by exact_mod_cast hrb
  rw [heq,zMh (by linarith)];have h2:(b:E) < 2*(r:E):=by exact_mod_cast (lt_of_not_ge hhalf)
  linarith
lemma zZo {M i i':ℕ} (hi:i < M) (hi':i' < M)
  (hdvd:(M:ℤ)∣((i:ℤ)-(i':ℤ))):i=i':=by
 obtain ⟨k,hk⟩:=hdvd
 have hk0:k=0:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have:k<=-1:=by omega
   have:(M:ℤ)*k<=-(M:ℤ):=by nlinarith
   omega
  ·
   have:1<=k:=by omega
   have:(M:ℤ)<=(M:ℤ)*k:=by nlinarith
   omega
 rw [hk0,mul_zero] at hk;omega
lemma zZY (c r m:ℤ) (hm:0 < m) (hcop:IsCoprime c m)
  (lo hi:E) (hlo:lo<=hi) :
  (((zQd ⌊lo⌋ ⌈hi⌉).filter (fun z:ℤ=>m∣c*z-r)).card:E) ≤ (hi-lo)/(m:E)+3:=by
 let S:=(zQd ⌊lo⌋ ⌈hi⌉).filter (fun z:ℤ=>m∣c*z-r);change (S.card:E)<=(hi-lo)/(m:E)+3
 by_cases hne:S.Nonempty
 ·
  obtain ⟨z0,hz0⟩:=hne;have hz0_dvd:m∣c*z0-r:=(zMj.mp hz0).2
  have hstep:∀ z∈S,m∣z-z0:=by
   intro z hz;have hzd:m∣c*z-r:=(zMj.mp hz).2
   have hdiff:m∣c*(z-z0):=by
    have:c*(z-z0)=(c*z-r)-(c*z0-r):=by ring
    rw [this];exact dvd_sub hzd hz0_dvd
   exact hcop.symm.dvd_of_dvd_mul_left hdiff
  let zmin:=S.min' ⟨z0,hz0⟩;have hzmin_mem:zmin∈S:=zQaC S _;have hlo_min:⌊lo⌋<=zmin:=(zQf.mp (zMj.mp hzmin_mem).1).1;let g:ℤ->ℕ:=fun z=>((z-zmin)/m).toNat
  have hg_inj:Set.InjOn g (S:Set ℤ):=by
   intro x hx y hy hxy;have hxge:zmin<=x:=zQR S x hx;have hyge:zmin<=y:=zQR S y hy
   have hdx:m∣x-zmin:=by
    have:x-zmin=(x-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (hstep x hx) (hstep zmin hzmin_mem)
   have hdy:m∣y-zmin:=by
    have:y-zmin=(y-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (hstep y hy) (hstep zmin hzmin_mem)
   obtain ⟨kx,hkx⟩:=hdx;obtain ⟨ky,hky⟩:=hdy;have hkx0:0<=kx:=by nlinarith
   have hky0:0<=ky:=by nlinarith
   have hgx:g x=kx.toNat:=by dsimp [g];rw [hkx,zQbp _ (ne_of_gt hm)]
   have hgy:g y=ky.toNat:=by dsimp [g];rw [hky,zQbp _ (ne_of_gt hm)]
   rw [hgx,hgy] at hxy;have hkeq:kx=ky:=by omega
   rw [hkeq] at hkx;omega
  have hhi_max:∀ z∈S,(g z:E)<=(hi-lo)/(m:E)+2:=by
   intro z hz;have hzge:zmin<=z:=zQR S z hz;have hzhi:z<=⌈hi⌉:=(zQf.mp (zMj.mp hz).1).2
   have hdx:m∣z-zmin:=by
    have:z-zmin=(z-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (hstep z hz) (hstep zmin hzmin_mem)
   obtain ⟨k,hk⟩:=hdx;have hk0:0<=k:=by nlinarith
   have hgz:g z=k.toNat:=by dsimp [g];rw [hk,zQbp _ (ne_of_gt hm)]
   rw [hgz];have hkR:((k.toNat:ℕ):E)=(k:E):=by exact_mod_cast zQaR hk0
   rw [hkR];have hmR:(0:E) < (m:E):=by exact_mod_cast hm
   have h1:(z:E)<=hi+1:=by
    have:(z:E)<=(⌈hi⌉:E):=by exact_mod_cast hzhi
    linarith [Int.ceil_lt_add_one hi]
   have h2:lo-1 < (zmin:E):=by
    have:(⌊lo⌋:E)<=(zmin:E):=by exact_mod_cast hlo_min
    linarith [Int.sub_one_lt_floor lo]
   have hmk:(m:E)*(k:E)=(z:E)-(zmin:E):=by exact_mod_cast hk.symm
   have hm1:(1:E)<=(m:E):=by exact_mod_cast hm
   have hle_m:(k:E)*(m:E)<=(hi-lo)+2*(m:E):=by nlinarith
   have hdiv_le:(k:E)<=((hi-lo)+2*(m:E))/(m:E):=(le_div_iff₀ hmR).mpr hle_m;have hsimp:((hi-lo)+2*(m:E))/(m:E)=(hi-lo)/(m:E)+2:=by field_simp [hmR.ne']
   linarith
  let N:ℕ:=⌊(hi-lo)/(m:E)+2⌋₊+1
  have hsub:S.image g⊆zQa N:=by
   intro t ht;rcases zQc.mp ht with ⟨z,hz,rfl⟩;rw [zQh];have hle:=hhi_max z hz
   have hlt:(g z:E) < (N:E):=by
    dsimp [N];push_cast;linarith [Nat.lt_floor_add_one ((hi-lo)/(m:E)+2)]
   exact_mod_cast hlt
  have hcard:S.card<=N:=by
   calc
    S.card=(S.image g).card:=(zQy.mpr hg_inj).symm
    _ <= (zQa N).card:=zQi hsub
    _ = N:=card_range N
  have hN:(N:E)<=(hi-lo)/(m:E)+3:=by
   dsimp [N];push_cast
   have hnn:0<=(hi-lo)/(m:E)+2:=by
    have hmR:(0:E) < (m:E):=by exact_mod_cast hm
    have:0<=(hi-lo)/(m:E):=zMp (sub_nonneg.mpr hlo) hmR.le
    linarith
   linarith [zQbw hnn]
  exact (by exact_mod_cast hcard:(S.card:E)<=(N:E)).trans hN
 ·
  rw [zQq.mp hne,zQV,zQal];have hmR:(0:E) < (m:E):=by exact_mod_cast hm
  have:0<=(hi-lo)/(m:E):=zMp (sub_nonneg.mpr hlo) hmR.le
  linarith
lemma zZX (lo hi:E) (hlo:lo<=hi) :
  ((zQd ⌊lo⌋ ⌈hi⌉).card:E)<=(hi-lo)+3:=by
 have h:=zZY 1 0 1 (by decide) isCoprime_one_right lo hi hlo;simp only [one_mul,sub_zero,one_dvd,Finset.filter_true,Int.cast_one,div_one] at h;exact h
lemma zZbo (N:E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2+v.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E),N (t*u.1,t*u.2) = |t| * N u)
  (w1 w2:ℤ × ℤ) (hdet:w1.1*w2.2-w1.2*w2.1≠0)
  (hw1:N (w1.1,w1.2)<=1) (hw2:N (w2.1,w2.2)<=1) :
  ∃ e1 e2:ℤ × ℤ,(e1.1*e2.2-e1.2*e2.1=1\/e1.1*e2.2-e1.2*e2.1=-1) ∧ N (e1.1,e1.2)<=1/\N (e2.1,e2.2)<=3/2:=by
 have hw1_ne:w1.1≠0\/w1.2≠0:=by
  by_contra h;push Not at h;rw [h.1,h.2] at hdet;simp at hdet
 let g:ℤ:=(Int.gcd w1.1 w1.2:ℤ)
 have hg_pos:0 < g:=by
  have hnat:0 < Int.gcd w1.1 w1.2:=by
   rcases hw1_ne with h1 | h2
   · exact zQaa w1.2 h1
   · exact zQaD w1.1 h2
  dsimp [g];exact_mod_cast hnat
 have hgd1:g∣w1.1:=zQG w1.1 w1.2;have hgd2:g∣w1.2:=zQL w1.1 w1.2;let e1:ℤ × ℤ:=(w1.1/g,w1.2/g);have he1_mul1:g*e1.1=w1.1:=zQv hgd1;have he1_mul2:g*e1.2=w1.2:=zQv hgd2
 have hcop:IsCoprime e1.1 e1.2:=by
  have hbez:=zQaL w1.1 w1.2;refine ⟨Int.gcdA w1.1 w1.2,Int.gcdB w1.1 w1.2,?_⟩
  have hmul:g*(Int.gcdA w1.1 w1.2*e1.1+Int.gcdB w1.1 w1.2*e1.2)=g*1:=by
   calc
    g*(Int.gcdA w1.1 w1.2*e1.1+Int.gcdB w1.1 w1.2*e1.2)
     = (g*e1.1)*Int.gcdA w1.1 w1.2+(g*e1.2)*Int.gcdB w1.1 w1.2:=by ring
    _ = w1.1*Int.gcdA w1.1 w1.2+w1.2*Int.gcdB w1.1 w1.2:=by rw [he1_mul1,he1_mul2]
    _ = g:=hbez.symm
    _ = g*1:=(mul_one g).symm
  exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
 obtain ⟨u,v,huv⟩:=hcop;let f2:ℤ × ℤ:=(-v,u);have hdet_f2:e1.1*f2.2-e1.2*f2.1=1:=by dsimp [f2];linarith
 let a:ℤ:=w2.1*f2.2-w2.2*f2.1;let b:ℤ:=e1.1*w2.2-e1.2*w2.1
 have hw2_1:w2.1=a*e1.1+b*f2.1:=by
  have:(e1.1*f2.2-e1.2*f2.1)*w2.1=a*e1.1+b*f2.1:=by dsimp [a,b];ring
  rw [hdet_f2,one_mul] at this;exact this
 have hw2_2:w2.2=a*e1.2+b*f2.2:=by
  have:(e1.1*f2.2-e1.2*f2.1)*w2.2=a*e1.2+b*f2.2:=by dsimp [a,b];ring
  rw [hdet_f2,one_mul] at this;exact this
 have hb_ne:b≠0:=by
  intro hb0;apply hdet;rw [← he1_mul1,← he1_mul2]
  have:(g*e1.1)*w2.2-(g*e1.2)*w2.1=g*b:=by dsimp [b];ring
  rw [this,hb0,mul_zero]
 let sgn:ℤ:=if 0 < b then 1 else -1;have hsgn_sq:sgn*sgn=1:=by dsimp [sgn];split_ifs <;> norm_num
 let f2':ℤ × ℤ:=(sgn*f2.1,sgn*f2.2);let b':ℤ:=sgn*b;have hb'_pos:0 < b':=by dsimp [b',sgn];split_ifs with h <;> omega
 have hw2_1':w2.1=a*e1.1+b'*f2'.1:=by dsimp [b',f2'];rw [hw2_1];linear_combination -b*f2.1*hsgn_sq
 have hw2_2':w2.2=a*e1.2+b'*f2'.2:=by dsimp [b',f2'];rw [hw2_2];linear_combination -b*f2.2*hsgn_sq
 obtain ⟨q,hq⟩:=zZP a b' hb'_pos;let e2:ℤ × ℤ:=(f2'.1+q*e1.1,f2'.2+q*e1.2)
 have hN_nn:∀ p:E × E,0<=N p:=by
  intro p;have h0:=hsmul 0 p;have hneg:=hadd p (-p.1,-p.2);have hneg2:=hsmul (-1) p;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 hneg2;have hzero:(p.1+-p.1,p.2+-p.2)=(0,0):=by simp
  rw [hzero,hneg2] at hneg;linarith
 have hNe1:N (e1.1,e1.2)<=1:=by
  have hgR:(0:E) < (g:E):=by exact_mod_cast hg_pos
  have hg1:(1:E)<=(g:E):=by exact_mod_cast hg_pos
  have h1:N (w1.1,w1.2)=(g:E)*N (e1.1,e1.2):=by
   have hm1:(w1.1:E)=(g:E)*(e1.1:E):=by exact_mod_cast he1_mul1.symm
   have hm2:(w1.2:E)=(g:E)*(e1.2:E):=by exact_mod_cast he1_mul2.symm
   rw [hm1,hm2,hsmul (g:E) (e1.1,e1.2),abs_of_pos hgR]
  nlinarith [hN_nn (e1.1,e1.2)]
 have hNe2:N (e2.1,e2.2)<=3/2:=by
  have hbR:(0:E) < (b':E):=by exact_mod_cast hb'_pos
  have hb1:(1:E)<=(b':E):=by exact_mod_cast hb'_pos
  let t1:E:=((q:E)*(b':E)-(a:E))/(b':E);let t2:E:=1/(b':E)
  have he2_eq:((e2.1:E),(e2.2:E)) = (t1*(e1.1:E)+t2*(w2.1:E),t1*(e1.2:E)+t2*(w2.2:E)):=by
   have h1:(w2.1:E)=(a:E)*(e1.1:E)+(b':E)*(f2'.1:E):=by exact_mod_cast hw2_1'
   have h2:(w2.2:E)=(a:E)*(e1.2:E)+(b':E)*(f2'.2:E):=by exact_mod_cast hw2_2'
   ext <;> dsimp [e2,t1,t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
  rw [he2_eq];have htri:=hadd (t1*(e1.1:E),t1*(e1.2:E)) (t2*(w2.1:E),t2*(w2.2:E));have hs1:=hsmul t1 (e1.1,e1.2);have hs2:=hsmul t2 (w2.1,w2.2);have ht1:|t1| ≤ 1/2:=by dsimp [t1];rw [abs_div,abs_of_pos hbR,div_le_iff₀ hbR];linarith
  have ht2:|t2| ≤ 1:=by dsimp [t2];rw [abs_of_pos (by positivity),div_le_one hbR];exact hb1
  nlinarith [hN_nn (e1.1,e1.2),hN_nn (w2.1,w2.2)]
 refine ⟨e1,e2,?_,hNe1,hNe2⟩;have hd:e1.1*e2.2-e1.2*e2.1=sgn:=by dsimp [e2,f2'];linear_combination sgn*hdet_f2
 rw [hd];dsimp [sgn];split_ifs <;> simp
theorem zZcn {p1 p2 A B:E} (hp1:0 < p1) (hp2:0 < p2)
  (hA:0 < A) (hB:0 < B)
  (S:Finset (ℤ × ℤ))
  (hS:∀ v∈S,|p1*(v.1:E)| ≤ A/\|p1*(v.1:E)-p2*(v.2:E)| ≤ B)
  (hrank:∃ w1∈S,∃ w2∈S,w1.1*w2.2-w1.2*w2.1≠0) :
  (S.card:E)<=100*A*B/(p1*p2):=by
 let N:E × E->E:=fun u=>max (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B)
 have hadd:∀ u v,N (u.1+v.1,u.2+v.2)<=N u+N v:=by
  intro u v;dsimp [N];apply max_le
  ·
    have h1:|p1*(u.1+v.1)| ≤ |p1*u.1| + |p1*v.1|:=by rw [mul_add];exact abs_add_le _ _
    have h2:|p1*(u.1+v.1)| / A ≤ |p1*u.1| / A + |p1*v.1| / A:=by rw [← add_div];exact zMd h1 hA.le
    linarith [zMm (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B),zMm (|p1*v.1| / A) (|p1*v.1-p2*v.2| / B)]
  ·
    have h1:|p1*(u.1+v.1)-p2*(u.2+v.2)| ≤
      |p1*u.1-p2*u.2| + |p1*v.1-p2*v.2|:=by
     have:p1*(u.1+v.1)-p2*(u.2+v.2) = (p1*u.1-p2*u.2)+(p1*v.1-p2*v.2):=by ring
     rw [this];exact abs_add_le _ _
    have h2:|p1*(u.1+v.1)-p2*(u.2+v.2)| / B ≤
      |p1*u.1-p2*u.2| / B + |p1*v.1-p2*v.2| / B:=by
     rw [← add_div];exact zMd h1 hB.le
    linarith [zMn (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B),zMn (|p1*v.1| / A) (|p1*v.1-p2*v.2| / B)]
 have hsmul:∀ (t:E) (u:E × E),N (t*u.1,t*u.2) = |t| * N u:=by
  intro t u;dsimp [N];have h1:|p1*(t*u.1)| / A = |t| * (|p1*u.1| / A):=by rw [show p1*(t*u.1)=t*(p1*u.1) by ring,abs_mul,mul_div_assoc]
  have h2:|p1*(t*u.1)-p2*(t*u.2)| / B = |t| * (|p1*u.1-p2*u.2| / B):=by
    rw [show p1*(t*u.1)-p2*(t*u.2)=t*(p1*u.1-p2*u.2) by ring,abs_mul,mul_div_assoc]
  rw [h1,h2,mul_max_of_nonneg _ _ (abs_nonneg t)]
 have hNS:∀ v∈S,N (v.1,v.2)<=1:=by
  intro v hv;dsimp [N];exact max_le ((div_le_one hA).mpr (hS v hv).1) ((div_le_one hB).mpr (hS v hv).2)
 obtain ⟨w1,hw1,w2,hw2,hdet⟩:=hrank;obtain ⟨e1,e2,hedet,hNe1,hNe2⟩ :=zZbo N hadd hsmul w1 w2 hdet (hNS w1 hw1) (hNS w2 hw2);let M:ℕ:=⌈max (2*p1/A) (2*p2/B)⌉₊+10;have hM_pos:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast hM_pos
 have hM1:2*p1/A<=(M:E):=by
  have h1:2*p1/A<=max (2*p1/A) (2*p2/B):=zMm _ _;have h2:=zQax (max (2*p1/A) (2*p2/B));dsimp [M];push_cast;linarith
 have hM2:2*p2/B<=(M:E):=by
  have h1:2*p2/B<=max (2*p1/A) (2*p2/B):=zMn _ _;have h2:=zQax (max (2*p1/A) (2*p2/B));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(zQa M×ˢFinset.range M)
 let φ:(ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2:ℤ)*e2.1,(M:ℤ)*t.1.2+(t.2.1:ℤ)*e1.2+(t.2.2:ℤ)*e2.2)
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j⟩ h1 ⟨v',i',j'⟩ h2 heq;simp only [dom,zQbX,zMk,zQh] at h1 h2;have he1:=congrArg Prod.fst heq;have he2:=congrArg Prod.snd heq;dsimp [φ] at he1 he2
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have hlin:(e1.1*e2.2-e1.2*e2.1)*((i:ℤ)-(i':ℤ)) = (M:ℤ)*((v'.1-v.1)*e2.2-(v'.2-v.2)*e2.1):=by linear_combination e2.2*he1-e2.1*he2
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    ·
     rw [hd,neg_one_mul] at hlin
     exact ⟨-((v'.1-v.1)*e2.2-(v'.2-v.2)*e2.1),by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have hlin:(e1.1*e2.2-e1.2*e2.1)*((j:ℤ)-(j':ℤ)) = (M:ℤ)*(e1.1*(v'.2-v.2)-e1.2*(v'.1-v.1)):=by linear_combination e1.1*he2-e1.2*he1
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    ·
     rw [hd,neg_one_mul] at hlin
     exact ⟨-(e1.1*(v'.2-v.2)-e1.2*(v'.1-v.1)),by linarith⟩
  have hi_eq:i=i':=zZo h1.2.1 h2.2.1 hdi;have hj_eq:j=j':=zZo h1.2.2 h2.2.2 hdj;subst hi_eq;subst hj_eq;have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1)
  have hv2:v.2=v'.2:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2=(M:ℤ)*v'.2);exact Prod.ext (Prod.ext hv1 hv2) rfl
 have hφ_bd:∀ t∈dom,
    |p1*((φ t).1:E)| ≤ 4*(M:E)*A ∧
    |p1*((φ t).1:E)-p2*((φ t).2:E)| ≤ 4*(M:E)*B:=by
  rintro ⟨v,i,j⟩ ht;simp only [dom,zMk,zQh] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.le
  have hNφ:N ((φ (v,i,j)).1,(φ (v,i,j)).2)<=4*(M:E):=by
    have heq:(((φ (v,i,j)).1:E),((φ (v,i,j)).2:E)) = (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2:E)+(i:E)*(e1.2:E))+(j:E)*(e2.2:E)):=by ext <;> dsimp [φ] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2:E)+(i:E)*(e1.2:E))
           ((j:E)*(e2.1:E),(j:E)*(e2.2:E))
    have h2:=hadd ((M:E)*(v.1:E),(M:E)*(v.2:E))
           ((i:E)*(e1.1:E),(i:E)*(e1.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2);have hsi:=hsmul (i:E) (e1.1,e1.2);have hsj:=hsmul (j:E) (e2.1,e2.2);rw [zMh hMR.le] at hsM;rw [zMh (zQg i)] at hsi;rw [zMh (zQg j)] at hsj;have hvN:=hNS v ht.1
    have hNe1_nn:0<=N (e1.1,e1.2) :=le_trans (zMp (abs_nonneg _) hA.le) (zMm _ _);have hNe2_nn:0<=N (e2.1,e2.2) :=le_trans (zMp (abs_nonneg _) hA.le) (zMm _ _);nlinarith
  exact ⟨(div_le_iff₀ hA).mp ((zMm _ _).trans hNφ),(div_le_iff₀ hB).mp ((zMn _ _).trans hNφ)⟩
 let I1:=zQd ⌊-(4*(M:E)*A/p1)⌋ ⌈4*(M:E)*A/p1⌉
 let fiber:ℤ->Finset ℤ:=fun z1 =>
  zQd ⌊(p1*(z1:E)-4*(M:E)*B)/p2⌋
         ⌈(p1*(z1:E)+4*(M:E)*B)/p2⌉
 let box:=I1.sigma fiber
 have himg_sub:(dom.image φ)⊆box.image (fun p=>(p.1,p.2)):=by
  intro z hz;rcases zQc.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine zQc.mpr ⟨⟨(φ t).1,(φ t).2⟩,?_,rfl⟩;rw [zQab];refine ⟨zQf.mpr ⟨?_,?_⟩,zQf.mpr ⟨?_,?_⟩⟩
  ·
    have hle:-(4*(M:E)*A/p1)<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp1];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).1:E)<=4*(M:E)*A/p1:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp1];linarith
    exact_mod_cast hle.trans (zQbt _)
  ·
    have hle:(p1*((φ t).1:E)-4*(M:E)*B)/p2<=((φ t).2:E):=by
     have:=(abs_le.mp hbd.2).2;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).2:E)<=(p1*((φ t).1:E)+4*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2).1;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (zQbt _)
 have hcard_dom:(dom.card:E)=(S.card:E)*(M:E)^2:=by
  simp only [dom,zQS,card_range];push_cast;ring
 have hcard_I1:(I1.card:E)<=10*(M:E)*A/p1:=by
  have hlo:-(4*(M:E)*A/p1)<=4*(M:E)*A/p1:=by
    have:0<=4*(M:E)*A/p1:=by positivity
    linarith
  have h:=zZX (-(4*(M:E)*A/p1)) (4*(M:E)*A/p1) hlo
  have h2:(3:E)<=2*(M:E)*A/p1:=by
    rw [le_div_iff₀ hp1]
    have:2*p1<=(M:E)*A:=(div_le_iff₀ hA).mp hM1
    linarith
  have hsum:4*(M:E)*A/p1 - -(4*(M:E)*A/p1)+2*(M:E)*A/p1 = 10*(M:E)*A/p1:=by ring
  change ((zQd ⌊-(4*(M:E)*A/p1)⌋ ⌈4*(M:E)*A/p1⌉).card:E)<=_;linarith
 have hcard_fib:∀ z1:ℤ,((fiber z1).card:E)<=10*(M:E)*B/p2:=by
  intro z1;have hlo:(p1*(z1:E)-4*(M:E)*B)/p2<=(p1*(z1:E)+4*(M:E)*B)/p2 :=zMd (by linarith [zMq hMR.le hB.le]) hp2.le;have h:=zZX _ _ hlo
  have hdiff:(p1*(z1:E)+4*(M:E)*B)/p2-(p1*(z1:E)-4*(M:E)*B)/p2 = 8*(M:E)*B/p2:=by ring
  rw [hdiff] at h
  have h2:(3:E)<=2*(M:E)*B/p2:=by
    rw [le_div_iff₀ hp2]
    have:2*p2<=(M:E)*B:=(div_le_iff₀ hB).mp hM2
    linarith
  have hsum:8*(M:E)*B/p2+2*(M:E)*B/p2=10*(M:E)*B/p2:=by ring
  change ((zQd ⌊(p1*(z1:E)-4*(M:E)*B)/p2⌋
         ⌈(p1*(z1:E)+4*(M:E)*B)/p2⌉).card:E)<=_
  linarith
 have hcard_box:(box.card:E)<=100*(M:E)^2*A*B/(p1*p2):=by
  rw [zQbL,zQai]
  calc
    (∑ z1∈I1,((fiber z1).card:E))<=∑ _z1∈I1,(10*(M:E)*B/p2) :=zMl (fun z1 _=>hcard_fib z1)
    _ = (I1.card:E)*(10*(M:E)*B/p2):=by simp
    _ <= (10*(M:E)*A/p1)*(10*(M:E)*B/p2) :=zMb hcard_I1 (by positivity)
    _ = 100*(M:E)^2*A*B/(p1*p2):=by ring
 have hle:(S.card:E)*(M:E)^2<=(100*A*B/(p1*p2))*(M:E)^2:=by
  calc
    (S.card:E)*(M:E)^2=(dom.card:E):=hcard_dom.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (zQy.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.1,p.2))).card:E):=by exact_mod_cast zQi himg_sub
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 100*(M:E)^2*A*B/(p1*p2):=hcard_box
    _ = (100*A*B/(p1*p2))*(M:E)^2:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 2)
def det3 (u v w:ℤ × ℤ × ℤ):ℤ := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
 u.2.1*(v.1*w.2.2-v.2.2*w.1) +
 u.2.2*(v.1*w.2.1-v.2.1*w.1)
lemma zZbA (e1:ℤ × ℤ × ℤ)
  (hprim:Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2=1) :
  ∃ u2 u3:ℤ × ℤ × ℤ,det3 e1 u2 u3=1\/det3 e1 u2 u3=-1:=by
 let g:ℤ:=(Int.gcd e1.1 e1.2.1:ℤ)
 by_cases hg0:g=0
 ·
  have hg_nat:Int.gcd e1.1 e1.2.1=0:=by dsimp [g] at hg0;exact_mod_cast hg0
  have ha0:e1.1=0:=(zQP.mp hg_nat).1;have hb0:e1.2.1=0:=(zQP.mp hg_nat).2;rw [hg_nat] at hprim;have hc_abs:e1.2.2.natAbs=1:=by simpa using hprim
  have hc:e1.2.2=1\/e1.2.2=-1:=Int.natAbs_eq_iff.mp hc_abs;refine ⟨(1,0,0),(0,1,0),?_⟩;dsimp [det3];rw [ha0,hb0];simp [hc]
 ·
  have hg_nat_pos:0 < Int.gcd e1.1 e1.2.1 :=zQN (fun h=>hg0 (by dsimp [g];exact_mod_cast h));have hg_pos:0 < g:=by dsimp [g];exact_mod_cast hg_nat_pos
  let a':ℤ:=e1.1/g;let b':ℤ:=e1.2.1/g;have ha_eq:g*a'=e1.1:=zQv (zQG e1.1 e1.2.1);have hb_eq:g*b'=e1.2.1:=zQv (zQL e1.1 e1.2.1)
  have hcop_ab:IsCoprime a' b':=by
   have hbez:=zQaL e1.1 e1.2.1;refine ⟨Int.gcdA e1.1 e1.2.1,Int.gcdB e1.1 e1.2.1,?_⟩
   have hmul:g*(Int.gcdA e1.1 e1.2.1*a'+Int.gcdB e1.1 e1.2.1*b')=g*1:=by
    calc
     g*(Int.gcdA e1.1 e1.2.1*a'+Int.gcdB e1.1 e1.2.1*b')
       = (g*a')*Int.gcdA e1.1 e1.2.1+(g*b')*Int.gcdB e1.1 e1.2.1:=by ring
     _ = e1.1*Int.gcdA e1.1 e1.2.1+e1.2.1*Int.gcdB e1.1 e1.2.1:=by rw [ha_eq,hb_eq]
     _ = g:=hbez.symm
     _ = g*1:=(mul_one g).symm
   exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
  obtain ⟨y,x_neg,hxy⟩:=hcop_ab;let x:ℤ:=-x_neg;have hxy':a'*y-b'*x=1:=by dsimp [x];linarith
  have hcop_gc:IsCoprime g e1.2.2:=by
   have hbez:=zQaL g e1.2.2;have hgg:Int.gcd g e1.2.2=1:=hprim;rw [hgg] at hbez;refine ⟨Int.gcdA g e1.2.2,Int.gcdB g e1.2.2,?_⟩
   calc
    Int.gcdA g e1.2.2*g+Int.gcdB g e1.2.2*e1.2.2
      = g*Int.gcdA g e1.2.2+e1.2.2*Int.gcdB g e1.2.2:=by ring
    _ = 1:=by simpa using hbez.symm
  obtain ⟨s,r_neg,hrs⟩:=hcop_gc;let r:ℤ:=-r_neg;have hrs':g*s-e1.2.2*r=1:=by dsimp [r];linarith
  refine ⟨(x,y,0),(r*a',r*b',s),Or.inl ?_⟩;dsimp [det3];rw [← ha_eq,← hb_eq];have hident:g*a'*(y*s-0*(r*b'))-g*b'*(x*s-0*(r*a')) + e1.2.2*(x*(r*b')-y*(r*a'))=(g*s-e1.2.2*r)*(a'*y-b'*x):=by ring
  rw [hident,hrs',hxy',mul_one]
lemma zZM (N:E × E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u)
  (w1 w2:ℤ × ℤ × ℤ)
  (hli:w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 ∨ w1.2.2*w2.1-w1.1*w2.2.2≠0 ∨ w1.1*w2.2.1-w1.2.1*w2.1≠0)
  (hw1:N (w1.1,w1.2.1,w1.2.2)<=1) (hw2:N (w2.1,w2.2.1,w2.2.2)<=1) :
  ∃ e1 e2 f3:ℤ × ℤ × ℤ,(det3 e1 e2 f3=1\/det3 e1 e2 f3=-1) ∧ (∃ g:ℤ,0 < g/\w1.1=g*e1.1/\w1.2.1=g*e1.2.1/\w1.2.2=g*e1.2.2) ∧ (∃ a b:ℤ,0 < b/\w2.1=a*e1.1+b*e2.1 ∧ w2.2.1=a*e1.2.1+b*e2.2.1/\w2.2.2=a*e1.2.2+b*e2.2.2) ∧ N (e1.1,e1.2.1,e1.2.2)<=1/\N (e2.1,e2.2.1,e2.2.2)<=3/2:=by
 have hw1_ne:w1.1≠0\/w1.2.1≠0\/w1.2.2≠0:=by
  by_contra h;push Not at h;rcases h with ⟨h1,h2,h3⟩
  rw [h1,h2,h3] at hli;simp at hli
 let g12:ℕ:=Int.gcd w1.1 w1.2.1;let g:ℕ:=Int.gcd (g12:ℤ) w1.2.2
 have hg_pos_nat:0 < g:=by
  dsimp [g,g12];rcases hw1_ne with h1 | h2 | h3
  ·
   have:(Int.gcd w1.1 w1.2.1:ℤ)≠0:=by exact_mod_cast (zQaa w1.2.1 h1).ne'
   exact zQaa w1.2.2 this
  ·
   have:(Int.gcd w1.1 w1.2.1:ℤ)≠0:=by exact_mod_cast (zQaD w1.1 h2).ne'
   exact zQaa w1.2.2 this
  · exact zQaD _ h3
 let gZ:ℤ:=(g:ℤ);have hgZ_pos:0 < gZ:=by dsimp [gZ];exact_mod_cast hg_pos_nat
 have hgd12:gZ∣(g12:ℤ):=zQG (g12:ℤ) w1.2.2;have hgd1:gZ∣w1.1:=dvd_trans hgd12 (zQG w1.1 w1.2.1);have hgd2:gZ∣w1.2.1:=dvd_trans hgd12 (zQL w1.1 w1.2.1);have hgd3:gZ∣w1.2.2:=zQL (g12:ℤ) w1.2.2
 let e1:ℤ × ℤ × ℤ:=(w1.1/gZ,w1.2.1/gZ,w1.2.2/gZ);have he1_1:gZ*e1.1=w1.1:=zQv hgd1;have he1_2:gZ*e1.2.1=w1.2.1:=zQv hgd2;have he1_3:gZ*e1.2.2=w1.2.2:=zQv hgd3
 have hprim:Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2=1:=by
  have hmul1:Int.gcd w1.1 w1.2.1=g*Int.gcd e1.1 e1.2.1:=by
   rw [← he1_1,← he1_2];dsimp [gZ];simpa using Int.gcd_mul_left (g:ℤ) e1.1 e1.2.1
  have hmul2:g=g*Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2:=by
   calc
    g=Int.gcd (Int.gcd w1.1 w1.2.1:ℤ) w1.2.2:=rfl
    _ = Int.gcd ((g:ℤ)*(Int.gcd e1.1 e1.2.1:ℤ)) ((g:ℤ)*e1.2.2):=by rw [hmul1,← he1_3];push_cast;rfl
    _ = g*Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2:=by simpa using Int.gcd_mul_left (g:ℤ) (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2
  exact Nat.eq_of_mul_eq_mul_left hg_pos_nat (by omega)
 obtain ⟨u2,u3,hu_det⟩:=zZbA e1 hprim;let D:ℤ:=det3 e1 u2 u3;have hD_sq:D*D=1:=by rcases hu_det with h | h <;> simp [D,h]
 let c1:ℤ:=D*det3 w2 u2 u3;let c2:ℤ:=D*det3 e1 w2 u3;let c3:ℤ:=D*det3 e1 u2 w2
 have hc_1:w2.1=c1*e1.1+c2*u2.1+c3*u3.1:=by
  have hcr:(det3 e1 u2 u3)*w2.1 = (det3 w2 u2 u3)*e1.1+(det3 e1 w2 u3)*u2.1+(det3 e1 u2 w2)*u3.1:=by dsimp [det3];ring
  dsimp [c1,c2,c3,D] at hD_sq ⊢
  linear_combination -w2.1*hD_sq+det3 e1 u2 u3*hcr
 have hc_2:w2.2.1=c1*e1.2.1+c2*u2.2.1+c3*u3.2.1:=by
  have hcr:(det3 e1 u2 u3)*w2.2.1 = (det3 w2 u2 u3)*e1.2.1+(det3 e1 w2 u3)*u2.2.1+(det3 e1 u2 w2)*u3.2.1:=by dsimp [det3];ring
  dsimp [c1,c2,c3,D] at hD_sq ⊢
  linear_combination -w2.2.1*hD_sq+det3 e1 u2 u3*hcr
 have hc_3:w2.2.2=c1*e1.2.2+c2*u2.2.2+c3*u3.2.2:=by
  have hcr:(det3 e1 u2 u3)*w2.2.2 = (det3 w2 u2 u3)*e1.2.2+(det3 e1 w2 u3)*u2.2.2+(det3 e1 u2 w2)*u3.2.2:=by dsimp [det3];ring
  dsimp [c1,c2,c3,D] at hD_sq ⊢
  linear_combination -w2.2.2*hD_sq+det3 e1 u2 u3*hcr
 have hc23_ne:c2≠0\/c3≠0:=by
  by_contra h;push Not at h
  rw [h.1,h.2] at hc_1 hc_2 hc_3;simp only [zero_mul,add_zero] at hc_1 hc_2 hc_3;rw [← he1_1,← he1_2,← he1_3,hc_1,hc_2,hc_3] at hli;rcases hli with h1 | h2 | h3 <;> apply ‹_› <;> ring
 let b:ℤ:=(Int.gcd c2 c3:ℤ)
 have hb_pos:0 < b:=by
  have hnat:0 < Int.gcd c2 c3:=by
   rcases hc23_ne with h2 | h3
   · exact zQaa c3 h2
   · exact zQaD c2 h3
  dsimp [b];exact_mod_cast hnat
 let p2:ℤ:=c2/b;let p3:ℤ:=c3/b;have hp2_mul:b*p2=c2:=zQv (zQG c2 c3);have hp3_mul:b*p3=c3:=zQv (zQL c2 c3)
 have hcop_p:IsCoprime p2 p3:=by
  have hbez:=zQaL c2 c3;refine ⟨Int.gcdA c2 c3,Int.gcdB c2 c3,?_⟩
  have hmul:b*(Int.gcdA c2 c3*p2+Int.gcdB c2 c3*p3)=b*1:=by
   calc
    b*(Int.gcdA c2 c3*p2+Int.gcdB c2 c3*p3)
        = (b*p2)*Int.gcdA c2 c3+(b*p3)*Int.gcdB c2 c3:=by ring
    _ = c2*Int.gcdA c2 c3+c3*Int.gcdB c2 c3:=by rw [hp2_mul,hp3_mul]
    _ = b:=hbez.symm
    _ = b*1:=(mul_one b).symm
  exact mul_left_cancel₀ (ne_of_gt hb_pos) hmul
 obtain ⟨q3,q2_neg,hqp⟩:=hcop_p;let q2:ℤ:=-q2_neg;have hdet2:p2*q3-p3*q2=1:=by dsimp [q2];linarith
 let f2:ℤ × ℤ × ℤ:=(p2*u2.1+p3*u3.1,p2*u2.2.1+p3*u3.2.1,p2*u2.2.2+p3*u3.2.2);let f3:ℤ × ℤ × ℤ:=(q2*u2.1+q3*u3.1,q2*u2.2.1+q3*u3.2.1,q2*u2.2.2+q3*u3.2.2);have hw2_f2_1:w2.1=c1*e1.1+b*f2.1:=by dsimp [f2];rw [hc_1,← hp2_mul,← hp3_mul];ring
 have hw2_f2_2:w2.2.1=c1*e1.2.1+b*f2.2.1:=by dsimp [f2];rw [hc_2,← hp2_mul,← hp3_mul];ring
 have hw2_f2_3:w2.2.2=c1*e1.2.2+b*f2.2.2:=by dsimp [f2];rw [hc_3,← hp2_mul,← hp3_mul];ring
 obtain ⟨q,hq⟩:=zZP c1 b hb_pos;let e2:ℤ × ℤ × ℤ:=(f2.1+q*e1.1,f2.2.1+q*e1.2.1,f2.2.2+q*e1.2.2)
 have hdet_e:det3 e1 e2 f3=D:=by
  have hmul:det3 e1 e2 f3=(det3 e1 u2 u3)*(p2*q3-p3*q2):=by dsimp [det3,e2,f2,f3];ring
  rw [hmul,hdet2,mul_one]
 have hN_nn:∀ u:E × E × E,0<=N u:=by
  intro u;have h0:=hsmul 0 u;have hneg:=hadd u (-u.1,-u.2.1,-u.2.2);have hneg2:=hsmul (-1) u;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 hneg2;have hzero:(u.1+-u.1,u.2.1+-u.2.1,u.2.2+-u.2.2)=(0,0,0):=by simp
  rw [hzero,hneg2] at hneg;linarith
 have hNe1:N (e1.1,e1.2.1,e1.2.2)<=1:=by
  have hgR:(0:E) < (gZ:E):=by exact_mod_cast hgZ_pos
  have hg1:(1:E)<=(gZ:E):=by exact_mod_cast hgZ_pos
  have h1:N (w1.1,w1.2.1,w1.2.2)=(gZ:E)*N (e1.1,e1.2.1,e1.2.2):=by
   have hm1:(w1.1:E)=(gZ:E)*(e1.1:E):=by exact_mod_cast he1_1.symm
   have hm2:(w1.2.1:E)=(gZ:E)*(e1.2.1:E):=by exact_mod_cast he1_2.symm
   have hm3:(w1.2.2:E)=(gZ:E)*(e1.2.2:E):=by exact_mod_cast he1_3.symm
   rw [hm1,hm2,hm3,hsmul (gZ:E) (e1.1,e1.2.1,e1.2.2),abs_of_pos hgR]
  nlinarith [hN_nn (e1.1,e1.2.1,e1.2.2)]
 have hNe2:N (e2.1,e2.2.1,e2.2.2)<=3/2:=by
  have hbR:(0:E) < (b:E):=by exact_mod_cast hb_pos
  have hb1:(1:E)<=(b:E):=by exact_mod_cast hb_pos
  let t1:E:=((q:E)*(b:E)-(c1:E))/(b:E);let t2:E:=1/(b:E)
  have he2_eq:((e2.1:E),(e2.2.1:E),(e2.2.2:E)) = (t1*(e1.1:E)+t2*(w2.1:E),t1*(e1.2.1:E)+t2*(w2.2.1:E),t1*(e1.2.2:E)+t2*(w2.2.2:E)):=by
   have h1:(w2.1:E)=(c1:E)*(e1.1:E)+(b:E)*(f2.1:E):=by exact_mod_cast hw2_f2_1
   have h2:(w2.2.1:E)=(c1:E)*(e1.2.1:E)+(b:E)*(f2.2.1:E):=by exact_mod_cast hw2_f2_2
   have h3:(w2.2.2:E)=(c1:E)*(e1.2.2:E)+(b:E)*(f2.2.2:E):=by exact_mod_cast hw2_f2_3
   refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp [e2,t1,t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
  rw [he2_eq]
  have htri:=hadd (t1*(e1.1:E),t1*(e1.2.1:E),t1*(e1.2.2:E))
         (t2*(w2.1:E),t2*(w2.2.1:E),t2*(w2.2.2:E))
  have hs1:=hsmul t1 (e1.1,e1.2.1,e1.2.2);have hs2:=hsmul t2 (w2.1,w2.2.1,w2.2.2);have ht1:|t1| ≤ 1/2:=by dsimp [t1];rw [abs_div,abs_of_pos hbR,div_le_iff₀ hbR];linarith
  have ht2:|t2| ≤ 1:=by dsimp [t2];rw [abs_of_pos (by positivity),div_le_one hbR];exact hb1
  nlinarith [hN_nn (e1.1,e1.2.1,e1.2.2),hN_nn (w2.1,w2.2.1,w2.2.2)]
 refine ⟨e1,e2,f3,?_,⟨gZ,hgZ_pos,he1_1.symm,he1_2.symm,he1_3.symm⟩,⟨c1-b*q,b,hb_pos,?_,?_,?_⟩,hNe1,hNe2⟩
 · rw [hdet_e];exact hu_det
 · dsimp [e2];rw [hw2_f2_1];ring
 · dsimp [e2];rw [hw2_f2_2];ring
 · dsimp [e2];rw [hw2_f2_3];ring
lemma zZbn (N:E × E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u)
  (w1 w2 w3:ℤ × ℤ × ℤ) (hdet:det3 w1 w2 w3≠0)
  (hw1:N (w1.1,w1.2.1,w1.2.2)<=1)
  (hw2:N (w2.1,w2.2.1,w2.2.2)<=1)
  (hw3:N (w3.1,w3.2.1,w3.2.2)<=1) :
  ∃ e1 e2 e3:ℤ × ℤ × ℤ,(det3 e1 e2 e3=1\/det3 e1 e2 e3=-1) ∧ N (e1.1,e1.2.1,e1.2.2)<=1 ∧ N (e2.1,e2.2.1,e2.2.2)<=3/2 ∧ N (e3.1,e3.2.1,e3.2.2)<=9/4:=by
 have hli:w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 ∨ w1.2.2*w2.1-w1.1*w2.2.2≠0 ∨ w1.1*w2.2.1-w1.2.1*w2.1≠0:=by
  by_contra h;push Not at h;rcases h with ⟨h1,h2,h3⟩
  apply hdet
  have:det3 w1 w2 w3=w3.1*(w1.2.1*w2.2.2-w1.2.2*w2.2.1) + w3.2.1*(w1.2.2*w2.1-w1.1*w2.2.2) + w3.2.2*(w1.1*w2.2.1-w1.2.1*w2.1):=by dsimp [det3];ring
  rw [this,h1,h2,h3];ring
 obtain ⟨e1,e2,f3,hdet_f,hw1_rep,hw2_rep,hNe1,hNe2⟩ :=zZM N hadd hsmul w1 w2 hli hw1 hw2;let D:ℤ:=det3 e1 e2 f3;have hD_sq:D*D=1:=by rcases hdet_f with h | h <;> simp [D,h]
 let d1:ℤ:=D*det3 w3 e2 f3;let d2:ℤ:=D*det3 e1 w3 f3;let d3:ℤ:=D*det3 e1 e2 w3
 have hw3_1:w3.1=d1*e1.1+d2*e2.1+d3*f3.1:=by
  have hcr:(det3 e1 e2 f3)*w3.1 = (det3 w3 e2 f3)*e1.1+(det3 e1 w3 f3)*e2.1+(det3 e1 e2 w3)*f3.1:=by dsimp [det3];ring
  dsimp [d1,d2,d3,D] at hD_sq ⊢
  linear_combination -w3.1*hD_sq+det3 e1 e2 f3*hcr
 have hw3_2:w3.2.1=d1*e1.2.1+d2*e2.2.1+d3*f3.2.1:=by
  have hcr:(det3 e1 e2 f3)*w3.2.1 = (det3 w3 e2 f3)*e1.2.1+(det3 e1 w3 f3)*e2.2.1+(det3 e1 e2 w3)*f3.2.1:=by dsimp [det3];ring
  dsimp [d1,d2,d3,D] at hD_sq ⊢
  linear_combination -w3.2.1*hD_sq+det3 e1 e2 f3*hcr
 have hw3_3:w3.2.2=d1*e1.2.2+d2*e2.2.2+d3*f3.2.2:=by
  have hcr:(det3 e1 e2 f3)*w3.2.2 = (det3 w3 e2 f3)*e1.2.2+(det3 e1 w3 f3)*e2.2.2+(det3 e1 e2 w3)*f3.2.2:=by dsimp [det3];ring
  dsimp [d1,d2,d3,D] at hD_sq ⊢
  linear_combination -w3.2.2*hD_sq+det3 e1 e2 f3*hcr
 have hd3_ne:d3≠0:=by
  intro hd0;apply hdet;obtain ⟨g,_,h11,h12,h13⟩:=hw1_rep;obtain ⟨a,b,_,h21,h22,h23⟩:=hw2_rep
  have hd_e:det3 e1 e2 w3=0:=by
    have:D*d3=det3 e1 e2 w3:=by dsimp [d3];linear_combination det3 e1 e2 w3*hD_sq
    rw [hd0,mul_zero] at this;exact this.symm
  have hrel:det3 w1 w2 w3=g*b*det3 e1 e2 w3:=by dsimp [det3];rw [h11,h12,h13,h21,h22,h23];ring
  rw [hrel,hd_e,mul_zero]
 let sgn:ℤ:=if 0 < d3 then 1 else -1;have hsgn_sq:sgn*sgn=1:=by dsimp [sgn];split_ifs <;> norm_num
 let f3':ℤ × ℤ × ℤ:=(sgn*f3.1,sgn*f3.2.1,sgn*f3.2.2);let c:ℤ:=sgn*d3;have hc_pos:0 < c:=by dsimp [c,sgn];split_ifs with h <;> omega
 have hw3_1':w3.1=d1*e1.1+d2*e2.1+c*f3'.1:=by dsimp [c,f3'];rw [hw3_1];linear_combination -d3*f3.1*hsgn_sq
 have hw3_2':w3.2.1=d1*e1.2.1+d2*e2.2.1+c*f3'.2.1:=by dsimp [c,f3'];rw [hw3_2];linear_combination -d3*f3.2.1*hsgn_sq
 have hw3_3':w3.2.2=d1*e1.2.2+d2*e2.2.2+c*f3'.2.2:=by dsimp [c,f3'];rw [hw3_3];linear_combination -d3*f3.2.2*hsgn_sq
 obtain ⟨k1,hk1⟩:=zZP d1 c hc_pos;obtain ⟨k2,hk2⟩:=zZP d2 c hc_pos;let e3:ℤ × ℤ × ℤ := (f3'.1+k1*e1.1+k2*e2.1,f3'.2.1+k1*e1.2.1+k2*e2.2.1,f3'.2.2+k1*e1.2.2+k2*e2.2.2)
 have hdet_e3:det3 e1 e2 e3=sgn*D:=by dsimp [det3,e3,f3',D];ring
 have hN_nn:∀ u:E × E × E,0<=N u:=by
  intro u;have h0:=hsmul 0 u;have hneg:=hadd u (-u.1,-u.2.1,-u.2.2);have hneg2:=hsmul (-1) u;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 hneg2;have hzero:(u.1+-u.1,u.2.1+-u.2.1,u.2.2+-u.2.2)=(0,0,0):=by simp
  rw [hzero,hneg2] at hneg;linarith
 have hNe3:N (e3.1,e3.2.1,e3.2.2)<=9/4:=by
  have hcR:(0:E) < (c:E):=by exact_mod_cast hc_pos
  have hc1:(1:E)<=(c:E):=by exact_mod_cast hc_pos
  let t1:E:=((k1:E)*(c:E)-(d1:E))/(c:E);let t2:E:=((k2:E)*(c:E)-(d2:E))/(c:E);let t3:E:=1/(c:E)
  have he3_eq:((e3.1:E),(e3.2.1:E),(e3.2.2:E)) = ((t1*(e1.1:E)+t2*(e2.1:E))+t3*(w3.1:E),(t1*(e1.2.1:E)+t2*(e2.2.1:E))+t3*(w3.2.1:E),(t1*(e1.2.2:E)+t2*(e2.2.2:E))+t3*(w3.2.2:E)):=by
    have h1:(w3.1:E)=(d1:E)*(e1.1:E)+(d2:E)*(e2.1:E)+(c:E)*(f3'.1:E):=by exact_mod_cast hw3_1'
    have h2:(w3.2.1:E)=(d1:E)*(e1.2.1:E)+(d2:E)*(e2.2.1:E)+(c:E)*(f3'.2.1:E):=by exact_mod_cast hw3_2'
    have h3:(w3.2.2:E)=(d1:E)*(e1.2.2:E)+(d2:E)*(e2.2.2:E)+(c:E)*(f3'.2.2:E):=by exact_mod_cast hw3_3'
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
     dsimp [e3,t1,t2,t3] <;> push_cast <;> field_simp [hcR.ne'] <;> linarith
  rw [he3_eq]
  have htri1:=hadd (t1*(e1.1:E)+t2*(e2.1:E),t1*(e1.2.1:E)+t2*(e2.2.1:E),t1*(e1.2.2:E)+t2*(e2.2.2:E))
         (t3*(w3.1:E),t3*(w3.2.1:E),t3*(w3.2.2:E))
  have htri2:=hadd (t1*(e1.1:E),t1*(e1.2.1:E),t1*(e1.2.2:E))
         (t2*(e2.1:E),t2*(e2.2.1:E),t2*(e2.2.2:E))
  have hs1:=hsmul t1 (e1.1,e1.2.1,e1.2.2);have hs2:=hsmul t2 (e2.1,e2.2.1,e2.2.2);have hs3:=hsmul t3 (w3.1,w3.2.1,w3.2.2);have ht1:|t1| ≤ 1/2:=by dsimp [t1];rw [abs_div,abs_of_pos hcR,div_le_iff₀ hcR];linarith
  have ht2:|t2| ≤ 1/2:=by dsimp [t2];rw [abs_div,abs_of_pos hcR,div_le_iff₀ hcR];linarith
  have ht3:|t3| ≤ 1:=by dsimp [t3];rw [abs_of_pos (by positivity),div_le_one hcR];exact hc1
  nlinarith [hN_nn (e1.1,e1.2.1,e1.2.2),hN_nn (e2.1,e2.2.1,e2.2.2),hN_nn (w3.1,w3.2.1,w3.2.2)]
 refine ⟨e1,e2,e3,?_,hNe1,hNe2,hNe3⟩;rw [hdet_e3];rcases hdet_f with hD | hD <;> dsimp [sgn,D] at hD ⊢ <;> rw [hD] <;> split_ifs <;> simp
private lemma zZbk {p1 p2 p3 A B:E} (hA:0 < A) (hB:0 < B) :
  let N:E × E × E->E:=fun u =>
   max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
  (∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v) ∧
  (∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u):=by
 refine ⟨?_,?_⟩
 ·
  intro u v;refine max_le ?_ (max_le ?_ ?_)
  ·
   have h1:|p3*(u.2.2+v.2.2)| ≤ |p3*u.2.2| + |p3*v.2.2|:=by rw [mul_add];exact abs_add_le _ _
   have h2:=zMd h1 hA.le;rw [add_div] at h2;have hu:=zMm (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B));have hv:=zMm (|p3*v.2.2| / A) (max (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
   linarith
  ·
   have h1:|p2*(u.2.1+v.2.1)-p3*(u.2.2+v.2.2)| ≤
     |p2*u.2.1-p3*u.2.2| + |p2*v.2.1-p3*v.2.2|:=by
    have:p2*(u.2.1+v.2.1)-p3*(u.2.2+v.2.2) = (p2*u.2.1-p3*u.2.2)+(p2*v.2.1-p3*v.2.2):=by ring
    rw [this];exact abs_add_le _ _
   have h2:=zMd h1 hB.le;rw [add_div] at h2
   have hu:=le_trans (zMm (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
    (zMn (|p3*u.2.2| / A) _)
   have hv:=le_trans (zMm (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
    (zMn (|p3*v.2.2| / A) _)
   linarith
  ·
   have h1:|p1*(u.1+v.1)-p3*(u.2.2+v.2.2)| ≤
     |p1*u.1-p3*u.2.2| + |p1*v.1-p3*v.2.2|:=by
    have:p1*(u.1+v.1)-p3*(u.2.2+v.2.2) = (p1*u.1-p3*u.2.2)+(p1*v.1-p3*v.2.2):=by ring
    rw [this];exact abs_add_le _ _
   have h2:=zMd h1 hB.le;rw [add_div] at h2
   have hu:=le_trans (zMn (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
    (zMn (|p3*u.2.2| / A) _)
   have hv:=le_trans (zMn (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
    (zMn (|p3*v.2.2| / A) _)
   linarith
 ·
  intro t u;have h1:|p3*(t*u.2.2)| / A = |t| * (|p3*u.2.2| / A):=by rw [show p3*(t*u.2.2)=t*(p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  have h2:|p2*(t*u.2.1)-p3*(t*u.2.2)| / B = |t| * (|p2*u.2.1-p3*u.2.2| / B):=by
   rw [show p2*(t*u.2.1)-p3*(t*u.2.2)=t*(p2*u.2.1-p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  have h3:|p1*(t*u.1)-p3*(t*u.2.2)| / B = |t| * (|p1*u.1-p3*u.2.2| / B):=by
   rw [show p1*(t*u.1)-p3*(t*u.2.2)=t*(p1*u.1-p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  dsimp only;rw [h1,h2,h3,mul_max_of_nonneg _ _ (abs_nonneg t),mul_max_of_nonneg _ _ (abs_nonneg t)]
theorem zZcm {p1 p2 p3 A B:E}
  (hp1:0 < p1) (hp2:0 < p2) (hp3:0 < p3) (hA:0 < A) (hB:0 < B)
  (S:Finset (ℤ × ℤ × ℤ))
  (hS:∀ v∈S,|p3*(v.2.2:E)| ≤ A ∧
         |p2*(v.2.1:E)-p3*(v.2.2:E)| ≤ B ∧
         |p1*(v.1:E)-p3*(v.2.2:E)| ≤ B)
  (hrank:∃ w1∈S,∃ w2∈S,∃ w3∈S,det3 w1 w2 w3≠0) :
  (S.card:E)<=3000*A*B^2/(p1*p2*p3):=by
 let N:E × E × E->E:=fun u =>
  max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
 obtain ⟨hadd,hsmul⟩:=zZbk (p1:=p1) (p2:=p2) (p3:=p3) hA hB
 have hNS:∀ v∈S,N (v.1,v.2.1,v.2.2)<=1:=by
  intro v hv;dsimp [N]
  exact max_le ((div_le_one hA).mpr (hS v hv).1)
    (max_le ((div_le_one hB).mpr (hS v hv).2.1) ((div_le_one hB).mpr (hS v hv).2.2))
 obtain ⟨w1,hw1,w2,hw2,w3,hw3,hdet⟩:=hrank;obtain ⟨e1,e2,e3,hedet,hNe1,hNe2,hNe3⟩ :=zZbn N hadd hsmul w1 w2 w3 hdet (hNS w1 hw1) (hNS w2 hw2) (hNS w3 hw3);let M:ℕ:=⌈max (2*p3/A) (max (2*p2/B) (2*p1/B))⌉₊+10
 have hM_pos:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast hM_pos
 have hM3:2*p3/A<=(M:E):=by
  have h1:=zMm (2*p3/A) (max (2*p2/B) (2*p1/B));have h2:=zQax (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 have hM2:2*p2/B<=(M:E):=by
  have h1:=le_trans (zMm (2*p2/B) (2*p1/B)) (zMn (2*p3/A) _);have h2:=zQax (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 have hM1:2*p1/B<=(M:E):=by
  have h1:=le_trans (zMn (2*p2/B) (2*p1/B)) (zMn (2*p3/A) _);have h2:=zQax (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(zQa M×ˢ(zQa M×ˢFinset.range M))
 let φ:(ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2.1:ℤ)*e2.1+(t.2.2.2:ℤ)*e3.1,(M:ℤ)*t.1.2.1+(t.2.1:ℤ)*e1.2.1+(t.2.2.1:ℤ)*e2.2.1+(t.2.2.2:ℤ)*e3.2.1,(M:ℤ)*t.1.2.2+(t.2.1:ℤ)*e1.2.2+(t.2.2.1:ℤ)*e2.2.2+(t.2.2.2:ℤ)*e3.2.2)
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j,k⟩ h1 ⟨v',i',j',k'⟩ h2 heq;simp only [dom,zQbX,zMk,zQh] at h1 h2;have he1:=congrArg Prod.fst heq;have he2:=congrArg (fun x=>x.2.1) heq;have he3:=congrArg (fun x=>x.2.2) heq;dsimp [φ] at he1 he2 he3
  let dv:ℤ × ℤ × ℤ:=(v'.1-v.1,v'.2.1-v.2.1,v'.2.2-v.2.2)
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have hlin:det3 e1 e2 e3*((i:ℤ)-(i':ℤ))=(M:ℤ)*det3 dv e2 e3:=by
     dsimp [det3,dv]
     linear_combination (e2.2.1*e3.2.2-e2.2.2*e3.2.1)*he1 -
      (e2.1*e3.2.2-e2.2.2*e3.1)*he2+(e2.1*e3.2.1-e2.2.1*e3.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 dv e2 e3,by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have hlin:det3 e1 e2 e3*((j:ℤ)-(j':ℤ))=(M:ℤ)*det3 e1 dv e3:=by
     dsimp [det3,dv]
     linear_combination -(e1.2.1*e3.2.2-e1.2.2*e3.2.1)*he1 + (e1.1*e3.2.2-e1.2.2*e3.1)*he2-(e1.1*e3.2.1-e1.2.1*e3.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 e1 dv e3,by linarith⟩
  have hdk:(M:ℤ)∣((k:ℤ)-(k':ℤ)):=by
    have hlin:det3 e1 e2 e3*((k:ℤ)-(k':ℤ))=(M:ℤ)*det3 e1 e2 dv:=by
     dsimp [det3,dv]
     linear_combination (e1.2.1*e2.2.2-e1.2.2*e2.2.1)*he1 -
      (e1.1*e2.2.2-e1.2.2*e2.1)*he2+(e1.1*e2.2.1-e1.2.1*e2.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 e1 e2 dv,by linarith⟩
  have hi_eq:i=i':=zZo h1.2.1 h2.2.1 hdi;have hj_eq:j=j':=zZo h1.2.2.1 h2.2.2.1 hdj;have hk_eq:k=k':=zZo h1.2.2.2 h2.2.2.2 hdk;subst hi_eq;subst hj_eq;subst hk_eq
  have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1);have hv2:v.2.1=v'.2.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.1=(M:ℤ)*v'.2.1)
  have hv3:v.2.2=v'.2.2:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.2=(M:ℤ)*v'.2.2);exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 hv3)) rfl
 have hφ_bd:∀ t∈dom,
    |p3*((φ t).2.2:E)| ≤ 6*(M:E)*A ∧
    |p2*((φ t).2.1:E)-p3*((φ t).2.2:E)| ≤ 6*(M:E)*B ∧
    |p1*((φ t).1:E)-p3*((φ t).2.2:E)| ≤ 6*(M:E)*B:=by
  rintro ⟨v,i,j,k⟩ ht;simp only [dom,zMk,zQh] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.1.le
  have hkM:(k:E)<=(M:E):=by exact_mod_cast ht.2.2.2.le
  have hNφ:N ((φ (v,i,j,k)).1,(φ (v,i,j,k)).2.1,(φ (v,i,j,k)).2.2)<=6*(M:E):=by
    have heq:(((φ (v,i,j,k)).1:E),((φ (v,i,j,k)).2.1:E),((φ (v,i,j,k)).2.2:E)) = ((((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E))+(k:E)*(e3.1:E),(((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E))+(k:E)*(e3.2.1:E),(((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E))+(k:E)*(e3.2.2:E)):=by
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E),((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E))
          ((k:E)*(e3.1:E),(k:E)*(e3.2.1:E),(k:E)*(e3.2.2:E))
    have h2:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E),(M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))
          ((j:E)*(e2.1:E),(j:E)*(e2.2.1:E),(j:E)*(e2.2.2:E))
    have h3:=hadd ((M:E)*(v.1:E),(M:E)*(v.2.1:E),(M:E)*(v.2.2:E))
          ((i:E)*(e1.1:E),(i:E)*(e1.2.1:E),(i:E)*(e1.2.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2.1,v.2.2);have hsi:=hsmul (i:E) (e1.1,e1.2.1,e1.2.2);have hsj:=hsmul (j:E) (e2.1,e2.2.1,e2.2.2);have hsk:=hsmul (k:E) (e3.1,e3.2.1,e3.2.2);rw [zMh hMR.le] at hsM;rw [zMh (zQg i)] at hsi
    rw [zMh (zQg j)] at hsj;rw [zMh (zQg k)] at hsk;have hnn:∀ u,0<=N u:=fun u=>le_trans (zMp (abs_nonneg _) hA.le) (zMm _ _);have hvN:=hNS v ht.1
    nlinarith [hnn (e1.1,e1.2.1,e1.2.2),hnn (e2.1,e2.2.1,e2.2.2),hnn (e3.1,e3.2.1,e3.2.2)]
  exact ⟨(div_le_iff₀ hA).mp ((zMm _ _).trans hNφ),(div_le_iff₀ hB).mp ((le_trans (zMm _ _) (zMn _ _)).trans hNφ),(div_le_iff₀ hB).mp ((le_trans (zMn _ _) (zMn _ _)).trans hNφ)⟩
 let I3:=zQd ⌊-(6*(M:E)*A/p3)⌋ ⌈6*(M:E)*A/p3⌉
 let F2:ℤ->Finset ℤ:=fun z3 =>
  zQd ⌊(p3*(z3:E)-6*(M:E)*B)/p2⌋ ⌈(p3*(z3:E)+6*(M:E)*B)/p2⌉
 let F1:ℤ->Finset ℤ:=fun z3 =>
  zQd ⌊(p3*(z3:E)-6*(M:E)*B)/p1⌋ ⌈(p3*(z3:E)+6*(M:E)*B)/p1⌉
 let box:=I3.sigma (fun z3=>F1 z3×ˢF2 z3)
 have himg_sub:(dom.image φ)⊆box.image (fun p=>(p.2.1,p.2.2,p.1)):=by
  intro z hz;rcases zQc.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine zQc.mpr ⟨⟨(φ t).2.2,((φ t).1,(φ t).2.1)⟩,?_,rfl⟩;rw [zQab,zMk]
  refine ⟨zQf.mpr ⟨?_,?_⟩,zQf.mpr ⟨?_,?_⟩,zQf.mpr ⟨?_,?_⟩⟩
  ·
    have hle:-(6*(M:E)*A/p3)<=((φ t).2.2:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp3];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).2.2:E)<=6*(M:E)*A/p3:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp3];linarith
    exact_mod_cast hle.trans (zQbt _)
  ·
    have hle:(p3*((φ t).2.2:E)-6*(M:E)*B)/p1<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.2.2).1;rw [div_le_iff₀ hp1];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).1:E)<=(p3*((φ t).2.2:E)+6*(M:E)*B)/p1:=by
     have:=(abs_le.mp hbd.2.2).2;rw [le_div_iff₀ hp1];linarith
    exact_mod_cast hle.trans (zQbt _)
  ·
    have hle:(p3*((φ t).2.2:E)-6*(M:E)*B)/p2<=((φ t).2.1:E):=by
     have:=(abs_le.mp hbd.2.1).1;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).2.1:E)<=(p3*((φ t).2.2:E)+6*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2.1).2;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (zQbt _)
 have hcard_I3:(I3.card:E)<=14*(M:E)*A/p3:=by
  have hlo:-(6*(M:E)*A/p3)<=6*(M:E)*A/p3:=by
    have:0<=6*(M:E)*A/p3:=by positivity
    linarith
  have h:=zZX (-(6*(M:E)*A/p3)) (6*(M:E)*A/p3) hlo;have h2:(3:E)<=2*(M:E)*A/p3:=by rw [le_div_iff₀ hp3];have:=(div_le_iff₀ hA).mp hM3;linarith
  have hsum:6*(M:E)*A/p3 - -(6*(M:E)*A/p3)+2*(M:E)*A/p3 = 14*(M:E)*A/p3:=by ring
  change ((zQd ⌊-(6*(M:E)*A/p3)⌋ ⌈6*(M:E)*A/p3⌉).card:E)<=_;linarith
 have hcard_F2:∀ z3:ℤ,((F2 z3).card:E)<=14*(M:E)*B/p2:=by
  intro z3;have hlo:(p3*(z3:E)-6*(M:E)*B)/p2<=(p3*(z3:E)+6*(M:E)*B)/p2 :=zMd (by linarith [zMq hMR.le hB.le]) hp2.le;have h:=zZX _ _ hlo
  have hd:(p3*(z3:E)+6*(M:E)*B)/p2-(p3*(z3:E)-6*(M:E)*B)/p2 = 12*(M:E)*B/p2:=by ring
  rw [hd] at h;have h2:(3:E)<=2*(M:E)*B/p2:=by rw [le_div_iff₀ hp2];have:=(div_le_iff₀ hB).mp hM2;linarith
  have hsum:12*(M:E)*B/p2+2*(M:E)*B/p2=14*(M:E)*B/p2:=by ring
  change ((zQd ⌊(p3*(z3:E)-6*(M:E)*B)/p2⌋
        ⌈(p3*(z3:E)+6*(M:E)*B)/p2⌉).card:E)<=_
  linarith
 have hcard_F1:∀ z3:ℤ,((F1 z3).card:E)<=14*(M:E)*B/p1:=by
  intro z3;have hlo:(p3*(z3:E)-6*(M:E)*B)/p1<=(p3*(z3:E)+6*(M:E)*B)/p1 :=zMd (by linarith [zMq hMR.le hB.le]) hp1.le;have h:=zZX _ _ hlo
  have hd:(p3*(z3:E)+6*(M:E)*B)/p1-(p3*(z3:E)-6*(M:E)*B)/p1 = 12*(M:E)*B/p1:=by ring
  rw [hd] at h;have h2:(3:E)<=2*(M:E)*B/p1:=by rw [le_div_iff₀ hp1];have:=(div_le_iff₀ hB).mp hM1;linarith
  have hsum:12*(M:E)*B/p1+2*(M:E)*B/p1=14*(M:E)*B/p1:=by ring
  change ((zQd ⌊(p3*(z3:E)-6*(M:E)*B)/p1⌋
        ⌈(p3*(z3:E)+6*(M:E)*B)/p1⌉).card:E)<=_
  linarith
 have hcard_box:(box.card:E)<=3000*(M:E)^3*A*B^2/(p1*p2*p3):=by
  rw [zQbL,zQai]
  calc
    (∑ z3∈I3,(((F1 z3×ˢF2 z3).card:ℕ):E))
      ≤ ∑ _z3∈I3,((14*(M:E)*B/p1)*(14*(M:E)*B/p2)):=by
     apply zMl;intro z3 _;rw [zQS,zQbx];exact mul_le_mul (hcard_F1 z3) (hcard_F2 z3) (zQg _) (by positivity)
    _ = (I3.card:E)*((14*(M:E)*B/p1)*(14*(M:E)*B/p2)):=by simp
    _ <= (14*(M:E)*A/p3)*((14*(M:E)*B/p1)*(14*(M:E)*B/p2)) :=zMb hcard_I3 (by positivity)
    _ = 2744*((M:E)^3*A*B^2/(p1*p2*p3)):=by ring
    _ <= 3000*((M:E)^3*A*B^2/(p1*p2*p3)):=by
     have:0<=(M:E)^3*A*B^2/(p1*p2*p3):=by positivity
     linarith
    _ = 3000*(M:E)^3*A*B^2/(p1*p2*p3):=by ring
 have hcard_dom:(dom.card:E)=(S.card:E)*(M:E)^3:=by
  simp only [dom,zQS,card_range];push_cast;ring
 have hle:(S.card:E)*(M:E)^3<=(3000*A*B^2/(p1*p2*p3))*(M:E)^3:=by
  calc
    (S.card:E)*(M:E)^3=(dom.card:E):=hcard_dom.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (zQy.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.2.1,p.2.2,p.1))).card:E) := by exact_mod_cast zQi himg_sub
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 3000*(M:E)^3*A*B^2/(p1*p2*p3):=hcard_box
    _ = (3000*A*B^2/(p1*p2*p3))*(M:E)^3:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 3)
theorem zZcg {p1 p2 p3 A B:E}
  (_hp1:0 < p1) (hp2:0 < p2) (hp3:0 < p3) (hA:0 < A) (hB:0 < B)
  (a1 a2 a3:ℤ) (ha1:a1≠0) (hprim:Int.gcd (Int.gcd a1 a2:ℤ) a3=1)
  (S:Finset (ℤ × ℤ × ℤ))
  (hplane:∀ v∈S,a1*v.1+a2*v.2.1+a3*v.2.2=0)
  (hS:∀ v∈S,|p3*(v.2.2:E)| ≤ A ∧
           |p2*(v.2.1:E)-p3*(v.2.2:E)| ≤ B ∧
           |p1*(v.1:E)-p3*(v.2.2:E)| ≤ B)
  (hrank:∃ w1∈S,∃ w2∈S,w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 ∨ w1.2.2*w2.1-w1.1*w2.2.2≠0 ∨ w1.1*w2.2.1-w1.2.1*w2.1≠0) :
  (S.card:E)<=100*A*B/(p2*p3 * |(a1:E)|):=by
 let N:E × E × E->E:=fun u =>
  max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
 obtain ⟨hadd,hsmul⟩:=zZbk (p1:=p1) (p2:=p2) (p3:=p3) hA hB
 have hNS:∀ v∈S,N (v.1,v.2.1,v.2.2)<=1:=by
  intro v hv;dsimp [N]
  exact max_le ((div_le_one hA).mpr (hS v hv).1)
    (max_le ((div_le_one hB).mpr (hS v hv).2.1) ((div_le_one hB).mpr (hS v hv).2.2))
 obtain ⟨w1,hw1,w2,hw2,hli⟩:=hrank;obtain ⟨e1,e2,f3,hdet_f,⟨g,hg_pos,hw1_1,hw1_2,hw1_3⟩,⟨ca,cb,hcb_pos,hw2_1,hw2_2,hw2_3⟩,hNe1,hNe2⟩ :=zZM N hadd hsmul w1 w2 hli (hNS w1 hw1) (hNS w2 hw2)
 have he1_plane:a1*e1.1+a2*e1.2.1+a3*e1.2.2=0:=by
  have hp:=hplane w1 hw1;rw [hw1_1,hw1_2,hw1_3] at hp
  have:g*(a1*e1.1+a2*e1.2.1+a3*e1.2.2)=0:=by linarith
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_pos)
 have he2_plane:a1*e2.1+a2*e2.2.1+a3*e2.2.2=0:=by
  have hp:=hplane w2 hw2;rw [hw2_1,hw2_2,hw2_3] at hp
  have:cb*(a1*e2.1+a2*e2.2.1+a3*e2.2.2)=0:=by linear_combination hp-ca*he1_plane
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hcb_pos)
 let g12:ℤ:=(Int.gcd a1 a2:ℤ);have hg12_pos:0 < g12:=by dsimp [g12];exact_mod_cast zQaa a2 ha1
 let a1abs:ℤ:=|a1|;have ha1abs_pos:0 < a1abs:=abs_pos.mpr ha1
 have hg12_dvd_a1abs:g12∣a1abs:=by
  dsimp [a1abs,g12];rcases le_or_gt 0 a1 with h | h
  · rw [zMh h];exact zQG a1 a2
  · rw [abs_of_neg h];exact (zQG a1 a2).neg_right
 let m2:ℤ:=a1abs/g12;have hm2_mul:g12*m2=a1abs:=zQv hg12_dvd_a1abs;have hm2_pos:0 < m2:=by nlinarith
 let a2':ℤ:=a2/g12;have ha2'_mul:g12*a2'=a2:=zQv (zQL a1 a2)
 have hcop_a2m2:IsCoprime a2' m2:=by
  have hbez:=zQaL a1 a2;let sgn1:ℤ:=if 0<=a1 then 1 else -1
  have hsgn1_mul:sgn1*a1abs=a1:=by
    dsimp [sgn1,a1abs];split_ifs with h
    · rw [zMh h];ring
    · rw [abs_of_neg (lt_of_not_ge h)];ring
  refine ⟨Int.gcdB a1 a2,sgn1*Int.gcdA a1 a2,?_⟩
  have hmul:g12*(Int.gcdB a1 a2*a2'+sgn1*Int.gcdA a1 a2*m2)=g12*1:=by
    calc
     g12*(Int.gcdB a1 a2*a2'+sgn1*Int.gcdA a1 a2*m2)
        = (g12*a2')*Int.gcdB a1 a2+(sgn1*(g12*m2))*Int.gcdA a1 a2:=by ring
     _ = a2*Int.gcdB a1 a2+a1*Int.gcdA a1 a2:=by rw [ha2'_mul,hm2_mul,hsgn1_mul]
     _ = g12:=by linarith [hbez]
     _ = g12*1:=(mul_one g12).symm
  exact mul_left_cancel₀ (ne_of_gt hg12_pos) hmul
 have hcop_g12_a3:IsCoprime g12 a3:=by
  have hbez:=zQaL g12 a3;have hgg:Int.gcd g12 a3=1:=hprim;rw [hgg] at hbez;refine ⟨Int.gcdA g12 a3,Int.gcdB g12 a3,?_⟩
  calc
    Int.gcdA g12 a3*g12+Int.gcdB g12 a3*a3
      = g12*Int.gcdA g12 a3+a3*Int.gcdB g12 a3:=by ring
    _ = 1:=by simpa using hbez.symm
 let M:ℕ:=⌈max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B)⌉₊+10;have hM_pos:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast hM_pos
 have hM3:2*p3*(g12:E)/A<=(M:E):=by
  have h1:=zMm (2*p3*(g12:E)/A) (2*p2*(m2:E)/B);have h2:=zQax (max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B));dsimp [M];push_cast;linarith
 have hM2:2*p2*(m2:E)/B<=(M:E):=by
  have h1:=zMn (2*p3*(g12:E)/A) (2*p2*(m2:E)/B);have h2:=zQax (max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(zQa M×ˢFinset.range M)
 let φ3:(ℤ × ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2:ℤ)*e2.1,(M:ℤ)*t.1.2.1+(t.2.1:ℤ)*e1.2.1+(t.2.2:ℤ)*e2.2.1,(M:ℤ)*t.1.2.2+(t.2.1:ℤ)*e1.2.2+(t.2.2:ℤ)*e2.2.2)
 let φ:(ℤ × ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ:=fun t=>((φ3 t).2.1,(φ3 t).2.2)
 have hφ3_plane:∀ t∈dom,a1*(φ3 t).1+a2*(φ3 t).2.1+a3*(φ3 t).2.2=0:=by
  rintro ⟨v,i,j⟩ ht;have hv:=hplane v (zMk.mp ht).1;dsimp [φ3]
  linear_combination (M:ℤ)*hv+(i:ℤ)*he1_plane+(j:ℤ)*he2_plane
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j⟩ h1 ⟨v',i',j'⟩ h2 heq;have h1':=h1;have h2':=h2;simp only [dom,zQbX,zMk,zQh] at h1 h2;have he2:=congrArg Prod.fst heq;have he3:=congrArg Prod.snd heq;dsimp [φ] at he2 he3;have hpl1:=hφ3_plane (v,i,j) h1'
  have hpl2:=hφ3_plane (v',i',j') h2'
  have he1:(φ3 (v,i,j)).1=(φ3 (v',i',j')).1:=by
    have:a1*((φ3 (v,i,j)).1-(φ3 (v',i',j')).1)=0:=by linear_combination hpl1-hpl2-a2*he2-a3*he3
    have hsub:=(mul_eq_zero.mp this).resolve_left ha1;linarith
  dsimp [φ3] at he1 he2 he3;let dv:ℤ × ℤ × ℤ:=(v'.1-v.1,v'.2.1-v.2.1,v'.2.2-v.2.2)
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have hlin:det3 e1 e2 f3*((i:ℤ)-(i':ℤ))=(M:ℤ)*det3 dv e2 f3:=by
     dsimp [det3,dv]
     linear_combination (e2.2.1*f3.2.2-e2.2.2*f3.2.1)*he1 -
      (e2.1*f3.2.2-e2.2.2*f3.1)*he2+(e2.1*f3.2.1-e2.2.1*f3.1)*he3
    rcases hdet_f with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 dv e2 f3,by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have hlin:det3 e1 e2 f3*((j:ℤ)-(j':ℤ))=(M:ℤ)*det3 e1 dv f3:=by
     dsimp [det3,dv]
     linear_combination -(e1.2.1*f3.2.2-e1.2.2*f3.2.1)*he1 + (e1.1*f3.2.2-e1.2.2*f3.1)*he2-(e1.1*f3.2.1-e1.2.1*f3.1)*he3
    rcases hdet_f with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 e1 dv f3,by linarith⟩
  have hi_eq:i=i':=zZo h1.2.1 h2.2.1 hdi;have hj_eq:j=j':=zZo h1.2.2 h2.2.2 hdj;subst hi_eq;subst hj_eq;have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1)
  have hv2:v.2.1=v'.2.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.1=(M:ℤ)*v'.2.1);have hv3:v.2.2=v'.2.2:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.2=(M:ℤ)*v'.2.2)
  exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 hv3)) rfl
 have hφ_bd:∀ t∈dom,
    |p3*((φ t).2:E)| ≤ 4*(M:E)*A ∧
    |p2*((φ t).1:E)-p3*((φ t).2:E)| ≤ 4*(M:E)*B ∧
    g12∣(φ t).2/\m2∣a2'*(φ t).1+a3*((φ t).2/g12):=by
  rintro ⟨v,i,j⟩ ht;have hpl:=hφ3_plane (v,i,j) ht;simp only [dom,zMk,zQh] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.le
  have hNφ:N ((φ3 (v,i,j)).1,(φ3 (v,i,j)).2.1,(φ3 (v,i,j)).2.2)<=4*(M:E):=by
    have heq:(((φ3 (v,i,j)).1:E),((φ3 (v,i,j)).2.1:E),((φ3 (v,i,j)).2.2:E)) = (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E),((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E)):=by
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ3] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E),(M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))
            ((j:E)*(e2.1:E),(j:E)*(e2.2.1:E),(j:E)*(e2.2.2:E))
    have h2:=hadd ((M:E)*(v.1:E),(M:E)*(v.2.1:E),(M:E)*(v.2.2:E))
            ((i:E)*(e1.1:E),(i:E)*(e1.2.1:E),(i:E)*(e1.2.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2.1,v.2.2);have hsi:=hsmul (i:E) (e1.1,e1.2.1,e1.2.2);have hsj:=hsmul (j:E) (e2.1,e2.2.1,e2.2.2);rw [zMh hMR.le] at hsM;rw [zMh (zQg i)] at hsi;rw [zMh (zQg j)] at hsj
    have hnn:∀ u,0<=N u:=fun u=>le_trans (zMp (abs_nonneg _) hA.le) (zMm _ _);nlinarith [hNS v ht.1,hnn (e1.1,e1.2.1,e1.2.2),hnn (e2.1,e2.2.1,e2.2.2)]
  have hdv_a1:a1abs∣a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2:=by
    dsimp [a1abs];rw [abs_dvd];exact ⟨-(φ3 (v,i,j)).1,by linarith⟩
  have hdv_g12_prod:g12∣a3*(φ3 (v,i,j)).2.2:=by
    have h1:g12∣a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2 :=dvd_trans hg12_dvd_a1abs hdv_a1;have h2:g12∣a2*(φ3 (v,i,j)).2.1 :=dvd_mul_of_dvd_left (zQL a1 a2) _
    have:=dvd_sub h1 h2
    simpa using this
  have hdv_z3:g12∣(φ3 (v,i,j)).2.2:=hcop_g12_a3.dvd_of_dvd_mul_left hdv_g12_prod
  have hdv_m2:m2∣a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12):=by
    obtain ⟨q,hq⟩:=hdv_a1;refine ⟨q,?_⟩;have hz3_mul:g12*((φ3 (v,i,j)).2.2/g12)=(φ3 (v,i,j)).2.2 :=zQv hdv_z3
    have hmul:g12*(a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12)) = g12*(m2*q):=by
     calc
      g12*(a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12))
         = (g12*a2')*(φ3 (v,i,j)).2.1+a3*(g12*((φ3 (v,i,j)).2.2/g12)):=by ring
      _ = a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2:=by rw [ha2'_mul,hz3_mul]
      _ = a1abs*q:=hq
      _ = (g12*m2)*q:=by rw [hm2_mul]
      _ = g12*(m2*q):=by ring
    exact mul_left_cancel₀ (ne_of_gt hg12_pos) hmul
  exact ⟨(div_le_iff₀ hA).mp ((zMm _ _).trans hNφ),(div_le_iff₀ hB).mp ((le_trans (zMm _ _) (zMn _ _)).trans hNφ),hdv_z3,hdv_m2⟩
 let I3:=(zQd ⌊-(4*(M:E)*A/p3)⌋ ⌈4*(M:E)*A/p3⌉).filter (fun z3=>g12∣1*z3-0)
 let F2:ℤ->Finset ℤ:=fun z3 =>
  (zQd ⌊(p3*(z3:E)-4*(M:E)*B)/p2⌋
          ⌈(p3*(z3:E)+4*(M:E)*B)/p2⌉).filter
    (fun z2=>m2∣a2'*z2-(-(a3*(z3/g12))))
 let box:=I3.sigma F2
 have himg_sub:(dom.image φ)⊆box.image (fun p=>(p.2,p.1)):=by
  intro z hz;rcases zQc.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine zQc.mpr ⟨⟨(φ t).2,(φ t).1⟩,?_,rfl⟩;rw [zQab];refine ⟨zMj.mpr ⟨zQf.mpr ⟨?_,?_⟩,?_⟩,zMj.mpr ⟨zQf.mpr ⟨?_,?_⟩,?_⟩⟩
  ·
    have hle:-(4*(M:E)*A/p3)<=((φ t).2:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp3];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).2:E)<=4*(M:E)*A/p3:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp3];linarith
    exact_mod_cast hle.trans (zQbt _)
  · simpa using hbd.2.2.1
  ·
    have hle:(p3*((φ t).2:E)-4*(M:E)*B)/p2<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.2.1).1;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (zQaZ _).trans hle
  ·
    have hle:((φ t).1:E)<=(p3*((φ t).2:E)+4*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2.1).2;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (zQbt _)
  · simpa [sub_neg_eq_add] using hbd.2.2.2
 have hg12R:(0:E) < (g12:E):=by exact_mod_cast hg12_pos
 have hm2R:(0:E) < (m2:E):=by exact_mod_cast hm2_pos
 have hcard_I3:(I3.card:E)<=10*(M:E)*A/(p3*(g12:E)):=by
  have hlo:-(4*(M:E)*A/p3)<=4*(M:E)*A/p3:=by
    have:0<=4*(M:E)*A/p3:=by positivity
    linarith
  have h:=zZY 1 0 g12 hg12_pos isCoprime_one_left
    (-(4*(M:E)*A/p3)) (4*(M:E)*A/p3) hlo
  have hd:(4*(M:E)*A/p3 - -(4*(M:E)*A/p3))/(g12:E) = 8*(M:E)*A/(p3*(g12:E)):=by ring
  rw [hd] at h
  have h2:(3:E)<=2*(M:E)*A/(p3*(g12:E)):=by
    rw [le_div_iff₀ (by positivity)];have hpos:0 < p3*(g12:E):=by positivity
    have:=(div_le_iff₀ hA).mp hM3
    linarith
  have hsum:8*(M:E)*A/(p3*(g12:E))+2*(M:E)*A/(p3*(g12:E)) = 10*(M:E)*A/(p3*(g12:E)):=by ring
  change (((zQd ⌊-(4*(M:E)*A/p3)⌋ ⌈4*(M:E)*A/p3⌉).filter _).card:E)<=_;linarith
 have hcard_F2:∀ z3:ℤ,((F2 z3).card:E)<=10*(M:E)*B/(p2*(m2:E)):=by
  intro z3;have hlo:(p3*(z3:E)-4*(M:E)*B)/p2<=(p3*(z3:E)+4*(M:E)*B)/p2 :=zMd (by linarith [zMq hMR.le hB.le]) hp2.le;have h:=zZY a2' (-(a3*(z3/g12))) m2 hm2_pos hcop_a2m2 _ _ hlo
  have hd:((p3*(z3:E)+4*(M:E)*B)/p2-(p3*(z3:E)-4*(M:E)*B)/p2)/(m2:E) = 8*(M:E)*B/(p2*(m2:E)):=by ring
  rw [hd] at h
  have h2:(3:E)<=2*(M:E)*B/(p2*(m2:E)):=by
    rw [le_div_iff₀ (by positivity)];have hpos:0 < p2*(m2:E):=by positivity
    have:=(div_le_iff₀ hB).mp hM2
    linarith
  have hsum:8*(M:E)*B/(p2*(m2:E))+2*(M:E)*B/(p2*(m2:E)) = 10*(M:E)*B/(p2*(m2:E)):=by ring
  change (((zQd ⌊(p3*(z3:E)-4*(M:E)*B)/p2⌋
          ⌈(p3*(z3:E)+4*(M:E)*B)/p2⌉).filter _).card:E)<=_
  linarith
 have hprod_a1:(g12:E)*(m2:E) = |(a1:E)|:=by
  have:(g12:E)*(m2:E)=(a1abs:E):=by exact_mod_cast hm2_mul
  rw [this];dsimp [a1abs];exact Int.cast_abs
 have hcard_box:(box.card:E)<=100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=by
  rw [zQbL,zQai]
  calc
    (∑ z3∈I3,((F2 z3).card:E))
      ≤ ∑ _z3∈I3,(10*(M:E)*B/(p2*(m2:E))) :=
     zMl (fun z3 _=>hcard_F2 z3)
    _ = (I3.card:E)*(10*(M:E)*B/(p2*(m2:E))):=by simp
    _ <= (10*(M:E)*A/(p3*(g12:E)))*(10*(M:E)*B/(p2*(m2:E))) :=zMb hcard_I3 (by positivity)
    _ = 100*(M:E)^2*A*B/(p2*p3*((g12:E)*(m2:E))):=by ring
    _ = 100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=by rw [hprod_a1]
 have hcard_dom:(dom.card:E)=(S.card:E)*(M:E)^2:=by
  simp only [dom,zQS,card_range];push_cast;ring
 have hle:(S.card:E)*(M:E)^2 ≤ (100*A*B/(p2*p3 * |(a1:E)|))*(M:E)^2:=by
  calc
    (S.card:E)*(M:E)^2=(dom.card:E):=hcard_dom.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (zQy.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.2,p.1))).card:E) := by exact_mod_cast zQi himg_sub
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=hcard_box
    _ = (100*A*B/(p2*p3 * |(a1:E)|))*(M:E)^2:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 2)
lemma zZaC {a b:ℤ} (h:a∣b):a∣|b|:=by
 rcases le_or_gt 0 b with hb | hb
 · rwa [zMh hb]
 · rw [abs_of_neg hb];exact h.neg_right
lemma zZas {A B θ:E} (hA:0<=A) (hB:0<=B) (hθ0:0<=θ) (hθ1:θ<=1) :
  min A B<=A^θ*B^(1-θ):=by
 by_cases hA0:A=0
 ·
  subst hA0;have hmin:min 0 B<=0:=min_le_left 0 B;exact hmin.trans (by positivity)
 ·
  by_cases hB0:B=0
  ·
   subst hB0;have hmin:min A 0<=0:=min_le_right A 0;exact hmin.trans (by positivity)
  ·
   have hAp:0 < A:=lt_of_le_of_ne hA (Ne.symm hA0);have hBp:0 < B:=lt_of_le_of_ne hB (Ne.symm hB0);rcases le_total A B with hAB | hBA
   ·
    rw [min_eq_left hAB];have h1:A^(1-θ)<=B^(1-θ):=rpow_le_rpow hA hAB (by linarith)
    calc
     A=A^(θ+(1-θ)):=by simp
     _ = A^θ*A^(1-θ):=zMg hAp θ (1-θ)
     _ <= A^θ*B^(1-θ):=zMa h1 (rpow_nonneg hA θ)
   ·
    rw [min_eq_right hBA];have h1:B^θ<=A^θ:=rpow_le_rpow hB hBA hθ0
    calc
     B=B^(θ+(1-θ)):=by simp
     _ = B^θ*B^(1-θ):=zMg hBp θ (1-θ)
     _ <= A^θ*B^(1-θ):=zMb h1 (rpow_nonneg hB (1-θ))
lemma zZbF (T:ℕ) {U V:E} (hU:0<=U) (hV:0<=V) :
  ∑ t∈zQa T,min ((2:E)^t*U) (V/(2:E)^t) ≤ 4*(U*V)^(1/2:E):=by
 classical
 by_cases hUV:U*V=0
 ·
  rcases mul_eq_zero.mp hUV with rfl | rfl
  ·
   have h0:∀ t∈zQa T,min ((2:E)^t*0) (V/(2:E)^t)=0:=by
    intro t _;rw [mul_zero];exact min_eq_left (by positivity)
   rw [zQaW h0];positivity
  ·
   have h0:∀ t∈zQa T,min ((2:E)^t*U) (0/(2:E)^t)=0:=by
    intro t _;rw [zero_div];exact min_eq_right (by positivity)
   rw [zQaW h0];positivity
 ·
  have hU_pos:0 < U:=lt_of_le_of_ne hU (fun h=>hUV (by rw [← h,zero_mul]));have hV_pos:0 < V:=lt_of_le_of_ne hV (fun h=>hUV (by rw [← h,mul_zero]));let M:E:=(U*V)^(1/2:E);have hM_sq:M*M=U*V:=by dsimp [M];rw [← zMg (by positivity)];norm_num
  let Slo:=(zQa T).filter (fun t=>(2:E)^t*U<=M);let Shi:=(zQa T).filter (fun t=>¬ ((2:E)^t*U<=M));rw [← zQA (zQa T) (fun t=>(2:E)^t*U<=M)]
  have hlo:∑ t∈Slo,min ((2:E)^t*U) (V/(2:E)^t)<=2*M:=by
   by_cases hne:Slo.Nonempty
   ·
    let tm:=Slo.max' hne;have htm_mem:tm∈Slo:=zQaj Slo hne;have htm_le:(2:E)^tm*U<=M:=(zMj.mp htm_mem).2
    have hsub:Slo⊆zQa (tm+1):=fun t ht =>
     zQh.mpr (zQbH (zQaf Slo t ht))
    have hgeom:∑ t∈zQa (tm+1),(2:E)^t=(2:E)^(tm+1)-1:=by
     induction tm with
     | zero=>norm_num
     | succ n ih=>rw [sum_range_succ,ih,pow_succ];ring
    calc
     ∑ t∈Slo,min ((2:E)^t*U) (V/(2:E)^t)
       ≤ ∑ t∈Slo,((2:E)^t*U):=zMl (fun t _=>min_le_left _ _)
     _ <= ∑ t∈zQa (tm+1),((2:E)^t*U) :=zQu hsub (fun _ _ _=>by positivity)
     _ = (∑ t∈zQa (tm+1),(2:E)^t)*U:=(Finset.sum_mul _ _ _).symm
     _ = ((2:E)^(tm+1)-1)*U:=by rw [hgeom]
     _ <= 2*((2:E)^tm*U):=by rw [pow_succ];nlinarith
     _ <= 2*M:=by linarith
   · rw [zQq.mp hne,zQaG];positivity
  have hhi:∑ t∈Shi,min ((2:E)^t*U) (V/(2:E)^t)<=2*M:=by
   by_cases hne:Shi.Nonempty
   ·
    let t0:=Shi.min' hne;have ht0_mem:t0∈Shi:=zQaC Shi hne;have ht0_gt:M < (2:E)^t0*U:=lt_of_not_ge (zMj.mp ht0_mem).2
    have hV_le:V/(2:E)^t0<=M:=by
     rw [div_le_iff₀ (by positivity)]
     have:M*M < (2:E)^t0*U*M:=by nlinarith [rpow_pos_of_pos (mul_pos hU_pos hV_pos) (1/2:E)]
     nlinarith
    have hgeom_half:∀ n:ℕ,∑ k∈zQa n,((1/2:E)^k)<=2:=by
     intro n
     have h:∑ k∈zQa n,((1/2:E)^k)=2-2*(1/2:E)^n:=by
      induction n with
      | zero=>norm_num
      | succ k ih=>rw [sum_range_succ,ih,pow_succ];ring
     rw [h];linarith [zMr (by norm_num:(0:E)<=1/2) n]
    have himg:∑ t∈Shi,(V/(2:E)^t) ≤ (V/(2:E)^t0)*∑ k∈zQa T,((1/2:E)^k):=by
     let shift:ℕ->ℕ:=fun t=>t-t0
     have hinj:Set.InjOn shift Shi:=by
      intro a ha b hb heq;have ha_ge:t0<=a:=zQR Shi a ha;have hb_ge:t0<=b:=zQR Shi b hb;dsimp [shift] at heq;omega
     have hsub:Shi.image shift⊆zQa T:=by
      intro k hk;rcases zQc.mp hk with ⟨t,ht,rfl⟩;have htT:t < T:=zQh.mp (zMj.mp ht).1;exact zQh.mpr (by dsimp [shift];omega)
     calc
      ∑ t∈Shi,(V/(2:E)^t)
        = ∑ t∈Shi,((V/(2:E)^t0)*(1/2:E)^(t-t0)):=by
       apply zMi rfl;intro t ht;have ht_ge:t0<=t:=zQR Shi t ht;have hpow:(2:E)^t=(2:E)^t0*(2:E)^(t-t0):=by rw [← pow_add,Nat.add_sub_cancel' ht_ge]
       rw [hpow,one_div,inv_pow];field_simp [pow_ne_zero t0 (by norm_num:(2:E)≠0),pow_ne_zero (t-t0) (by norm_num:(2:E)≠0)]
      _ = (V/(2:E)^t0)*∑ t∈Shi,((1/2:E)^(shift t)):=by rw [← zQz]
      _ = (V/(2:E)^t0)*∑ k∈Shi.image shift,((1/2:E)^k):=by rw [zQbd (fun a ha b hb h=>hinj ha hb h)]
      _ <= (V/(2:E)^t0)*∑ k∈zQa T,((1/2:E)^k) := zMa
        (zQu hsub (fun _ _ _=>by positivity)) (by positivity)
    calc
     ∑ t∈Shi,min ((2:E)^t*U) (V/(2:E)^t)
       ≤ ∑ t∈Shi,(V/(2:E)^t):=zMl (fun t _=>min_le_right _ _)
     _ <= (V/(2:E)^t0)*∑ k∈zQa T,((1/2:E)^k):=himg
     _ <= (V/(2:E)^t0)*2:=zMa (hgeom_half T) (by positivity)
     _ <= 2*M:=by linarith
   · rw [zQq.mp hne,zQaG];positivity
  linarith
lemma zZK (T:ℕ) {α:E} (hα:0 < α) :
  ∑ t∈zQa T,((2:E)^t)^(-α)<=1/(1-(2:E)^(-α)):=by
 let r:E:=(2:E)^(-α);have hr_pos:0 < r:=rpow_pos_of_pos (by norm_num) _
 have hr_lt1:r < 1:=by
  dsimp [r];rw [rpow_neg (by norm_num)];exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
 have h1r_pos:0 < 1-r:=by linarith
 have hterm:∀ t:ℕ,((2:E)^t)^(-α)=r^t:=by
  intro t;dsimp [r];rw [← zMf (2:E) t,← rpow_mul (by norm_num),← zMf ((2:E)^(-α)) t,← rpow_mul (by norm_num)];congr 1;ring
 have hsum:∑ t∈zQa T,r^t=(1-r^T)/(1-r):=by
  induction T with
  | zero=>simp
  | succ n ih =>
   rw [sum_range_succ,ih,pow_succ];field_simp [h1r_pos.ne'];ring
 calc
  ∑ t∈zQa T,((2:E)^t)^(-α)=∑ t∈zQa T,r^t :=zMi rfl (fun t _=>hterm t)
  _ = (1-r^T)/(1-r):=hsum
  _ <= 1/(1-r):=zMd (by linarith [zMr hr_pos.le T]) h1r_pos.le
lemma zZch {S:Finset ℕ} {X α:E} (hX:0 < X) (hα:0 < α)
  (hS:∀ t∈S,(2:E)^t<=X) :
  ∑ t∈S,((2:E)^t)^α<=(1/(1-(2:E)^(-α)))*X^α:=by
 by_cases hne:S.Nonempty
 ·
  let tm:=S.max' hne;have htm_le:(2:E)^tm<=X:=hS tm (zQaj S hne)
  have hsub:S⊆zQa (tm+1):=fun t ht =>
   zQh.mpr (zQbH (zQaf S t ht))
  have h1:∑ t∈S,((2:E)^t)^α<=∑ t∈zQa (tm+1),((2:E)^t)^α :=zQu hsub (fun _ _ _=>by positivity)
  have hrev:∑ t∈zQa (tm+1),((2:E)^t)^α = ((2:E)^tm)^α*∑ k∈zQa (tm+1),((2:E)^k)^(-α):=by
   rw [zQz];rw [← Finset.sum_range_reflect (fun t=>((2:E)^t)^α) (tm+1)];apply zMi rfl;intro k hk;have hk_le:k<=tm:=by have:=zQh.mp hk;omega
   have hidx:tm+1-1-k=tm-k:=by omega
   rw [hidx]
   have hpow:(2:E)^(tm-k)=(2:E)^tm*((2:E)^k)⁻¹:=by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k (by norm_num:(2:E)≠0)),← pow_add,zQbl hk_le]
   rw [hpow,mul_rpow (by positivity) (by positivity),zQbj (by positivity),← rpow_neg (by positivity)]
  have hgeom:=zZK (tm+1) hα;have hpow_le:((2:E)^tm)^α<=X^α:=rpow_le_rpow (by positivity) htm_le hα.le
  calc
   ∑ t∈S,((2:E)^t)^α<=((2:E)^tm)^α*∑ k∈zQa (tm+1),((2:E)^k)^(-α) :=hrev ▸ h1
   _ <= X^α*(1/(1-(2:E)^(-α))) :=mul_le_mul hpow_le hgeom (by positivity) (by positivity)
   _ = (1/(1-(2:E)^(-α)))*X^α:=mul_comm _ _
 ·
  rw [zQq.mp hne,zQaG]
  have hr_lt1:(2:E)^(-α) < 1:=by
   rw [rpow_neg (by norm_num)];exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have:0 < 1-(2:E)^(-α):=by linarith
  positivity
lemma zZak {ι:Type*} (S:Finset ι) (f:ι->E) {α0 R s:E}
  (hR:0<=R) (hs:0 < s)
  (hbd:∀ x∈S,|f x-α0| ≤ R)
  (hsep:∀ x∈S,∀ y∈S,x≠y->s ≤ |f x-f y|) :
  (S.card:E)<=1+2*R/s:=by
 classical
 by_cases hcard:S.card<=1
 ·
  have:(S.card:E)<=1:=by exact_mod_cast hcard
  linarith [show 0<=2*R/s by positivity]
 ·
  have hf_inj:Set.InjOn f S:=by
   intro x hx y hy heq
   by_contra hne
   have:=hsep x hx y hy hne
   rw [heq,sub_self,abs_zero] at this;linarith
  let img:=S.image f;have himg_card:img.card=S.card:=zQy.mpr hf_inj;let t:=img.card;let emb:=img.orderEmbOfFin rfl
  have hstep:∀ i:ℕ,(hi:i+1 < t)->s<=emb ⟨i+1,hi⟩-emb ⟨i,by omega⟩:=by
   intro i hi;rcases zQc.mp (zQb img rfl ⟨i,by omega⟩) with ⟨x,hx,hfx⟩;rcases zQc.mp (zQb img rfl ⟨i+1,hi⟩) with ⟨y,hy,hfy⟩
   have hlt:emb ⟨i,by omega⟩ < emb ⟨i+1,hi⟩:=emb.strictMono (by show i < i+1;omega);have hne:x≠y:=fun h=>by subst h;linarith
   have hs_le:=hsep y hy x hx hne.symm;rw [hfx,hfy,abs_of_pos (sub_pos.mpr hlt)] at hs_le;exact hs_le
  let term:ℕ->E:=fun i =>
   if hi:i+1 < t then emb ⟨i+1,hi⟩-emb ⟨i,by omega⟩ else 0
  have htele:∀ k:ℕ,(hk:k<=t-1) → ∑ i∈zQa k,term i=emb ⟨k,by omega⟩-emb ⟨0,by omega⟩:=by
   intro k hk;induction k with
   | zero=>simp
   | succ k ih =>
    rw [sum_range_succ,ih (by omega)];have hlt:k+1 < t:=by omega
    simp only [term,hlt,↓reduceDIte];ring
  have hspan:emb ⟨t-1,by omega⟩-emb ⟨0,by omega⟩<=2*R:=by
   rcases zQc.mp (zQb img rfl ⟨0,by omega⟩) with ⟨x0,hx0,hfx0⟩;rcases zQc.mp (zQb img rfl ⟨t-1,by omega⟩) with ⟨x1,hx1,hfx1⟩;have h0:=abs_le.mp (hbd x0 hx0);have h1:=abs_le.mp (hbd x1 hx1)
   linarith
  have hprod:((t-1:ℕ):E)*s<=2*R:=by
   calc
    ((t-1:ℕ):E)*s=∑ _i∈zQa (t-1),s:=by simp
    _ <= ∑ i∈zQa (t-1),term i:=by
     apply zMl;intro i hi;have hlt:i+1 < t:=by have:=zQh.mp hi;omega
     simp only [term,hlt,↓reduceDIte];exact hstep i hlt
    _ = emb ⟨t-1,by omega⟩-emb ⟨0,by omega⟩:=htele (t-1) le_rfl
    _ <= 2*R:=hspan
  have ht1:((t-1:ℕ):E)<=2*R/s:=(le_div_iff₀ hs).mpr hprod
  have ht_eq:(S.card:E)=((t-1:ℕ):E)+1:=by
   rw [← himg_card];change (t:E)=((t-1:ℕ):E)+1;rw [zQaB (by omega:1<=t),zQaP];ring
  linarith
lemma zZao {P p1 p2:ℕ} {a1 A:ℤ}
  (_hP:2<=P) (hp1_ico:p1∈zQx P (2*P)) (hp1:Nat.Prime p1)
  (hp2:Nat.Prime p2) (h12:p1≠p2) (ha1_ne:a1≠0) (ha1_lt:|a1| < (P:ℤ)^2) :
  ((zQx P (2*P)).filter (fun p3 =>
   Nat.Prime p3/\p3≠p1/\((p1:ℤ)^2∣a1*(p2:ℤ)^2*(p3:ℤ)^2-A))).card<=2:=by
 let F:=(zQx P (2*P)).filter (fun p3 =>
  Nat.Prime p3/\p3≠p1/\((p1:ℤ)^2∣a1*(p2:ℤ)^2*(p3:ℤ)^2-A))
 change F.card<=2
 by_contra hgt
 have hge3:3<=F.card:=by omega
 let emb:=F.orderEmbOfFin rfl;let x:=emb ⟨0,by omega⟩;let y:=emb ⟨1,by omega⟩;let z:=emb ⟨2,by omega⟩;have hx_mem:x∈F:=zQb F rfl _;have hy_mem:y∈F:=zQb F rfl _;have hz_mem:z∈F:=zQb F rfl _
 have hxy:x < y:=emb.strictMono (show (⟨0,by omega⟩:Fin F.card) < ⟨1,by omega⟩ by show 0 < 1;omega);have hyz:y < z:=emb.strictMono (show (⟨1,by omega⟩:Fin F.card) < ⟨2,by omega⟩ by show 1 < 2;omega);have hp1_ge:P<=p1:=(zQe.mp hp1_ico).1
 have hnot_p1sq_a1:¬ ((p1:ℤ)^2∣a1):=by
  intro hdvd;have hle:(p1:ℤ)^2 ≤ |a1|:=zQay (abs_pos.mpr ha1_ne) (zZaC hdvd);have hp1sq:(P:ℤ)^2<=(p1:ℤ)^2:=by nlinarith
  linarith
 have hdvd_sum:∀ u v:ℕ,u∈F->v∈F->u < v->(p1:ℤ)∣(u:ℤ)+(v:ℤ):=by
  intro u v hu hv huv;have hu_fl:=zMj.mp hu;have hv_fl:=zMj.mp hv
  have hsub:(p1:ℤ)^2∣a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2):=by
   have h1:=hv_fl.2.2.2;have h2:=hu_fl.2.2.2;have hdiff:a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2) = (a1*(p2:ℤ)^2*(v:ℤ)^2-A)-(a1*(p2:ℤ)^2*(u:ℤ)^2-A):=by ring
   rw [hdiff];exact dvd_sub h1 h2
  have hcop_p2:IsCoprime ((p1:ℤ)^2) ((p2:ℤ)^2):=by
   have hcopN:Nat.Coprime p1 p2:=(zQbm hp1 hp2).mpr h12;exact ((zQaK.mpr hcopN).pow_left).pow_right
  have hdiv1:(p1:ℤ)^2∣a1*((v:ℤ)^2-(u:ℤ)^2):=by
   have hrew:a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2) = (p2:ℤ)^2*(a1*((v:ℤ)^2-(u:ℤ)^2)):=by ring
   rw [hrew] at hsub;exact hcop_p2.dvd_of_dvd_mul_left hsub
  have hp1_int:Prime (p1:ℤ):=Nat.prime_iff_prime_int.mp hp1
  have hp1_dvd_sq:(p1:ℤ)∣(v:ℤ)^2-(u:ℤ)^2:=by
   by_cases hpa:(p1:ℤ)∣a1
   ·
    rcases hpa with ⟨a1',ha1'⟩
    have hnot_p1_a1':¬ ((p1:ℤ)∣a1'):=by
     intro h;rcases h with ⟨k,rfl⟩;exact hnot_p1sq_a1 ⟨k,by rw [ha1'];ring⟩
    have hd2:(p1:ℤ)∣a1'*((v:ℤ)^2-(u:ℤ)^2):=by
     rcases hdiv1 with ⟨k,hk⟩;refine ⟨k,?_⟩;have hmul:(p1:ℤ)*(a1'*((v:ℤ)^2-(u:ℤ)^2))=(p1:ℤ)*((p1:ℤ)*k):=by rw [ha1'] at hk;linarith
     exact mul_left_cancel₀ (by exact_mod_cast hp1.ne_zero) hmul
    exact (hp1_int.dvd_or_dvd hd2).resolve_left hnot_p1_a1'
   ·
    have h1:(p1:ℤ)∣a1*((v:ℤ)^2-(u:ℤ)^2) :=(dvd_pow_self (p1:ℤ) (by norm_num:2≠0)).trans hdiv1;exact (hp1_int.dvd_or_dvd h1).resolve_left hpa
  have hfac:(v:ℤ)^2-(u:ℤ)^2=((v:ℤ)-(u:ℤ))*((u:ℤ)+(v:ℤ)):=by ring
  rw [hfac] at hp1_dvd_sq;rcases hp1_int.dvd_or_dvd hp1_dvd_sq with hsub_d | hadd_d
  ·
   exfalso
   have hle:(p1:ℤ)<=(v:ℤ)-(u:ℤ):=zQay (by omega) hsub_d;have hu_ge:P<=u:=(zQe.mp hu_fl.1).1;have hv_lt:v < 2*P:=(zQe.mp hv_fl.1).2;omega
  · exact hadd_d
 have h1:(p1:ℤ)∣(x:ℤ)+(y:ℤ):=hdvd_sum x y hx_mem hy_mem hxy;have h2:(p1:ℤ)∣(x:ℤ)+(z:ℤ):=hdvd_sum x z hx_mem hz_mem (hxy.trans hyz)
 have h3:(p1:ℤ)∣(z:ℤ)-(y:ℤ):=by
  have:(z:ℤ)-(y:ℤ)=((x:ℤ)+(z:ℤ))-((x:ℤ)+(y:ℤ)):=by ring
  rw [this];exact dvd_sub h2 h1
 have hle:(p1:ℤ)<=(z:ℤ)-(y:ℤ):=zQay (by omega) h3;have hy_ge:P<=y:=(zQe.mp (zMj.mp hy_mem).1).1;have hz_lt:z < 2*P:=(zQe.mp (zMj.mp hz_mem).1).2;omega
def zZv (P p n:ℕ):Prop := p∈zQx P (2*P)/\Nat.Prime p/\p^2∣n ∧ ∀ q∈zQx P (2*P),Nat.Prime q->q^2∣n->p<=q
lemma zZaN {P p p' n:ℕ} (h1:zZv P p n) (h2:zZv P p' n) :
  p=p' :=
 le_antisymm (h1.2.2.2 p' h2.1 h2.2.1 h2.2.2.1) (h2.2.2.2 p h1.1 h1.2.1 h1.2.2.1)
lemma zZbm {P p r d:ℕ} (h:zZv P p (p^2*(d*r))) :
  zZv P p (p^2*r):=by
 refine ⟨h.1,h.2.1,dvd_mul_right _ _,?_⟩;intro q hq_ico hq_pr hq_dvd;apply h.2.2.2 q hq_ico hq_pr;have hmul:p^2*r∣p^2*(d*r):=⟨d,by ring⟩;exact hq_dvd.trans hmul
def zZh (P:ℕ):Finset (ℕ × ℕ × ℕ) := ((zQx P (2*P))×ˢ(zQx P (2*P))×ˢ(zQx P (2*P))).filter (fun t =>
  Nat.Prime t.1/\Nat.Prime t.2.1/\Nat.Prime t.2.2 ∧
  t.1≠t.2.1/\t.1≠t.2.2/\t.2.1≠t.2.2)
lemma zZI (P:ℕ):((zZh P).card:E)<=(P:E)^3:=by
 have h1:(zZh P).card ≤ ((zQx P (2*P))×ˢ(zQx P (2*P))×ˢ(zQx P (2*P))).card :=zQm _ _;simp only [zQS,zQbC] at h1;have h2:2*P-P=P:=by omega
 rw [h2] at h1;have hcast:((zZh P).card:E)<=(P:E)*((P:E)*(P:E)):=by exact_mod_cast h1
 linarith
noncomputable def zZa (N H P D D':ℕ) (t:ℕ × ℕ × ℕ):Finset (ℕ × ℕ × ℕ):=by
 classical
 let Qmax:=2*N/P^2
 exact ((zQd 1 Qmax)×ˢ(zQd 1 Qmax)×ˢ(zQd 1 Qmax)).filter (fun q =>
  t.1^2*q.1<=2*N/\t.2.1^2*q.2.1<=2*N/\t.2.2^2*q.2.2<=2*N ∧
  |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| < (H:ℤ) ∧
  |((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| < (H:ℤ) ∧
  |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| < (H:ℤ) ∧
  zZv P t.1 (t.1^2*q.1) ∧
  zZv P t.2.1 (t.2.1^2*q.2.1) ∧
  zZv P t.2.2 (t.2.2^2*q.2.2) ∧
  Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2<=D ∧
  Nat.gcd q.1 q.2.1<=D')
noncomputable def zZn (N H P D D':ℕ):ℕ :=∑ t∈zZh P,(zZa N H P D D' t).card
def zZf (q:ℕ × ℕ × ℕ):ℤ × ℤ × ℤ:=((q.1:ℤ),(q.2.1:ℤ),(q.2.2:ℤ))
lemma zZaU:zQI zZf:=by
 intro a b h;simp only [zZf,Prod.mk.injEq,zQbS] at h;rcases a with ⟨a1,a2,a3⟩;rcases b with ⟨b1,b2,b3⟩;simp only [Prod.mk.injEq] at h ⊢;exact h
def zZaz (Q:Finset (ℕ × ℕ × ℕ)):Prop :=∃ w1∈Q,∃ w2∈Q,∃ w3∈Q,det3 (zZf w1) (zZf w2) (zZf w3)≠0
def zZbg (Q:Finset (ℕ × ℕ × ℕ)):Prop := ¬ zZaz Q ∧ ∃ w1∈Q,∃ w2∈Q,
  let u:=zZf w1;let v:=zZf w2
  u.2.1*v.2.2-u.2.2*v.2.1≠0 ∨
  u.2.2*v.1-u.1*v.2.2≠0 ∨
  u.1*v.2.1-u.2.1*v.1≠0
def zZbZ (Q:Finset (ℕ × ℕ × ℕ)):Prop :=Q.Nonempty/\¬ zZaz Q/\¬ zZbg Q
section
open Classical
lemma zZcb {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P) :
  (∑ t∈(zZh P).filter (fun t=>zZaz (zZa N H P D D' t)),((zZa N H P D D' t).card:E)) ≤ 6000*(N:E)*(H:E)^2/(P:E)^3:=by
 have hP_pos:(0:E) < (P:E):=by exact_mod_cast hP
 have hfib:∀ t∈(zZh P).filter (fun t=>zZaz (zZa N H P D D' t)),((zZa N H P D D' t).card:E)<=6000*(N:E)*(H:E)^2/(P:E)^6:=by
  intro t ht;rcases zMj.mp ht with ⟨ht_pr,w1,hw1,w2,hw2,w3,hw3,hdet⟩;have ht_fl:=zMj.mp ht_pr;have ht_prod:=zMk.mp ht_fl.1;have ht_prod2:=zMk.mp ht_prod.2;have hp1_ge:P<=t.1:=(zQe.mp ht_prod.1).1
  have hp2_ge:P<=t.2.1:=(zQe.mp ht_prod2.1).1;have hp3_ge:P<=t.2.2:=(zQe.mp ht_prod2.2).1;let Q:=zZa N H P D D' t;let S:Finset (ℤ × ℤ × ℤ):=Q.image zZf
  have hcard_eq:(Q.card:E)=(S.card:E):=by exact_mod_cast (zQl Q zZaU).symm
  have hS_bd:∀ v∈S,
     |((t.2.2:E)^2)*(v.2.2:E)| ≤ 2*(N:E) ∧
     |((t.2.1:E)^2)*(v.2.1:E)-((t.2.2:E)^2)*(v.2.2:E)| ≤ (H:E) ∧
     |((t.1:E)^2)*(v.1:E)-((t.2.2:E)^2)*(v.2.2:E)| ≤ (H:E):=by
   intro v hv;rcases zQc.mp hv with ⟨q,hq,rfl⟩;have hfl:=(zMj.mp hq).2;refine ⟨?_,?_,?_⟩
   ·
     dsimp [zZf];rw [zMh (by positivity)];exact_mod_cast hfl.2.2.1
   ·
     dsimp [zZf];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
   ·
     dsimp [zZf];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
  have h3:=zZcm (p1:=(t.1:E)^2) (p2:=(t.2.1:E)^2) (p3:=(t.2.2:E)^2)
   (A:=2*(N:E)) (B:=(H:E))
   (pow_pos (by exact_mod_cast (show 0 < t.1 by omega)) 2)
   (pow_pos (by exact_mod_cast (show 0 < t.2.1 by omega)) 2)
   (pow_pos (by exact_mod_cast (show 0 < t.2.2 by omega)) 2)
   (by positivity) (by positivity) S hS_bd
   ⟨zZf w1,zQH _ hw1,zZf w2,zQH _ hw2,zZf w3,zQH _ hw3,hdet⟩
  rw [hcard_eq]
  have hden:(P:E)^6<=(t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=by
   have h1:(P:E)^2<=(t.1:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp1_ge) 2;have h2:(P:E)^2<=(t.2.1:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ge) 2;have h3':(P:E)^2<=(t.2.2:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp3_ge) 2
   have h12:(P:E)^4<=(t.1:E)^2*(t.2.1:E)^2:=by
     calc
      (P:E)^4=(P:E)^2*(P:E)^2:=by ring
      _ <= (t.1:E)^2*(t.2.1:E)^2:=mul_le_mul h1 h2 (by positivity) (by positivity)
   calc
     (P:E)^6=(P:E)^4*(P:E)^2:=by ring
     _ <= (t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=mul_le_mul h12 h3' (by positivity) (by positivity)
  calc
   (S.card:E)<=3000*(2*(N:E))*(H:E)^2/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=h3
   _ = 6000*(N:E)*(H:E)^2/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=by ring
   _ <= 6000*(N:E)*(H:E)^2/(P:E)^6 :=zMc (by positivity) (pow_pos hP_pos 6) hden
 calc
  _ <= ∑ _t∈(zZh P).filter (fun t=>zZaz (zZa N H P D D' t)),(6000*(N:E)*(H:E)^2/(P:E)^6):=zMl hfib
  _ = (((zZh P).filter (fun t=>zZaz (zZa N H P D D' t))).card:E) * (6000*(N:E)*(H:E)^2/(P:E)^6):=by simp
  _ <= (P:E)^3*(6000*(N:E)*(H:E)^2/(P:E)^6):=by
   have h1:(((zZh P).filter (fun t=>zZaz (zZa N H P D D' t))).card:E) ≤ ((zZh P).card:E):=by exact_mod_cast zQm _ _
   exact zMb (h1.trans (zZI P)) (by positivity)
  _ = 6000*(N:E)*(H:E)^2/(P:E)^3:=by field_simp [hP_pos.ne']
set_option maxHeartbeats 800000 in
lemma zZaX {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P)
  {t:ℕ × ℕ × ℕ} (ht:t∈zZh P)
  (hrk2:zZbg (zZa N H P D D' t)) :
  ∃ a1 a2 a3:ℤ,Int.gcd (Int.gcd a1 a2:ℤ) a3=1 ∧ (∀ q∈zZa N H P D D' t,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0) ∧ ((zZa N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a1:E)| (max |(a2:E)| |(a3:E)|)) ∧ (let A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((zZa N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
 let Q:=zZa N H P D D' t;rcases hrk2 with ⟨hno3,w1,hw1,w2,hw2,hcross⟩;let u:=zZf w1;let v:=zZf w2;let c1:ℤ:=u.2.1*v.2.2-u.2.2*v.2.1;let c2:ℤ:=u.2.2*v.1-u.1*v.2.2;let c3:ℤ:=u.1*v.2.1-u.2.1*v.1;have hc_ne:c1≠0\/c2≠0\/c3≠0:=hcross
 let g12:ℕ:=Int.gcd c1 c2;let gN:ℕ:=Int.gcd (g12:ℤ) c3;let g:ℤ:=(gN:ℤ)
 have hg_pos:0 < g:=by
  have:gN≠0:=by
   intro h0;have h3:c3=0:=(zQP.mp h0).2;have h12:(g12:ℤ)=0:=(zQP.mp h0).1;have hg12_0:g12=0:=by omega
   have h1:=(zQP.mp hg12_0).1;have h2:=(zQP.mp hg12_0).2;rcases hc_ne with h | h | h <;> contradiction
  dsimp [g];exact_mod_cast zQN this
 have hg_dvd1:g∣c1:=(zQG (g12:ℤ) c3).trans (zQG c1 c2);have hg_dvd2:g∣c2:=(zQG (g12:ℤ) c3).trans (zQL c1 c2);have hg_dvd3:g∣c3:=zQL (g12:ℤ) c3;let a1:ℤ:=c1/g;let a2:ℤ:=c2/g;let a3:ℤ:=c3/g
 have ha1_mul:g*a1=c1:=zQv hg_dvd1;have ha2_mul:g*a2=c2:=zQv hg_dvd2;have ha3_mul:g*a3=c3:=zQv hg_dvd3
 have hprim:Int.gcd (Int.gcd a1 a2:ℤ) a3=1:=by
  set d:=Int.gcd (Int.gcd a1 a2:ℤ) a3
  have hd_pos:0 < d:=by
   apply zQN;intro h0;have h3:a3=0:=(zQP.mp h0).2;have h12Z:(Int.gcd a1 a2:ℤ)=0:=(zQP.mp h0).1;have h12N:Int.gcd a1 a2=0:=by exact_mod_cast h12Z
   have h1:a1=0:=(zQP.mp h12N).1;have h2:a2=0:=(zQP.mp h12N).2;rw [h1,mul_zero] at ha1_mul;rw [h2,mul_zero] at ha2_mul;rw [h3,mul_zero] at ha3_mul;rcases hc_ne with h | h | h <;> exact h (by omega)
  have hd_dvd_a1:(d:ℤ)∣a1:=(zQG _ _).trans (zQG a1 a2);have hd_dvd_a2:(d:ℤ)∣a2:=(zQG _ _).trans (zQL a1 a2);have hd_dvd_a3:(d:ℤ)∣a3:=zQL _ _
  have hgd_dvd_c1:((gN*d:ℕ):ℤ)∣c1:=by push_cast;exact ha1_mul ▸ mul_dvd_mul_left g hd_dvd_a1
  have hgd_dvd_c2:((gN*d:ℕ):ℤ)∣c2:=by push_cast;exact ha2_mul ▸ mul_dvd_mul_left g hd_dvd_a2
  have hgd_dvd_c3:((gN*d:ℕ):ℤ)∣c3:=by push_cast;exact ha3_mul ▸ mul_dvd_mul_left g hd_dvd_a3
  have hgd_dvd_g12:((gN*d:ℕ):ℤ)∣(g12:ℤ):=zQbZ.mpr (zQbW hgd_dvd_c1 hgd_dvd_c2);have hgd_dvd_gN:gN*d∣gN:=zQbW hgd_dvd_g12 hgd_dvd_c3;have hle:gN*d<=gN:=zQM (by dsimp [g] at hg_pos;omega) hgd_dvd_gN
  have hgN_pos:0 < gN:=by dsimp [g] at hg_pos;omega
  nlinarith
 have hplane:∀ q∈Q,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0:=by
  intro q hq
  have hdet0:det3 u v (zZf q)=0:=by
   by_contra hne;exact hno3 ⟨w1,hw1,w2,hw2,q,hq,hne⟩
  have hdot:c1*(q.1:ℤ)+c2*(q.2.1:ℤ)+c3*(q.2.2:ℤ)=0:=by dsimp [det3,zZf,c1,c2,c3] at hdet0 ⊢;linarith
  have hmul:g*(a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ))=0:=by linear_combination (q.1:ℤ)*ha1_mul+(q.2.1:ℤ)*ha2_mul+(q.2.2:ℤ)*ha3_mul+hdot
  exact (mul_eq_zero.mp hmul).resolve_left hg_pos.ne'
 have ht_fl:=zMj.mp ht;have ht_prod:=zMk.mp ht_fl.1;have ht_prod2:=zMk.mp ht_prod.2;have hp1_ico:=zQe.mp ht_prod.1;have hp2_ico:=zQe.mp ht_prod2.1;have hp3_ico:=zQe.mp ht_prod2.2
 have hP_pos:(0:E) < (P:E):=by exact_mod_cast hP
 let Ma:E:=max |(a1:E)| (max |(a2:E)| |(a3:E)|)
 have hsym_bound:∀ A_bd:E,0 < A_bd → (∀ q∈Q,((t.1:E)^2*(q.1:E)<=A_bd) ∧ ((t.2.1:E)^2*(q.2.1:E)<=A_bd) ∧ ((t.2.2:E)^2*(q.2.2:E)<=A_bd)) → (Q.card:E)<=100*A_bd*(H:E)/((P:E)^4*Ma):=by
  intro A_bd hAbd hQbd
  have ha_ne:a1≠0\/a2≠0\/a3≠0:=by
   rcases hc_ne with h | h | h
   · left;intro h0;rw [h0,mul_zero] at ha1_mul;exact h ha1_mul.symm
   · right;left;intro h0;rw [h0,mul_zero] at ha2_mul;exact h ha2_mul.symm
   · right;right;intro h0;rw [h0,mul_zero] at ha3_mul;exact h ha3_mul.symm
  have hperm:∀ (p1 p2 p3:ℕ) (b1 b2 b3:ℤ) (perm:ℕ × ℕ × ℕ->ℤ × ℤ × ℤ),P<=p1->P<=p2->P<=p3 → zQI perm → b1≠0->|(b1:E)| = Ma → Int.gcd (Int.gcd b1 b2:ℤ) b3=1 → (∀ q∈Q,b1*(perm q).1+b2*(perm q).2.1+b3*(perm q).2.2=0) → (∀ q∈Q,|((p3:E)^2)*((perm q).2.2:E)| ≤ A_bd ∧
            |((p2:E)^2)*((perm q).2.1:E)-((p3:E)^2)*((perm q).2.2:E)| ≤ (H:E) ∧
            |((p1:E)^2)*((perm q).1:E)-((p3:E)^2)*((perm q).2.2:E)| ≤ (H:E)) →
     (let pu:=perm w1;let pv:=perm w2
      pu.2.1*pv.2.2-pu.2.2*pv.2.1≠0 ∨
      pu.2.2*pv.1-pu.1*pv.2.2≠0 ∨
      pu.1*pv.2.1-pu.2.1*pv.1≠0) →
     (Q.card:E)<=100*A_bd*(H:E)/((P:E)^4*Ma):=by
   intro p1 p2 p3 b1 b2 b3 perm hp1 hp2 hp3 hinj hb1 hMa hpr hpl hbox hli;let S:=Q.image perm;have hcard:(Q.card:E)=(S.card:E):=by exact_mod_cast (zQl Q hinj).symm
   have hres:=zZcg
     (p1:=(p1:E)^2) (p2:=(p2:E)^2) (p3:=(p3:E)^2)
     (A:=A_bd) (B:=(H:E))
     (pow_pos (by exact_mod_cast (show 0 < p1 by omega)) 2)
     (pow_pos (by exact_mod_cast (show 0 < p2 by omega)) 2)
     (pow_pos (by exact_mod_cast (show 0 < p3 by omega)) 2)
     hAbd (by positivity) b1 b2 b3 hb1 hpr S
     (by intro z hz;rcases zQc.mp hz with ⟨q,hq,rfl⟩;exact hpl q hq)
     (by intro z hz;rcases zQc.mp hz with ⟨q,hq,rfl⟩;exact hbox q hq)
     ⟨perm w1,zQH _ hw1,perm w2,zQH _ hw2,hli⟩
   rw [hMa] at hres;rw [hcard]
   have hden:(P:E)^4<=(p2:E)^2*(p3:E)^2:=by
     have h2:(P:E)^2<=(p2:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2) 2;have h3:(P:E)^2<=(p3:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp3) 2
     calc
       (P:E)^4=(P:E)^2*(P:E)^2:=by ring
       _ <= (p2:E)^2*(p3:E)^2:=mul_le_mul h2 h3 (by positivity) (by positivity)
   have hMa_pos:0 < Ma:=by rw [← hMa];exact abs_pos.mpr (by exact_mod_cast hb1)
   have hden2:(P:E)^4*Ma<=(p2:E)^2*(p3:E)^2*Ma :=zMb hden hMa_pos.le
   calc
     (S.card:E)<=100*A_bd*(H:E)/((p2:E)^2*(p3:E)^2*Ma):=hres
     _ <= 100*A_bd*(H:E)/((P:E)^4*Ma) :=zMc (by positivity) (by positivity) hden2
  have hgcd_sym12:Int.gcd (Int.gcd a2 a1:ℤ) a3=1:=by rw [Int.gcd_comm a2 a1];exact hprim
  have hgcd_cyc:Int.gcd (Int.gcd a3 a1:ℤ) a2=1:=by
   set d:=Int.gcd (Int.gcd a3 a1:ℤ) a2;have hd_dvd3:(d:ℤ)∣a3:=(zQG _ _).trans (zQG a3 a1);have hd_dvd1:(d:ℤ)∣a1:=(zQG _ _).trans (zQL a3 a1);have hd_dvd2:(d:ℤ)∣a2:=zQL _ _
   have hd_dvd12:(d:ℤ)∣(Int.gcd a1 a2:ℤ):=zQbZ.mpr (zQbW hd_dvd1 hd_dvd2)
   have hd_dvd_1:d∣1:=by
     have:=zQbW hd_dvd12 hd_dvd3;rwa [hprim] at this
   exact Nat.eq_one_of_dvd_one hd_dvd_1
  have hMa_pos:0 < Ma:=by
   dsimp [Ma];rcases ha_ne with h | h | h
   · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (zMm _ _)
   · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (zMm _ _) (zMn _ _))
   · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (zMn _ _) (zMn _ _))
  rcases le_total |(a1:E)| (max |(a2:E)| |(a3:E)|) with h1_le | h1_ge
  ·
   rcases le_total |(a2:E)| |(a3:E)| with h2_le | h2_ge
   ·
     have hMa3:|(a3:E)| = Ma:=by dsimp [Ma];rw [max_eq_right h1_le,max_eq_right h2_le]
     have ha3_ne:a3≠0:=by intro h;rw [h,zQbk,abs_zero] at hMa3;linarith
     refine hperm t.2.2 t.1 t.2.1 a3 a1 a2 (fun q=>((q.2.2:ℤ),(q.1:ℤ),(q.2.1:ℤ)))
       hp3_ico.1 hp1_ico.1 hp2_ico.1 ?_ ha3_ne hMa3 hgcd_cyc ?_ ?_ ?_
     ·
       intro x y h;simp only [Prod.mk.injEq,zQbS] at h;rcases x with ⟨x1,x2,x3⟩;rcases y with ⟨y1,y2,y3⟩;simp only [Prod.mk.injEq] at h ⊢;exact ⟨h.2.1,h.2.2,h.1⟩
     · intro q hq;have:=hplane q hq;linarith
     ·
       intro q hq;have hfl:=(zMj.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [zMh (by positivity)];exact hqb.2.1
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.2.1.le;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;rw [abs_sub_comm];exact_mod_cast h
     ·
       dsimp [u,v,zZf] at hcross ⊢;rcases hcross with h | h | h
       · right;left;exact h
       · right;right;exact h
       · left;exact h
   ·
     have hMa2:|(a2:E)| = Ma:=by dsimp [Ma];rw [max_eq_right h1_le,max_eq_left h2_ge]
     have ha2_ne:a2≠0:=by intro h;rw [h,zQbk,abs_zero] at hMa2;linarith
     refine hperm t.2.1 t.1 t.2.2 a2 a1 a3 (fun q=>((q.2.1:ℤ),(q.1:ℤ),(q.2.2:ℤ)))
       hp2_ico.1 hp1_ico.1 hp3_ico.1 ?_ ha2_ne hMa2 hgcd_sym12 ?_ ?_ ?_
     ·
       intro x y h;simp only [Prod.mk.injEq,zQbS] at h;rcases x with ⟨x1,x2,x3⟩;rcases y with ⟨y1,y2,y3⟩;simp only [Prod.mk.injEq] at h ⊢;exact ⟨h.2.1,h.1,h.2.2⟩
     · intro q hq;have:=hplane q hq;linarith
     ·
       intro q hq;have hfl:=(zMj.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [zMh (by positivity)];exact hqb.2.2
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
     ·
       dsimp [u,v,zZf] at hcross ⊢;rcases hcross with h | h | h
       · right;left;intro h0;exact h (by linarith)
       · left;intro h0;exact h (by linarith)
       · right;right;intro h0;exact h (by linarith)
  ·
   have hMa1:|(a1:E)| = Ma:=by dsimp [Ma];rw [max_eq_left h1_ge]
   have ha1_ne:a1≠0:=by intro h;rw [h,zQbk,abs_zero] at hMa1;linarith
   refine hperm t.1 t.2.1 t.2.2 a1 a2 a3 zZf
     hp1_ico.1 hp2_ico.1 hp3_ico.1 zZaU ha1_ne hMa1 hprim hplane ?_ hcross
   intro q hq;have hfl:=(zMj.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
   · dsimp [zZf];rw [zMh (by positivity)];exact hqb.2.2
   ·
     dsimp [zZf];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
   ·
     dsimp [zZf];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
 have hbd1:(Q.card:E)<=200*(N:E)*(H:E)/((P:E)^4*Ma):=by
  have h:=hsym_bound (2*(N:E)) (by positivity) (by
   intro q hq;have hfl:=(zMj.mp hq).2
   exact ⟨by exact_mod_cast hfl.1,by exact_mod_cast hfl.2.1,by exact_mod_cast hfl.2.2.1⟩)
  have hrew:100*(2*(N:E))*(H:E)/((P:E)^4*Ma) = 200*(N:E)*(H:E)/((P:E)^4*Ma):=by ring
  linarith
 refine ⟨a1,a2,a3,hprim,hplane,hbd1,?_⟩;dsimp only;intro hAne;set A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2;have hAR_pos:0 < |(A:E)|:=abs_pos.mpr (by exact_mod_cast hAne)
 have hMa_pos:0 < Ma:=by
  dsimp [Ma]
  have ha_ne:a1≠0\/a2≠0\/a3≠0:=by
   by_contra hall;push Not at hall
   have h0:A=0:=by dsimp [A];rw [hall.1,hall.2.1,hall.2.2];ring
   exact hAne h0
  rcases ha_ne with h | h | h
  · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (zMm _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (zMm _ _) (zMn _ _))
  · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (zMn _ _) (zMn _ _))
 have ha1_le:|(a1:E)| ≤ Ma:=zMm _ _;have ha2_le:|(a2:E)| ≤ Ma:=le_trans (zMm _ _) (zMn _ _);have ha3_le:|(a3:E)| ≤ Ma:=le_trans (zMn _ _) (zMn _ _)
 have hp1_sq:(t.1:E)^2<=4*(P:E)^2:=by
  have:(t.1:E)<=2*(P:E):=by exact_mod_cast hp1_ico.2.le
  nlinarith
 have hp2_sq:(t.2.1:E)^2<=4*(P:E)^2:=by
  have:(t.2.1:E)<=2*(P:E):=by exact_mod_cast hp2_ico.2.le
  nlinarith
 have hp3_sq:(t.2.2:E)^2<=4*(P:E)^2:=by
  have:(t.2.2:E)<=2*(P:E):=by exact_mod_cast hp3_ico.2.le
  nlinarith
 have hQ_Abd:∀ q∈Q,((t.1:E)^2*(q.1:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|) ∧ ((t.2.1:E)^2*(q.2.1:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|) ∧ ((t.2.2:E)^2*(q.2.2:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|):=by
  intro q hq;have hfl:=(zMj.mp hq).2;have hplR:(a1:E)*(q.1:E)+(a2:E)*(q.2.1:E)+(a3:E)*(q.2.2:E)=0:=by exact_mod_cast hplane q hq
  have hd13:|(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.1.le
  have hd23:|(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.2.1.le
  have hd12:|(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.2.2.1.le
  have hA_cast:(A:E)=(a1:E)*(t.2.1:E)^2*(t.2.2:E)^2 + (a2:E)*(t.1:E)^2*(t.2.2:E)^2+(a3:E)*(t.1:E)^2*(t.2.1:E)^2:=by dsimp [A];push_cast;ring
  have hstep_coord:∀ (p_k q_k:E),0<=q_k->p_k^2<=4*(P:E)^2 →
     |(A:E)*q_k| ≤ 8*(P:E)^2*Ma*(H:E) →
     p_k^2*q_k<=32*(P:E)^4*Ma*(H:E) / |(A:E)|:=by
   intro pk qk hqk hpk hAq;rw [abs_mul,zMh hqk] at hAq;rw [le_div_iff₀ hAR_pos]
   calc
     pk^2*qk * |(A:E)| = pk^2*(|(A:E)| * qk):=by ring
     _ <= (4*(P:E)^2)*(8*(P:E)^2*Ma*(H:E)) :=mul_le_mul hpk hAq (by positivity) (by positivity)
     _ = 32*(P:E)^4*Ma*(H:E):=by ring
  refine ⟨hstep_coord (t.1:E) (q.1:E) (zQg _) hp1_sq ?_,hstep_coord (t.2.1:E) (q.2.1:E) (zQg _) hp2_sq ?_,hstep_coord (t.2.2:E) (q.2.2:E) (zQg _) hp3_sq ?_⟩
  ·
   have hid:(A:E)*(q.1:E) = (a2:E)*(t.2.2:E)^2*((t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)) + (a3:E)*(t.2.1:E)^2*((t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)):=by rw [hA_cast];linear_combination (t.2.1:E)^2*(t.2.2:E)^2*hplR
   rw [hid]
   calc
     _ <= |(a2:E)*(t.2.2:E)^2*((t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E))| +
        |(a3:E)*(t.2.1:E)^2*((t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E))|:=abs_add_le _ _
     _ = |(a2:E)| * (t.2.2:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| +
        |(a3:E)| * (t.2.1:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,zMh (sq_nonneg (t.2.2:E)),zMh (sq_nonneg (t.2.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
  ·
   have hid:(A:E)*(q.2.1:E) = (a1:E)*(t.2.2:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.1:E)^2*(q.1:E)) + (a3:E)*(t.1:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)):=by rw [hA_cast];linear_combination (t.1:E)^2*(t.2.2:E)^2*hplR
   rw [hid]
   calc
     _ <= |(a1:E)*(t.2.2:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.1:E)^2*(q.1:E))| +
        |(a3:E)*(t.1:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E))|:=abs_add_le _ _
     _ = |(a1:E)| * (t.2.2:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| +
        |(a3:E)| * (t.1:E)^2 * |(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,zMh (sq_nonneg (t.2.2:E)),zMh (sq_nonneg (t.1:E)),abs_sub_comm ((t.2.1:E)^2*(q.2.1:E)) ((t.1:E)^2*(q.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
  ·
   have hid:(A:E)*(q.2.2:E) = (a1:E)*(t.2.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.1:E)^2*(q.1:E)) + (a2:E)*(t.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.2.1:E)^2*(q.2.1:E)):=by rw [hA_cast];linear_combination (t.1:E)^2*(t.2.1:E)^2*hplR
   rw [hid]
   calc
     _ <= |(a1:E)*(t.2.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.1:E)^2*(q.1:E))| +
        |(a2:E)*(t.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.2.1:E)^2*(q.2.1:E))|:=abs_add_le _ _
     _ = |(a1:E)| * (t.2.1:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| +
        |(a2:E)| * (t.1:E)^2 * |(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,zMh (sq_nonneg (t.2.1:E)),zMh (sq_nonneg (t.1:E)),abs_sub_comm ((t.2.2:E)^2*(q.2.2:E)) ((t.1:E)^2*(q.1:E)),abs_sub_comm ((t.2.2:E)^2*(q.2.2:E)) ((t.2.1:E)^2*(q.2.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
 have hbd2:=hsym_bound (32*(P:E)^4*Ma*(H:E) / |(A:E)|) (by positivity) hQ_Abd;have hsimp:100*(32*(P:E)^4*Ma*(H:E) / |(A:E)|)*(H:E)/((P:E)^4*Ma) = 3200*(H:E)^2 / |(A:E)|:=by field_simp [hP_pos.ne',hMa_pos.ne',hAR_pos.ne'];ring
 rw [hsimp] at hbd2;exact hbd2
set_option maxHeartbeats 800000 in
lemma zZcc {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P) (hHP:H<=4*P) :
  (∑ t∈(zZh P).filter (fun t=>zZbg (zZa N H P D D' t)),((zZa N H P D D' t).card:E)) ≤ 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
      (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)):=by
 classical
 let R2:=(zZh P).filter (fun t=>zZbg (zZa N H P D D' t));have hP_pos:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have hN_pos:(0:E) < (N:E):=by exact_mod_cast hN
 have hH_pos:(0:E) < (H:E):=by exact_mod_cast hH
 have hex:∀ t∈R2,∃ a:ℤ × ℤ × ℤ,Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 ∧ (∀ q∈zZa N H P D D' t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) ∧ ((zZa N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) ∧ (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((zZa N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;rcases zMj.mp ht with ⟨ht_pr,hrk2⟩;obtain ⟨a1,a2,a3,h1,h2,h3,h4⟩:=zZaX hN hH (by omega) ht_pr hrk2;exact ⟨(a1,a2,a3),h1,h2,h3,h4⟩
 let normOf:(ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t=>if h:t∈R2 then Classical.choose (hex t h) else (0,0,0)
 have hnorm_spec:∀ t∈R2,
   let a:=normOf t
   Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 ∧
   (∀ q∈zZa N H P D D' t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) ∧
   ((zZa N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) ∧
   (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((zZa N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;simp only [normOf,ht,↓reduceDIte];exact Classical.choose_spec (hex t ht)
 let A_of:(ℕ × ℕ × ℕ)->ℤ:=fun t =>
  let a:=normOf t
  a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 +
  a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 +
  a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
 let M_of:(ℕ × ℕ × ℕ)->ℤ:=fun t =>
  let a:=normOf t
  max |a.1| (max |a.2.1| |a.2.2|)
 let R2_big:=R2.filter (fun t=>(P:ℤ)^2<=M_of t);let R2_small:=R2.filter (fun t=>¬ ((P:ℤ)^2<=M_of t));let R2_zero:=R2_small.filter (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2=0)
 let R2_main:=R2_small.filter (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2≠0)
 have hsplit:∑ t∈R2,((zZa N H P D D' t).card:E) = (∑ t∈R2_big,((zZa N H P D D' t).card:E)) + (∑ t∈R2_zero,((zZa N H P D D' t).card:E)) + (∑ t∈R2_main,((zZa N H P D D' t).card:E)):=by
  rw [← zQA R2 (fun t=>(P:ℤ)^2<=M_of t)];rw [← zQA R2_small (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2=0)];ring
 have hA_ne_of_small:∀ t∈R2_small,A_of t≠0:=by
  intro t ht hA0;rcases zMj.mp ht with ⟨htR2,hMlt⟩
  push Not at hMlt
  have ht_pr:=(zMj.mp htR2).1;have ht_fl:=zMj.mp ht_pr;have ht_prod:=zMk.mp ht_fl.1;have ht_prod2:=zMk.mp ht_prod.2;have hsp:=hnorm_spec t htR2;set a:=normOf t
  have ha_ne:a.1≠0\/a.2.1≠0\/a.2.2≠0:=by
   by_contra hall;push Not at hall
   have:=hsp.1;rw [hall.1,hall.2.1,hall.2.2] at this;simp at this
  have hdvd_i:∀ (pi pj pk:ℕ) (ai aj ak:ℤ),Nat.Prime pi->Nat.Prime pj->Nat.Prime pk->pi≠pj->pi≠pk → ai*(pj:ℤ)^2*(pk:ℤ)^2+aj*(pi:ℤ)^2*(pk:ℤ)^2+ak*(pi:ℤ)^2*(pj:ℤ)^2=0 → (pi:ℤ)^2∣ai:=by
   intro pi pj pk ai aj ak hpi hpj hpk hij hik hsum0;have h1:(pi:ℤ)^2∣ai*((pj:ℤ)^2*(pk:ℤ)^2) :=⟨-(aj*(pk:ℤ)^2+ak*(pj:ℤ)^2),by linarith⟩
   have hcopj:IsCoprime ((pi:ℤ)^2) ((pj:ℤ)^2) :=((zQaK.mpr ((zQbm hpi hpj).mpr hij)).pow_left).pow_right
   have hcopk:IsCoprime ((pi:ℤ)^2) ((pk:ℤ)^2) :=((zQaK.mpr ((zQbm hpi hpk).mpr hik)).pow_left).pow_right;exact (hcopj.mul_right hcopk).dvd_of_dvd_mul_right h1
  rcases ha_ne with h1 | h2 | h3
  ·
   have hd:=hdvd_i t.1 t.2.1 t.2.2 a.1 a.2.1 a.2.2 ht_fl.2.1 ht_fl.2.2.1 ht_fl.2.2.2.1
     ht_fl.2.2.2.2.1 ht_fl.2.2.2.2.2.1 hA0
   have hle:(t.1:ℤ)^2 ≤ |a.1|:=zQay (abs_pos.mpr h1) (zZaC hd);have hp1:P<=t.1:=(zQe.mp ht_prod.1).1;have hPsq:(P:ℤ)^2<=(t.1:ℤ)^2:=by nlinarith
   have hM:|a.1| ≤ M_of t:=zMm _ _;omega
  ·
   have hd:=hdvd_i t.2.1 t.1 t.2.2 a.2.1 a.1 a.2.2 ht_fl.2.2.1 ht_fl.2.1 ht_fl.2.2.2.1
     ht_fl.2.2.2.2.1.symm ht_fl.2.2.2.2.2.2 (by dsimp [A_of] at hA0;linarith)
   have hle:(t.2.1:ℤ)^2 ≤ |a.2.1|:=zQay (abs_pos.mpr h2) (zZaC hd);have hp2:P<=t.2.1:=(zQe.mp ht_prod2.1).1;have hPsq:(P:ℤ)^2<=(t.2.1:ℤ)^2:=by nlinarith
   have hM:|a.2.1| ≤ M_of t:=le_trans (zMm _ _) (zMn _ _);omega
  ·
   have hd:=hdvd_i t.2.2 t.1 t.2.1 a.2.2 a.1 a.2.1 ht_fl.2.2.2.1 ht_fl.2.1 ht_fl.2.2.1
     ht_fl.2.2.2.2.2.1.symm ht_fl.2.2.2.2.2.2.symm (by dsimp [A_of] at hA0;linarith)
   have hle:(t.2.2:ℤ)^2 ≤ |a.2.2|:=zQay (abs_pos.mpr h3) (zZaC hd);have hp3:P<=t.2.2:=(zQe.mp ht_prod2.2).1;have hPsq:(P:ℤ)^2<=(t.2.2:ℤ)^2:=by nlinarith
   have hM:|a.2.2| ≤ M_of t:=le_trans (zMn _ _) (zMn _ _);omega
 have hbig:∑ t∈R2_big,((zZa N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/(P:E)^3:=by
  have hterm:∀ t∈R2_big,((zZa N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/(P:E)^6:=by
   intro t ht;rcases zMj.mp ht with ⟨htR2,hMge⟩;have hsp:=hnorm_spec t htR2
   have hMR:(P:E)^2<=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by
     have h1:(P:E)^2<=(M_of t:E):=by exact_mod_cast hMge
     have h2:(M_of t:E)=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by dsimp [M_of];push_cast;rfl
     linarith
   have hden:(P:E)^6<=(P:E)^4*max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by
     calc
      (P:E)^6=(P:E)^4*(P:E)^2:=by ring
      _ <= _:=zMa hMR (by positivity)
   exact hsp.2.2.1.trans (zMc (by positivity) (pow_pos hP_pos 6) hden)
  calc
   _ <= ∑ _t∈R2_big,(200*(N:E)*(H:E)/(P:E)^6):=zMl hterm
   _ = (R2_big.card:E)*(200*(N:E)*(H:E)/(P:E)^6):=by simp
   _ <= (P:E)^3*(200*(N:E)*(H:E)/(P:E)^6):=by
     have h1:(R2_big.card:E)<=((zZh P).card:E):=by exact_mod_cast (zQm _ _).trans (zQm _ _)
     exact zMb (h1.trans (zZI P)) (by positivity)
   _ = 200*(N:E)*(H:E)/(P:E)^3:=by field_simp [hP_pos.ne']
 have hzero:∑ t∈R2_zero,((zZa N H P D D' t).card:E)<=200000*(H:E)^3:=by
  by_cases hne:R2_zero.Nonempty
  ·
   have hterm:∀ t∈R2_zero,((zZa N H P D D' t).card:E)<=3200*(H:E)^2/(P:E)^2:=by
     intro t ht;rcases zMj.mp ht with ⟨ht_sm,hprod0⟩;have htR2:t∈R2:=(zMj.mp ht_sm).1;have hAne:A_of t≠0:=hA_ne_of_small t ht_sm;have hsp:=hnorm_spec t htR2;have ht_prod:=zMk.mp (zMj.mp (zMj.mp htR2).1).1
     have ht_prod2:=zMk.mp ht_prod.2
     have hA_ge:(P:E)^2 ≤ |(A_of t:E)|:=by
      rcases mul_eq_zero.mp hprod0 with h12 | h3
      ·
       rcases mul_eq_zero.mp h12 with h1 | h2
       ·
        have hd:(t.1:ℤ)^2∣A_of t :=⟨(normOf t).2.1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.2.1:ℤ)^2,by dsimp [A_of];rw [h1];ring⟩;have hle:(t.1:ℤ)^2 ≤ |A_of t|:=zQay (abs_pos.mpr hAne) (zZaC hd);have hp:P<=t.1:=(zQe.mp ht_prod.1).1
        have:(P:ℤ)^2 ≤ |A_of t|:=by nlinarith
        exact_mod_cast this
       ·
        have hd:(t.2.1:ℤ)^2∣A_of t :=⟨(normOf t).1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.1:ℤ)^2,by dsimp [A_of];rw [h2];ring⟩;have hle:(t.2.1:ℤ)^2 ≤ |A_of t|:=zQay (abs_pos.mpr hAne) (zZaC hd);have hp:P<=t.2.1:=(zQe.mp ht_prod2.1).1
        have:(P:ℤ)^2 ≤ |A_of t|:=by nlinarith
        exact_mod_cast this
      ·
       have hd:(t.2.2:ℤ)^2∣A_of t :=⟨(normOf t).1*(t.2.1:ℤ)^2+(normOf t).2.1*(t.1:ℤ)^2,by dsimp [A_of];rw [h3];ring⟩;have hle:(t.2.2:ℤ)^2 ≤ |A_of t|:=zQay (abs_pos.mpr hAne) (zZaC hd);have hp:P<=t.2.2:=(zQe.mp ht_prod2.2).1
       have:(P:ℤ)^2 ≤ |A_of t|:=by nlinarith
       exact_mod_cast this
     exact (hsp.2.2.2 hAne).trans (zMc (by positivity) (sq_pos_of_pos hP_pos) hA_ge)
   have hP_le:(P:E)<=60*(H:E):=by
     rcases hne with ⟨t0,ht0⟩;have h1:=hterm t0 ht0;have hrk2:=(zMj.mp (zMj.mp (zMj.mp ht0).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have hge1:(1:E)<=((zZa N H P D D' t0).card:E):=by exact_mod_cast zQar.mpr ⟨w1,hw1⟩
     have hsq:(P:E)^2<=3200*(H:E)^2:=by
      have:=(le_div_iff₀ (sq_pos_of_pos hP_pos)).mp (hge1.trans h1);linarith
     nlinarith [sq_nonneg ((P:E)-60*(H:E))]
   calc
     _ <= ∑ _t∈R2_zero,(3200*(H:E)^2/(P:E)^2):=zMl hterm
     _ = (R2_zero.card:E)*(3200*(H:E)^2/(P:E)^2):=by simp
     _ <= (P:E)^3*(3200*(H:E)^2/(P:E)^2):=by
      have h1:(R2_zero.card:E)<=((zZh P).card:E):=by exact_mod_cast ((zQm _ _).trans (zQm _ _)).trans (zQm _ _)
      exact zMb (h1.trans (zZI P)) (by positivity)
     _ = 3200*(H:E)^2*(P:E):=by field_simp [hP_pos.ne']
     _ <= 3200*(H:E)^2*(60*(H:E)):=zMa hP_le (by positivity)
     _ <= 200000*(H:E)^3:=by nlinarith [pow_pos hH_pos 3]
  · rw [zQq.mp hne,zQaG];positivity
 let Kmax:ℕ:=3200*H^2+1;let B_log:ℕ:=Nat.log 2 Kmax+2
 let layer:ℕ->Finset (ℕ × ℕ × ℕ):=fun k =>
  R2_main.filter (fun t=>2^k<=(zZa N H P D D' t).card ∧ (zZa N H P D D' t).card < 2^(k+1))
 have hmain_layers:∑ t∈R2_main,((zZa N H P D D' t).card:E) ≤ ∑ k∈zQa B_log,(2*(2:E)^k*((layer k).card:E)):=by
  have hcov:R2_main=(zQa B_log).biUnion layer:=by
   ext t;simp only [zQk,zQh,layer,zMj];constructor
   ·
     intro ht;have hrk2:=(zMj.mp (zMj.mp (zMj.mp ht).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have hpos:1<=(zZa N H P D D' t).card:=zQar.mpr ⟨w1,hw1⟩;have hA_ne:A_of t≠0:=hA_ne_of_small t (zMj.mp ht).1
     have hA_ge1:(1:E) ≤ |(A_of t:E)|:=by exact_mod_cast zQap hA_ne
     have hsp:=hnorm_spec t (zMj.mp (zMj.mp ht).1).1;have hcard_le:((zZa N H P D D' t).card:E)<=3200*(H:E)^2 :=(hsp.2.2.2 hA_ne).trans (div_le_self (by positivity) hA_ge1)
     have hcard_nat:(zZa N H P D D' t).card<=Kmax:=by
      have:(zZa N H P D D' t).card<=3200*H^2:=by exact_mod_cast hcard_le
      dsimp [Kmax];omega
     let k:=Nat.log 2 (zZa N H P D D' t).card;refine ⟨k,?_,ht,zQK 2 (by omega),zQC (by norm_num) _⟩
     have:=zQan (b:=2) hcard_nat
     dsimp [B_log];omega
   · rintro ⟨_,_,ht,_,_⟩;exact ht
  have hdisj:zQba (↑(zQa B_log):Set ℕ) layer:=by
   intro k1 _ k2 _ hne;dsimp only [zQQ];rw [zQt];intro t ht1 ht2;have h1:=(zMj.mp ht1).2;have h2:=(zMj.mp ht2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
   ·
     have:2^(k1+1)<=2^k2:=zQU (by norm_num) (by omega)
     omega
   ·
     have:2^(k2+1)<=2^k1:=zQU (by norm_num) (by omega)
     omega
  rw [hcov,zQbn hdisj];apply zMl;intro k _
  calc
   ∑ t∈layer k,((zZa N H P D D' t).card:E)
      ≤ ∑ _t∈layer k,(2*(2:E)^k):=by
     apply zMl;intro t ht;have hlt:(zZa N H P D D' t).card<=2^(k+1):=(zMj.mp ht).2.2.le
     have:((zZa N H P D D' t).card:E)<=(2:E)^(k+1):=by exact_mod_cast hlt
     rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((layer k).card:E):=by simp;ring
 have hlayer_triv:∀ k,((layer k).card:E)<=(P:E)^3:=fun k =>
  (by exact_mod_cast (((zQm _ _).trans (zQm _ _)).trans
   (zQm _ _)).trans (zQm _ _):((layer k).card:E)<=((zZh P).card:E)).trans
   (zZI P)
 have hlayer_MA:∀ k,∀ t∈layer k,(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*(2:E)^k) ∧
   |(A_of t:E)| ≤ 3200*(H:E)^2/(2:E)^k:=by
  intro k t ht;rcases zMj.mp ht with ⟨ht_m,hge,_⟩;have ht_sm:t∈R2_small:=(zMj.mp ht_m).1;have htR2:t∈R2:=(zMj.mp ht_sm).1;have hsp:=hnorm_spec t htR2;have hK_le:(2:E)^k<=((zZa N H P D D' t).card:E):=by exact_mod_cast hge
  have hAne:A_of t≠0:=hA_ne_of_small t ht_sm;have hAR_pos:0 < |(A_of t:E)|:=abs_pos.mpr (by exact_mod_cast hAne);have hMR_eq:(M_of t:E)=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by dsimp [M_of];push_cast;rfl
  have hMR_pos:0 < (M_of t:E):=by
   have h1:(normOf t).1≠0:=by
     have:=(zMj.mp ht_m).2
     intro h0;exact this (by rw [h0];simp)
   rw [hMR_eq];exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h1)) (zMm _ _)
  refine ⟨?_,?_⟩
  ·
   have h1:=hK_le.trans hsp.2.2.1;rw [← hMR_eq,le_div_iff₀ (by positivity)] at h1;rw [le_div_iff₀ (by positivity)];linarith
  ·
   have h1:=hK_le.trans (hsp.2.2.2 hAne);rw [le_div_iff₀ hAR_pos] at h1;rw [le_div_iff₀ (by positivity)];linarith
 have hlayer_2A:∀ k,((layer k).card:E) ≤ 4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2):=by
  intro k;let K:E:=(2:E)^k;let Mmax:ℕ:=⌊200*(N:E)*(H:E)/((P:E)^4*K)⌋₊;let key:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℤ × ℤ:=fun t=>(t.1,t.2.1,(normOf t).1,(normOf t).2.1)
  let Kset:=(zQx P (2*P))×ˢ(zQx P (2*P)) ×ˢ
     ((zQd (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0)×ˢ((zQd (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0)
  by_cases hM0:Mmax=0
  ·
   have hemp:layer k=∅:=by
     rw [zQZ];intro t ht;have hM:=(hlayer_MA k t ht).1
     have hlt1:200*(N:E)*(H:E)/((P:E)^4*K) < 1:=by
      have:=zQbI.mp hM0;exact this
     have ha1_ne:(normOf t).1≠0:=by
      have:=(zMj.mp (zMj.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have hge1:(1:E)<=(M_of t:E):=by
      have:(1:ℤ) ≤ |(normOf t).1|:=zQap ha1_ne
      have:(1:ℤ)<=M_of t:=le_trans this (zMm _ _)
      exact_mod_cast this
     linarith
   rw [hemp,zQV,zQal];positivity
  ·
   have hMmax_pos:1<=Mmax:=zQN hM0;have hMmax_le:(Mmax:E)<=200*(N:E)*(H:E)/((P:E)^4*K) :=zQbw (by positivity)
   have hkey_in:∀ t∈layer k,key t∈Kset:=by
     intro t ht;have ht_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht).1).1).1).1;have ht_prod:=zMk.mp (zMj.mp ht_pr).1;have ht_prod2:=zMk.mp ht_prod.2;have hM:=(hlayer_MA k t ht).1
     have hM_nat:M_of t<=(Mmax:ℤ):=by
      have h1:(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*K):=hM;have hnn:(0:ℤ)<=M_of t:=le_trans (abs_nonneg _) (zMm _ _);have hcast_tn:((M_of t).toNat:E)=(M_of t:E):=by exact_mod_cast zQaR hnn
      have h2:(M_of t).toNat<=Mmax:=zQbQ (by rw [hcast_tn];exact h1);omega
     have ha1_bd:|(normOf t).1| ≤ (Mmax:ℤ):=le_trans (zMm _ _) hM_nat;have ha2_bd:|(normOf t).2.1| ≤ (Mmax:ℤ):=le_trans (le_trans (zMm _ _) (zMn _ _)) hM_nat
     have ha1_ne:(normOf t).1≠0:=by
      have:=(zMj.mp (zMj.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have ha2_ne:(normOf t).2.1≠0:=by
      have:=(zMj.mp (zMj.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     simp only [Kset,key,zMk,mem_erase,zQf];exact ⟨ht_prod.1,ht_prod2.1,⟨ha1_ne,abs_le.mp ha1_bd⟩,⟨ha2_ne,abs_le.mp ha2_bd⟩⟩
   have hfib_2A:∀ w∈Kset,((layer k).filter (fun t=>key t=w)).card<=2*10^6:=by
     intro w _;let F:=(layer k).filter (fun t=>key t=w);let α0:E:=-((w.2.2.1:E)/(w.1:E)^2+(w.2.2.2:E)/(w.2.1:E)^2)
     have hF_bd:∀ t∈F,|((normOf t).2.2:E)/(t.2.2:E)^2-α0| ≤ 3200*(H:E)^2/(K*(P:E)^6):=by
      intro t ht;rcases zMj.mp ht with ⟨ht_lk,hkw⟩;have ht_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht_lk).1).1).1).1;have ht_prod:=zMk.mp (zMj.mp ht_pr).1;have ht_prod2:=zMk.mp ht_prod.2
      have hp1:(P:E)<=(t.1:E):=by exact_mod_cast (zQe.mp ht_prod.1).1
      have hp2:(P:E)<=(t.2.1:E):=by exact_mod_cast (zQe.mp ht_prod2.1).1
      have hp3:(P:E)<=(t.2.2:E):=by exact_mod_cast (zQe.mp ht_prod2.2).1
      have hp1_pos:(0:E) < (t.1:E):=lt_of_lt_of_le hP_pos hp1;have hp2_pos:(0:E) < (t.2.1:E):=lt_of_lt_of_le hP_pos hp2;have hp3_pos:(0:E) < (t.2.2:E):=lt_of_lt_of_le hP_pos hp3
      have heq:((normOf t).2.2:E)/(t.2.2:E)^2-α0 = (A_of t:E)/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=by
       have hw1:w.1=t.1:=congrArg Prod.fst hkw.symm;have hw2:w.2.1=t.2.1:=congrArg (fun x=>x.2.1) hkw.symm;have hw3:w.2.2.1=(normOf t).1:=congrArg (fun x=>x.2.2.1) hkw.symm;have hw4:w.2.2.2=(normOf t).2.1:=congrArg (fun x=>x.2.2.2) hkw.symm
       dsimp [α0,A_of];rw [hw1,hw2,hw3,hw4];push_cast;field_simp [hp1_pos.ne',hp2_pos.ne',hp3_pos.ne'];ring
      have hden_pos:0 < (t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2 :=mul_pos (mul_pos (sq_pos_of_pos hp1_pos) (sq_pos_of_pos hp2_pos)) (sq_pos_of_pos hp3_pos);rw [heq,abs_div,abs_of_pos hden_pos];have hA:=(hlayer_MA k t ht_lk).2
      have hden:(P:E)^6<=(t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=by
       have h12:(P:E)^4<=(t.1:E)^2*(t.2.1:E)^2:=by
        calc
          (P:E)^4=(P:E)^2*(P:E)^2:=by ring
          _ <= (t.1:E)^2*(t.2.1:E)^2 :=mul_le_mul (pow_le_pow_left₀ hP_pos.le hp1 2) (pow_le_pow_left₀ hP_pos.le hp2 2) (by positivity) (by positivity)
       calc
        (P:E)^6=(P:E)^4*(P:E)^2:=by ring
        _ <= _:=mul_le_mul h12 (pow_le_pow_left₀ hP_pos.le hp3 2) (by positivity) (by positivity)
      calc
       |(A_of t:E)| / ((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2)
          ≤ (3200*(H:E)^2/K)/(P:E)^6 :=
        div_le_div₀ (by positivity) hA (pow_pos hP_pos 6) hden
       _ = 3200*(H:E)^2/(K*(P:E)^6):=by ring
     have hF_sep:∀ t1∈F,∀ t2∈F,t1≠t2 → 1/(16*(P:E)^4) ≤ |((normOf t1).2.2:E)/(t1.2.2:E)^2 -
        ((normOf t2).2.2:E)/(t2.2.2:E)^2|:=by
      intro t1 ht1 t2 ht2 hne;rcases zMj.mp ht1 with ⟨ht1_lk,hkw1⟩;rcases zMj.mp ht2 with ⟨ht2_lk,hkw2⟩;have ht1_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht1_lk).1).1).1).1
      have ht2_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht2_lk).1).1).1).1;have hfl1:=zMj.mp ht1_pr;have hfl2:=zMj.mp ht2_pr;have hp3_1_ico:=zQe.mp (zMk.mp (zMk.mp hfl1.1).2).2
      have hp3_2_ico:=zQe.mp (zMk.mp (zMk.mp hfl2.1).2).2
      have hp3_ne:t1.2.2≠t2.2.2:=by
       intro heq;apply hne;have hkw:key t1=key t2:=hkw1.trans hkw2.symm;rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [key,Prod.mk.injEq] at hkw heq ⊢;exact ⟨hkw.1,hkw.2.1,heq⟩
      have ha3_1_ne:(normOf t1).2.2≠0:=by
       have:=(zMj.mp (zMj.mp ht1_lk).1).2
       intro h0;exact this (by rw [h0];simp)
      have ha3_1_lt:|(normOf t1).2.2| < (P:ℤ)^2:=by
       have hlt:M_of t1 < (P:ℤ)^2:=lt_of_not_ge (zMj.mp (zMj.mp (zMj.mp ht1_lk).1).1).2
       have:|(normOf t1).2.2| ≤ M_of t1:=le_trans (zMn _ _) (zMn _ _)
       omega
      have hnum_ne:(normOf t1).2.2*(t2.2.2:ℤ)^2-(normOf t2).2.2*(t1.2.2:ℤ)^2≠0:=by
       intro h0;have hd:(t1.2.2:ℤ)^2∣(normOf t1).2.2*(t2.2.2:ℤ)^2:=⟨(normOf t2).2.2,by linarith⟩
       have hcop:IsCoprime ((t1.2.2:ℤ)^2) ((t2.2.2:ℤ)^2) :=((zQaK.mpr ((zQbm hfl1.2.2.2.1 hfl2.2.2.2.1).mpr hp3_ne)).pow_left).pow_right;have hd1:(t1.2.2:ℤ)^2∣(normOf t1).2.2:=hcop.dvd_of_dvd_mul_right hd
       have hle:(t1.2.2:ℤ)^2 ≤ |(normOf t1).2.2|:=zQay (abs_pos.mpr ha3_1_ne) (zZaC hd1);have hPsq:(P:ℤ)^2<=(t1.2.2:ℤ)^2:=by have:=hp3_1_ico.1;nlinarith
       omega
      have hnum_ge1:(1:E) ≤ |((normOf t1).2.2:E)*(t2.2.2:E)^2-((normOf t2).2.2:E)*(t1.2.2:E)^2|:=by
       have:(1:ℤ) ≤ |(normOf t1).2.2*(t2.2.2:ℤ)^2-(normOf t2).2.2*(t1.2.2:ℤ)^2| :=zQap hnum_ne
       exact_mod_cast this
      have hp3_1_pos:(0:E) < (t1.2.2:E):=by exact_mod_cast (show 0 < t1.2.2 by have:=hp3_1_ico.1;omega)
      have hp3_2_pos:(0:E) < (t2.2.2:E):=by exact_mod_cast (show 0 < t2.2.2 by have:=hp3_2_ico.1;omega)
      have hdiff_eq:((normOf t1).2.2:E)/(t1.2.2:E)^2-((normOf t2).2.2:E)/(t2.2.2:E)^2 = (((normOf t1).2.2:E)*(t2.2.2:E)^2-((normOf t2).2.2:E)*(t1.2.2:E)^2) / ((t1.2.2:E)^2*(t2.2.2:E)^2):=by field_simp [hp3_1_pos.ne',hp3_2_pos.ne']
      have hden2_pos:0 < (t1.2.2:E)^2*(t2.2.2:E)^2 :=mul_pos (sq_pos_of_pos hp3_1_pos) (sq_pos_of_pos hp3_2_pos);rw [hdiff_eq,abs_div,abs_of_pos hden2_pos]
      have hden:(t1.2.2:E)^2*(t2.2.2:E)^2<=16*(P:E)^4:=by
       have h1:(t1.2.2:E)^2<=4*(P:E)^2:=by
        have:(t1.2.2:E)<=2*(P:E):=by exact_mod_cast hp3_1_ico.2.le
        nlinarith
       have h2:(t2.2.2:E)^2<=4*(P:E)^2:=by
        have:(t2.2.2:E)<=2*(P:E):=by exact_mod_cast hp3_2_ico.2.le
        nlinarith
       calc
        _ <= (4*(P:E)^2)*(4*(P:E)^2):=mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16*(P:E)^4:=by ring
      exact div_le_div₀ (by norm_num) hnum_ge1 hden2_pos hden
     have hsep_res:=zZak F (fun t=>((normOf t).2.2:E)/(t.2.2:E)^2)
      (by positivity) (by positivity) hF_bd hF_sep
     have hbound:1+2*(3200*(H:E)^2/(K*(P:E)^6))/(1/(16*(P:E)^4))<=2*10^6:=by
      have hK_ge1:(1:E)<=K:=one_le_pow₀ (by norm_num:(1:E)<=2);have hHP_R:(H:E)<=4*(P:E):=by exact_mod_cast hHP
      have hHP2:(H:E)^2/(P:E)^2<=16:=by rw [div_le_iff₀ (sq_pos_of_pos hP_pos)];nlinarith
      have hrew:2*(3200*(H:E)^2/(K*(P:E)^6))/(1/(16*(P:E)^4)) = 102400*((H:E)^2/(P:E)^2)/K:=by field_simp [hP_pos.ne',(by positivity:K≠0)];ring
      rw [hrew]
      have hdiv:102400*((H:E)^2/(P:E)^2)/K<=102400*16:=by
       calc
        _ <= 102400*((H:E)^2/(P:E)^2):=div_le_self (by positivity) hK_ge1
        _ <= 102400*16:=by linarith
      linarith
     have hF_le:(F.card:E)<=2*10^6:=hsep_res.trans hbound;exact_mod_cast hF_le
   have hpart:(layer k).card=∑ w∈Kset,((layer k).filter (fun t=>key t=w)).card:=by
     rw [← card_biUnion]
     ·
      congr 1;ext t;simp only [zQk,zMj];constructor
      · intro ht;exact ⟨key t,hkey_in t ht,ht,rfl⟩
      · rintro ⟨_,_,ht,_⟩;exact ht
     ·
      intro w1 _ w2 _ hne;dsimp only [zQQ];rw [zQt];intro t h1 h2;exact hne ((zMj.mp h1).2.symm.trans (zMj.mp h2).2)
   have hKset_card:(Kset.card:E)<=4*(P:E)^2*(Mmax:E)^2:=by
     have herase:((zQd (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0).card=2*Mmax:=by
      rw [card_erase_of_mem (zQf.mpr ⟨by omega,by omega⟩),zQbD];omega
     have h1:Kset.card=P*(P*((2*Mmax)*(2*Mmax))):=by
      simp only [Kset,zQS,zQbC,herase];have h2P:2*P-P=P:=by omega
      rw [h2P]
     have h2:Kset.card=4*P^2*Mmax^2:=by rw [h1];ring
     exact_mod_cast h2.le
   have htot:((layer k).card:E)<=(Kset.card:E)*(2*10^6:E):=by
     rw [hpart,zQai]
     calc
      _ <= ∑ _w∈Kset,(2*10^6:E):=zMl (fun w hw=>by exact_mod_cast hfib_2A w hw)
      _ = _:=by simp
   calc
     ((layer k).card:E)<=4*(P:E)^2*(Mmax:E)^2*(2*10^6):=by
      have:=zMb hKset_card (by norm_num:(0:E)<=2*10^6)
      linarith
     _ <= 4*(P:E)^2*(200*(N:E)*(H:E)/((P:E)^4*K))^2*(2*10^6):=by
      have:=pow_le_pow_left₀ (zQg Mmax) hMmax_le 2
      gcongr
     _ = (32*10^10:E)*((N:E)^2*(H:E)^2/((P:E)^6*K^2)):=by field_simp [hP_pos.ne',(by positivity:K≠0)];ring
     _ <= (4*10^11:E)*((N:E)^2*(H:E)^2/((P:E)^6*K^2)) :=zMb (by norm_num) (by positivity)
     _ = 4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*K^2):=by ring
 have hlayer_2B:∀ k,((layer k).card:E) ≤ 2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2):=by
  intro k;let K:E:=(2:E)^k;let Mmax:ℕ:=⌊200*(N:E)*(H:E)/((P:E)^4*K)⌋₊;let Amax:ℕ:=⌊3200*(H:E)^2/K⌋₊
  by_cases hMA0:Mmax=0\/Amax=0
  ·
   have hemp:layer k=∅:=by
     rw [zQZ];intro t ht;have hMA:=hlayer_MA k t ht;rcases hMA0 with hM0 | hA0
     ·
      have hlt1:200*(N:E)*(H:E)/((P:E)^4*K) < 1:=zQbI.mp hM0
      have ha1_ne:(normOf t).1≠0:=by
       have:=(zMj.mp (zMj.mp ht).1).2
       intro h0;exact this (by rw [h0];simp)
      have hge1:(1:E)<=(M_of t:E):=by
       have:(1:ℤ)<=M_of t:=le_trans (zQap ha1_ne) (zMm _ _)
       exact_mod_cast this
      linarith
     ·
      have hlt1:3200*(H:E)^2/K < 1:=zQbI.mp hA0;have hAne:A_of t≠0:=hA_ne_of_small t (zMj.mp (zMj.mp ht).1).1;have hge1:(1:E) ≤ |(A_of t:E)|:=by exact_mod_cast zQap hAne
      linarith
   rw [hemp,zQV,zQal];positivity
  ·
   push Not at hMA0
   have hMmax_pos:1<=Mmax:=zQN hMA0.1;have hAmax_pos:1<=Amax:=zQN hMA0.2;have hMmax_le:(Mmax:E)<=200*(N:E)*(H:E)/((P:E)^4*K):=zQbw (by positivity);have hAmax_le:(Amax:E)<=3200*(H:E)^2/K:=zQbw (by positivity)
   let key:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℤ × ℤ:=fun t=>(t.1,t.2.1,(normOf t).1,A_of t)
   let Kset:=(zQx P (2*P))×ˢ(zQx P (2*P)) ×ˢ
      ((zQd (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0) ×ˢ
      ((zQd (-(Amax:ℤ)) (Amax:ℤ)).erase 0)
   have hkey_in:∀ t∈layer k,key t∈Kset:=by
     intro t ht;have ht_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht).1).1).1).1;have ht_prod:=zMk.mp (zMj.mp ht_pr).1;have ht_prod2:=zMk.mp ht_prod.2;have hMA:=hlayer_MA k t ht
     have hM_nat:M_of t<=(Mmax:ℤ):=by
      have hnn:(0:ℤ)<=M_of t:=le_trans (abs_nonneg _) (zMm _ _);have hcast_tn:((M_of t).toNat:E)=(M_of t:E):=by exact_mod_cast zQaR hnn
      have h2:(M_of t).toNat<=Mmax:=zQbQ (by rw [hcast_tn];exact hMA.1);omega
     have hA_nat:|A_of t| ≤ (Amax:ℤ):=by
      have hnn:(0:ℤ) ≤ |A_of t|:=abs_nonneg _
      have hcast_tn:((|A_of t|).toNat:E) = |(A_of t:E)|:=by
       have h1:((|A_of t|).toNat:E)=((|A_of t|:ℤ):E):=by exact_mod_cast zQaR hnn
       rw [h1];exact Int.cast_abs
      have h2:(|A_of t|).toNat<=Amax:=zQbQ (by rw [hcast_tn];exact hMA.2);omega
     have ha1_ne:(normOf t).1≠0:=by
      have:=(zMj.mp (zMj.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have hA_ne:A_of t≠0:=hA_ne_of_small t (zMj.mp (zMj.mp ht).1).1;simp only [Kset,key,zMk,mem_erase,zQf];exact ⟨ht_prod.1,ht_prod2.1,⟨ha1_ne,abs_le.mp (le_trans (zMm _ _) hM_nat)⟩,⟨hA_ne,abs_le.mp hA_nat⟩⟩
   have hfib_2B:∀ w∈Kset,((layer k).filter (fun t=>key t=w)).card<=2:=by
     intro w hw;let F:=(layer k).filter (fun t=>key t=w)
     by_cases hne:F.Nonempty
     ·
      rcases hne with ⟨t0,ht0⟩;have ht0_lk:=(zMj.mp ht0).1;have hkw0:=(zMj.mp ht0).2;have ht0_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht0_lk).1).1).1).1;have hfl0:=zMj.mp ht0_pr
      have hw1:w.1=t0.1:=congrArg Prod.fst hkw0.symm;have hw2:w.2.1=t0.2.1:=congrArg (fun x=>x.2.1) hkw0.symm;have hw3:w.2.2.1=(normOf t0).1:=congrArg (fun x=>x.2.2.1) hkw0.symm;have hp1_ico:w.1∈zQx P (2*P):=(zMk.mp hw).1
      have hp1_pr:Nat.Prime w.1:=hw1 ▸ hfl0.2.1;have hp2_pr:Nat.Prime w.2.1:=hw2 ▸ hfl0.2.2.1;have h12:w.1≠w.2.1:=by rw [hw1,hw2];exact hfl0.2.2.2.2.1
      have ha1_ne:w.2.2.1≠0:=(mem_erase.mp (zMk.mp (zMk.mp (zMk.mp hw).2).2).1).1
      have ha1_lt:|w.2.2.1| < (P:ℤ)^2:=by
       rw [hw3];have hlt:M_of t0 < (P:ℤ)^2:=lt_of_not_ge (zMj.mp (zMj.mp (zMj.mp ht0_lk).1).1).2;exact zMo (zMm _ _) hlt
      have hinj:Set.InjOn (fun t:ℕ × ℕ × ℕ=>t.2.2) F:=by
       intro t1 ht1 t2 ht2 heq;have hk1:=(zMj.mp ht1).2;have hk2:=(zMj.mp ht2).2;have hk:key t1=key t2:=hk1.trans hk2.symm;rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [key,Prod.mk.injEq] at hk heq ⊢;exact ⟨hk.1,hk.2.1,heq⟩
      have hsub:F.image (fun t=>t.2.2) ⊆
        (zQx P (2*P)).filter (fun p3 =>
          Nat.Prime p3/\p3≠w.1/\((w.1:ℤ)^2∣w.2.2.1*(w.2.1:ℤ)^2*(p3:ℤ)^2-w.2.2.2)):=by
       intro p3 hp3;rcases zQc.mp hp3 with ⟨t,htF,rfl⟩;rcases zMj.mp htF with ⟨ht_lk,hkw⟩;have ht_pr:=(zMj.mp (zMj.mp (zMj.mp (zMj.mp ht_lk).1).1).1).1;have hfl:=zMj.mp ht_pr
       have h1:t.1=w.1:=congrArg Prod.fst hkw;have h2:t.2.1=w.2.1:=congrArg (fun x=>x.2.1) hkw;have h3:(normOf t).1=w.2.2.1:=congrArg (fun x=>x.2.2.1) hkw;have h4:A_of t=w.2.2.2:=congrArg (fun x=>x.2.2.2) hkw
       refine zMj.mpr ⟨(zMk.mp (zMk.mp hfl.1).2).2,hfl.2.2.2.1,by rw [← h1];exact hfl.2.2.2.2.2.1.symm,?_⟩;refine ⟨-((normOf t).2.1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.2.1:ℤ)^2),?_⟩;rw [← h1,← h2,← h3,← h4];dsimp [A_of];ring
      calc
       F.card=(F.image (fun t=>t.2.2)).card:=(zQy.mpr hinj).symm
       _ <= _:=zQi hsub
       _ <= 2:=zZao (by omega) hp1_ico hp1_pr hp2_pr h12 ha1_ne ha1_lt
     · change F.card<=2;rw [zQq.mp hne,zQV];omega
   have hpart:(layer k).card=∑ w∈Kset,((layer k).filter (fun t=>key t=w)).card:=by
     rw [← card_biUnion]
     ·
      congr 1;ext t;simp only [zQk,zMj];constructor
      · intro ht;exact ⟨key t,hkey_in t ht,ht,rfl⟩
      · rintro ⟨_,_,ht,_⟩;exact ht
     ·
      intro w1 _ w2 _ hne;dsimp only [zQQ];rw [zQt];intro t h1 h2;exact hne ((zMj.mp h1).2.symm.trans (zMj.mp h2).2)
   have hKset_card:(Kset.card:E)<=4*(P:E)^2*(Mmax:E)*(Amax:E):=by
     have herase:∀ m:ℕ,((zQd (-(m:ℤ)) (m:ℤ)).erase 0).card=2*m:=by
      intro m;rw [card_erase_of_mem (zQf.mpr ⟨by omega,by omega⟩),zQbD];omega
     have h1:Kset.card=P*(P*((2*Mmax)*(2*Amax))):=by
      simp only [Kset,zQS,zQbC,herase];have h2P:2*P-P=P:=by omega
      rw [h2P]
     have h2:Kset.card=4*P^2*Mmax*Amax:=by rw [h1];ring
     exact_mod_cast h2.le
   have htot:((layer k).card:E)<=(Kset.card:E)*2:=by
     rw [hpart,zQai]
     calc
      _ <= ∑ _w∈Kset,(2:E):=zMl (fun w hw=>by exact_mod_cast hfib_2B w hw)
      _ = _:=by simp
   calc
     ((layer k).card:E)<=8*(P:E)^2*(Mmax:E)*(Amax:E):=by linarith
     _ <= 8*(P:E)^2*(200*(N:E)*(H:E)/((P:E)^4*K))*(3200*(H:E)^2/K):=by gcongr
     _ = (5120000:E)*((N:E)*(H:E)^3/((P:E)^2*K^2)):=by field_simp [hP_pos.ne',(by positivity:K≠0)];ring
     _ <= (2*10^7:E)*((N:E)*(H:E)^3/((P:E)^2*K^2)) :=zMb (by norm_num) (by positivity)
     _ = 2*10^7*(N:E)*(H:E)^3/((P:E)^2*K^2):=by ring
 have hmain_2A:∑ t∈R2_main,((zZa N H P D D' t).card:E) ≤ 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by
  have hsum:=zZbF B_log (U:=(P:E)^3)
   (V:=4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) (by positivity) (by positivity)
  have hterm:∀ k∈zQa B_log,2*(2:E)^k*((layer k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=zMa (hlayer_triv k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) ≤ 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by
     have h:=zMa (hlayer_2A k) (by positivity:(0:E)<=(2:E)^k);have hrew:(2:E)^k*(4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2)) = 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have hle1:∑ t∈R2_main,((zZa N H P D D' t).card:E) ≤ 8*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E):=by
   calc
     _ <= ∑ k∈zQa B_log,(2*(2:E)^k*((layer k).card:E)):=hmain_layers
     _ <= ∑ k∈zQa B_log,(2*min ((2:E)^k*(P:E)^3)
        (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k)):=zMl hterm
     _ = 2*∑ k∈zQa B_log,min ((2:E)^k*(P:E)^3)
        (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=(zQz _ _ _).symm
     _ <= 2*(4*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E)) :=zMa hsum (by norm_num)
     _ = _:=by ring
  have hsimp:((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E) ≤ 10^6*((N:E)*(H:E)/(P:E)^(3/2:E)):=by
   have hrew:(P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) = (4*10^11:E)*(((N:E)*(H:E))^2/(P:E)^3):=by field_simp [hP_pos.ne']
   rw [hrew,mul_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),← zMf ((N:E)*(H:E)) 2,← rpow_mul (by positivity),← zMf (P:E) 3,← rpow_mul hP_pos.le];have h2half:(2:E)*(1/2:E)=1:=by norm_num
   have h3half:(3:E)*(1/2:E)=3/2:=by norm_num
   push_cast;rw [h2half,rpow_one,h3half]
   have hc:(4*10^11:E)^(1/2:E)<=10^6:=by
     have hle:(4*10^11:E)<=(10^6:E)^2:=by norm_num
     have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/2);rw [← zMf (10^6:E) 2,← rpow_mul (by positivity)] at hrp;push_cast at hrp;rw [h2half,rpow_one] at hrp;exact hrp
   exact zMb hc (by positivity)
  calc
   ∑ t∈R2_main,((zZa N H P D D' t).card:E)
      ≤ 8*(10^6*((N:E)*(H:E)/(P:E)^(3/2:E))) :=
     hle1.trans (zMa hsimp (by norm_num))
   _ = (8*10^6:E)*((N:E)*(H:E)/(P:E)^(3/2:E)):=by ring
   _ <= (10^7:E)*((N:E)*(H:E)/(P:E)^(3/2:E)) :=zMb (by norm_num) (by positivity)
   _ = 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by ring
 have hmain_2B:∑ t∈R2_main,((zZa N H P D D' t).card:E) ≤ 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by
  have hsum:=zZbF B_log (U:=(P:E)^3)
   (V:=2*10^7*(N:E)*(H:E)^3/(P:E)^2) (by positivity) (by positivity)
  have hterm:∀ k∈zQa B_log,2*(2:E)^k*((layer k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=zMa (hlayer_triv k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) ≤ 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by
     have h:=zMa (hlayer_2B k) (by positivity:(0:E)<=(2:E)^k);have hrew:(2:E)^k*(2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2)) = 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have hle1:∑ t∈R2_main,((zZa N H P D D' t).card:E) ≤ 8*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E):=by
   calc
     _ <= ∑ k∈zQa B_log,(2*(2:E)^k*((layer k).card:E)):=hmain_layers
     _ <= ∑ k∈zQa B_log,(2*min ((2:E)^k*(P:E)^3)
        (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k)):=zMl hterm
     _ = 2*∑ k∈zQa B_log,min ((2:E)^k*(P:E)^3)
        (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=(zQz _ _ _).symm
     _ <= 2*(4*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E)) :=zMa hsum (by norm_num)
     _ = _:=by ring
  have hsimp:((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E) ≤ 5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E))):=by
   have hrew:(P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2) = (2*10^7:E)*((N:E)*((H:E)^3*(P:E))):=by field_simp [hP_pos.ne']
   rw [hrew,mul_rpow (by positivity) (by positivity),mul_rpow hN_pos.le (by positivity),mul_rpow (by positivity) hP_pos.le,← zMf (H:E) 3,← rpow_mul hH_pos.le];have h2half:(2:E)*(1/2:E)=1:=by norm_num
   have h3half:(3:E)*(1/2:E)=3/2:=by norm_num
   push_cast;rw [h3half]
   have hc:(2*10^7:E)^(1/2:E)<=5000:=by
     have hle:(2*10^7:E)<=(5000:E)^2:=by norm_num
     have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/2);rw [← zMf (5000:E) 2,← rpow_mul (by positivity)] at hrp;push_cast at hrp;rw [h2half,rpow_one] at hrp;exact hrp
   exact zMb hc (by positivity)
  calc
   ∑ t∈R2_main,((zZa N H P D D' t).card:E)
      ≤ 8*(5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E)))) :=
     hle1.trans (zMa hsimp (by norm_num))
   _ = 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by ring
 have hmain_min:=le_min hmain_2A hmain_2B;linarith
set_option maxHeartbeats 400000 in
lemma zZaf {N H P D D':ℕ} {t:ℕ × ℕ × ℕ}
  (hrk1:zZbZ (zZa N H P D D' t)) :
  ∃ r1 r2 r3 d0:ℕ,1<=r1/\1<=r2/\1<=r3 ∧ (zZa N H P D D' t).card<=d0/\d0<=D ∧ (d0*r1,d0*r2,d0*r3)∈zZa N H P D D' t:=by
 let Q:=zZa N H P D D' t;rcases hrk1 with ⟨⟨q0,hq0⟩,hno3,hno2⟩
 have hprop:∀ a∈Q,∀ b∈Q,a.2.1*b.2.2=a.2.2*b.2.1/\a.2.2*b.1=a.1*b.2.2/\a.1*b.2.1=a.2.1*b.1:=by
  intro a ha b hb
  have hnot:¬ ((zZf a).2.1*(zZf b).2.2-(zZf a).2.2*(zZf b).2.1≠0 ∨ (zZf a).2.2*(zZf b).1-(zZf a).1*(zZf b).2.2≠0 ∨ (zZf a).1*(zZf b).2.1-(zZf a).2.1*(zZf b).1≠0) := fun h=>hno2 ⟨hno3,a,ha,b,hb,h⟩
  push Not at hnot
  dsimp [zZf] at hnot;exact ⟨by exact_mod_cast (sub_eq_zero.mp hnot.1),by exact_mod_cast (sub_eq_zero.mp hnot.2.1),by exact_mod_cast (sub_eq_zero.mp hnot.2.2)⟩
 let g0:=Nat.gcd (Nat.gcd q0.1 q0.2.1) q0.2.2
 have hq0_pos:1<=q0.1/\1<=q0.2.1/\1<=q0.2.2:=by
  have hprod:=zMk.mp (zMj.mp hq0).1;have hprod2:=zMk.mp hprod.2;exact ⟨(zQf.mp hprod.1).1,(zQf.mp hprod2.1).1,(zQf.mp hprod2.2).1⟩
 have hg0_pos:0 < g0:=zQaO _ (by omega);let r1:=q0.1/g0;let r2:=q0.2.1/g0;let r3:=q0.2.2/g0;have hr1_mul:g0*r1=q0.1:=zQn ((zQw _ _).trans (zQw _ _))
 have hr2_mul:g0*r2=q0.2.1:=zQn ((zQw _ _).trans (zQF _ _));have hr3_mul:g0*r3=q0.2.2:=zQn (zQF _ _)
 have hr_pos:1<=r1/\1<=r2/\1<=r3:=by
  refine ⟨?_,?_,?_⟩
  · by_contra h;push Not at h;have h0:r1=0:=zQak.mp h;rw [h0,mul_zero] at hr1_mul;omega
  · by_contra h;push Not at h;have h0:r2=0:=zQak.mp h;rw [h0,mul_zero] at hr2_mul;omega
  · by_contra h;push Not at h;have h0:r3=0:=zQak.mp h;rw [h0,mul_zero] at hr3_mul;omega
 have hmul_all:∀ q∈Q,
   let d:=Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2
   q=(d*r1,d*r2,d*r3)/\1<=d/\d<=D:=by
  intro q hq
  have hq_pos:1<=q.1/\1<=q.2.1/\1<=q.2.2:=by
   have hprod:=zMk.mp (zMj.mp hq).1;have hprod2:=zMk.mp hprod.2;exact ⟨(zQf.mp hprod.1).1,(zQf.mp hprod2.1).1,(zQf.mp hprod2.2).1⟩
  set d:=Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2;have hd_pos:1<=d:=zQaO _ (by omega);have hd_le:d<=D:=(zMj.mp hq).2.2.2.2.2.2.2.2.2.2.1;have hp:=hprop q0 hq0 q hq;let s1:=q.1/d;let s2:=q.2.1/d;let s3:=q.2.2/d
  have hs1_mul:d*s1=q.1:=zQn ((zQw _ _).trans (zQw _ _));have hs2_mul:d*s2=q.2.1:=zQn ((zQw _ _).trans (zQF _ _))
  have hs3_mul:d*s3=q.2.2:=zQn (zQF _ _)
  have hprim_r:Nat.gcd (Nat.gcd r1 r2) r3=1:=by
   set k:=Nat.gcd (Nat.gcd r1 r2) r3;have hk1:g0*k∣q0.1:=hr1_mul ▸ mul_dvd_mul_left g0 ((zQw _ _).trans (zQw _ _));have hk2:g0*k∣q0.2.1:=hr2_mul ▸ mul_dvd_mul_left g0 ((zQw _ _).trans (zQF _ _))
   have hk3:g0*k∣q0.2.2:=hr3_mul ▸ mul_dvd_mul_left g0 (zQF _ _);have hkg:g0*k∣g0:=zQby (zQby hk1 hk2) hk3;have hle:g0*k<=g0:=zQM hg0_pos hkg;have hk_pos:0 < k:=zQaO _ (by omega);nlinarith
  have hprim_s:Nat.gcd (Nat.gcd s1 s2) s3=1:=by
   set k:=Nat.gcd (Nat.gcd s1 s2) s3;have hk1:d*k∣q.1:=hs1_mul ▸ mul_dvd_mul_left d ((zQw _ _).trans (zQw _ _));have hk2:d*k∣q.2.1:=hs2_mul ▸ mul_dvd_mul_left d ((zQw _ _).trans (zQF _ _))
   have hk3:d*k∣q.2.2:=hs3_mul ▸ mul_dvd_mul_left d (zQF _ _);have hkd:d*k∣d:=zQby (zQby hk1 hk2) hk3;have hle:d*k<=d:=zQM (by omega) hkd
   have hs3_pos:1<=s3:=by
    by_contra h;push Not at h
    have hs0:s3=0:=zQak.mp h;rw [hs0,mul_zero] at hs3_mul;omega
   have hk_pos:0 < k:=zQaO _ (by omega);nlinarith
  have hsr12:r1*s2=r2*s1:=by
   have:(g0*d)*(r1*s2)=(g0*d)*(r2*s1):=by
    calc
     (g0*d)*(r1*s2)=(g0*r1)*(d*s2):=by ring
     _ = q0.1*q.2.1:=by rw [hr1_mul,hs2_mul]
     _ = q0.2.1*q.1:=hp.2.2
     _ = (g0*r2)*(d*s1):=by rw [hr2_mul,hs1_mul]
     _ = (g0*d)*(r2*s1):=by ring
   exact mul_left_cancel₀ (by positivity) this
  have hsr13:r1*s3=r3*s1:=by
   have:(g0*d)*(r1*s3)=(g0*d)*(r3*s1):=by
    calc
     (g0*d)*(r1*s3)=(g0*r1)*(d*s3):=by ring
     _ = q0.1*q.2.2:=by rw [hr1_mul,hs3_mul]
     _ = q0.2.2*q.1:=hp.2.1.symm
     _ = (g0*r3)*(d*s1):=by rw [hr3_mul,hs1_mul]
     _ = (g0*d)*(r3*s1):=by ring
   exact mul_left_cancel₀ (by positivity) this
  have hr1_eq_s1:r1=s1:=by
   have h1:Nat.gcd (Nat.gcd (r1*s1) (r1*s2)) (r1*s3)=r1:=by rw [zQaF,zQaF,hprim_s,mul_one]
   have h2:Nat.gcd (Nat.gcd (s1*r1) (s1*r2)) (s1*r3)=s1:=by rw [zQaF,zQaF,hprim_r,mul_one]
   calc
    r1=Nat.gcd (Nat.gcd (r1*s1) (r1*s2)) (r1*s3):=h1.symm
    _ = Nat.gcd (Nat.gcd (s1*r1) (s1*r2)) (s1*r3):=by rw [mul_comm r1 s1,hsr12,hsr13,mul_comm r2 s1,mul_comm r3 s1]
    _ = s1:=h2
  have hr2_eq_s2:r2=s2:=by
   have:r1*s2=r1*r2:=by rw [hsr12,← hr1_eq_s1,mul_comm]
   exact (mul_left_cancel₀ (by omega) this).symm
  have hr3_eq_s3:r3=s3:=by
   have:r1*s3=r1*r3:=by rw [hsr13,← hr1_eq_s1,mul_comm]
   exact (mul_left_cancel₀ (by omega) this).symm
  refine ⟨?_,hd_pos,hd_le⟩;rcases q with ⟨q1,q2,q3⟩;simp only [Prod.mk.injEq];exact ⟨by rw [hr1_eq_s1,hs1_mul],by rw [hr2_eq_s2,hs2_mul],by rw [hr3_eq_s3,hs3_mul]⟩
 let dSet:=Q.image (fun q=>Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2);have hdSet_ne:dSet.Nonempty:=⟨_,zQH _ hq0⟩;let d0:=dSet.max' hdSet_ne;rcases zQc.mp (zQaj dSet hdSet_ne) with ⟨qm,hqm,hd0_eq⟩
 have hd0_eq':Nat.gcd (Nat.gcd qm.1 qm.2.1) qm.2.2=d0:=hd0_eq;have hqm_spec:=hmul_all qm hqm
 have hcard_le_d0:Q.card<=d0:=by
  have hinj:Set.InjOn (fun q:ℕ × ℕ × ℕ=>Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2) Q:=by
   intro a ha b hb heq;dsimp only at heq;rw [(hmul_all a ha).1,(hmul_all b hb).1,heq]
  have hsub:dSet⊆zQd 1 d0:=by
   intro d hd;rcases zQc.mp hd with ⟨q,hq,rfl⟩;exact zQf.mpr ⟨(hmul_all q hq).2.1,zQaf dSet _ hd⟩
  calc
   Q.card=dSet.card:=(zQy.mpr hinj).symm
   _ <= (zQd 1 d0).card:=zQi hsub
   _ = d0:=by rw [zQaY];omega
 refine ⟨r1,r2,r3,d0,hr_pos.1,hr_pos.2.1,hr_pos.2.2,hcard_le_d0,hd0_eq' ▸ hqm_spec.2.2,?_⟩;rw [← hd0_eq',← hqm_spec.1];exact hqm
set_option maxHeartbeats 2000000 in
lemma zZcd {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P)
  (hHP:H<=4*P) (hD:1<=D) (hDH:D<=H) (hD':1<=D') :
  (∑ t∈(zZh P).filter (fun t=>zZbZ (zZa N H P D D' t)),((zZa N H P D D' t).card:E)) ≤ 300*(N:E)^(3/5:E)*(H:E)^(6/5:E) + 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
 classical
 let R1:=(zZh P).filter (fun t=>zZbZ (zZa N H P D D' t));have hP_pos:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have hN_pos:(0:E) < (N:E):=by exact_mod_cast hN
 have hH_pos:(0:E) < (H:E):=by exact_mod_cast hH
 have hD'_pos:(0:E) < (D':E):=by exact_mod_cast hD'
 let B1:ℕ:=Nat.log 2 D+2
 let T1:ℕ->Finset (ℕ × ℕ × ℕ):=fun k =>
  R1.filter (fun t=>2^k<=(zZa N H P D D' t).card ∧ (zZa N H P D D' t).card < 2^(k+1))
 have hR1_layers:∑ t∈R1,((zZa N H P D D' t).card:E) ≤ ∑ k∈zQa B1,(2*(2:E)^k*((T1 k).card:E)):=by
  have hcov:R1=(zQa B1).biUnion T1:=by
   ext t;simp only [zQk,zQh,T1,zMj];constructor
   ·
    intro ht;have hrk1:=(zMj.mp ht).2;obtain ⟨_,_,_,d0,_,_,_,hcd0,hd0D,_⟩:=zZaf hrk1;have hpos:1<=(zZa N H P D D' t).card:=zQar.mpr hrk1.1;have hleD:(zZa N H P D D' t).card<=D:=hcd0.trans hd0D
    let k:=Nat.log 2 (zZa N H P D D' t).card;refine ⟨k,?_,ht,zQK 2 (by omega),zQC (by norm_num) _⟩
    have:=zQan (b:=2) hleD;dsimp [B1];omega
   · rintro ⟨_,_,ht,_,_⟩;exact ht
  have hdisj:zQba (↑(zQa B1):Set ℕ) T1:=by
   intro k1 _ k2 _ hne;dsimp only [zQQ];rw [zQt];intro t ht1 ht2;have h1:=(zMj.mp ht1).2;have h2:=(zMj.mp ht2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
   · have:2^(k1+1)<=2^k2:=zQU (by norm_num) (by omega);omega
   · have:2^(k2+1)<=2^k1:=zQU (by norm_num) (by omega);omega
  rw [hcov,zQbn hdisj];apply zMl;intro k _
  calc
   ∑ t∈T1 k,((zZa N H P D D' t).card:E)
      ≤ ∑ _t∈T1 k,(2*(2:E)^k):=by
    apply zMl;intro t ht
    have:((zZa N H P D D' t).card:E)<=(2:E)^(k+1):=by exact_mod_cast (zMj.mp ht).2.2.le
    rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((T1 k).card:E):=by simp;ring
 let PrimePairs:Finset (ℕ × ℕ) := ((zQx P (2*P))×ˢ(zQx P (2*P))).filter (fun p =>
   Nat.Prime p.1/\Nat.Prime p.2/\p.1≠p.2)
 have hPP_card:(PrimePairs.card:E)<=(P:E)^2:=by
  have h1:PrimePairs.card<=((zQx P (2*P))×ˢ(zQx P (2*P))).card :=zQm _ _;simp only [zQS,zQbC] at h1;have h2P:2*P-P=P:=by omega
  rw [h2P] at h1
  have:(PrimePairs.card:E)<=(P:E)*(P:E):=by exact_mod_cast h1
  linarith
 let pairFiber:ℕ->(ℕ × ℕ)->Finset (ℕ × ℕ):=fun k p =>
  let K:=2^k;let Rmax:=2*N/(K*P^2)
  ((zQd 1 Rmax)×ˢ(zQd 1 Rmax)).filter (fun r =>
   K*(p.1^2*r.1)<=2*N/\K*(p.2^2*r.2)<=2*N ∧
   1 ≤ |((p.1:ℤ)^2*(r.1:ℤ)-(p.2:ℤ)^2*(r.2:ℤ))| ∧
   (K:ℤ) * |((p.1:ℤ)^2*(r.1:ℤ)-(p.2:ℤ)^2*(r.2:ℤ))| < (H:ℤ) ∧
   Nat.gcd r.1 r.2<=D')
 let pairRank2:ℕ->(ℕ × ℕ)->Prop:=fun k p =>
  ∃ u∈pairFiber k p,∃ v∈pairFiber k p,(u.1:ℤ)*(v.2:ℤ)-(u.2:ℤ)*(v.1:ℤ)≠0
 have hT1_bound:∀ k∈zQa B1,2*(2:E)^k*((T1 k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) +
    6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)):=by
  intro k _
  by_cases hne:(T1 k).Nonempty
  ·
   have hK_le_H:2^k<=H:=by
    rcases hne with ⟨t0,ht0⟩;rcases zMj.mp ht0 with ⟨ht0_R1,hge,_⟩;obtain ⟨_,_,_,d0,_,_,_,hcd0,hd0D,_⟩:=zZaf (zMj.mp ht0_R1).2;omega
   let K:=2^k;have hKR_pos:(0:E) < (K:E):=by positivity
   have hex_prim:∀ t∈T1 k,∃ r:ℕ × ℕ × ℕ,(r.1,r.2.1)∈pairFiber k (t.1,t.2.1) ∧ (K:ℤ) * |((t.1:ℤ)^2*(r.1:ℤ)-(t.2.2:ℤ)^2*(r.2.2:ℤ))| < (H:ℤ) ∧ zZv P t.2.2 (t.2.2^2*r.2.2):=by
    intro t ht;rcases zMj.mp ht with ⟨ht_R1,hge,_⟩;have ht_pr:=(zMj.mp ht_R1).1;have hfl_pr:=zMj.mp ht_pr;obtain ⟨r1,r2,r3,d0,hr1,hr2,hr3,hcd0,_,hmem⟩ :=zZaf (zMj.mp ht_R1).2;have hK_le_d0:K<=d0:=hge.trans hcd0
    have hfl:=(zMj.mp hmem).2;have hp1_ge:P<=t.1:=(zQe.mp (zMk.mp hfl_pr.1).1).1;have hp2_ge:P<=t.2.1:=(zQe.mp (zMk.mp (zMk.mp hfl_pr.1).2).1).1
    have h1_le:K*(t.1^2*r1)<=2*N:=by
      calc
        K*(t.1^2*r1)<=d0*(t.1^2*r1):=zQah _ hK_le_d0
        _ = t.1^2*(d0*r1):=by ring
        _ <= 2*N:=hfl.1
    have h2_le:K*(t.2.1^2*r2)<=2*N:=by
      calc
        K*(t.2.1^2*r2)<=d0*(t.2.1^2*r2):=zQah _ hK_le_d0
        _ = t.2.1^2*(d0*r2):=by ring
        _ <= 2*N:=hfl.2.1
    have hr1_le:r1<=2*N/(K*P^2):=by
      apply zQX (by positivity) |>.mpr
      calc
        r1*(K*P^2)=K*(P^2*r1):=by ring
        _ <= K*(t.1^2*r1):=zQE _ (zQah _ (zQB hp1_ge 2))
        _ <= 2*N:=h1_le
    have hr2_le:r2<=2*N/(K*P^2):=by
      apply zQX (by positivity) |>.mpr
      calc
        r2*(K*P^2)=K*(P^2*r2):=by ring
        _ <= K*(t.2.1^2*r2):=zQE _ (zQah _ (zQB hp2_ge 2))
        _ <= 2*N:=h2_le
    have h12_ne:(t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ)≠0:=by
      intro h0
      have heqN:t.1^2*(d0*r1)=t.2.1^2*(d0*r2):=by
        have:(t.1:ℤ)^2*((d0:ℤ)*(r1:ℤ))=(t.2.1:ℤ)^2*((d0:ℤ)*(r2:ℤ)):=by linear_combination (d0:ℤ)*h0
        exact_mod_cast this
      have hmin1:=hfl.2.2.2.2.2.2.1;have hmin2:=hfl.2.2.2.2.2.2.2.1;rw [heqN] at hmin1;exact hfl_pr.2.2.2.2.1 (zZaN hmin1 hmin2)
    have h12_lt:(K:ℤ) * |((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ))| < (H:ℤ):=by
      have h:=hfl.2.2.2.2.2.1;have hrew:(t.1:ℤ)^2*((d0*r1:ℕ):ℤ)-(t.2.1:ℤ)^2*((d0*r2:ℕ):ℤ) = (d0:ℤ)*((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ)):=by push_cast;ring
      rw [hrew,abs_mul,zMh (zQg d0)] at h;have hKd:(K:ℤ)<=(d0:ℤ):=by exact_mod_cast hK_le_d0
      nlinarith [abs_nonneg ((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ))]
    have h13_lt:(K:ℤ) * |((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ))| < (H:ℤ):=by
      have h:=hfl.2.2.2.1;have hrew:(t.1:ℤ)^2*((d0*r1:ℕ):ℤ)-(t.2.2:ℤ)^2*((d0*r3:ℕ):ℤ) = (d0:ℤ)*((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ)):=by push_cast;ring
      rw [hrew,abs_mul,zMh (zQg d0)] at h;have hKd:(K:ℤ)<=(d0:ℤ):=by exact_mod_cast hK_le_d0
      nlinarith [abs_nonneg ((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ))]
    have hgcd12:Nat.gcd r1 r2<=D':=by
      have h:=hfl.2.2.2.2.2.2.2.2.2.2;rw [zQaF] at h;have hd0_pos:1<=d0:=by omega
      nlinarith
    refine ⟨(r1,r2,r3),?_,h13_lt,zZbm hfl.2.2.2.2.2.2.2.2.1⟩;simp only [pairFiber,zMj,zMk,zQf];exact ⟨⟨⟨hr1,hr1_le⟩,⟨hr2,hr2_le⟩⟩,h1_le,h2_le,zQap h12_ne,h12_lt,hgcd12⟩
   let rOf:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℕ:=fun t=>if h:t∈T1 k then Classical.choose (hex_prim t h) else (0,0,0)
   have hrOf_spec:∀ t∈T1 k,((rOf t).1,(rOf t).2.1)∈pairFiber k (t.1,t.2.1) ∧ (K:ℤ) * |((t.1:ℤ)^2*((rOf t).1:ℤ)-(t.2.2:ℤ)^2*((rOf t).2.2:ℤ))| < (H:ℤ) ∧ zZv P t.2.2 (t.2.2^2*(rOf t).2.2):=by
    intro t ht;simp only [rOf,ht,↓reduceDIte];exact Classical.choose_spec (hex_prim t ht)
   let T1_rk2:=(T1 k).filter (fun t=>pairRank2 k (t.1,t.2.1));let T1_rk1:=(T1 k).filter (fun t=>¬ pairRank2 k (t.1,t.2.1));have hT1_split:(T1 k).card=T1_rk2.card+T1_rk1.card :=(zQaI _).symm
   have hproj:∀ (U:Finset (ℕ × ℕ × ℕ)) (PP_sub:Finset (ℕ × ℕ)),U⊆T1 k->(∀ t∈U,(t.1,t.2.1)∈PP_sub) → (U.card:E)<=(3*(H:E)/(K:E))*∑ p∈PP_sub,((pairFiber k p).card:E):=by
    intro U PP_sub hU_sub hU_pp;let proj:(ℕ × ℕ × ℕ)->(ℕ × ℕ) × (ℕ × ℕ):=fun t=>((t.1,t.2.1),((rOf t).1,(rOf t).2.1));let target:Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=PP_sub.biUnion (fun p=>(pairFiber k p).image (fun r=>(p,r)))
    have hproj_mem:∀ t∈U,proj t∈target:=by
      intro t ht;refine zQk.mpr ⟨(t.1,t.2.1),hU_pp t ht,?_⟩;exact zQH _ (hrOf_spec t (hU_sub ht)).1
    have hfib_proj:∀ w∈target,((U.filter (fun t=>proj t=w)).card:E)<=3*(H:E)/(K:E):=by
      intro w _;let F:=U.filter (fun t=>proj t=w);let mOf:(ℕ × ℕ × ℕ)->ℤ:=fun t=>((t.2.2^2*(rOf t).2.2:ℕ):ℤ)
      have hm_inj:Set.InjOn mOf F:=by
        intro t1 ht1 t2 ht2 heq;have h1:=zMj.mp ht1;have h2:=zMj.mp ht2;have hmeq:t1.2.2^2*(rOf t1).2.2=t2.2.2^2*(rOf t2).2.2:=by dsimp [mOf] at heq;exact_mod_cast heq
        have hm1:=(hrOf_spec t1 (hU_sub h1.1)).2.2;have hm2:=(hrOf_spec t2 (hU_sub h2.1)).2.2;rw [hmeq] at hm1;have hp3_eq:t1.2.2=t2.2.2:=zZaN hm1 hm2;have hpeq:proj t1=proj t2:=h1.2.trans h2.2.symm
        rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [proj,Prod.mk.injEq] at hpeq hp3_eq ⊢;exact ⟨hpeq.1.1,hpeq.1.2,hp3_eq⟩
      let center:ℤ:=(w.1.1:ℤ)^2*(w.2.1:ℤ);let rad:ℤ:=(H/K:ℕ)
      have hm_sub:F.image mOf⊆zQd (center-rad) (center+rad):=by
        intro m hm;rcases zQc.mp hm with ⟨t,htF,rfl⟩;have hfl:=zMj.mp htF;have hlt:=(hrOf_spec t (hU_sub hfl.1)).2.1;have hp1:t.1=w.1.1:=congrArg (fun x=>x.1.1) hfl.2;have hr1:(rOf t).1=w.2.1:=congrArg (fun x=>x.2.1) hfl.2
        rw [hp1,hr1] at hlt
        have habs_le:|(center-mOf t)| ≤ rad:=by
          have h1:(K:ℤ) * |center-mOf t| < (H:ℤ):=by dsimp [center,mOf];exact hlt
          have hdiv:|center-mOf t| ≤ (H:ℤ)/(K:ℤ) :=Int.le_ediv_of_mul_le (by exact_mod_cast (show 0 < K by positivity)) (by linarith);dsimp [rad];exact_mod_cast hdiv
        have hbd:=abs_le.mp habs_le;exact zQf.mpr ⟨by omega,by omega⟩
      have hcard:F.card<=2*(H/K)+1:=by
        calc
          F.card=(F.image mOf).card:=(zQy.mpr hm_inj).symm
          _ <= (zQd (center-rad) (center+rad)).card:=zQi hm_sub
          _ = 2*(H/K)+1:=by rw [zQbD];dsimp [rad];omega
      have hdiv_le:((H/K:ℕ):E)<=(H:E)/(K:E):=by rw [le_div_iff₀ hKR_pos];exact_mod_cast zQaA H K
      have h1_le:(1:E)<=(H:E)/(K:E):=(one_le_div hKR_pos).mpr (by exact_mod_cast hK_le_H);have hcast:(F.card:E)<=2*((H/K:ℕ):E)+1:=by exact_mod_cast hcard
      change (F.card:E)<=3*(H:E)/(K:E);have h3:3*(H:E)/(K:E)=3*((H:E)/(K:E)):=by ring
      linarith
    have hpart:U.card=∑ w∈target,(U.filter (fun t=>proj t=w)).card:=by
      rw [← card_biUnion]
      ·
        congr 1;ext t;simp only [zQk,zMj];constructor
        · intro ht;exact ⟨proj t,hproj_mem t ht,ht,rfl⟩
        · rintro ⟨_,_,ht,_⟩;exact ht
      ·
        intro w1 _ w2 _ hne;dsimp only [zQQ];rw [zQt];intro t h1 h2;exact hne ((zMj.mp h1).2.symm.trans (zMj.mp h2).2)
    have htarget_card:(target.card:E)<=∑ p∈PP_sub,((pairFiber k p).card:E):=by
      have h1:target.card<=∑ p∈PP_sub,((pairFiber k p).image (fun r=>(p,r))).card :=zQD
      have h2:∑ p∈PP_sub,((pairFiber k p).image (fun r=>(p,r))).card = ∑ p∈PP_sub,(pairFiber k p).card:=by
        apply zMi rfl;intro p _;exact zQl _ (fun a b h=>(Prod.mk.inj h).2)
      exact_mod_cast (h2 ▸ h1)
    rw [hpart,zQai]
    calc
      _ <= ∑ _w∈target,(3*(H:E)/(K:E)):=zMl hfib_proj
      _ = (3*(H:E)/(K:E))*(target.card:E):=by simp;ring
      _ <= (3*(H:E)/(K:E))*∑ p∈PP_sub,((pairFiber k p).card:E) :=zMa htarget_card (by positivity)
   have hT1_rk2_triv:(T1_rk2.card:E)<=(P:E)^3:=by
    have hnat:T1_rk2.card<=(zZh P).card :=((zQm _ _).trans (zQm _ _)).trans (zQm _ _);exact (by exact_mod_cast hnat:(T1_rk2.card:E)<=((zZh P).card:E)).trans (zZI P)
   have hT1_rk2_lat:(T1_rk2.card:E)<=600*(N:E)*(H:E)^2/((K:E)^3*(P:E)^2):=by
    let PP2:=PrimePairs.filter (fun p=>pairRank2 k p)
    have h1:=hproj T1_rk2 PP2 (zQaN _ _) (by
      intro t ht;rcases zMj.mp ht with ⟨ht_T1,hrk2⟩;have ht_pr:=(zMj.mp (zMj.mp ht_T1).1).1;have hfl:=zMj.mp ht_pr;have hp:=zMk.mp hfl.1;have hp2:=zMk.mp hp.2
      exact zMj.mpr ⟨zMj.mpr ⟨zMk.mpr ⟨hp.1,hp2.1⟩,hfl.2.1,hfl.2.2.1,hfl.2.2.2.2.1⟩,hrk2⟩)
    have hfib2:∀ p∈PP2,((pairFiber k p).card:E)<=200*(N:E)*(H:E)/((K:E)^2*(P:E)^4):=by
      intro p hp;rcases zMj.mp hp with ⟨hp_PP,u,hu,v,hv,hdet2⟩;have hfl_p:=zMj.mp hp_PP;have hp1_ge:P<=p.1:=(zQe.mp (zMk.mp hfl_p.1).1).1;have hp2_ge:P<=p.2:=(zQe.mp (zMk.mp hfl_p.1).2).1
      let S2:Finset (ℤ × ℤ):=(pairFiber k p).image (fun r=>((r.1:ℤ),(r.2:ℤ)))
      have hinj2:zQI (fun r:ℕ × ℕ=>((r.1:ℤ),(r.2:ℤ))):=by
        intro a b h;simp only [Prod.mk.injEq,zQbS] at h;ext <;> [exact h.1;exact h.2]
      have hcard2:((pairFiber k p).card:E)=(S2.card:E):=by exact_mod_cast (zQl _ hinj2).symm
      have hS2_bd:∀ z∈S2,
          |((p.1:E)^2)*(z.1:E)| ≤ 2*(N:E)/(K:E) ∧
          |((p.1:E)^2)*(z.1:E)-((p.2:E)^2)*(z.2:E)| ≤ (H:E)/(K:E):=by
        intro z hz;rcases zQc.mp hz with ⟨r,hr,rfl⟩;have hfl:=(zMj.mp hr).2;refine ⟨?_,?_⟩
        ·
          dsimp only;rw [zMh (by positivity),le_div_iff₀ hKR_pos]
          have:(K:E)*((p.1:E)^2*(r.1:E))<=2*(N:E):=by exact_mod_cast hfl.1
          push_cast;linarith
        ·
          dsimp only;rw [le_div_iff₀ hKR_pos]
          have:(K:E) * |((p.1:E)^2*(r.1:E)-(p.2:E)^2*(r.2:E))| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.1.le
          push_cast;linarith
      have hbox2:=zZcn (p1:=(p.1:E)^2) (p2:=(p.2:E)^2)
        (A:=2*(N:E)/(K:E)) (B:=(H:E)/(K:E))
        (pow_pos (by exact_mod_cast (show 0 < p.1 by omega)) 2)
        (pow_pos (by exact_mod_cast (show 0 < p.2 by omega)) 2)
        (by positivity) (by positivity) S2 hS2_bd
        ⟨((u.1:ℤ),(u.2:ℤ)),zQH _ hu,((v.1:ℤ),(v.2:ℤ)),zQH _ hv,hdet2⟩
      rw [hcard2]
      have hden:(P:E)^4<=(p.1:E)^2*(p.2:E)^2:=by
        calc
          (P:E)^4=(P:E)^2*(P:E)^2:=by ring
          _ <= (p.1:E)^2*(p.2:E)^2 := mul_le_mul (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp1_ge) 2)
            (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ge) 2) (by positivity) (by positivity)
      calc
        (S2.card:E)<=100*(2*(N:E)/(K:E))*((H:E)/(K:E))/((p.1:E)^2*(p.2:E)^2):=hbox2
        _ = (200*(N:E)*(H:E)/(K:E)^2)/((p.1:E)^2*(p.2:E)^2):=by ring
        _ <= (200*(N:E)*(H:E)/(K:E)^2)/(P:E)^4 :=zMc (by positivity) (pow_pos hP_pos 4) hden
        _ = 200*(N:E)*(H:E)/((K:E)^2*(P:E)^4):=by ring
    have hsum2:∑ p∈PP2,((pairFiber k p).card:E)<=200*(N:E)*(H:E)/((K:E)^2*(P:E)^2):=by
      calc
        _ <= ∑ _p∈PP2,(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=zMl hfib2
        _ = (PP2.card:E)*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=by simp
        _ <= (P:E)^2*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=by
          have hle:(PP2.card:E)<=(PrimePairs.card:E):=by exact_mod_cast zQm _ _
          exact zMb (hle.trans hPP_card) (by positivity)
        _ = 200*(N:E)*(H:E)/((K:E)^2*(P:E)^2):=by field_simp [hP_pos.ne']
    calc
      (T1_rk2.card:E)<=(3*(H:E)/(K:E))*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^2)) :=h1.trans (zMa hsum2 (by positivity))
      _ = 600*(N:E)*(H:E)^2/((K:E)^3*(P:E)^2):=by ring
   let PP1:=PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p)
   have hT1_rk1:(T1_rk1.card:E)<=(3*(H:E)/(K:E))*∑ p∈PP1,((pairFiber k p).card:E) := hproj T1_rk1 PP1 (zQaN _ _) (by
      intro t ht;rcases zMj.mp ht with ⟨ht_T1,hnot2⟩;have ht_pr:=(zMj.mp (zMj.mp ht_T1).1).1;have hfl:=zMj.mp ht_pr;have hp:=zMk.mp hfl.1;have hp2:=zMk.mp hp.2
      exact zMj.mpr ⟨zMj.mpr ⟨zMk.mpr ⟨hp.1,hp2.1⟩,hfl.2.1,hfl.2.2.1,hfl.2.2.2.2.1⟩,⟨_,(hrOf_spec t ht_T1).1⟩,hnot2⟩)
   have hK_cast:(K:E)=(2:E)^k:=by dsimp [K];push_cast;rfl
   have h2K_rk2:2*(2:E)^k*(T1_rk2.card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
            (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)):=by
    have h1:(2:E)^k*(T1_rk2.card:E)<=(2:E)^k*(P:E)^3 :=zMa hT1_rk2_triv (by positivity)
    have h2:(2:E)^k*(T1_rk2.card:E) ≤ 600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2):=by
      rw [hK_cast] at hT1_rk2_lat;have h:=zMa hT1_rk2_lat (by positivity:(0:E)<=(2:E)^k)
      have hrew:(2:E)^k*(600*(N:E)*(H:E)^2/(((2:E)^k)^3*(P:E)^2)) = 600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2):=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
      linarith
    linarith [le_min h1 h2]
   have h2K_rk1:2*(2:E)^k*(T1_rk1.card:E) ≤ 6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E):=by
    rw [hK_cast] at hT1_rk1;have h:=zMa hT1_rk1 (by positivity:(0:E)<=2*(2:E)^k)
    have hrew:2*(2:E)^k*(3*(H:E)/(2:E)^k*∑ p∈PP1,((pairFiber k p).card:E)) = 6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E):=by
      generalize ∑ p∈PP1,((pairFiber k p).card:E)=S
      field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)];ring
    linarith
   have hsplitR:((T1 k).card:E)=(T1_rk2.card:E)+(T1_rk1.card:E):=by exact_mod_cast hT1_split
   dsimp only [PP1] at h2K_rk1;rw [hsplitR];linarith
  ·
   rw [zQq.mp hne,zQV,zQal,mul_zero]
   have hmin_nn:0<=min ((2:E)^k*(P:E)^3)
      (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) :=
    le_min (by positivity) (by positivity)
   have hsum_nn:0<=∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E):=Finset.sum_nonneg (fun _ _=>zQg _);exact add_nonneg (zMq (by norm_num) hmin_nn) (zMq (by positivity) hsum_nn)
 have hS1b:∑ k∈zQa B1,2*min ((2:E)^k*(P:E)^3)
          (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) ≤
   300*(N:E)^(3/5:E)*(H:E)^(6/5:E):=by
  have hterm:∀ k∈zQa B1,2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) ≤
      2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E)):=by
   intro k _
   have hm:=zZas (A:=(2:E)^k*(P:E)^3)
    (B:=600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))
    (θ:=2/5) (by positivity) (by positivity) (by norm_num) (by norm_num)
   have hK_pos:(0:E) < (2:E)^k:=by positivity
   have hA_exp:((2:E)^k*(P:E)^3)^(2/5:E) = ((2:E)^k)^(2/5:E)*(P:E)^(6/5:E):=by
    rw [mul_rpow hK_pos.le (by positivity),← zMf (P:E) 3,← rpow_mul hP_pos.le];norm_num
   have hB_exp:(600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))^(1-2/5:E) = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(6/5:E))*(P:E)^(-(6/5:E)):=by
    norm_num
    rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) hN_pos.le,mul_rpow (by positivity) (by positivity),← zMf (H:E) 2,← rpow_mul hH_pos.le,← zMf ((2:E)^k) 2,← rpow_mul hK_pos.le,← zMf (P:E) 2,← rpow_mul hP_pos.le]
    norm_num;rw [div_eq_mul_inv,mul_inv,← rpow_neg hK_pos.le,← rpow_neg hP_pos.le];ring
   rw [hA_exp,hB_exp] at hm;have hP_cancel:(P:E)^(6/5:E)*(P:E)^(-(6/5:E))=1:=by rw [← zMg hP_pos];simp
   have hK_comb:((2:E)^k)^(2/5:E)*((2:E)^k)^(-(6/5:E)) = ((2:E)^k)^(-(4/5:E)):=by rw [← zMg hK_pos];norm_num
   have hprod_eq:((2:E)^k)^(2/5:E)*(P:E)^(6/5:E) * ((600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(6/5:E))*(P:E)^(-(6/5:E))) = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E)):=by
    calc
      _ = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * (((2:E)^k)^(2/5:E)*((2:E)^k)^(-(6/5:E))) * ((P:E)^(6/5:E)*(P:E)^(-(6/5:E))):=by ring
      _ = _:=by rw [hK_comb,hP_cancel,mul_one]
   rw [hprod_eq] at hm;linarith
  have hgeom:=zZK B1 (α:=4/5) (by norm_num)
  have hgeom_le:1/(1-(2:E)^(-(4/5:E)))<=3:=by
   have h2:(2:E)^(-(4/5:E))<=2/3:=by
    rw [rpow_neg (by norm_num)]
    have hle:(3/2:E)<=(2:E)^(4/5:E):=by
      have h5:(3/2:E)^5<=(2:E)^4:=by norm_num
      have hrp:=rpow_le_rpow (by positivity) h5 (by norm_num:(0:E)<=1/5);rw [← zMf (3/2:E) 5,← rpow_mul (by norm_num),← zMf (2:E) 4,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
    have hinv:=inv_anti₀ (by norm_num:(0:E) < 3/2) hle;norm_num at hinv;exact hinv
   have hpos:0 < 1-(2:E)^(-(4/5:E)):=by linarith
   rw [div_le_iff₀ hpos];linarith
  have h600:(600:E)^(3/5:E)<=50:=by
   have hle:(600:E)^3<=(50:E)^5:=by norm_num
   have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/5);rw [← zMf (600:E) 3,← rpow_mul (by norm_num),← zMf (50:E) 5,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
  calc
   _ <= ∑ k∈zQa B1,(2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E))):=zMl hterm
   _ = (2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E)) * ∑ k∈zQa B1,((2:E)^k)^(-(4/5:E)):=(zQz _ _ _).symm
   _ <= (2*50*(N:E)^(3/5:E)*(H:E)^(6/5:E))*3:=by
    apply mul_le_mul _ (hgeom.trans hgeom_le) (by positivity) (by positivity)
    have:0<=(N:E)^(3/5:E)*(H:E)^(6/5:E):=by positivity
    nlinarith
   _ = 300*(N:E)^(3/5:E)*(H:E)^(6/5:E):=by ring
 have hS1a_k:∀ k∈zQa B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)) ≤ 260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
  intro k _;let K:=2^k;have hKR_pos:(0:E) < (K:E):=by positivity
  let PP1:=PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p)
  have hpair_prim:∀ p∈PP1,∃ t u e0:ℕ,1<=t/\1<=u ∧ (pairFiber k p).card<=e0/\e0<=D'/\(e0*t,e0*u)∈pairFiber k p:=by
   intro p hp;rcases zMj.mp hp with ⟨_,⟨r0,hr0⟩,hno2⟩
   have hprop:∀ a∈pairFiber k p,∀ b∈pairFiber k p,a.1*b.2=a.2*b.1:=by
    intro a ha b hb;have h:¬ ((a.1:ℤ)*(b.2:ℤ)-(a.2:ℤ)*(b.1:ℤ)≠0):=fun hne=>hno2 ⟨a,ha,b,hb,hne⟩
    push Not at h;exact_mod_cast (sub_eq_zero.mp h)
   have hr0_pos:1<=r0.1/\1<=r0.2:=by
    have h:=zMk.mp (zMj.mp hr0).1;exact ⟨(zQf.mp h.1).1,(zQf.mp h.2).1⟩
   let g0:=Nat.gcd r0.1 r0.2;have hg0_pos:0 < g0:=zQaU _ (by omega);let t:=r0.1/g0;let u:=r0.2/g0;have ht_mul:g0*t=r0.1:=zQn (zQw _ _);have hu_mul:g0*u=r0.2:=zQn (zQF _ _)
   have htu_pos:1<=t/\1<=u := ⟨by by_contra h;push Not at h;have h0:t=0:=zQak.mp h;rw [h0,mul_zero] at ht_mul;omega,by by_contra h;push Not at h;have h0:u=0:=zQak.mp h;rw [h0,mul_zero] at hu_mul;omega⟩
   have hprim_tu:Nat.gcd t u=1:=by
    set d:=Nat.gcd t u;have h1:g0*d∣r0.1:=ht_mul ▸ mul_dvd_mul_left g0 (zQw _ _);have h2:g0*d∣r0.2:=hu_mul ▸ mul_dvd_mul_left g0 (zQF _ _);have hle:g0*d<=g0:=zQM hg0_pos (zQby h1 h2)
    have hd_pos:0 < d:=zQaU _ (by omega);nlinarith
   have hmul_all:∀ r∈pairFiber k p,
      let e:=Nat.gcd r.1 r.2
      r=(e*t,e*u)/\1<=e/\e<=D':=by
    intro r hr
    have hr_pos:1<=r.1/\1<=r.2:=by
      have h:=zMk.mp (zMj.mp hr).1;exact ⟨(zQf.mp h.1).1,(zQf.mp h.2).1⟩
    set e:=Nat.gcd r.1 r.2;have he_pos:1<=e:=zQaU _ (by omega);have he_le:e<=D':=(zMj.mp hr).2.2.2.2.2;let s1:=r.1/e;let s2:=r.2/e;have hs1:e*s1=r.1:=zQn (zQw _ _)
    have hs2:e*s2=r.2:=zQn (zQF _ _)
    have hs_pos:1<=s1/\1<=s2 := ⟨by by_contra h;push Not at h;have h0:s1=0:=zQak.mp h;rw [h0,mul_zero] at hs1;omega,by by_contra h;push Not at h;have h0:s2=0:=zQak.mp h;rw [h0,mul_zero] at hs2;omega⟩
    have hprim_s:Nat.gcd s1 s2=1:=by
      set d:=Nat.gcd s1 s2;have h1:e*d∣r.1:=hs1 ▸ mul_dvd_mul_left e (zQw _ _);have h2:e*d∣r.2:=hs2 ▸ mul_dvd_mul_left e (zQF _ _);have hle:e*d<=e:=zQM (by omega) (zQby h1 h2)
      have hd_pos:0 < d:=zQaU _ (by omega);nlinarith
    have hts:t*s2=u*s1:=by
      have:(g0*e)*(t*s2)=(g0*e)*(u*s1):=by
        calc
          (g0*e)*(t*s2)=(g0*t)*(e*s2):=by ring
          _ = r0.1*r.2:=by rw [ht_mul,hs2]
          _ = r0.2*r.1:=hprop r0 hr0 r hr
          _ = (g0*u)*(e*s1):=by rw [hu_mul,hs1]
          _ = (g0*e)*(u*s1):=by ring
      exact mul_left_cancel₀ (by positivity) this
    have ht_eq:t=s1:=by
      have h1:Nat.gcd (t*s1) (t*s2)=t:=by rw [zQaF,hprim_s,mul_one]
      have h2:Nat.gcd (s1*t) (s1*u)=s1:=by rw [zQaF,hprim_tu,mul_one]
      calc
        t=Nat.gcd (t*s1) (t*s2):=h1.symm
        _ = Nat.gcd (s1*t) (s1*u):=by rw [mul_comm t s1,hts,mul_comm u s1]
        _ = s1:=h2
    have hu_eq:u=s2:=by
      have:t*s2=t*u:=by rw [hts,← ht_eq,mul_comm]
      exact (mul_left_cancel₀ (by omega) this).symm
    refine ⟨?_,he_pos,he_le⟩;rcases r with ⟨a,b⟩;simp only [Prod.mk.injEq];exact ⟨by rw [ht_eq,hs1],by rw [hu_eq,hs2]⟩
   let eSet:=(pairFiber k p).image (fun r=>Nat.gcd r.1 r.2);have heSet_ne:eSet.Nonempty:=⟨_,zQH _ hr0⟩;let e0:=eSet.max' heSet_ne;rcases zQc.mp (zQaj eSet heSet_ne) with ⟨rm,hrm,he0_eq⟩
   have he0_eq':Nat.gcd rm.1 rm.2=e0:=he0_eq;have hrm_spec:=hmul_all rm hrm
   have hcard_le:(pairFiber k p).card<=e0:=by
    have hinj:Set.InjOn (fun r:ℕ × ℕ=>Nat.gcd r.1 r.2) (pairFiber k p):=by
      intro a ha b hb heq;dsimp only at heq;rw [(hmul_all a ha).1,(hmul_all b hb).1,heq]
    have hsub:eSet⊆zQd 1 e0:=by
      intro e he;rcases zQc.mp he with ⟨r,hr,rfl⟩;exact zQf.mpr ⟨(hmul_all r hr).2.1,zQaf eSet _ he⟩
    calc
      (pairFiber k p).card=eSet.card:=(zQy.mpr hinj).symm
      _ <= (zQd 1 e0).card:=zQi hsub
      _ = e0:=by rw [zQaY];omega
   refine ⟨t,u,e0,htu_pos.1,htu_pos.2,hcard_le,he0_eq' ▸ hrm_spec.2.2,?_⟩;rw [← he0_eq',← hrm_spec.1];exact hrm
  let B2:ℕ:=Nat.log 2 D'+1
  let Llay:ℕ->Finset (ℕ × ℕ):=fun s =>
   PP1.filter (fun p=>2^s<=(pairFiber k p).card/\(pairFiber k p).card < 2^(s+1))
  have hPP1_layers:∑ p∈PP1,((pairFiber k p).card:E) ≤ ∑ s∈zQa B2,(2*(2:E)^s*((Llay s).card:E)):=by
   have hcov:PP1=(zQa B2).biUnion Llay:=by
    ext p;simp only [zQk,zQh,Llay,zMj];constructor
    ·
      intro hp;obtain ⟨_,_,e0,_,_,hce,heD',_⟩:=hpair_prim p hp;have hpos:1<=(pairFiber k p).card:=zQar.mpr (zMj.mp hp).2.1;have hleD':(pairFiber k p).card<=D':=hce.trans heD';let s:=Nat.log 2 (pairFiber k p).card
      refine ⟨s,?_,hp,zQK 2 (by omega),zQC (by norm_num) _⟩
      have:=zQan (b:=2) hleD';dsimp [B2];omega
    · rintro ⟨_,_,hp,_,_⟩;exact hp
   have hdisj:zQba (↑(zQa B2):Set ℕ) Llay:=by
    intro s1 _ s2 _ hne;dsimp only [zQQ];rw [zQt];intro p hp1 hp2;have h1:=(zMj.mp hp1).2;have h2:=(zMj.mp hp2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
    · have:2^(s1+1)<=2^s2:=zQU (by norm_num) (by omega);omega
    · have:2^(s2+1)<=2^s1:=zQU (by norm_num) (by omega);omega
   rw [hcov,zQbn hdisj];apply zMl;intro s _
   calc
    ∑ p∈Llay s,((pairFiber k p).card:E)<=∑ _p∈Llay s,(2*(2:E)^s):=by
      apply zMl;intro p hp
      have:((pairFiber k p).card:E)<=(2:E)^(s+1):=by exact_mod_cast (zMj.mp hp).2.2.le
      rw [pow_succ'] at this;linarith
    _ = 2*(2:E)^s*((Llay s).card:E):=by simp;ring
  have hLlay_bound:∀ s∈zQa B2,((Llay s).card:E) ≤ 80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4) + 640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2):=by
   intro s _;let L:ℕ:=2^s;have hLR_pos:(0:E) < (L:E):=by positivity
   let Tmax:ℕ:=2*N/(K*L*P^2);let Δ:E:=(H:E)/((K:E)*(L:E))
   have hex_tu:∀ p∈Llay s,∃ tu:ℕ × ℕ,1<=tu.1/\tu.1<=Tmax/\1<=tu.2/\tu.2<=20*tu.1 ∧
      |((p.1:E)^2*(tu.1:E)-(p.2:E)^2*(tu.2:E))| < Δ:=by
    intro p hp;rcases zMj.mp hp with ⟨hp_PP1,hLge,_⟩;obtain ⟨t,u,e0,ht1,hu1,hce,_,hmem⟩:=hpair_prim p hp_PP1;have hL_le_e0:L<=e0:=hLge.trans hce;have hfl:=(zMj.mp hmem).2;have hp_PP:=(zMj.mp hp_PP1).1
    have hp_prod:=zMk.mp (zMj.mp hp_PP).1;have hp1_ico:=zQe.mp hp_prod.1;have hp2_ico:=zQe.mp hp_prod.2
    have ht_le:t<=Tmax:=by
      apply zQX (by positivity) |>.mpr
      calc
        t*(K*L*P^2)<=t*(K*e0*p.1^2) :=zQE t (Nat.mul_le_mul (zQE K hL_le_e0) (zQB hp1_ico.1 2))
        _ = K*(p.1^2*(e0*t)):=by ring
        _ <= 2*N:=hfl.1
    have hdiff_lt:|((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))| < Δ:=by
      have h1:(K:ℤ) * |((p.1:ℤ)^2*((e0*t:ℕ):ℤ)-(p.2:ℤ)^2*((e0*u:ℕ):ℤ))| < (H:ℤ) :=hfl.2.2.2.1;have hrew:(p.1:ℤ)^2*((e0*t:ℕ):ℤ)-(p.2:ℤ)^2*((e0*u:ℕ):ℤ) = (e0:ℤ)*((p.1:ℤ)^2*(t:ℤ)-(p.2:ℤ)^2*(u:ℤ)):=by push_cast;ring
      rw [hrew,abs_mul,zMh (zQg e0)] at h1;have h1R:(K:E)*((e0:E) * |((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))|) < (H:E):=by exact_mod_cast h1
      have hKL:(K:E)*(L:E)<=(K:E)*(e0:E) :=zMa (by exact_mod_cast hL_le_e0) hKR_pos.le;have h2:(K:E)*(L:E) * |((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))| < (H:E):=by nlinarith [abs_nonneg ((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))]
      dsimp [Δ];rw [lt_div_iff₀ (by positivity)];linarith
    have hu_le:u<=20*t:=by
      have h1:(p.2:E)^2*(u:E)<=(p.1:E)^2*(t:E)+Δ:=by linarith [(abs_le.mp hdiff_lt.le).1]
      have hP2u:(P:E)^2*(u:E)<=(p.2:E)^2*(u:E) :=zMb (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ico.1) 2) (zQg u)
      have hp1t:(p.1:E)^2*(t:E)<=4*(P:E)^2*(t:E):=by
        have h1p:(p.1:E)<=2*(P:E):=by exact_mod_cast hp1_ico.2.le
        have hsq:(p.1:E)^2<=4*(P:E)^2:=by nlinarith [(zQg p.1:(0:E)<=p.1)]
        exact zMb hsq (zQg t)
      have hΔ_le:Δ<=(P:E)^2*(t:E):=by
        have hKL_ge1:(1:E)<=(K:E)*(L:E):=by
          have:1<=K*L:=Nat.mul_pos (pow_pos (by norm_num:0 < 2) k) (pow_pos (by norm_num:0 < 2) s)
          exact_mod_cast this
        have hΔH:Δ<=(H:E):=div_le_self hH_pos.le hKL_ge1;have hHP_R:(H:E)<=4*(P:E):=by exact_mod_cast hHP
        have h4P:4*(P:E)<=(P:E)^2:=by
          have:(4:E)<=(P:E):=by exact_mod_cast hP
          nlinarith
        have htR:(1:E)<=(t:E):=by exact_mod_cast ht1
        nlinarith [sq_nonneg (P:E)]
      have:(P:E)^2*(u:E)<=20*(P:E)^2*(t:E):=by linarith [zMq (sq_nonneg (P:E)) (zQg t)]
      have huR:(u:E)<=20*(t:E):=by nlinarith [sq_pos_of_pos hP_pos]
      exact_mod_cast huR
    exact ⟨(t,u),ht1,ht_le,hu1,hu_le,hdiff_lt⟩
   let tuOf:(ℕ × ℕ)->ℕ × ℕ:=fun p=>if h:p∈Llay s then Classical.choose (hex_tu p h) else (1,1)
   have htu_spec:∀ p∈Llay s,1<=(tuOf p).1/\(tuOf p).1<=Tmax/\1<=(tuOf p).2/\(tuOf p).2<=20*(tuOf p).1 ∧
      |((p.1:E)^2*((tuOf p).1:E)-(p.2:E)^2*((tuOf p).2:E))| < Δ:=by
    intro p hp;simp only [tuOf,hp,↓reduceDIte];exact Classical.choose_spec (hex_tu p hp)
   let TUset:Finset (ℕ × ℕ) :=(zQd 1 Tmax).biUnion (fun t=>(zQd 1 (20*t)).image (fun u=>(t,u)))
   have hfib_tu:∀ tu∈TUset,(((Llay s).filter (fun p=>tuOf p=tu)).card:E)<=1+16*Δ/(tu.1:E):=by
    intro tu htu;rcases zQk.mp htu with ⟨t0,ht0,htu_img⟩;rcases zQc.mp htu_img with ⟨u0,hu0,rfl⟩;dsimp only;have ht0_pos:(0:E) < (t0:E):=by exact_mod_cast (zQf.mp ht0).1
    let F:=(Llay s).filter (fun p=>tuOf p=(t0,u0));let α0:E:=Real.sqrt ((u0:E)/(t0:E))
    have hF_bd:∀ p∈F,|(p.1:E)/(p.2:E)-α0| ≤ 2*Δ/((P:E)^2*(t0:E)):=by
      intro p hp;rcases zMj.mp hp with ⟨hp_L,htu_eq⟩;have hsp:=htu_spec p hp_L;rw [htu_eq] at hsp;have hp_PP:=(zMj.mp (zMj.mp hp_L).1).1;have hp_prod:=zMk.mp (zMj.mp hp_PP).1;have hp1_ico:=zQe.mp hp_prod.1
      have hp2_ico:=zQe.mp hp_prod.2;have hp1_pos:(0:E) < (p.1:E):=by exact_mod_cast (show 0 < p.1 by omega)
      have hp2_pos:(0:E) < (p.2:E):=by exact_mod_cast (show 0 < p.2 by omega)
      have hsum_ge:(1/2:E)<=(p.1:E)/(p.2:E)+α0:=by
        have h1:(1/2:E)<=(p.1:E)/(p.2:E):=by
          rw [div_le_div_iff₀ (by norm_num) hp2_pos];have h1':(P:E)<=(p.1:E):=by exact_mod_cast hp1_ico.1
          have h2':(p.2:E)<=2*(P:E):=by exact_mod_cast hp2_ico.2.le
          linarith
        linarith [zQav ((u0:E)/(t0:E))]
      have hdiff_sq:((p.1:E)/(p.2:E)-α0)*((p.1:E)/(p.2:E)+α0) = ((p.1:E)^2*(t0:E)-(p.2:E)^2*(u0:E))/((p.2:E)^2*(t0:E)):=by
        have hsq:α0^2=(u0:E)/(t0:E):=Real.sq_sqrt (by positivity);have h1:((p.1:E)/(p.2:E)-α0)*((p.1:E)/(p.2:E)+α0) = ((p.1:E)/(p.2:E))^2-α0^2:=by ring
        rw [h1,hsq];field_simp [hp2_pos.ne',ht0_pos.ne']
      have hmul_abs:|(p.1:E)/(p.2:E)-α0| * ((p.1:E)/(p.2:E)+α0) ≤ Δ/((P:E)^2*(t0:E)):=by
        dsimp only at hsp;rw [← abs_of_pos (by linarith:0 < (p.1:E)/(p.2:E)+α0),← abs_mul,hdiff_sq,abs_div,abs_of_pos (mul_pos (sq_pos_of_pos hp2_pos) ht0_pos)]
        have hden:(P:E)^2*(t0:E)<=(p.2:E)^2*(t0:E) :=zMb (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ico.1) 2) ht0_pos.le;exact div_le_div₀ (by positivity) hsp.2.2.2.2.le (by positivity) hden
      have hhalf:(1/2:E) * |(p.1:E)/(p.2:E)-α0| ≤ Δ/((P:E)^2*(t0:E)):=by
        calc
          (1/2:E) * |(p.1:E)/(p.2:E)-α0|
            = |(p.1:E)/(p.2:E)-α0| * (1/2):=mul_comm _ _
          _ <= |(p.1:E)/(p.2:E)-α0| * ((p.1:E)/(p.2:E)+α0) :=zMa hsum_ge (abs_nonneg _)
          _ <= Δ/((P:E)^2*(t0:E)):=hmul_abs
      have h2Δ:2*Δ/((P:E)^2*(t0:E))=2*(Δ/((P:E)^2*(t0:E))):=by ring
      linarith
    have hF_sep:∀ p1∈F,∀ p2∈F,p1≠p2 → 1/(4*(P:E)^2) ≤ |(p1.1:E)/(p1.2:E)-(p2.1:E)/(p2.2:E)|:=by
      intro p1 hp1 p2 hp2 hne;have hfl1:=zMj.mp (zMj.mp (zMj.mp (zMj.mp hp1).1).1).1;have hfl2:=zMj.mp (zMj.mp (zMj.mp (zMj.mp hp2).1).1).1;have hp12_ico:=zQe.mp (zMk.mp hfl1.1).2
      have hp22_ico:=zQe.mp (zMk.mp hfl2.1).2
      have hnum_ne:(p1.1:ℤ)*(p2.2:ℤ)-(p2.1:ℤ)*(p1.2:ℤ)≠0:=by
        intro h0;have heqN:p1.1*p2.2=p2.1*p1.2:=by exact_mod_cast (sub_eq_zero.mp h0)
        have hd1:p1.1∣p2.1*p1.2:=⟨p2.2,by linarith⟩;rcases hfl1.2.1.dvd_mul.mp hd1 with h11 | h12
        ·
          have hp1_eq:p1.1=p2.1:=(Nat.prime_dvd_prime_iff_eq hfl1.2.1 hfl2.2.1).mp h11
          have hp2_eq:p1.2=p2.2:=by
           rw [hp1_eq] at heqN;exact (mul_left_cancel₀ hfl2.2.1.ne_zero heqN).symm
          exact hne (Prod.ext hp1_eq hp2_eq)
        · exact hfl1.2.2.2 ((Nat.prime_dvd_prime_iff_eq hfl1.2.1 hfl1.2.2.1).mp h12)
      have hnum_ge1:(1:E) ≤ |(p1.1:E)*(p2.2:E)-(p2.1:E)*(p1.2:E)|:=by exact_mod_cast zQap hnum_ne
      have hp12_pos:(0:E) < (p1.2:E):=by exact_mod_cast hfl1.2.2.1.pos
      have hp22_pos:(0:E) < (p2.2:E):=by exact_mod_cast hfl2.2.2.1.pos
      have heq:(p1.1:E)/(p1.2:E)-(p2.1:E)/(p2.2:E) = ((p1.1:E)*(p2.2:E)-(p2.1:E)*(p1.2:E))/((p1.2:E)*(p2.2:E)):=by field_simp [hp12_pos.ne',hp22_pos.ne']
      rw [heq,abs_div,abs_of_pos (mul_pos hp12_pos hp22_pos)]
      have hden:(p1.2:E)*(p2.2:E)<=4*(P:E)^2:=by
        have h1:(p1.2:E)<=2*(P:E):=by exact_mod_cast hp12_ico.2.le
        have h2:(p2.2:E)<=2*(P:E):=by exact_mod_cast hp22_ico.2.le
        calc
          _ <= (2*(P:E))*(2*(P:E)):=mul_le_mul h1 h2 hp22_pos.le (by positivity)
          _ = 4*(P:E)^2:=by ring
      exact div_le_div₀ (by norm_num) hnum_ge1 (mul_pos hp12_pos hp22_pos) hden
    have hsep:=zZak F (fun p=>(p.1:E)/(p.2:E))
      (by positivity) (by positivity) hF_bd hF_sep
    have hrew:1+2*(2*Δ/((P:E)^2*(t0:E)))/(1/(4*(P:E)^2)) = 1+16*Δ/(t0:E):=by field_simp [hP_pos.ne',ht0_pos.ne'];ring
    linarith
   have hpart:(Llay s).card=∑ tu∈TUset,((Llay s).filter (fun p=>tuOf p=tu)).card:=by
    rw [← card_biUnion]
    ·
      congr 1;ext p;simp only [zQk,zMj];constructor
      ·
        intro hp;have hsp:=htu_spec p hp;refine ⟨tuOf p,?_,hp,rfl⟩;exact zQk.mpr ⟨(tuOf p).1,zQf.mpr ⟨hsp.1,hsp.2.1⟩,zQc.mpr ⟨(tuOf p).2,zQf.mpr ⟨hsp.2.2.1,hsp.2.2.2.1⟩,Prod.mk.eta⟩⟩
      · rintro ⟨_,_,hp,_⟩;exact hp
    ·
      intro a _ b _ hne;dsimp only [zQQ];rw [zQt];intro p h1 h2;exact hne ((zMj.mp h1).2.symm.trans (zMj.mp h2).2)
   have hsum_TU:∑ tu∈TUset,(1+16*Δ/(tu.1:E)) ≤ 20*(Tmax:E)^2+320*(Tmax:E)*Δ:=by
    have hdisj:zQba (↑(zQd 1 Tmax):Set ℕ)
        (fun t=>(zQd 1 (20*t)).image (fun u=>(t,u))):=by
      intro t1 _ t2 _ hne;dsimp only [zQQ];rw [zQt];intro x hx1 hx2;rcases zQc.mp hx1 with ⟨u1,_,rfl⟩;rcases zQc.mp hx2 with ⟨u2,_,heq⟩;exact hne (congrArg Prod.fst heq).symm
    rw [zQbn hdisj]
    have hinner:∀ t∈zQd 1 Tmax,∑ tu∈(zQd 1 (20*t)).image (fun u=>(t,u)),(1+16*Δ/(tu.1:E)) = 20*(t:E)+320*Δ:=by
      intro t ht;have ht_pos:(0:E) < (t:E):=by exact_mod_cast (zQf.mp ht).1
      rw [zQbd (fun a _ b _ h=>(Prod.mk.inj h).2)];simp only [sum_const,zQaY,zQao,nsmul_eq_mul];push_cast;field_simp [ht_pos.ne'];ring
    rw [zMi rfl hinner,sum_add_distrib]
    have hs1:∑ t∈zQd 1 Tmax,(20*(t:E))<=20*(Tmax:E)^2:=by
      calc
        _ <= ∑ _t∈zQd 1 Tmax,(20*(Tmax:E)):=by
          apply zMl;intro t ht
          have:(t:E)<=(Tmax:E):=by exact_mod_cast (zQf.mp ht).2
          linarith
        _ = ((zQd 1 Tmax).card:E)*(20*(Tmax:E)):=by simp
        _ = 20*(Tmax:E)^2:=by rw [zQaY];simp only [zQao];ring
    have hs2:∑ _t∈zQd 1 Tmax,(320*Δ)=320*(Tmax:E)*Δ:=by simp only [sum_const,zQaY,zQao,nsmul_eq_mul];ring
    linarith
   have hTmax_le:(Tmax:E)<=2*(N:E)/((K:E)*(L:E)*(P:E)^2):=by
    rw [le_div_iff₀ (by positivity)]
    have:Tmax*(K*L*P^2)<=2*N:=zQaA (2*N) (K*L*P^2)
    exact_mod_cast this
   have hKL_cast:(K:E)*(L:E)=(2:E)^k*(2:E)^s:=by dsimp [K,L];push_cast;rfl
   calc
    ((Llay s).card:E)=∑ tu∈TUset,(((Llay s).filter (fun p=>tuOf p=tu)).card:E):=by rw [hpart,zQai]
    _ <= ∑ tu∈TUset,(1+16*Δ/(tu.1:E)):=zMl hfib_tu
    _ <= 20*(Tmax:E)^2+320*(Tmax:E)*Δ:=hsum_TU
    _ <= 20*(2*(N:E)/((K:E)*(L:E)*(P:E)^2))^2 + 320*(2*(N:E)/((K:E)*(L:E)*(P:E)^2))*((H:E)/((K:E)*(L:E))):=by
      have:=pow_le_pow_left₀ (zQg Tmax) hTmax_le 2
      dsimp [Δ];gcongr
    _ = 80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4) + 640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2):=by rw [hKL_cast];ring
  have hLlay_bal:∀ s∈zQa B2,12*(H:E)*(2:E)^s*((Llay s).card:E) ≤ 52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E) + 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
   intro s hs
   have htriv:((Llay s).card:E)<=(P:E)^2 := (by exact_mod_cast ((zQm _ _).trans (zQm _ _)) :
      ((Llay s).card:E)<=(PrimePairs.card:E)).trans hPP_card
   have hbd:=hLlay_bound s hs;let X1:E:=80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4);let X2:E:=640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2)
   have hmin_sum:((Llay s).card:E)<=min ((P:E)^2) X1+min ((P:E)^2) X2:=by
    have h1:min ((P:E)^2) (X1+X2)<=min ((P:E)^2) X1+min ((P:E)^2) X2:=by
      rcases le_total ((P:E)^2) X1 with h1 | h1 <;> rcases le_total ((P:E)^2) X2 with h2 | h2
      · rw [min_eq_left h1,min_eq_left h2];linarith [min_le_left ((P:E)^2) (X1+X2),sq_nonneg (P:E)]
      · rw [min_eq_left h1,min_eq_right h2];linarith [min_le_left ((P:E)^2) (X1+X2),show 0<=X2 by positivity]
      · rw [min_eq_right h1,min_eq_left h2];linarith [min_le_left ((P:E)^2) (X1+X2),show 0<=X1 by positivity]
      · rw [min_eq_right h1,min_eq_right h2];exact min_le_right _ _
    exact (le_min htriv hbd).trans h1
   have hK_pos:(0:E) < (2:E)^k:=by positivity
   have hL_pos:(0:E) < (2:E)^s:=by positivity
   have hm1:min ((P:E)^2) X1<=(80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E)):=by
    have h:=zZas (A:=(P:E)^2) (B:=X1) (θ:=2/3)
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hA:((P:E)^2)^(2/3:E)=(P:E)^(4/3:E):=by rw [← zMf (P:E) 2,← rpow_mul hP_pos.le];norm_num
    have hB:X1^(1-2/3:E)=(80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))*(P:E)^(-(4/3:E)):=by
      dsimp [X1];norm_num
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),← zMf (N:E) 2,← rpow_mul hN_pos.le,← zMf ((2:E)^k) 2,← rpow_mul hK_pos.le,← zMf ((2:E)^s) 2,← rpow_mul hL_pos.le,← zMf (P:E) 4,← rpow_mul hP_pos.le]
      norm_num;rw [div_eq_mul_inv,mul_inv,mul_inv,← rpow_neg hK_pos.le,← rpow_neg hL_pos.le,← rpow_neg hP_pos.le];ring
    rw [hA,hB] at h;have hPc:(P:E)^(4/3:E)*(P:E)^(-(4/3:E))=1:=by rw [← zMg hP_pos];simp
    have hre:(P:E)^(4/3:E)*((80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))*(P:E)^(-(4/3:E))) = (80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E)):=by
      calc
        _ = (80:E)^(1/3:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s)^(-(2/3:E))*((P:E)^(4/3:E)*(P:E)^(-(4/3:E))):=by ring
        _ = _:=by rw [hPc,mul_one]
    rwa [hre] at h
   have hm2:min ((P:E)^2) X2<=(640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E)):=by
    have h:=zZas (A:=(P:E)^2) (B:=X2) (θ:=1/2)
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hA:((P:E)^2)^(1/2:E)=(P:E):=by rw [← zMf (P:E) 2,← rpow_mul hP_pos.le];norm_num
    have hB:X2^(1-1/2:E)=(640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*(P:E)⁻¹:=by
      dsimp [X2];norm_num
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) hH_pos.le,mul_rpow (by norm_num) hN_pos.le,mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),← zMf ((2:E)^k) 2,← rpow_mul hK_pos.le,← zMf ((2:E)^s) 2,← rpow_mul hL_pos.le,← zMf (P:E) 2,← rpow_mul hP_pos.le]
      norm_num;rw [div_eq_mul_inv,mul_inv,mul_inv,zQbq,zQbq];ring
    rw [hA,hB] at h;have hPc:(P:E)*(P:E)⁻¹=1:=mul_inv_cancel₀ hP_pos.ne'
    have hre:(P:E)*((640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*(P:E)⁻¹) = (640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E)):=by
      calc
        _ = (640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*((P:E)*(P:E)⁻¹):=by ring
        _ = _:=by rw [hPc,mul_one]
    rwa [hre] at h
   have h80:12*(80:E)^(1/3:E)<=52:=by
    have hle:(80:E)<=(52/12:E)^3:=by norm_num
    have hrp:=rpow_le_rpow (by norm_num) hle (by norm_num:(0:E)<=1/3);rw [← zMf (52/12:E) 3,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;linarith
   have h640:12*(640:E)^(1/2:E)<=310:=by
    have hle:(640:E)<=(310/12:E)^2:=by norm_num
    have hrp:=rpow_le_rpow (by norm_num) hle (by norm_num:(0:E)<=1/2);rw [← zMf (310/12:E) 2,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;linarith
   have hL13:(2:E)^s*((2:E)^s)^(-(2/3:E))=((2:E)^s)^(1/3:E):=by
    conv_lhs=>arg 1;rw [← rpow_one ((2:E)^s)]
    rw [← zMg hL_pos];norm_num
   have hL0:(2:E)^s*((2:E)^s)^(-(1:E))=1:=by rw [zQbq];exact mul_inv_cancel₀ hL_pos.ne'
   have hH32:(H:E)*(H:E)^(1/2:E)=(H:E)^(3/2:E):=by
    conv_lhs=>arg 1;rw [← rpow_one (H:E)]
    rw [← zMg hH_pos];norm_num
   have ht1:12*(H:E)*(2:E)^s*min ((P:E)^2) X1 ≤ 52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E):=by
    calc
      _ <= 12*(H:E)*(2:E)^s*((80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))) :=zMa hm1 (by positivity)
      _ = (12*(80:E)^(1/3:E))*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s*((2:E)^s)^(-(2/3:E)))):=by ring
      _ = (12*(80:E)^(1/3:E))*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s)^(1/3:E)):=by rw [hL13]
      _ <= 52*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E)) :=zMb h80 (by positivity)
      _ = _:=by ring
   have ht2:12*(H:E)*(2:E)^s*min ((P:E)^2) X2 ≤ 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
    calc
      _ <= 12*(H:E)*(2:E)^s*((640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))) :=zMa hm2 (by positivity)
      _ = (12*(640:E)^(1/2:E))*(((H:E)*(H:E)^(1/2:E))*(N:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s*((2:E)^s)^(-(1:E)))):=by ring
      _ = (12*(640:E)^(1/2:E))*((H:E)^(3/2:E)*(N:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*1):=by rw [hH32,hL0]
      _ <= 310*((H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))):=by rw [mul_one];exact zMb h640 (by positivity)
      _ = _:=by ring
   have hmul:=zMa hmin_sum (by positivity:(0:E)<=12*(H:E)*(2:E)^s);linarith
  have h2s_le:∀ s∈zQa B2,(2:E)^s<=(D':E):=by
   intro s hs;have hs':s<=Nat.log 2 D':=by have:=zQh.mp hs;dsimp [B2] at this;omega
   have h1:2^s<=2^(Nat.log 2 D'):=zQU (by norm_num) hs';have h2:2^(Nat.log 2 D')<=D':=zQK 2 (by omega);exact_mod_cast h1.trans h2
  have hsum_L13:∑ s∈zQa B2,((2:E)^s)^(1/3:E)<=5*(D':E)^(1/3:E):=by
   have h:=zZch hD'_pos (by norm_num:(0:E) < 1/3) h2s_le
   have hc:1/(1-(2:E)^(-(1/3:E)))<=5:=by
    have h2:(2:E)^(-(1/3:E))<=4/5:=by
      rw [rpow_neg (by norm_num)]
      have hle:(5/4:E)<=(2:E)^(1/3:E):=by
        have h3:(5/4:E)^3<=(2:E):=by norm_num
        have hrp:=rpow_le_rpow (by positivity) h3 (by norm_num:(0:E)<=1/3);rw [← zMf (5/4:E) 3,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
      have hinv:=inv_anti₀ (by norm_num:(0:E) < 5/4) hle;norm_num at hinv;exact hinv
    have hpos:0 < 1-(2:E)^(-(1/3:E)):=by linarith
    rw [div_le_iff₀ hpos];linarith
   exact h.trans (zMb hc (by positivity))
  have hB2_le:(B2:E)<=3*(D':E)^(1/3:E):=by
   have h1:∀ m:ℕ,(m+1:E)<=3*((2:E)^m)^(1/3:E):=by
    intro m
    have hpow:((m+1:ℕ):E)^3<=27*(2:E)^m:=by
      have hnat:(m+1)^3<=27*2^m:=by
        induction m with
        | zero=>norm_num
        | succ n ih =>
          by_cases hn:n<=2
          · interval_cases n <;> norm_num
          ·
           have hn3:3<=n:=by omega
           have hstep:(n+2)^3<=2*(n+1)^3:=by
            have h1:(n+1)^3=n^3+3*n^2+3*n+1:=by ring
            have h2:(n+2)^3=n^3+6*n^2+12*n+8:=by ring
            have h3:3*n^2<=n^3:=by nlinarith
            have h4:9*n+7<=3*n^2+3*n+1:=by nlinarith
            omega
           calc
            (n+2)^3<=2*(n+1)^3:=hstep
            _ <= 2*(27*2^n):=zQE 2 ih
            _ = 27*2^(n+1):=by rw [pow_succ];ring
      exact_mod_cast hnat
    have hrp:=rpow_le_rpow (by positivity) hpow (by norm_num:(0:E)<=1/3);rw [← zMf _ 3,← rpow_mul (by positivity),mul_rpow (by norm_num) (by positivity)] at hrp;norm_num at hrp;exact hrp
   have h2:=h1 (Nat.log 2 D');have h3:((2:E)^(Nat.log 2 D'))^(1/3:E)<=(D':E)^(1/3:E) :=rpow_le_rpow (by positivity) (by exact_mod_cast zQK 2 (by omega)) (by norm_num);have hB2_eq:(B2:E)=(Nat.log 2 D':E)+1:=by dsimp [B2];push_cast;rfl
   linarith
  calc
   6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E)
      ≤ 6*(H:E)*∑ s∈zQa B2,(2*(2:E)^s*((Llay s).card:E)) :=
    zMa hPP1_layers (by positivity)
   _ = ∑ s∈zQa B2,(12*(H:E)*(2:E)^s*((Llay s).card:E)):=by rw [zQz];apply zMi rfl;intro s _;ring
   _ <= ∑ s∈zQa B2,(52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E) + 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) :=zMl hLlay_bal
   _ = (52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))) * (∑ s∈zQa B2,((2:E)^s)^(1/3:E)) + (B2:E)*(310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))):=by rw [sum_add_distrib,← zQz,sum_const,card_range,nsmul_eq_mul]
   _ <= (52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)))*(5*(D':E)^(1/3:E)) + (3*(D':E)^(1/3:E))*(310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) := add_le_add (zMa hsum_L13 (by positivity))
             (zMb hB2_le (by positivity))
   _ <= 260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
    have:0<=(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by positivity
    linarith
 have hS1a:∑ k∈zQa B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)) ≤ 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
  have hgeom23:∑ k∈zQa B1,((2:E)^k)^(-(2/3:E))<=3:=by
   have h:=zZK B1 (α:=2/3) (by norm_num)
   have hc:1/(1-(2:E)^(-(2/3:E)))<=3:=by
    have h2:(2:E)^(-(2/3:E))<=2/3:=by
      rw [rpow_neg (by norm_num)]
      have hle:(3/2:E)<=(2:E)^(2/3:E):=by
        have h3:(3/2:E)^3<=(2:E)^2:=by norm_num
        have hrp:=rpow_le_rpow (by positivity) h3 (by norm_num:(0:E)<=1/3);rw [← zMf (3/2:E) 3,← rpow_mul (by norm_num),← zMf (2:E) 2,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
      have hinv:=inv_anti₀ (by norm_num:(0:E) < 3/2) hle;norm_num at hinv;exact hinv
    have hpos:0 < 1-(2:E)^(-(2/3:E)):=by linarith
    rw [div_le_iff₀ hpos];linarith
   exact h.trans hc
  have hgeom1:∑ k∈zQa B1,((2:E)^k)^(-(1:E))<=2:=by
   have h:=zZK B1 (α:=1) (by norm_num);norm_num at h;exact h
  calc
   _ <= ∑ k∈zQa B1,(260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) :=zMl hS1a_k
   _ = (260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)) * (∑ k∈zQa B1,((2:E)^k)^(-(2/3:E))) + (950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)) * (∑ k∈zQa B1,((2:E)^k)^(-(1:E))):=by rw [sum_add_distrib,← zQz,← zQz]
   _ <= (260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))*3 + (950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))*2 := add_le_add (zMa hgeom23 (by positivity))
             (zMa hgeom1 (by positivity))
   _ <= 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
    have h1:0<=(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E):=by positivity
    have h2:0<=(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by positivity
    linarith
 have hsum_comb:∑ k∈zQa B1,(2*(2:E)^k*((T1 k).card:E)) ≤ (∑ k∈zQa B1,2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))) +
   (∑ k∈zQa B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E))):=by
  rw [← sum_add_distrib];exact zMl hT1_bound
 linarith
theorem zZcq {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P)
  (hHP:H<=4*P) (hD:1<=D) (hDH:D<=H) (hD':1<=D') :
  (zZn N H P D D':E) ≤ 6000*(N:E)*(H:E)^2/(P:E)^3 + 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
     (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)) +
   300*(N:E)^(3/5:E)*(H:E)^(6/5:E) +
   800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) +
   2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
 classical
 let R3:=(zZh P).filter (fun t=>zZaz (zZa N H P D D' t));let R2:=(zZh P).filter (fun t=>zZbg (zZa N H P D D' t));let R1:=(zZh P).filter (fun t=>zZbZ (zZa N H P D D' t))
 let R0:=(zZh P).filter (fun t=>zZa N H P D D' t=∅)
 have hpart:(zZn N H P D D':E) = (∑ t∈R3,((zZa N H P D D' t).card:E)) + (∑ t∈R2,((zZa N H P D D' t).card:E)) + (∑ t∈R1,((zZa N H P D D' t).card:E)):=by
  unfold zZn;rw [zQai]
  have h1:=(zQA (zZh P)
   (fun t=>zZaz (zZa N H P D D' t))
   (fun t=>((zZa N H P D D' t).card:E))).symm
  let Rest1:=(zZh P).filter (fun t=>¬ zZaz (zZa N H P D D' t))
  have h2:=(zQA Rest1
   (fun t=>zZbg (zZa N H P D D' t))
   (fun t=>((zZa N H P D D' t).card:E))).symm
  let Rest2:=Rest1.filter (fun t=>¬ zZbg (zZa N H P D D' t))
  have hR2_eq:Rest1.filter (fun t=>zZbg (zZa N H P D D' t))=R2:=by
   ext t;simp only [Rest1,R2,zMj];constructor
   · rintro ⟨⟨ht,_⟩,h2⟩;exact ⟨ht,h2⟩
   · rintro ⟨ht,h2⟩;exact ⟨⟨ht,h2.1⟩,h2⟩
  have hRest2_eq:∑ t∈Rest2,((zZa N H P D D' t).card:E) = ∑ t∈R1,((zZa N H P D D' t).card:E):=by
   have h3:=(zQA Rest2
    (fun t=>(zZa N H P D D' t).Nonempty)
    (fun t=>((zZa N H P D D' t).card:E))).symm
   have hR1_eq:Rest2.filter (fun t=>(zZa N H P D D' t).Nonempty)=R1:=by
    ext t;simp only [Rest2,Rest1,R1,zMj];dsimp only [zZbZ];tauto
   have hemp0:∑ t∈Rest2.filter (fun t=>¬ (zZa N H P D D' t).Nonempty),((zZa N H P D D' t).card:E)=0:=by
    apply zQaW;intro t ht;have hemp:=zQq.mp (zMj.mp ht).2;rw [hemp,zQV,zQal]
   rw [h3,hR1_eq,hemp0,add_zero]
  rw [h1,h2,hR2_eq,hRest2_eq];ring
 have h3:=zZcb (D:=D) (D':=D') hN hH (by omega:1<=P);have h2:=zZcc (D:=D) (D':=D') hN hH hP hHP;have h1:=zZcd hN hH hP hHP hD hDH hD';linarith
end
section
open Classical
lemma zZbG {H:ℕ} (hH:1<=H) {β:E} (hβ:0 < β) :
  ((Nat.log 2 H+1:ℕ):E)<=(2/β+1)*(H:E)^β:=by
 have hHR:(1:E)<=(H:E):=by exact_mod_cast hH
 have hH_pos:(0:E) < (H:E):=by linarith
 have hpow:((2:E)^(Nat.log 2 H))<=(H:E):=by exact_mod_cast zQK 2 (by omega)
 have hlog_pow:((Nat.log 2 H:ℕ):E)*Real.log 2<=Real.log (H:E):=by
  have h1:=log_le_log (by positivity) hpow;rwa [log_pow] at h1
 have hlog2_gt:(1/2:E) < Real.log 2:=by linarith [log_two_gt_d9]
 have hlogH_le:Real.log (H:E)<=(H:E)^β/β:=by
  have h1:Real.log ((H:E)^β)<=(H:E)^β-1 :=log_le_sub_one_of_pos (rpow_pos_of_pos hH_pos β);rw [log_rpow hH_pos] at h1;rw [le_div_iff₀ hβ];linarith
 have hlog_nat_le:((Nat.log 2 H:ℕ):E)<=(2/β)*(H:E)^β:=by
  have h1:((Nat.log 2 H:ℕ):E)*(1/2)<=(H:E)^β/β:=by
   have hnn:(0:E)<=((Nat.log 2 H:ℕ):E):=zQg _
   have:=zMa hlog2_gt.le hnn
   linarith
  have h2:(2/β)*(H:E)^β=2*((H:E)^β/β):=by ring
  linarith
 have hH_rpow_ge1:(1:E)<=(H:E)^β:=one_le_rpow hHR hβ.le;push_cast;linarith
lemma zZad {C α:E} (hC:0 < C) (hα:0 < α) (m:ℕ) :
  ∃ H₀:ℕ,1000<=H₀/\∀ H:ℕ,H₀<=H → C*((Nat.log 2 H+1:ℕ):E)^m<=(H:E)^α:=by
 let β:E:=α/(2*((m:E)+1));have hβ_pos:0 < β:=by positivity
 let K:E:=C*(2/β+1)^m;have hK_pos:0 < K:=by positivity
 let H₀:ℕ:=max 1000 (⌈K^(2/α)⌉₊+1);refine ⟨H₀,zMm _ _,?_⟩;intro H hH;have hH_ge1:1<=H:=by omega
 have hHR_ge1:(1:E)<=(H:E):=by exact_mod_cast hH_ge1
 have hH_pos:(0:E) < (H:E):=by linarith
 have hH_ge_K:K^(2/α)<=(H:E):=by
  have h1:(⌈K^(2/α)⌉₊:E)<=(H:E):=by exact_mod_cast (le_trans (by omega) hH)
  exact (zQax _).trans h1
 have hK_le_Hhalf:K<=(H:E)^(α/2):=by
  have hrp:=rpow_le_rpow (by positivity) hH_ge_K (by positivity:(0:E)<=α/2);rw [← rpow_mul hK_pos.le] at hrp;have hmul:(2/α)*(α/2)=1:=by field_simp [hα.ne']
  rwa [hmul,rpow_one] at hrp
 have hlog:=zZbG hH_ge1 hβ_pos;have hpow:=pow_le_pow_left₀ (zQg _) hlog m;rw [mul_pow,← zMf ((H:E)^β) m,← rpow_mul hH_pos.le] at hpow
 have hmβ_le:β*(m:E)<=α/2:=by
  dsimp [β];rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 have hH_mβ:(H:E)^(β*(m:E))<=(H:E)^(α/2) :=zMe hHR_ge1 hmβ_le
 calc
  C*((Nat.log 2 H+1:ℕ):E)^m
    ≤ C*((2/β+1)^m*(H:E)^(β*(m:E))) :=
   zMa hpow hC.le
  _ = K*(H:E)^(β*(m:E)):=by dsimp [K];ring
  _ <= (H:E)^(α/2)*(H:E)^(α/2) :=mul_le_mul hK_le_Hhalf hH_mβ (by positivity) (by positivity)
  _ = (H:E)^α:=by rw [← zMg hH_pos];congr 1;ring
lemma zZaV (a b:ℕ) (ha:2<=a) :
  ∑ n∈zQd a b,(1:E)/(n:E)^2<=1/((a:E)-1):=by
 have ha1_pos:(0:E) < (a:E)-1:=by
  have:(2:E)<=(a:E):=by exact_mod_cast ha
  linarith
 by_cases hab:a<=b
 ·
  have hstep:∀ n∈zQd a b,(1:E)/(n:E)^2<=1/((n:E)-1)-1/(n:E):=by
   intro n hn;have hn_ge:a<=n:=(zQf.mp hn).1;have hn2:(2:E)<=(n:E):=by exact_mod_cast (le_trans ha hn_ge)
   have hn_pos:(0:E) < (n:E):=by linarith
   have hn1_pos:(0:E) < (n:E)-1:=by linarith
   have hrhs:1/((n:E)-1)-1/(n:E)=1/(((n:E)-1)*(n:E)):=by field_simp [hn1_pos.ne',hn_pos.ne'];ring
   rw [hrhs];exact zMc (by norm_num) (by positivity) (by nlinarith)
  have htele:∀ m:ℕ,a<=m → ∑ n∈zQd a m,(1/((n:E)-1)-1/(n:E)) = 1/((a:E)-1)-1/(m:E):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>simp
   | succ k hk ih =>
    have hIcc:zQd a (k+1)=insert (k+1) (zQd a k):=by ext x;simp only [zQf,zQat];omega
    rw [hIcc,Finset.sum_insert (by simp),ih];push_cast;ring
  calc
   ∑ n∈zQd a b,(1:E)/(n:E)^2
     ≤ ∑ n∈zQd a b,(1/((n:E)-1)-1/(n:E)):=zMl hstep
   _ = 1/((a:E)-1)-1/(b:E):=htele b hab
   _ <= 1/((a:E)-1):=by linarith [show (0:E)<=1/(b:E) by positivity]
 ·
  have hemp:zQd a b=∅:=Finset.Icc_eq_empty hab;rw [hemp,zQaG];positivity
lemma zZce (a b:ℕ) (ha:2<=a) :
  ∑ n∈zQd a b,(1:E)/(n:E)^3<=1/((a:E)-1)^2:=by
 have ha1_pos:(0:E) < (a:E)-1:=by
  have:(2:E)<=(a:E):=by exact_mod_cast ha
  linarith
 calc
  ∑ n∈zQd a b,(1:E)/(n:E)^3
    ≤ ∑ n∈zQd a b,(1/((a:E)-1))*((1:E)/(n:E)^2):=by
   apply zMl;intro n hn;have hn_ge:(a:E)<=(n:E):=by exact_mod_cast (zQf.mp hn).1
   have hn_pos:(0:E) < (n:E):=by linarith
   have h1:(1:E)/(n:E)<=1/((a:E)-1) :=zMc (by norm_num) ha1_pos (by linarith);have h2:(1:E)/(n:E)^3=(1/(n:E))*(1/(n:E)^2):=by ring
   rw [h2];exact zMb h1 (by positivity)
  _ = (1/((a:E)-1))*∑ n∈zQd a b,(1:E)/(n:E)^2:=(zQz _ _ _).symm
  _ <= (1/((a:E)-1))*(1/((a:E)-1)) :=zMa (zZaV a b ha) (by positivity)
  _ = 1/((a:E)-1)^2:=by rw [one_div_mul_one_div,sq]
noncomputable def zZah (N H:ℕ):Finset ℕ :=(zQx (N/2) N).filter (fun v=>∀ j∈zQs 0 H,¬ Squarefree (v+j))
noncomputable def zZr (N H P₁:ℕ):Finset ℕ := (zQx (N/2) N).filter (fun v =>
  ∃ j∈zQs 0 H,∃ p,P₁<=p/\Nat.Prime p/\p^2∣v+j)
lemma zZbQ {N H P₁:ℕ} (hP₁:2<=P₁) (hHN:H<=N) :
  ((zZr N H P₁).card:E)<=4*(N:E)*(H:E)/(P₁:E):=by
 let cover:Finset ℕ:=(zQd P₁ (2*N)).biUnion (fun p =>
  (zQd 1 (2*N/p^2)).biUnion (fun m =>
   (zQs 0 H).image (fun j=>p^2*m-j)))
 have hsub:zZr N H P₁⊆cover:=by
  intro v hv;rcases zMj.mp hv with ⟨hv_ico,j,hj_ioo,p,hp_ge,hp_pr,m,hm⟩;have hv_lt:v < N:=(zQe.mp hv_ico).2;have hj_bounds:=zQp.mp hj_ioo
  have hp_sq_le:p^2<=2*N:=by
   have hm_pos:1<=m:=by
    by_contra h0;push Not at h0
    have hm0:m=0:=zQak.mp h0;rw [hm0,mul_zero] at hm;omega
   have h1:p^2<=p^2*m:=zQaT _ hm_pos;omega
  have hp_le:p<=2*N:=le_trans (Nat.le_self_pow (by norm_num) p) hp_sq_le
  have hm_pos:1<=m:=by
   by_contra h0;push Not at h0
   have hm0:m=0:=zQak.mp h0;rw [hm0,mul_zero] at hm;omega
  have hm_le:m<=2*N/p^2 :=zQX (pow_pos hp_pr.pos 2) |>.mpr (by rw [mul_comm];omega)
  refine zQk.mpr ⟨p,zQf.mpr ⟨hp_ge,hp_le⟩,zQk.mpr ⟨m,zQf.mpr ⟨hm_pos,hm_le⟩,zQc.mpr ⟨j,hj_ioo,by omega⟩⟩⟩
 have hcard_nat:(zZr N H P₁).card ≤ ∑ p∈zQd P₁ (2*N),(2*N/p^2)*H:=by
  calc
   (zZr N H P₁).card<=cover.card:=zQi hsub
   _ <= ∑ p∈zQd P₁ (2*N),((zQd 1 (2*N/p^2)).biUnion (fun m =>
       (zQs 0 H).image (fun j=>p^2*m-j))).card:=zQD
   _ <= ∑ p∈zQd P₁ (2*N),(2*N/p^2)*H:=by
    apply zMl;intro p _
    calc
     _ <= ∑ m∈zQd 1 (2*N/p^2),((zQs 0 H).image (fun j=>p^2*m-j)).card:=zQD
     _ <= ∑ _m∈zQd 1 (2*N/p^2),H:=by
      apply zMl;intro m _
      calc
       ((zQs 0 H).image (fun j=>p^2*m-j)).card
         ≤ (zQs 0 H).card:=card_image_le
       _ = H-1:=zQbB 0 H
       _ <= H:=Nat.sub_le H 1
     _ = (2*N/p^2)*H:=by rw [sum_const,smul_eq_mul,zQaY,zQao]
 have hcast:((zZr N H P₁).card:E) ≤ ∑ p∈zQd P₁ (2*N),(((2*N/p^2:ℕ):E)*(H:E)):=by
  have:((zZr N H P₁).card:E) ≤ ((∑ p∈zQd P₁ (2*N),(2*N/p^2)*H:ℕ):E):=by exact_mod_cast hcard_nat
  simpa [zQai,zQbx] using this
 have hP₁R:(2:E)<=(P₁:E):=by exact_mod_cast hP₁
 have hP₁_pos:(0:E) < (P₁:E):=by linarith
 have hinv_le:1/((P₁:E)-1)<=2/(P₁:E):=by rw [div_le_div_iff₀ (by linarith) hP₁_pos];linarith
 calc
  ((zZr N H P₁).card:E)
    ≤ ∑ p∈zQd P₁ (2*N),(2*(N:E)*(H:E)*((1:E)/(p:E)^2)):=by
   refine hcast.trans (zMl (fun p hp=>?_));have hp_pos:(0:E) < (p:E):=by exact_mod_cast (show 0 < p by have:=(zQf.mp hp).1;omega)
   have hdiv:((2*N/p^2:ℕ):E)<=(2*(N:E))/(p:E)^2:=by
    rw [le_div_iff₀ (pow_pos hp_pos 2)];exact_mod_cast zQaA (2*N) (p^2)
   calc
    ((2*N/p^2:ℕ):E)*(H:E)
      ≤ (2*(N:E)/(p:E)^2)*(H:E) :=
     zMb hdiv (zQg H)
    _ = 2*(N:E)*(H:E)*((1:E)/(p:E)^2):=by ring
  _ = 2*(N:E)*(H:E)*∑ p∈zQd P₁ (2*N),(1:E)/(p:E)^2 :=(zQz _ _ _).symm
  _ <= 2*(N:E)*(H:E)*(1/((P₁:E)-1)) :=zMa (zZaV P₁ (2*N) hP₁) (by positivity)
  _ <= 2*(N:E)*(H:E)*(2/(P₁:E)) :=zMa hinv_le (by positivity)
  _ = 4*(N:E)*(H:E)/(P₁:E):=by ring
noncomputable def zZs (N H P L₀:ℕ):Finset ℕ := (zQx (N/2) N).filter (fun v =>
  L₀<=((zQs 0 H).filter (fun j =>
   ∃ p∈zQx P (2*P),Nat.Prime p/\p^2∣v+j)).card)
set_option maxHeartbeats 800000 in
lemma zZap {N H P L₀ D D':ℕ}
  (_hN:1<=N) (hH:1<=H) (hHN:H<=N) (hP_sq:H<=P^2)
  (hL₀:10<=L₀) (hD:2<=D) (hD':2<=D')
  (hD_big:8*(H:E)^3/(D:E)^2<=(L₀:E)^3/8)
  (hD'_big:4*(L₀:E)*(H:E)^2/(D':E)<=(L₀:E)^3/8) :
  ((zZs N H P L₀).card:E) ≤ 4*(H:E)/(L₀:E)^3*(zZn N H P D D':E):=by
 let B:=zZs N H P L₀
 let Jv:ℕ->Finset ℕ:=fun v =>
  (zQs 0 H).filter (fun j=>∃ p∈zQx P (2*P),Nat.Prime p/\p^2∣v+j)
 have hexA:∀ v∈B,∃ A⊆Jv v,A.card=L₀:=fun v hv =>
  Finset.exists_subset_card_eq (zMj.mp hv).2
 let Av:ℕ->Finset ℕ:=fun v=>if h:v∈B then Classical.choose (hexA v h) else ∅;have hAv_sub:∀ v∈B,Av v⊆Jv v:=fun v hv=>by simp only [Av,hv,↓reduceDIte];exact (Classical.choose_spec (hexA v hv)).1
 have hAv_card:∀ v∈B,(Av v).card=L₀:=fun v hv=>by simp only [Av,hv,↓reduceDIte];exact (Classical.choose_spec (hexA v hv)).2
 let minP:ℕ->ℕ:=fun n =>
  let S:=(zQx P (2*P)).filter (fun p=>Nat.Prime p/\p^2∣n)
  if h:S.Nonempty then S.min' h else 0
 have hminP_spec:∀ n,(∃ p∈zQx P (2*P),Nat.Prime p/\p^2∣n) → zZv P (minP n) n:=by
  intro n hex;let S:=(zQx P (2*P)).filter (fun p=>Nat.Prime p/\p^2∣n)
  have hne:S.Nonempty:=by
    rcases hex with ⟨p,hp1,hp2,hp3⟩;exact ⟨p,zMj.mpr ⟨hp1,hp2,hp3⟩⟩
  have heq:minP n=S.min' hne:=dif_pos hne;rw [heq];have hmem:=zMj.mp (zQaC S hne);refine ⟨hmem.1,hmem.2.1,hmem.2.2,?_⟩;intro q hq1 hq2 hq3;exact zQR S q (zMj.mpr ⟨hq1,hq2,hq3⟩)
 let qOf:ℕ->ℕ:=fun n=>n/(minP n)^2
 have hminP_inj:∀ v∈B,∀ j1∈Av v,∀ j2∈Av v,j1≠j2->minP (v+j1)≠minP (v+j2):=by
  intro v hv j1 hj1 j2 hj2 hne heq;have hm1:=hminP_spec (v+j1) (zMj.mp (hAv_sub v hv hj1)).2;have hm2:=hminP_spec (v+j2) (zMj.mp (hAv_sub v hv hj2)).2;have hp_ge:P<=minP (v+j1):=(zQe.mp hm1.1).1
  have hp_sq_ge:H<=(minP (v+j1))^2:=hP_sq.trans (zQB hp_ge 2);have hd1:(minP (v+j1))^2∣v+j1:=hm1.2.2.1;have hd2:(minP (v+j1))^2∣v+j2:=heq ▸ hm2.2.2.1;have hj1_ioo:=zQp.mp (zMj.mp (hAv_sub v hv hj1)).1
  have hj2_ioo:=zQp.mp (zMj.mp (hAv_sub v hv hj2)).1;rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
    have hsub:(minP (v+j1))^2∣j2-j1:=by
     have:v+j2=(v+j1)+(j2-j1):=by omega
     exact (zQae hd1).mp (this ▸ hd2)
    have hle:=zQM (by omega) hsub;omega
  ·
    have hsub:(minP (v+j1))^2∣j1-j2:=by
     have:v+j1=(v+j2)+(j1-j2):=by omega
     exact (zQae hd2).mp (this ▸ hd1)
    have hle:=zQM (by omega) hsub;omega
 let Triples:ℕ->Finset (ℕ × ℕ × ℕ):=fun v =>
  (Av v×ˢAv v×ˢAv v).filter (fun x=>x.1≠x.2.1/\x.1≠x.2.2/\x.2.1≠x.2.2)
 let Good:ℕ->Finset (ℕ × ℕ × ℕ):=fun v =>
  (Triples v).filter (fun x =>
    Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))<=D ∧
    Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))<=D')
 have hGood_lb:∀ v∈B,(L₀:E)^3/4<=((Good v).card:E):=by
  intro v hv
  have hTriples_card:(Triples v).card=L₀*(L₀-1)*(L₀-2):=by
    have h1:(Triples v).card=∑ a∈Av v,∑ b∈(Av v).erase a,(((Av v).erase a).erase b).card:=by
     let F1:ℕ->Finset (ℕ × ℕ × ℕ):=fun a =>
      ((Av v).erase a).biUnion (fun b=>(((Av v).erase a).erase b).image (fun c=>(a,b,c)))
     have heq:Triples v=(Av v).biUnion F1:=by
      ext ⟨a,b,c⟩;simp only [Triples,F1,zMj,zMk,zQk,mem_erase,zQc,Prod.mk.injEq];constructor
      ·
       rintro ⟨⟨ha,hb,hc⟩,hab,hac,hbc⟩;exact ⟨a,ha,b,⟨hab.symm,hb⟩,c,⟨hbc.symm,hac.symm,hc⟩,rfl,rfl,rfl⟩
      ·
       rintro ⟨a',ha',b',⟨hba',hb'⟩,c',⟨hcb',hca',hc'⟩,rfl,rfl,rfl⟩;exact ⟨⟨ha',hb',hc'⟩,hba'.symm,hca'.symm,hcb'.symm⟩
     rw [heq,card_biUnion]
     ·
      apply zMi rfl;intro a _;rw [card_biUnion]
      ·
       apply zMi rfl;intro b _;exact zQl _ (fun c1 c2 h=>by simpa using h)
      ·
       intro b1 _ b2 _ hne;dsimp only [zQQ];rw [zQt];intro x hx1 hx2;rcases zQc.mp hx1 with ⟨c1,_,rfl⟩;rcases zQc.mp hx2 with ⟨c2,_,h⟩;exact hne (congrArg (fun p=>p.2.1) h).symm
     ·
      intro a1 _ a2 _ hne;dsimp only [zQQ];rw [zQt];intro x hx1 hx2;rcases zQk.mp hx1 with ⟨b1,_,h1⟩;rcases zQc.mp h1 with ⟨c1,_,rfl⟩;rcases zQk.mp hx2 with ⟨b2,_,h2⟩
      rcases zQc.mp h2 with ⟨c2,_,h⟩;exact hne (congrArg Prod.fst h).symm
    rw [h1];have hcardA:=hAv_card v hv
    calc
     ∑ a∈Av v,∑ b∈(Av v).erase a,(((Av v).erase a).erase b).card
       = ∑ a∈Av v,∑ _b∈(Av v).erase a,(L₀-2):=by
      apply zMi rfl;intro a ha;apply zMi rfl;intro b hb;rw [card_erase_of_mem hb,card_erase_of_mem ha,hcardA];omega
     _ = ∑ a∈Av v,(L₀-1)*(L₀-2):=by
      apply zMi rfl;intro a ha;rw [sum_const,smul_eq_mul,card_erase_of_mem ha,hcardA]
     _ = L₀*((L₀-1)*(L₀-2)):=by rw [sum_const,smul_eq_mul,hcardA]
     _ = L₀*(L₀-1)*(L₀-2):=by ring
  have hTriples_ge:(L₀:E)^3/2<=((Triples v).card:E):=by
    have hL₀R:(10:E)<=(L₀:E):=by exact_mod_cast hL₀
    have hcast:((Triples v).card:E)=(L₀:E)*((L₀:E)-1)*((L₀:E)-2):=by
     rw [hTriples_card];push_cast [zQaB (by omega:1<=L₀),zQaB (by omega:2<=L₀)];ring
    rw [hcast];nlinarith [sq_nonneg ((L₀:E)-5)]
  let Bad1:=(Triples v).filter (fun x =>
    D < Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2)))
  have hBad1_le:(Bad1.card:E)<=(L₀:E)^3/8:=by
    let Md:ℕ->Finset ℕ:=fun d=>(zQs 0 H).filter (fun j=>d∣v+j)
    have hsub1:Bad1⊆(zQd (D+1) H).biUnion (fun d=>Md d×ˢMd d×ˢMd d):=by
     intro x hx;rcases zMj.mp hx with ⟨hxT,hgtD⟩;rcases zMj.mp hxT with ⟨hxP,h12,_,_⟩;have hx1:=(zMk.mp hxP).1;have hx2:=(zMk.mp (zMk.mp hxP).2).1;have hx3:=(zMk.mp (zMk.mp hxP).2).2
     set d:=Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))
     have hq_dvd:∀ j∈Av v,qOf (v+j)∣v+j:=by
      intro j hj;have hm:=hminP_spec (v+j) (zMj.mp (hAv_sub v hv hj)).2;exact ⟨(minP (v+j))^2,(zQn hm.2.2.1).symm.trans (mul_comm _ _)⟩
     have hd1:d∣v+x.1 :=((zQw _ _).trans (zQw _ _)).trans (hq_dvd x.1 hx1);have hd2:d∣v+x.2.1 :=((zQw _ _).trans (zQF _ _)).trans (hq_dvd x.2.1 hx2)
     have hd3:d∣v+x.2.2 :=(zQF _ _).trans (hq_dvd x.2.2 hx3);have hj1_ioo:=(zMj.mp (hAv_sub v hv hx1)).1;have hj2_ioo:=(zMj.mp (hAv_sub v hv hx2)).1;have hj3_ioo:=(zMj.mp (hAv_sub v hv hx3)).1
     have hd_le_H:d<=H:=by
      have hb1:=zQp.mp hj1_ioo;have hb2:=zQp.mp hj2_ioo;rcases lt_or_gt_of_ne h12 with hlt | hgt
      ·
       have hsub:d∣x.2.1-x.1:=by
         have:v+x.2.1=(v+x.1)+(x.2.1-x.1):=by omega
         exact (zQae hd1).mp (this ▸ hd2)
       exact le_trans (zQM (by omega) hsub) (by omega)
      ·
       have hsub:d∣x.1-x.2.1:=by
         have:v+x.1=(v+x.2.1)+(x.1-x.2.1):=by omega
         exact (zQae hd2).mp (this ▸ hd1)
       exact le_trans (zQM (by omega) hsub) (by omega)
     refine zQk.mpr ⟨d,zQf.mpr ⟨by omega,hd_le_H⟩,zMk.mpr ⟨zMj.mpr ⟨hj1_ioo,hd1⟩,zMk.mpr ⟨zMj.mpr ⟨hj2_ioo,hd2⟩,zMj.mpr ⟨hj3_ioo,hd3⟩⟩⟩⟩
    have hcard1:(Bad1.card:E)<=∑ d∈zQd (D+1) H,((Md d).card:E)^3:=by
     have hnat:Bad1.card<=∑ d∈zQd (D+1) H,(Md d).card^3:=by
      calc
       Bad1.card<=((zQd (D+1) H).biUnion (fun d=>Md d×ˢMd d×ˢMd d)).card :=zQi hsub1
       _ <= ∑ d∈zQd (D+1) H,(Md d×ˢMd d×ˢMd d).card:=zQD
       _ = ∑ d∈zQd (D+1) H,(Md d).card^3:=by
         apply zMi rfl;intro d _;simp only [zQS];ring
     have:(Bad1.card:E)<=((∑ d∈zQd (D+1) H,(Md d).card^3:ℕ):E):=by exact_mod_cast hnat
     simpa [zQai,zQbR] using this
    calc
     (Bad1.card:E)<=∑ d∈zQd (D+1) H,(8*(H:E)^3*((1:E)/(d:E)^3)):=by
      refine hcard1.trans (zMl (fun d hd=>?_));have hd_bounds:=zQf.mp hd;have hd_pos:0 < d:=by omega
      have hMd:=zZaJ v H d hd_pos;have hdR_pos:(0:E) < (d:E):=by exact_mod_cast hd_pos
      have h1_le:(1:E)<=(H:E)/(d:E):=(one_le_div hdR_pos).mpr (by exact_mod_cast hd_bounds.2)
      have hMd2:((Md d).card:E)<=2*(H:E)/(d:E):=by
       have:2*(H:E)/(d:E)=2*((H:E)/(d:E)):=by ring
       linarith
      calc
       ((Md d).card:E)^3<=(2*(H:E)/(d:E))^3 :=pow_le_pow_left₀ (zQg _) hMd2 3
       _ = 8*(H:E)^3*((1:E)/(d:E)^3):=by ring
     _ = 8*(H:E)^3*∑ d∈zQd (D+1) H,(1:E)/(d:E)^3 :=(zQz _ _ _).symm
     _ <= 8*(H:E)^3*(1/(((D+1:ℕ):E)-1)^2) :=zMa (zZce (D+1) H (by omega)) (by positivity)
     _ = 8*(H:E)^3/(D:E)^2:=by push_cast;ring
     _ <= (L₀:E)^3/8:=hD_big
  let Bad2:=(Triples v).filter (fun x=>D' < Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1)))
  have hBad2_le:(Bad2.card:E)<=(L₀:E)^3/8:=by
    let Md:ℕ->Finset ℕ:=fun d=>(zQs 0 H).filter (fun j=>d∣v+j)
    have hsub2:Bad2⊆(zQd (D'+1) H).biUnion (fun d=>Md d×ˢMd d×ˢAv v):=by
     intro x hx;rcases zMj.mp hx with ⟨hxT,hgtD'⟩;rcases zMj.mp hxT with ⟨hxP,h12,_,_⟩;have hx1:=(zMk.mp hxP).1;have hx2:=(zMk.mp (zMk.mp hxP).2).1;have hx3:=(zMk.mp (zMk.mp hxP).2).2
     set d:=Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))
     have hq_dvd:∀ j∈Av v,qOf (v+j)∣v+j:=by
      intro j hj;have hm:=hminP_spec (v+j) (zMj.mp (hAv_sub v hv hj)).2;exact ⟨(minP (v+j))^2,(zQn hm.2.2.1).symm.trans (mul_comm _ _)⟩
     have hd1:d∣v+x.1:=(zQw _ _).trans (hq_dvd x.1 hx1);have hd2:d∣v+x.2.1:=(zQF _ _).trans (hq_dvd x.2.1 hx2);have hj1_ioo:=(zMj.mp (hAv_sub v hv hx1)).1;have hj2_ioo:=(zMj.mp (hAv_sub v hv hx2)).1
     have hd_le_H:d<=H:=by
      have hb1:=zQp.mp hj1_ioo;have hb2:=zQp.mp hj2_ioo;rcases lt_or_gt_of_ne h12 with hlt | hgt
      ·
       have hsub:d∣x.2.1-x.1:=by
         have:v+x.2.1=(v+x.1)+(x.2.1-x.1):=by omega
         exact (zQae hd1).mp (this ▸ hd2)
       exact le_trans (zQM (by omega) hsub) (by omega)
      ·
       have hsub:d∣x.1-x.2.1:=by
         have:v+x.1=(v+x.2.1)+(x.1-x.2.1):=by omega
         exact (zQae hd2).mp (this ▸ hd1)
       exact le_trans (zQM (by omega) hsub) (by omega)
     refine zQk.mpr ⟨d,zQf.mpr ⟨by omega,hd_le_H⟩,zMk.mpr ⟨zMj.mpr ⟨hj1_ioo,hd1⟩,zMk.mpr ⟨zMj.mpr ⟨hj2_ioo,hd2⟩,hx3⟩⟩⟩
    have hcard2:(Bad2.card:E)<=∑ d∈zQd (D'+1) H,((Md d).card:E)^2*(L₀:E):=by
     have hnat:Bad2.card<=∑ d∈zQd (D'+1) H,(Md d).card^2*L₀:=by
      calc
       Bad2.card<=((zQd (D'+1) H).biUnion (fun d=>Md d×ˢMd d×ˢAv v)).card :=zQi hsub2
       _ <= ∑ d∈zQd (D'+1) H,(Md d×ˢMd d×ˢAv v).card:=zQD
       _ = ∑ d∈zQd (D'+1) H,(Md d).card^2*L₀:=by
         apply zMi rfl;intro d _;simp only [zQS,hAv_card v hv];ring
     have:(Bad2.card:E)<=((∑ d∈zQd (D'+1) H,(Md d).card^2*L₀:ℕ):E):=by exact_mod_cast hnat
     simpa [zQai,zQbx,zQbR] using this
    calc
     (Bad2.card:E)<=∑ d∈zQd (D'+1) H,(4*(L₀:E)*(H:E)^2*((1:E)/(d:E)^2)):=by
      refine hcard2.trans (zMl (fun d hd=>?_));have hd_bounds:=zQf.mp hd;have hd_pos:0 < d:=by omega
      have hMd:=zZaJ v H d hd_pos;have hdR_pos:(0:E) < (d:E):=by exact_mod_cast hd_pos
      have h1_le:(1:E)<=(H:E)/(d:E):=(one_le_div hdR_pos).mpr (by exact_mod_cast hd_bounds.2)
      have hMd2:((Md d).card:E)<=2*(H:E)/(d:E):=by
       have:2*(H:E)/(d:E)=2*((H:E)/(d:E)):=by ring
       linarith
      calc
       ((Md d).card:E)^2*(L₀:E)<=(2*(H:E)/(d:E))^2*(L₀:E) :=zMb (pow_le_pow_left₀ (zQg _) hMd2 2) (zQg L₀)
       _ = 4*(L₀:E)*(H:E)^2*((1:E)/(d:E)^2):=by ring
     _ = 4*(L₀:E)*(H:E)^2*∑ d∈zQd (D'+1) H,(1:E)/(d:E)^2 :=(zQz _ _ _).symm
     _ <= 4*(L₀:E)*(H:E)^2*(1/(((D'+1:ℕ):E)-1)) :=zMa (zZaV (D'+1) H (by omega)) (by positivity)
     _ = 4*(L₀:E)*(H:E)^2/(D':E):=by push_cast;ring
     _ <= (L₀:E)^3/8:=hD'_big
  have hcov:Triples v⊆Good v∪(Bad1∪Bad2):=by
    intro x hx
    by_cases h1:Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))<=D
    ·
     by_cases h2:Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))<=D'
     · exact zQY _ (zMj.mpr ⟨hx,h1,h2⟩)
     · exact zQW _ (zQW _ (zMj.mpr ⟨hx,by omega⟩))
    · exact zQW _ (zQY _ (zMj.mpr ⟨hx,by omega⟩))
  have hcard_cov:(Triples v).card<=(Good v).card+Bad1.card+Bad2.card:=by
    calc
     (Triples v).card<=(Good v∪(Bad1∪Bad2)).card:=zQi hcov
     _ <= (Good v).card+(Bad1∪Bad2).card:=zQaq _ _
     _ <= (Good v).card+(Bad1.card+Bad2.card):=zQaQ (zQaq _ _) _
     _ = (Good v).card+Bad1.card+Bad2.card:=by omega
  have hcast_cov:((Triples v).card:E)<=((Good v).card:E)+(Bad1.card:E)+(Bad2.card:E):=by exact_mod_cast hcard_cov
  linarith
 let Pairs:Finset (ℕ × (ℕ × ℕ × ℕ)):=B.biUnion (fun v=>(Good v).image (fun x=>(v,x)))
 have hPairs_lb:(B.card:E)*((L₀:E)^3/4)<=(Pairs.card:E):=by
  have hcard_eq:Pairs.card=∑ v∈B,(Good v).card:=by
    rw [card_biUnion]
    ·
     apply zMi rfl;intro v _;exact zQl _ (fun a b h=>by simpa using h)
    ·
     intro v1 _ v2 _ hne;dsimp only [zQQ];rw [zQt];intro p hp1 hp2;rcases zQc.mp hp1 with ⟨x1,_,rfl⟩;rcases zQc.mp hp2 with ⟨x2,_,h⟩;exact hne (congrArg Prod.fst h).symm
  rw [hcard_eq,zQai]
  calc
    (B.card:E)*((L₀:E)^3/4)=∑ _v∈B,((L₀:E)^3/4):=by simp
    _ <= ∑ v∈B,((Good v).card:E):=zMl hGood_lb
 let AllSext:Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=(zZh P).biUnion (fun t=>(zZa N H P D D' t).image (fun q=>(t,q)))
 have hAllSext_card:AllSext.card=zZn N H P D D':=by
  unfold zZn;rw [card_biUnion]
  ·
    apply zMi rfl;intro t _;exact zQl _ (fun a b h=>by simpa using h)
  ·
    intro t1 _ t2 _ hne;dsimp only [zQQ];rw [zQt];intro w hw1 hw2;rcases zQc.mp hw1 with ⟨q1,_,rfl⟩;rcases zQc.mp hw2 with ⟨q2,_,h⟩;exact hne (congrArg Prod.fst h).symm
 let Φ:(ℕ × (ℕ × ℕ × ℕ))->((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)):=fun vx =>
  let v:=vx.1;let x:=vx.2
  ((minP (v+x.1),minP (v+x.2.1),minP (v+x.2.2)),(qOf (v+x.1),qOf (v+x.2.1),qOf (v+x.2.2)))
 have hΦ_mem:∀ vx∈Pairs,Φ vx∈AllSext:=by
  intro vx hvx;rcases zQk.mp hvx with ⟨v,hvB,hximg⟩;rcases zQc.mp hximg with ⟨x,hxGood,rfl⟩;rcases zMj.mp hxGood with ⟨hxT,hgcd3,hgcd2⟩;rcases zMj.mp hxT with ⟨hxP,h12,h13,h23⟩;have hx1:=(zMk.mp hxP).1
  have hx2:=(zMk.mp (zMk.mp hxP).2).1;have hx3:=(zMk.mp (zMk.mp hxP).2).2;have hm1:=hminP_spec (v+x.1) (zMj.mp (hAv_sub v hvB hx1)).2;have hm2:=hminP_spec (v+x.2.1) (zMj.mp (hAv_sub v hvB hx2)).2
  have hm3:=hminP_spec (v+x.2.2) (zMj.mp (hAv_sub v hvB hx3)).2;have hp12:=hminP_inj v hvB x.1 hx1 x.2.1 hx2 h12;have hp13:=hminP_inj v hvB x.1 hx1 x.2.2 hx3 h13;have hp23:=hminP_inj v hvB x.2.1 hx2 x.2.2 hx3 h23
  have ht_mem:(minP (v+x.1),minP (v+x.2.1),minP (v+x.2.2))∈zZh P := zMj.mpr ⟨zMk.mpr ⟨hm1.1,zMk.mpr ⟨hm2.1,hm3.1⟩⟩,hm1.2.1,hm2.2.1,hm3.2.1,hp12,hp13,hp23⟩;refine zQk.mpr ⟨_,ht_mem,zQc.mpr ⟨_,?_,rfl⟩⟩
  have hv_lt:v < N:=(zQe.mp (zMj.mp hvB).1).2;have hj1:=zQp.mp (zMj.mp (hAv_sub v hvB hx1)).1;have hj2:=zQp.mp (zMj.mp (hAv_sub v hvB hx2)).1
  have hj3:=zQp.mp (zMj.mp (hAv_sub v hvB hx3)).1;have heq1:(minP (v+x.1))^2*qOf (v+x.1)=v+x.1:=zQn hm1.2.2.1;have heq2:(minP (v+x.2.1))^2*qOf (v+x.2.1)=v+x.2.1:=zQn hm2.2.2.1
  have heq3:(minP (v+x.2.2))^2*qOf (v+x.2.2)=v+x.2.2:=zQn hm3.2.2.1
  have hq_range:∀ (p q j:ℕ),P<=p->0 < j->j < H->p^2*q=v+j → q∈zQd 1 (2*N/P^2):=by
    intro p q j hp hj0 hjH heq
    have hq1:1<=q:=by
     by_contra h0;push Not at h0
     have hq0:q=0:=zQak.mp h0;rw [hq0,mul_zero] at heq;omega
    have hP2_pos:0 < P^2:=by omega
    have hP2_le:P^2*q<=2*N:=by
     have h1:P^2*q<=p^2*q:=zQah q (zQB hp 2);omega
    have hq_le:q<=2*N/P^2:=(zQX hP2_pos).mpr (by rw [mul_comm];exact hP2_le);exact zQf.mpr ⟨hq1,hq_le⟩
  unfold zZa;simp only [zMj,zMk]
  refine ⟨⟨hq_range _ _ _ (zQe.mp hm1.1).1 hj1.1 hj1.2 heq1,hq_range _ _ _ (zQe.mp hm2.1).1 hj2.1 hj2.2 heq2,hq_range _ _ _ (zQe.mp hm3.1).1 hj3.1 hj3.2 heq3⟩,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,hgcd3,hgcd2⟩
  ·
    have h1:((minP (v+x.1):ℤ)^2*(qOf (v+x.1):ℤ))=(v:ℤ)+(x.1:ℤ):=by exact_mod_cast heq1
    have h3:((minP (v+x.2.2):ℤ)^2*(qOf (v+x.2.2):ℤ))=(v:ℤ)+(x.2.2:ℤ):=by exact_mod_cast heq3
    rw [h1,h3,abs_lt];omega
  ·
    have h2:((minP (v+x.2.1):ℤ)^2*(qOf (v+x.2.1):ℤ))=(v:ℤ)+(x.2.1:ℤ):=by exact_mod_cast heq2
    have h3:((minP (v+x.2.2):ℤ)^2*(qOf (v+x.2.2):ℤ))=(v:ℤ)+(x.2.2:ℤ):=by exact_mod_cast heq3
    rw [h2,h3,abs_lt];omega
  ·
    have h1:((minP (v+x.1):ℤ)^2*(qOf (v+x.1):ℤ))=(v:ℤ)+(x.1:ℤ):=by exact_mod_cast heq1
    have h2:((minP (v+x.2.1):ℤ)^2*(qOf (v+x.2.1):ℤ))=(v:ℤ)+(x.2.1:ℤ):=by exact_mod_cast heq2
    rw [h1,h2,abs_lt];omega
  · rwa [heq1]
  · rwa [heq2]
  · rwa [heq3]
 have hfib_le:∀ w∈AllSext,(Pairs.filter (fun vx=>Φ vx=w)).card<=H:=by
  intro w _;let F:=Pairs.filter (fun vx=>Φ vx=w)
  have hinj:Set.InjOn (fun vx:ℕ × (ℕ × ℕ × ℕ)=>vx.2.1) F:=by
    intro a ha b hb heq;have ha_fl:=zMj.mp ha;have hb_fl:=zMj.mp hb;have hΦeq:Φ a=Φ b:=ha_fl.2.trans hb_fl.2.symm
    have extract_eq:∀ vx∈Pairs,(minP (vx.1+vx.2.1))^2*qOf (vx.1+vx.2.1)=vx.1+vx.2.1 ∧ (minP (vx.1+vx.2.2.1))^2*qOf (vx.1+vx.2.2.1)=vx.1+vx.2.2.1 ∧ (minP (vx.1+vx.2.2.2))^2*qOf (vx.1+vx.2.2.2)=vx.1+vx.2.2.2:=by
     intro vx hvx;rcases zQk.mp hvx with ⟨v,hvB,hximg⟩;rcases zQc.mp hximg with ⟨x,hxGood,rfl⟩;have hxP:=(zMj.mp (zMj.mp hxGood).1).1;have hx1:=(zMk.mp hxP).1;have hx2:=(zMk.mp (zMk.mp hxP).2).1
     have hx3:=(zMk.mp (zMk.mp hxP).2).2;have hm1:=hminP_spec (v+x.1) (zMj.mp (hAv_sub v hvB hx1)).2;have hm2:=hminP_spec (v+x.2.1) (zMj.mp (hAv_sub v hvB hx2)).2
     have hm3:=hminP_spec (v+x.2.2) (zMj.mp (hAv_sub v hvB hx3)).2;exact ⟨zQn hm1.2.2.1,zQn hm2.2.2.1,zQn hm3.2.2.1⟩
    have ha_eq:=extract_eq a ha_fl.1;have hb_eq:=extract_eq b hb_fl.1;dsimp only [Φ] at hΦeq;simp only [Prod.mk.injEq] at hΦeq;have h1:a.1+a.2.1=b.1+b.2.1:=by rw [← ha_eq.1,← hb_eq.1,hΦeq.1.1,hΦeq.2.1]
    have h2:a.1+a.2.2.1=b.1+b.2.2.1:=by rw [← ha_eq.2.1,← hb_eq.2.1,hΦeq.1.2.1,hΦeq.2.2.1]
    have h3:a.1+a.2.2.2=b.1+b.2.2.2:=by rw [← ha_eq.2.2,← hb_eq.2.2,hΦeq.1.2.2,hΦeq.2.2.2]
    dsimp only at heq;rcases a with ⟨va,xa1,xa2,xa3⟩;rcases b with ⟨vb,xb1,xb2,xb3⟩;simp only [Prod.mk.injEq] at h1 h2 h3 heq ⊢;omega
  have hsub_ioo:F.image (fun vx=>vx.2.1)⊆zQs 0 H:=by
    intro j hj;rcases zQc.mp hj with ⟨vx,hvx,rfl⟩;rcases zQk.mp (zMj.mp hvx).1 with ⟨v,hvB,hximg⟩;rcases zQc.mp hximg with ⟨x,hxGood,rfl⟩;have hx1:=(zMk.mp (zMj.mp (zMj.mp hxGood).1).1).1
    exact (zMj.mp (hAv_sub v hvB hx1)).1
  calc
    F.card=(F.image (fun vx=>vx.2.1)).card:=(zQy.mpr hinj).symm
    _ <= (zQs 0 H).card:=zQi hsub_ioo
    _ = H-1:=zQbB 0 H
    _ <= H:=Nat.sub_le H 1
 have hPairs_ub:(Pairs.card:E)<=(zZn N H P D D':E)*(H:E):=by
  have hpart:Pairs.card=∑ w∈AllSext,(Pairs.filter (fun vx=>Φ vx=w)).card:=by
    rw [← card_biUnion]
    ·
     congr 1;ext vx;simp only [zQk,zMj];constructor
     · intro h;exact ⟨Φ vx,hΦ_mem vx h,h,rfl⟩
     · rintro ⟨_,_,h,_⟩;exact h
    ·
     intro w1 _ w2 _ hne;dsimp only [zQQ];rw [zQt];intro vx h1 h2;exact hne ((zMj.mp h1).2.symm.trans (zMj.mp h2).2)
  have hnat:Pairs.card<=AllSext.card*H:=by
    rw [hpart]
    calc
     _ <= ∑ _w∈AllSext,H:=zMl hfib_le
     _ = AllSext.card*H:=by simp
  rw [hAllSext_card] at hnat;exact_mod_cast hnat
 have hcomb:(B.card:E)*((L₀:E)^3/4)<=(zZn N H P D D':E)*(H:E) :=hPairs_lb.trans hPairs_ub;have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
 have h4:(B.card:E)*(L₀:E)^3<=4*(H:E)*(zZn N H P D D':E):=by linarith
 have hdiv:(B.card:E)<=(4*(H:E)*(zZn N H P D D':E))/(L₀:E)^3 :=(le_div_iff₀ (pow_pos hL₀_pos 3)).mpr h4;have hrew:(4*(H:E)*(zZn N H P D D':E))/(L₀:E)^3 = 4*(H:E)/(L₀:E)^3*(zZn N H P D D':E):=by ring
 linarith
set_option maxHeartbeats 2500000 in
lemma zZcp {r:E} (hr_lo:5/2<=r) (hr_hi:r < 8/3) :
  ∃ H₀:ℕ,64<=H₀/\∀ N H:ℕ,H₀<=H->4∣H → (H:E) < (N:E)^(1/5+(8/3-r)/100) → ((zZah N H).card:E)<=5*(N:E)/(H:E)^r:=by
 let ε:E:=(8/3-r)/100;have hε_pos:0 < ε:=by dsimp [ε];linarith
 have hε_le:ε<=1/600:=by dsimp [ε];linarith
 obtain ⟨H₁,hH₁_ge,hH₁_spec⟩ :=zZad (C:=10^17) (α:=10*ε) (by positivity) (by positivity) 5;obtain ⟨H₂,hH₂_ge,hH₂_spec⟩ :=zZad (C:=10^10) (α:=1/100) (by positivity) (by norm_num) 2;let H₀:ℕ:=max H₁ H₂
 refine ⟨H₀,by dsimp [H₀];omega,?_⟩;intro N H hH_ge h4H hH_lt_N;have hH_ge1000:1000<=H:=by dsimp [H₀] at hH_ge;omega
 have hHR_pos:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
 have hHR_ge1:(1:E)<=(H:E):=by exact_mod_cast (show 1<=H by omega)
 have h10ε_le:10*ε<=1/60:=by linarith
 let LogH:E:=((Nat.log 2 H+1:ℕ):E);have hLogH_ge1:(1:E)<=LogH:=by dsimp [LogH];exact_mod_cast (Nat.succ_pos _)
 have hTh1:10^17*LogH^5<=(H:E)^(10*ε) :=hH₁_spec H (le_trans (zMm _ _) hH_ge);have hTh2:10^10*LogH^2<=(H:E)^(1/100:E) :=hH₂_spec H (le_trans (zMn _ _) hH_ge)
 have hN_pos:(0:E) < (N:E):=by
  by_contra hle;push Not at hle
  have hN0:N=0:=by
   have:(N:E)<=0:=hle
   have:N<=0:=by exact_mod_cast this
   omega
  rw [hN0,zQal,Real.zero_rpow (by positivity)] at hH_lt_N;linarith
 have hN_ge1:(1:E)<=(N:E):=by
  have:1<=N:=by
   by_contra h0;push Not at h0
   have hN0:N=0:=zQak.mp h0;rw [hN0,zQal] at hN_pos;linarith
  exact_mod_cast this
 have hN_lb:(H:E)^(5-25*ε)<=(N:E):=by
  have hrp:=rpow_le_rpow hHR_pos.le hH_lt_N.le (by linarith:(0:E)<=5-25*ε);rw [← rpow_mul hN_pos.le] at hrp;have hexp_le:(1/5+ε)*(5-25*ε)<=1:=by nlinarith
  calc
   (H:E)^(5-25*ε)<=(N:E)^((1/5+ε)*(5-25*ε)):=hrp
   _ <= (N:E)^(1:E):=zMe hN_ge1 hexp_le
   _ = (N:E):=rpow_one _
 have hN_ge_H4:(H:E)^4<=(N:E):=by
  calc
   (H:E)^4=(H:E)^(4:E):=(zMf _ 4).symm
   _ <= (H:E)^(5-25*ε):=zMe hHR_ge1 (by linarith)
   _ <= (N:E):=hN_lb
 have hHN:H<=N:=by
  have h1:(H:E)<=(H:E)^4:=by
   have:(H:E)^(1:E)<=(H:E)^((4:ℕ):E):=zMe hHR_ge1 (by norm_num)
   rwa [rpow_one,zMf] at this
  exact_mod_cast (h1.trans hN_ge_H4)
 let P₁:ℕ:=⌈(H:E)^(r+1)⌉₊;have hP₁_lb:(H:E)^(r+1)<=(P₁:E):=zQax _
 have hP₁_ge2:2<=P₁:=by
  have h1:(2:E)<=(H:E)^(r+1):=by
   calc
    (2:E)<=(H:E):=by exact_mod_cast (show 2<=H by omega)
    _ = (H:E)^(1:E):=(rpow_one _).symm
    _ <= (H:E)^(r+1):=zMe hHR_ge1 (by linarith)
  have:(2:E)<=(P₁:E):=h1.trans hP₁_lb
  exact_mod_cast this
 have hP₁_le_H4:P₁<=H^4:=by
  have h1:(H:E)^(r+1)<=(H:E)^4-1:=by
   have hH4:(H:E)^(r+1)<=(H:E)^(11/3:E) :=zMe hHR_ge1 (by linarith)
   have hgap:(2:E)<=(H:E)^(1/3:E):=by
    have:(2:E)^3<=(H:E):=by exact_mod_cast (show 8<=H by omega)
    have hrp:=rpow_le_rpow (by norm_num) this (by norm_num:(0:E)<=1/3);rw [← zMf (2:E) 3,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
   have hmul:2*(H:E)^(11/3:E)<=(H:E)^4:=by
    calc
     2*(H:E)^(11/3:E)<=(H:E)^(1/3:E)*(H:E)^(11/3:E) :=zMb hgap (by positivity)
     _ = (H:E)^(4:E):=by rw [← zMg hHR_pos];norm_num
     _ = (H:E)^4:=zMf _ 4
   have hge1:(1:E)<=(H:E)^(11/3:E):=one_le_rpow hHR_ge1 (by norm_num);linarith
  have hlt:(P₁:E) < (H:E)^(r+1)+1:=zQbg (by positivity)
  have:(P₁:E)<=(H:E)^4:=by linarith
  exact_mod_cast this
 have hLarge_bd:((zZr N H P₁).card:E)<=4*(N:E)/(H:E)^r:=by
  have h1:=zZbQ hP₁_ge2 hHN
  calc
   ((zZr N H P₁).card:E)<=4*(N:E)*(H:E)/(P₁:E):=h1
   _ <= 4*(N:E)*(H:E)/(H:E)^(r+1) :=zMc (by positivity) (by positivity) hP₁_lb
   _ = 4*(N:E)/(H:E)^r:=by
    rw [zMg hHR_pos,rpow_one];field_simp [hHR_pos.ne',(rpow_pos_of_pos hHR_pos r).ne']
 let P_of:ℕ->ℕ:=fun t=>(H/4)*2^t;let K_P:ℕ:=Nat.log 2 (4*P₁/H)+2;have hK_P_pos:(0:E) < (K_P:E):=by dsimp [K_P];positivity
 have hK_P_le:(K_P:E)<=6*LogH:=by
  have h4P₁:4*P₁/H<=H^4:=by
   have h1:4*P₁<=4*H^4:=zQE 4 hP₁_le_H4
   have h2:4*H^4/H<=H^4:=by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have:4<=H:=by omega
    nlinarith [show H^4=H^3*H by ring]
   exact (zQbz h1).trans h2
  have hlog_le:Nat.log 2 (4*P₁/H)<=Nat.log 2 (H^4):=zQan h4P₁
  have hlog_pow:Nat.log 2 (H^4)<=4*(Nat.log 2 H+1):=by
   have hlt:H < 2^(Nat.log 2 H+1):=zQC (by norm_num) H
   have hlt4:H^4 < 2^(4*(Nat.log 2 H+1)):=by
    calc
     H^4 < (2^(Nat.log 2 H+1))^4:=Nat.pow_lt_pow_left hlt (by norm_num)
     _ = 2^((Nat.log 2 H+1)*4):=(pow_mul 2 _ 4).symm
     _ = 2^(4*(Nat.log 2 H+1)):=by ring_nf
   exact (Nat.log_lt_of_lt_pow (by positivity) hlt4).le
  have hnat:K_P<=6*(Nat.log 2 H+1):=by dsimp [K_P];omega
  dsimp [LogH];exact_mod_cast hnat
 let L₀:ℕ:=H/(16*K_P)
 have h16K_le:32*(K_P:E)<=(H:E)/10:=by
  have h1:32*(K_P:E)<=192*LogH:=by linarith
  have h2:192*LogH<=10^10*LogH^2:=by nlinarith
  have h3:(H:E)^(1/100:E)<=(H:E)/10:=by
   have h10:(10:E)<=(H:E)^(99/100:E):=by
    have h1000:(1000:E)<=(H:E):=by exact_mod_cast hH_ge1000
    have:(10:E)^(1:E)<=(1000:E)^(99/100:E):=by
     have h10_3:(10:E)^3=1000:=by norm_num
     rw [← h10_3,← zMf (10:E) 3,← rpow_mul (by norm_num)];exact zMe (by norm_num) (by norm_num)
    rw [rpow_one] at this;exact this.trans (rpow_le_rpow (by norm_num) h1000 (by norm_num))
   rw [le_div_iff₀ (by norm_num)]
   calc
    (H:E)^(1/100:E)*10<=(H:E)^(1/100:E)*(H:E)^(99/100:E) :=zMa h10 (by positivity)
    _ = (H:E):=by rw [← zMg hHR_pos];norm_num
  linarith
 have hL₀_ge10:10<=L₀:=by
  have h1:10*(16*K_P)<=H:=by
   have:(160:E)*(K_P:E)<=(H:E):=by linarith
   have h160:160*K_P<=H:=by exact_mod_cast this
   omega
  exact (zQX (by dsimp [K_P];omega)).mpr h1
 have hL₀_lb:(H:E)/(32*(K_P:E))<=(L₀:E):=by
  have h1:(H:E)/(16*(K_P:E))-1<=(L₀:E):=by
   have hlt:H < (16*K_P)*(L₀+1):=by
    have:=zQbU H (16*K_P)
    have:=Nat.mod_lt H (show 0 < 16*K_P by dsimp [K_P];omega)
    dsimp [L₀];nlinarith
   have hltR:(H:E) < (16*(K_P:E))*((L₀:E)+1):=by exact_mod_cast hlt
   have hdiv:(H:E)/(16*(K_P:E)) < (L₀:E)+1 :=(div_lt_iff₀ (by positivity)).mpr (by linarith);linarith
  have h2:(1:E)<=(H:E)/(32*(K_P:E)) :=(one_le_div (by positivity)).mpr (by linarith);have h3:(H:E)/(16*(K_P:E))=2*((H:E)/(32*(K_P:E))):=by ring
  linarith
 have hcov:zZah N H ⊆
   zZr N H P₁∪(zQa K_P).biUnion (fun t=>zZs N H (P_of t) L₀):=by
  intro v hv;rcases zMj.mp hv with ⟨hv_ico,hno_sq⟩
  by_cases hlg:v∈zZr N H P₁
  · exact zQY _ hlg
  ·
   apply zQW
   by_contra hnone
   simp only [zQk,zQh,zZs,zMj,not_exists,not_and,not_le] at hnone;let Jsmall:=(zQs 0 H).filter (fun j=>∃ p,p < H/4/\Nat.Prime p/\p^2∣v+j)
   let Jdyad:ℕ->Finset ℕ:=fun t =>
    (zQs 0 H).filter (fun j=>∃ p∈zQx (P_of t) (2*P_of t),Nat.Prime p/\p^2∣v+j)
   have hIoo_cov:zQs 0 H⊆Jsmall∪(zQa K_P).biUnion Jdyad:=by
    intro j hj;have hnsq:=hno_sq j hj;rw [zQT] at hnsq
    push Not at hnsq
    obtain ⟨p,hp_pr,hp_dvd⟩:=hnsq;have hp_sq_dvd:p^2∣v+j:=by simpa [sq] using hp_dvd
    have hp_lt_P₁:p < P₁:=by
     by_contra hge
     exact hlg (zMj.mpr ⟨hv_ico,j,hj,p,by omega,hp_pr,hp_sq_dvd⟩)
    by_cases hsm:p < H/4
    · exact zQY _ (zMj.mpr ⟨hj,p,hsm,hp_pr,hp_sq_dvd⟩)
    ·
     apply zQW;have hH4_eq:4*(H/4)=H:=zQn h4H;have hq_pos:1<=p/(H/4):=Nat.div_pos (by omega) (by omega);let t:=Nat.log 2 (p/(H/4));have ht_lo:2^t<=p/(H/4):=zQK 2 (by omega)
     have ht_hi:p/(H/4) < 2^(t+1):=zQC (by norm_num) _
     have hP_le_p:P_of t<=p:=by
      dsimp [P_of];exact (zQE _ ht_lo).trans (zQbb p (H/4))
     have hp_lt_2P:p < 2*P_of t:=by
      dsimp [P_of]
      have h1:p < (H/4)*(p/(H/4)+1):=by
       have:=zQbU p (H/4)
       have:=Nat.mod_lt p (show 0 < H/4 by omega)
       nlinarith
      have h2:p/(H/4)+1<=2^(t+1):=ht_hi;have h3:(H/4)*2^(t+1)=2*((H/4)*2^t):=by rw [pow_succ];ring
      calc
       p < (H/4)*(p/(H/4)+1):=h1
       _ <= (H/4)*2^(t+1):=zQE _ h2
       _ = 2*((H/4)*2^t):=h3
     have ht_lt:t < K_P:=by
      have hdiv_le:p/(H/4)<=4*P₁/H:=by
       rw [zQX (by omega)];have h1:(H/4)*(p/(H/4))<=p:=zQbb p (H/4)
       have h2:(p/(H/4))*H=4*((H/4)*(p/(H/4))):=by
        calc
         (p/(H/4))*H=(p/(H/4))*(4*(H/4)):=by rw [hH4_eq]
         _ = 4*((H/4)*(p/(H/4))):=by ring
       omega
      have hlog_le:t<=Nat.log 2 (4*P₁/H):=zQan hdiv_le;dsimp [K_P];omega
     exact zQk.mpr ⟨t,zQh.mpr ht_lt,zMj.mpr ⟨hj,p,zQe.mpr ⟨hP_le_p,hp_lt_2P⟩,hp_pr,hp_sq_dvd⟩⟩
   have hcard_tot:((zQs 0 H).card:E) ≤ (Jsmall.card:E)+∑ t∈zQa K_P,((Jdyad t).card:E):=by
    have h1:(zQs 0 H).card<=Jsmall.card+((zQa K_P).biUnion Jdyad).card :=(zQi hIoo_cov).trans (zQaq _ _)
    have h2:((zQa K_P).biUnion Jdyad).card<=∑ t∈zQa K_P,(Jdyad t).card :=zQD;exact_mod_cast h1.trans (zQaQ h2 _)
   have hsmall_lt:(Jsmall.card:E) < (3/4:E)*(H:E):=zZab v H (by omega)
   have hdyad_le:∑ t∈zQa K_P,((Jdyad t).card:E)<=(H:E)/16:=by
    have h1:∑ t∈zQa K_P,(Jdyad t).card<=K_P*L₀:=by
     calc
      _ <= ∑ _t∈zQa K_P,L₀:=zMl (fun t ht =>
       (hnone t (zQh.mp ht) hv_ico).le)
      _ = K_P*L₀:=by simp
    have h2:K_P*L₀<=H/16:=by
     have:(16*K_P)*L₀<=H:=zQbb H (16*K_P)
     exact (zQX (by norm_num)).mpr (by linarith)
    have h3:((H/16:ℕ):E)<=(H:E)/16:=by rw [le_div_iff₀ (by norm_num)];exact_mod_cast zQaA H 16
    exact (by exact_mod_cast (h1.trans h2):_ <= ((H/16:ℕ):E)).trans h3
   have hIoo_eq:((zQs 0 H).card:E)=(H:E)-1:=by rw [zQbB,zQbO,zQaB (by omega:1<=H),zQaP]
   have hHR1000:(1000:E)<=(H:E):=by exact_mod_cast hH_ge1000
   linarith
 have hP_bound:∀ t∈zQa K_P,((zZs N H (P_of t) L₀).card:E)<=(N:E)/((K_P:E)*(H:E)^r):=by
  intro t _;set P:=P_of t;have hH4_eq:4*(H/4)=H:=zQn h4H;have hP_ge_H4:H/4<=P:=zQaT _ (pow_pos (by norm_num) t);have h4P_ge_H:H<=4*P:=by omega
  have hP_ge4:4<=P:=by omega
  have hP_pos:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
  have h4H_le_P2:4*H<=P^2:=by
   have h1:(H/4)^2<=P^2:=zQB hP_ge_H4 2;have h2:4*H<=(H/4)^2:=by nlinarith
   omega
  have hP_cut_pos:0 < (H:E)^(10/9-60*ε):=by positivity
  by_cases hwin:(P:E)<=(H:E)^(10/9-60*ε)/\(N:E)<=(H:E)^(49/9-240*ε)
  ·
   have hemp:zZs N H P L₀=∅:=by
    rw [zQZ];intro v hv;rcases zMj.mp hv with ⟨hv_ico,hcard_ge⟩;have hv_lo:N/2<=v:=(zQe.mp hv_ico).1;have hv_lt:v < N:=(zQe.mp hv_ico).2
    have hv_ge1:1<=v:=by
     have hN2:2<=N:=by omega
     omega
    have hvR_le_N:(v:E)<=(N:E):=by exact_mod_cast hv_lt.le
    have hcov_dyad:=zZaO v H P (by omega);have hRA:=zZaw hv_ge1 (by omega) (by omega) h4H_le_P2;have hL₀_le_dyad:(L₀:E)<=((zZe v H P).card:E):=by exact_mod_cast hcard_ge.trans hcov_dyad
    have ht1:(v:E)^(1/10:E)*(P:E)^(2/5:E)<=(H:E)^(99/100:E):=by
     have h1:(v:E)^(1/10:E)<=(H:E)^((49/9-240*ε)*(1/10:E)):=by
      calc
       (v:E)^(1/10:E)<=(N:E)^(1/10:E) :=rpow_le_rpow (zQg v) hvR_le_N (by norm_num)
       _ <= ((H:E)^(49/9-240*ε))^(1/10:E) :=rpow_le_rpow hN_pos.le hwin.2 (by norm_num)
       _ = (H:E)^((49/9-240*ε)*(1/10:E)):=(rpow_mul hHR_pos.le _ _).symm
     have h2:(P:E)^(2/5:E)<=(H:E)^((10/9-60*ε)*(2/5:E)):=by
      calc
       (P:E)^(2/5:E)<=((H:E)^(10/9-60*ε))^(2/5:E) :=rpow_le_rpow hP_pos.le hwin.1 (by norm_num)
       _ = (H:E)^((10/9-60*ε)*(2/5:E)):=(rpow_mul hHR_pos.le _ _).symm
     calc
      _ <= (H:E)^((49/9-240*ε)*(1/10:E)) * (H:E)^((10/9-60*ε)*(2/5:E)) :=mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (H:E)^((49/9-240*ε)*(1/10:E)+(10/9-60*ε)*(2/5:E)) :=(zMg hHR_pos _ _).symm
      _ <= (H:E)^(99/100:E) :=zMe hHR_ge1 (by linarith)
    have ht2:(P:E)^(2/3:E)*(H:E)^(1/6:E)<=(H:E)^(99/100:E):=by
     have h1:(P:E)^(2/3:E)<=(H:E)^((10/9-60*ε)*(2/3:E)):=by
      calc
       (P:E)^(2/3:E)<=((H:E)^(10/9-60*ε))^(2/3:E) :=rpow_le_rpow hP_pos.le hwin.1 (by norm_num)
       _ = (H:E)^((10/9-60*ε)*(2/3:E)):=(rpow_mul hHR_pos.le _ _).symm
     calc
      _ <= (H:E)^((10/9-60*ε)*(2/3:E))*(H:E)^(1/6:E) :=zMb h1 (by positivity)
      _ = (H:E)^((10/9-60*ε)*(2/3:E)+1/6):=(zMg hHR_pos _ _).symm
      _ <= (H:E)^(99/100:E):=zMe hHR_ge1 (by linarith)
    have ht3:(H:E)^(1/4:E)*(P:E)/(v:E)^(1/4:E)<=2*(H:E)^(99/100:E):=by
     have hv_lb4:(H:E)^4/16<=(v:E):=by
      have h1:N<=2*v+1:=by omega
      have h1R:(N:E)<=2*(v:E)+1:=by exact_mod_cast h1
      have h1000:(1000:E)<=(H:E):=by exact_mod_cast hH_ge1000
      have hH4_big:(16:E)<=(H:E)^4:=by
       have hsq:(100:E)<=(H:E)^2:=by nlinarith
       nlinarith
      linarith
     have hv14:(H:E)/2<=(v:E)^(1/4:E):=by
      have h1:((H:E)/2)^4<=(v:E):=by
       have:((H:E)/2)^4=(H:E)^4/16:=by ring
       linarith
      have hrp:=rpow_le_rpow (by positivity) h1 (by norm_num:(0:E)<=1/4);rw [← zMf ((H:E)/2) 4,← rpow_mul (by positivity)] at hrp;norm_num at hrp;exact hrp
     calc
      (H:E)^(1/4:E)*(P:E)/(v:E)^(1/4:E)
        ≤ (H:E)^(1/4:E)*(H:E)^(10/9-60*ε)/((H:E)/2) :=
       div_le_div₀ (by positivity)
        (zMa hwin.1 (by positivity))
        (by positivity) hv14
      _ = 2*((H:E)^(1/4+(10/9-60*ε))*(H:E)^(-(1:E))):=by
       rw [zMg hHR_pos,rpow_neg hHR_pos.le,rpow_one];field_simp [hHR_pos.ne']
      _ = 2*(H:E)^(1/4+(10/9-60*ε)-1):=by rw [← zMg hHR_pos,← sub_eq_add_neg]
      _ <= 2*(H:E)^(99/100:E) :=zMa (zMe hHR_ge1 (by linarith)) (by norm_num)
    have ht4:(1:E)<=(H:E)^(99/100:E):=one_le_rpow hHR_ge1 (by norm_num);have hdyad_ub:((zZe v H P).card:E)<=15*10^5*(H:E)^(99/100:E):=by linarith
    have hL₀_gt:15*10^5*(H:E)^(99/100:E) < (L₀:E):=by
     have h1:32*(K_P:E)*(15*10^5) < (H:E)^(1/100:E):=by
      have h2:32*(K_P:E)*(15*10^5)<=288*10^6*LogH:=by linarith
      have h3:288*10^6*LogH < 10^10*LogH^2:=by nlinarith
      linarith
     have h2:(15*10^5)*(H:E)^(99/100:E) < (H:E)/(32*(K_P:E)):=by
      rw [lt_div_iff₀ (by positivity)]
      calc
       (15*10^5)*(H:E)^(99/100:E)*(32*(K_P:E))
         = (32*(K_P:E)*(15*10^5))*(H:E)^(99/100:E):=by ring
       _ < (H:E)^(1/100:E)*(H:E)^(99/100:E) :=mul_lt_mul_of_pos_right h1 (by positivity)
       _ = (H:E):=by rw [← zMg hHR_pos];norm_num
     linarith
    linarith
   rw [hemp,zQV,zQal];positivity
  ·
   let D:ℕ:=⌈8*((H:E)/(L₀:E))^(3/2:E)⌉₊+2;let D':ℕ:=⌈32*((H:E)/(L₀:E))^2⌉₊+2
   have hHL₀_le:(H:E)/(L₀:E)<=192*LogH:=by
    have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
    calc
     (H:E)/(L₀:E)<=(H:E)/((H:E)/(32*(K_P:E))) :=zMc hHR_pos.le (by positivity) hL₀_lb
     _ = 32*(K_P:E):=by field_simp [hHR_pos.ne',hK_P_pos.ne']
     _ <= 192*LogH:=by linarith
   have hD_big:8*(H:E)^3/(D:E)^2<=(L₀:E)^3/8:=by
    have h1:8*((H:E)/(L₀:E))^(3/2:E)<=(D:E):=by
     have:=zQax (8*((H:E)/(L₀:E))^(3/2:E))
     have h2:((⌈8*((H:E)/(L₀:E))^(3/2:E)⌉₊:ℕ):E)<=(D:E):=by dsimp [D];push_cast;linarith
     exact this.trans h2
    have hsq:64*((H:E)/(L₀:E))^3<=(D:E)^2:=by
     have hp:=pow_le_pow_left₀ (by positivity) h1 2;rw [mul_pow,← zMf (((H:E)/(L₀:E))^(3/2:E)) 2,← rpow_mul (by positivity)] at hp;have h32:(3/2:E)*((2:ℕ):E)=(3:ℕ):=by norm_num
     rw [h32,zMf] at hp;linarith
    have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
    have hD_pos:(0:E) < (D:E):=by dsimp [D];positivity
    rw [div_le_div_iff₀ (pow_pos hD_pos 2) (by norm_num)];have hmul:=zMa hsq (zMr hL₀_pos.le 3);have hrew:(L₀:E)^3*(64*((H:E)/(L₀:E))^3)=64*(H:E)^3:=by field_simp [hL₀_pos.ne']
    linarith
   have hD'_big:4*(L₀:E)*(H:E)^2/(D':E)<=(L₀:E)^3/8:=by
    have h1:32*((H:E)/(L₀:E))^2<=(D':E):=by
     have:=zQax (32*((H:E)/(L₀:E))^2)
     have h2:((⌈32*((H:E)/(L₀:E))^2⌉₊:ℕ):E)<=(D':E):=by dsimp [D'];push_cast;linarith
     exact this.trans h2
    have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
    have hD'_pos:(0:E) < (D':E):=by dsimp [D'];positivity
    rw [div_le_div_iff₀ hD'_pos (by norm_num)];have hmul:=zMa h1 (zMr hL₀_pos.le 3);have hrew:(L₀:E)^3*(32*((H:E)/(L₀:E))^2)=32*(L₀:E)*(H:E)^2:=by field_simp [hL₀_pos.ne']
    linarith
   have hD_le_H:D<=H:=by
    have h1:(D:E)<=8*(192*LogH)^(3/2:E)+3:=by
     have hlt:=zQbg (by positivity:(0:E)<=8*((H:E)/(L₀:E))^(3/2:E));have hrp:((H:E)/(L₀:E))^(3/2:E)<=(192*LogH)^(3/2:E) :=rpow_le_rpow (by positivity) hHL₀_le (by norm_num)
     have hDcast:(D:E)=(⌈8*((H:E)/(L₀:E))^(3/2:E)⌉₊:E)+2:=by dsimp [D];push_cast;ring
     linarith
    have h2:(192*LogH)^(3/2:E)<=(192*LogH)^2:=by
     have hge1:(1:E)<=192*LogH:=by linarith
     calc
      _ <= (192*LogH)^(2:E):=zMe hge1 (by norm_num)
      _ = (192*LogH)^2:=zMf _ 2
    have h3:(D:E)<=10^10*LogH^2:=by nlinarith
    have h4:(H:E)^(1/100:E)<=(H:E):=by
     calc
      _ <= (H:E)^(1:E):=zMe hHR_ge1 (by norm_num)
      _ = (H:E):=rpow_one _
    exact_mod_cast (h3.trans (hTh2.trans h4))
   have hD'_13:(D':E)^(1/3:E)<=200*LogH:=by
    have h1:(D':E)<=32*(192*LogH)^2+3:=by
     have hlt:=zQbg (by positivity:(0:E)<=32*((H:E)/(L₀:E))^2);have hsq:=pow_le_pow_left₀ (by positivity) hHL₀_le 2;have hcast:(D':E)=(⌈32*((H:E)/(L₀:E))^2⌉₊:E)+2:=by dsimp [D'];push_cast;ring
     linarith
    have h2:(D':E)<=(200*LogH)^3:=by nlinarith [sq_nonneg LogH]
    have hrp:=rpow_le_rpow (zQg D') h2 (by norm_num:(0:E)<=1/3);rw [← zMf (200*LogH) 3,← rpow_mul (by positivity)] at hrp;norm_num at hrp;exact hrp
   have hdc:=zZap (P:=P) (show 1<=N by omega) (show 1<=H by omega)
    hHN (by omega) hL₀_ge10 (show 2<=D by dsimp [D];omega) (show 2<=D' by dsimp [D'];omega) hD_big hD'_big
   have hsex:=zZcq (show 1<=N by omega) (show 1<=H by omega) hP_ge4 h4P_ge_H
    (show 1<=D by dsimp [D];omega) hD_le_H (show 1<=D' by dsimp [D'];omega)
   have hpref:4*(H:E)/(L₀:E)^3*((K_P:E)*(H:E)^r) ≤ 2*10^8*LogH^4*(H:E)^(r-2):=by
    have h1:4*(H:E)/(L₀:E)^3<=4*(192*LogH)^3/(H:E)^2:=by
     have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
     have hcub:=pow_le_pow_left₀ (by positivity) hHL₀_le 3;have hrew:4*(H:E)/(L₀:E)^3=4*((H:E)/(L₀:E))^3/(H:E)^2:=by field_simp [hHR_pos.ne',hL₀_pos.ne']
     rw [hrew];exact zMd (zMa hcub (by norm_num)) (by positivity)
    have h2:(4*(192*LogH)^3/(H:E)^2)*((6*LogH)*(H:E)^r) = (4*192^3*6:E)*LogH^4*(H:E)^(r-2):=by
     have hHr:(H:E)^r/(H:E)^2=(H:E)^(r-2):=by
      rw [sub_eq_add_neg,zMg hHR_pos,rpow_neg hHR_pos.le,← div_eq_mul_inv,Real.rpow_two]
     calc
      (4*(192*LogH)^3/(H:E)^2)*((6*LogH)*(H:E)^r)
        = (4*192^3*6:E)*LogH^4*((H:E)^r/(H:E)^2):=by ring
      _ = (4*192^3*6:E)*LogH^4*(H:E)^(r-2):=by rw [hHr]
    calc
     4*(H:E)/(L₀:E)^3*((K_P:E)*(H:E)^r)
       ≤ (4*(192*LogH)^3/(H:E)^2)*((6*LogH)*(H:E)^r) :=
      mul_le_mul h1 (zMb hK_P_le (by positivity)) (by positivity) (by positivity)
     _ = (4*192^3*6:E)*LogH^4*(H:E)^(r-2):=h2
     _ <= (2*10^8:E)*LogH^4*(H:E)^(r-2):=by
      have hnn:0<=LogH^4*(H:E)^(r-2):=by positivity
      have hnum:(4*192^3*6:E)<=2*10^8:=by norm_num
      nlinarith
   let W:E:=14*10^8*LogH^4*(H:E)^(r-2);have hW_pos:0 < W:=by dsimp [W];positivity
   have hH_10ε_le_13:(H:E)^(10*ε)<=(H:E)^(1/3:E) :=zMe hHR_ge1 (by linarith);have hH_10ε_le_110:(H:E)^(10*ε)<=(H:E)^(1/10:E) :=zMe hHR_ge1 (by linarith);have hLog5_10ε:10^17*LogH^5<=(H:E)^(10*ε):=hTh1
   have hLog4_10ε:10^17*LogH^4<=(H:E)^(10*ε):=by
    have:LogH^4<=LogH^5:=by nlinarith [zMr (show 0<=LogH by linarith) 4]
    linarith
   have hT1:W*(6000*(N:E)*(H:E)^2/(P:E)^3)<=(N:E):=by
    have hP3:(H:E)^3/64<=(P:E)^3:=by
     have h1:(H:E)/4<=(P:E):=by
      have:(H:E)<=4*(P:E):=by exact_mod_cast h4P_ge_H
      linarith
     have hp:=pow_le_pow_left₀ (by positivity) h1 3
     have:((H:E)/4)^3=(H:E)^3/64:=by ring
     linarith
    have hfrac:6000*(N:E)*(H:E)^2/(P:E)^3<=384000*(N:E)/(H:E):=by
     calc
      6000*(N:E)*(H:E)^2/(P:E)^3
        ≤ 6000*(N:E)*(H:E)^2/((H:E)^3/64) :=
       zMc (by positivity) (by positivity) hP3
      _ = 384000*(N:E)/(H:E):=by field_simp [hHR_pos.ne'];ring
    have hHr3:(H:E)^(r-2)/(H:E)<=(H:E)^(-(1/3:E)):=by
     rw [div_eq_mul_inv,← zQbq,← zMg hHR_pos];exact zMe hHR_ge1 (by linarith)
    calc
     W*(6000*(N:E)*(H:E)^2/(P:E)^3)
       ≤ W*(384000*(N:E)/(H:E)):=zMa hfrac hW_pos.le
     _ = (14*10^8*384000*LogH^4)*((H:E)^(r-2)/(H:E))*(N:E):=by dsimp [W];ring
     _ <= (10^17*LogH^4)*(H:E)^(-(1/3:E))*(N:E):=by
      have hc:(14*10^8*384000:E)*LogH^4<=10^17*LogH^4 :=zMb (by norm_num) (by positivity);exact zMb (mul_le_mul hc hHr3 (by positivity) (by positivity)) hN_pos.le
     _ <= (H:E)^(1/3:E)*(H:E)^(-(1/3:E))*(N:E) :=zMb (zMb (hLog4_10ε.trans hH_10ε_le_13) (by positivity)) hN_pos.le
     _ = (N:E):=by rw [← zMg hHR_pos];norm_num
   have hT2:W*(200*(N:E)*(H:E)/(P:E)^3)<=(N:E):=by
    have hle:200*(N:E)*(H:E)/(P:E)^3<=6000*(N:E)*(H:E)^2/(P:E)^3:=by
     apply zMd _ (by positivity);have hHsq:(H:E)<=(H:E)^2:=by nlinarith
     have h1:200*(H:E)<=6000*(H:E)^2:=by linarith
     have h2:=zMa h1 hN_pos.le;linarith
    exact (zMa hle hW_pos.le).trans hT1
   have hT3:W*(200000*(H:E)^3)<=(N:E):=by
    have hHr1:(H:E)^(r-2)*(H:E)^3<=(H:E)^(11/3:E):=by
     rw [← zMf (H:E) 3,← zMg hHR_pos];exact zMe hHR_ge1 (by push_cast;linarith)
    calc
     W*(200000*(H:E)^3)
       = (14*10^8*200000*LogH^4)*((H:E)^(r-2)*(H:E)^3):=by
      dsimp [W];ring
     _ <= (10^17*LogH^4)*(H:E)^(11/3:E):=by
      have hc:(14*10^8*200000:E)*LogH^4<=10^17*LogH^4 :=zMb (by norm_num) (by positivity);exact mul_le_mul hc hHr1 (by positivity) (by positivity)
     _ <= (H:E)^(1/3:E)*(H:E)^(11/3:E) :=zMb (hLog4_10ε.trans hH_10ε_le_13) (by positivity)
     _ = (H:E)^4:=by rw [← zMg hHR_pos];norm_num
     _ <= (N:E):=hN_ge_H4
   have hT4:W*min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
     (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E))<=(N:E):=by
    by_cases hPgt:(H:E)^(10/9-60*ε) < (P:E)
    ·
     have hP32:(H:E)^(5/3-90*ε)<=(P:E)^(3/2:E):=by
      have hrp:=rpow_le_rpow (by positivity) hPgt.le (by norm_num:(0:E)<=3/2);rw [← rpow_mul hHR_pos.le] at hrp;convert hrp using 2;ring
     have hHexp:(H:E)^(r-2)*(H:E)/(H:E)^(5/3-90*ε) = (H:E)^(-(10*ε)):=by
      rw [div_eq_mul_inv,← rpow_neg hHR_pos.le]
      conv_lhs=>arg 1;arg 2;rw [← rpow_one (H:E)]
      rw [← zMg hHR_pos,← zMg hHR_pos];congr 1;dsimp [ε];ring
     calc
      W*min _ _ <= W*(10^7*(N:E)*(H:E)/(P:E)^(3/2:E)) :=zMa (min_le_left _ _) hW_pos.le
      _ <= W*(10^7*(N:E)*(H:E)/(H:E)^(5/3-90*ε)) :=zMa (zMc (by positivity) (by positivity) hP32) hW_pos.le
      _ = (14*10^15*LogH^4)*((H:E)^(r-2)*(H:E)/(H:E)^(5/3-90*ε))*(N:E):=by dsimp [W];ring
      _ = (14*10^15*LogH^4)*(H:E)^(-(10*ε))*(N:E):=by rw [hHexp]
      _ <= (10^17*LogH^4)*(H:E)^(-(10*ε))*(N:E):=by
       have hc:(14*10^15:E)*LogH^4<=10^17*LogH^4 :=zMb (by norm_num) (by positivity);exact zMb (zMb hc (by positivity)) hN_pos.le
      _ <= (H:E)^(10*ε)*(H:E)^(-(10*ε))*(N:E) :=zMb (zMb hLog4_10ε (by positivity)) hN_pos.le
      _ = (N:E):=by rw [← zMg hHR_pos];simp
    ·
     push Not at hPgt
     have hNgt:(H:E)^(49/9-240*ε) < (N:E):=by
      by_contra hle;push Not at hle;exact hwin ⟨hPgt,hle⟩
     have hP12:(P:E)^(1/2:E)<=(H:E)^(5/9-30*ε):=by
      have hrp:=rpow_le_rpow hP_pos.le hPgt (by norm_num:(0:E)<=1/2);rw [← rpow_mul hHR_pos.le] at hrp;convert hrp using 2;ring
     have hN12:(H:E)^(49/18-120*ε)<=(N:E)^(1/2:E):=by
      have hrp:=rpow_le_rpow (by positivity) hNgt.le (by norm_num:(0:E)<=1/2);rw [← rpow_mul hHR_pos.le] at hrp;convert hrp using 2;ring
     have hHprod:(H:E)^(r-2)*(H:E)^(3/2:E)*(H:E)^(5/9-30*ε) = (H:E)^(49/18-130*ε):=by
      rw [← zMg hHR_pos,← zMg hHR_pos];congr 1;dsimp [ε];ring
     calc
      W*min _ _ <= W*(4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)) :=zMa (min_le_right _ _) hW_pos.le
      _ <= W*(4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(H:E)^(5/9-30*ε)):=by
       apply zMa _ hW_pos.le;exact zMa hP12 (by positivity)
      _ = (14*4*10^12*LogH^4) * ((H:E)^(r-2)*(H:E)^(3/2:E)*(H:E)^(5/9-30*ε)) * (N:E)^(1/2:E):=by dsimp [W];ring
      _ = (56*10^12*LogH^4)*(H:E)^(49/18-130*ε)*(N:E)^(1/2:E):=by rw [hHprod];ring
      _ <= (10^17*LogH^4)*(H:E)^(49/18-130*ε)*(N:E)^(1/2:E):=by
       have hc:(56*10^12:E)*LogH^4<=10^17*LogH^4 :=zMb (by norm_num) (by positivity);exact zMb (zMb hc (by positivity)) (by positivity)
      _ <= (H:E)^(10*ε)*(H:E)^(49/18-130*ε)*(N:E)^(1/2:E) :=zMb (zMb hLog4_10ε (by positivity)) (by positivity)
      _ = (H:E)^(49/18-120*ε)*(N:E)^(1/2:E):=by rw [← zMg hHR_pos];congr 2;ring
      _ <= (N:E)^(1/2:E)*(N:E)^(1/2:E) :=zMb hN12 (by positivity)
      _ = (N:E):=by rw [← zMg hN_pos];norm_num
   have hT5:W*(300*(N:E)^(3/5:E)*(H:E)^(6/5:E))<=(N:E):=by
    have hN25:(H:E)^(2-10*ε)<=(N:E)^(2/5:E):=by
     have hrp:=rpow_le_rpow (by positivity) hN_lb (by norm_num:(0:E)<=2/5);rw [← rpow_mul hHR_pos.le] at hrp;convert hrp using 2;ring
    have hHprod:(H:E)^(1/10:E)*((H:E)^(r-2)*(H:E)^(6/5:E)) ≤ (H:E)^(2-10*ε):=by
     rw [← zMg hHR_pos,← zMg hHR_pos];exact zMe hHR_ge1 (by dsimp [ε];linarith)
    calc
     W*(300*(N:E)^(3/5:E)*(H:E)^(6/5:E))
       = (42*10^10*LogH^4)*((H:E)^(r-2)*(H:E)^(6/5:E)) * (N:E)^(3/5:E):=by dsimp [W];ring
     _ <= (10^17*LogH^4)*((H:E)^(r-2)*(H:E)^(6/5:E)) * (N:E)^(3/5:E):=by
      have hc:(42*10^10:E)*LogH^4<=10^17*LogH^4 :=zMb (by norm_num) (by positivity);exact zMb (zMb hc (by positivity)) (by positivity)
     _ <= (H:E)^(1/10:E)*((H:E)^(r-2)*(H:E)^(6/5:E)) * (N:E)^(3/5:E) := zMb
       (zMb (hLog4_10ε.trans hH_10ε_le_110) (by positivity)) (by positivity)
     _ <= (H:E)^(2-10*ε)*(N:E)^(3/5:E) :=zMb hHprod (by positivity)
     _ <= (N:E)^(2/5:E)*(N:E)^(3/5:E) :=zMb hN25 (by positivity)
     _ = (N:E):=by rw [← zMg hN_pos];norm_num
   have hT6:W*(800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))<=(N:E):=by
    have hN13:(H:E)^(5/3-25*ε/3)<=(N:E)^(1/3:E):=by
     have hrp:=rpow_le_rpow (by positivity) hN_lb (by norm_num:(0:E)<=1/3);rw [← rpow_mul hHR_pos.le] at hrp;convert hrp using 2;ring
    have hHprod:(H:E)^(10*ε)*((H:E)^(r-2)*(H:E)) ≤ (H:E)^(5/3-25*ε/3):=by
     conv_lhs=>arg 2;arg 2;rw [← rpow_one (H:E)]
     rw [← zMg hHR_pos,← zMg hHR_pos];exact zMe hHR_ge1 (by dsimp [ε];linarith)
    calc
     W*(800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))
       ≤ W*(800*(200*LogH)*(H:E)*(N:E)^(2/3:E)):=by
      apply zMa _ hW_pos.le;have h1:800*(D':E)^(1/3:E)<=800*(200*LogH) :=zMa hD'_13 (by norm_num);exact zMb (zMb h1 hHR_pos.le) (by positivity)
     _ = (224*10^12*LogH^5)*((H:E)^(r-2)*(H:E))*(N:E)^(2/3:E):=by dsimp [W];ring
     _ <= (10^17*LogH^5)*((H:E)^(r-2)*(H:E))*(N:E)^(2/3:E):=by
      have hc:(224*10^12:E)*LogH^5<=10^17*LogH^5 :=zMb (by norm_num) (by positivity);exact zMb (zMb hc (by positivity)) (by positivity)
     _ <= (H:E)^(10*ε)*((H:E)^(r-2)*(H:E))*(N:E)^(2/3:E) :=zMb (zMb hLog5_10ε (by positivity)) (by positivity)
     _ <= (H:E)^(5/3-25*ε/3)*(N:E)^(2/3:E) :=zMb hHprod (by positivity)
     _ <= (N:E)^(1/3:E)*(N:E)^(2/3:E) :=zMb hN13 (by positivity)
     _ = (N:E):=by rw [← zMg hN_pos];norm_num
   have hT7:W*(2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))<=(N:E):=by
    have hN12:(H:E)^(5/2-25*ε/2)<=(N:E)^(1/2:E):=by
     have hrp:=rpow_le_rpow (by positivity) hN_lb (by norm_num:(0:E)<=1/2);rw [← rpow_mul hHR_pos.le] at hrp;convert hrp using 2;ring
    have hHprod:(H:E)^(1/3:E)*((H:E)^(r-2)*(H:E)^(3/2:E)) ≤ (H:E)^(5/2-25*ε/2):=by
     rw [← zMg hHR_pos,← zMg hHR_pos];exact zMe hHR_ge1 (by dsimp [ε];linarith)
    calc
     W*(2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))
       ≤ W*(2000*(200*LogH)*(H:E)^(3/2:E)*(N:E)^(1/2:E)):=by
      apply zMa _ hW_pos.le;have h1:2000*(D':E)^(1/3:E)<=2000*(200*LogH) :=zMa hD'_13 (by norm_num);exact zMb (zMb h1 (by positivity)) (by positivity)
     _ = (56*10^13*LogH^5)*((H:E)^(r-2)*(H:E)^(3/2:E)) * (N:E)^(1/2:E):=by dsimp [W];ring
     _ <= (10^17*LogH^5)*((H:E)^(r-2)*(H:E)^(3/2:E)) * (N:E)^(1/2:E):=by
      have hc:(56*10^13:E)*LogH^5<=10^17*LogH^5 :=zMb (by norm_num) (by positivity);exact zMb (zMb hc (by positivity)) (by positivity)
     _ <= (H:E)^(1/3:E)*((H:E)^(r-2)*(H:E)^(3/2:E)) * (N:E)^(1/2:E) := zMb
       (zMb (hLog5_10ε.trans hH_10ε_le_13) (by positivity)) (by positivity)
     _ <= (H:E)^(5/2-25*ε/2)*(N:E)^(1/2:E) :=zMb hHprod (by positivity)
     _ <= (N:E)^(1/2:E)*(N:E)^(1/2:E) :=zMb hN12 (by positivity)
     _ = (N:E):=by rw [← zMg hN_pos];norm_num
   have hW_sex:W*(zZn N H P D D':E)<=7*(N:E):=by
    have h1:=zMa hsex hW_pos.le;rw [mul_add,mul_add,mul_add,mul_add,mul_add,mul_add] at h1;linarith
   have hprod_le:((zZs N H P L₀).card:E)*((K_P:E)*(H:E)^r)<=(N:E):=by
    calc
     ((zZs N H P L₀).card:E)*((K_P:E)*(H:E)^r)
       ≤ (4*(H:E)/(L₀:E)^3*(zZn N H P D D':E)) * ((K_P:E)*(H:E)^r) :=
      zMb hdc (by positivity)
     _ = (4*(H:E)/(L₀:E)^3*((K_P:E)*(H:E)^r)) * (zZn N H P D D':E):=by ring
     _ <= (2*10^8*LogH^4*(H:E)^(r-2))*(zZn N H P D D':E) :=zMb hpref (zQg _)
     _ = (W*(zZn N H P D D':E))/7:=by dsimp [W];ring
     _ <= (7*(N:E))/7:=zMd hW_sex (by norm_num)
     _ = (N:E):=by ring
   exact (le_div_iff₀ (by positivity)).mpr hprod_le
 have htot:((zZah N H).card:E) ≤ ((zZr N H P₁).card:E) + ∑ t∈zQa K_P,((zZs N H (P_of t) L₀).card:E):=by
  have h1:(zZah N H).card<=(zZr N H P₁).card + ((zQa K_P).biUnion (fun t=>zZs N H (P_of t) L₀)).card :=(zQi hcov).trans (zQaq _ _)
  have h2:((zQa K_P).biUnion (fun t=>zZs N H (P_of t) L₀)).card ≤ ∑ t∈zQa K_P,(zZs N H (P_of t) L₀).card:=zQD;exact_mod_cast h1.trans (zQaQ h2 _)
 have hdyad_sum:∑ t∈zQa K_P,((zZs N H (P_of t) L₀).card:E) ≤ (N:E)/(H:E)^r:=by
  calc
   _ <= ∑ _t∈zQa K_P,((N:E)/((K_P:E)*(H:E)^r)):=zMl hP_bound
   _ = (K_P:E)*((N:E)/((K_P:E)*(H:E)^r)):=by simp
   _ = (N:E)/(H:E)^r:=by field_simp [hK_P_pos.ne']
 have h5:4*(N:E)/(H:E)^r+(N:E)/(H:E)^r=5*(N:E)/(H:E)^r:=by ring
 linarith
theorem zZcA :
  OMA.zZc.H2:=by
 intro r hr_pos hr_lt;let r':E:=max r (13/5);have hr'_lo:5/2<=r':=le_trans (by norm_num) (zMn r (13/5));have hr'_hi:r' < 8/3:=max_lt hr_lt (by norm_num);have hr_le_r':r<=r':=zMm _ _;let ε:E:=(8/3-r')/100
 have hε_pos:0 < ε:=by dsimp [ε];linarith
 have hε_le:ε<=1/1000:=by
  have:(13/5:E)<=r':=zMn _ _
  dsimp [ε];linarith
 obtain ⟨N_gap,hN_gap_ge,hGap⟩:=zZae hε_pos hε_le;obtain ⟨H₀,hH₀_ge,hDyad⟩:=zZcp hr'_lo hr'_hi;let K₀:ℕ:=Nat.log 2 (2*H₀)+4;let C:E:=max (10*((2:E)^r')^K₀) (100*(2:E)^r')
 have hC_pos:0 < C:=lt_of_lt_of_le (by positivity) (zMn _ _);refine ⟨C,hC_pos,?_⟩;rw [zQbv];let X₀:E:=max (N_gap:E) ((N_gap:E)^3+100);refine ⟨X₀,?_⟩;intro x hx k;have hx_ge_gap:(N_gap:E)<=x:=le_trans (zMm _ _) hx
 have hx_ge_cube:(N_gap:E)^3+100<=x:=le_trans (zMn _ _) hx;have hx_ge100:(100:E)<=x:=by linarith [show (0:E)<=(N_gap:E)^3 by positivity]
 let X:ℕ:=2*⌊x⌋₊+5
 have hX_ge_gap:N_gap<=X:=by
  have hfl:x-1 < (⌊x⌋₊:E):=Nat.sub_one_lt_floor x;have h1:(N_gap:E)<=(X:E):=by dsimp [X];push_cast;linarith
  exact_mod_cast h1
 have hX_le_3x:(X:E)<=3*x:=by
  have hfl:(⌊x⌋₊:E)<=x:=zQbw (by linarith);dsimp [X];push_cast;linarith
 have h2r_le:((2:E)^r)^k<=((2:E)^r')^k:=by
  apply pow_le_pow_left₀ (by positivity);exact zMe (by norm_num) hr_le_r'
 let badX:=(zQa X).filter (fun v=>∀ j∈zQs 0 (2^k/2),¬ Squarefree (v+j));have hbad_mem:∀ v,v∈badX<->v < X/\∀ j∈zQs 0 (2^k/2),¬ Squarefree (v+j) := fun v=>by simp only [badX,zMj,zQh]
 dsimp only
 suffices hmain:((2:E)^r')^k*(badX.card:E)<=C*x by
  have hstep:=(zMb h2r_le (zQg badX.card)).trans hmain
  refine (le_of_eq ?_).trans hstep;congr 3;ext v;simp only [badX,X,zMj]
 by_cases hk:k < K₀
 ·
  have hcard:(badX.card:E)<=3*x:=by
   have h1:badX.card<=X := (zQi (fun v hv=>zQh.mpr ((hbad_mem v).mp hv).1)).trans
     (card_range X).le
   exact (by exact_mod_cast h1:(badX.card:E)<=(X:E)).trans hX_le_3x
  have h2pow:((2:E)^r')^k<=((2:E)^r')^K₀:=by
   have hbase:(1:E)<=(2:E)^r':=one_le_rpow (by norm_num) (by linarith);exact pow_le_pow_right₀ hbase hk.le
  calc
   ((2:E)^r')^k*(badX.card:E)
     ≤ ((2:E)^r')^K₀*(3*x):=mul_le_mul h2pow hcard (zQg _) (by positivity)
   _ = (3*((2:E)^r')^K₀)*x:=by ring
   _ <= C*x:=by
    apply zMb _ (by linarith)
    have:=zMm (10*((2:E)^r')^K₀) (100*(2:E)^r')
    linarith [show (0:E)<=((2:E)^r')^K₀ by positivity]
 ·
  push Not at hk
  let H:ℕ:=2^k/2;have hk_ge4:4<=k:=by dsimp [K₀] at hk;omega
  have hH_eq:H=2^(k-1):=by
   dsimp [H];have hk1:k=(k-1)+1:=by omega
   conv_lhs=>rw [hk1,pow_succ,Nat.mul_div_cancel _ (by norm_num)]
  have h4H:4∣H:=by
   rw [hH_eq];have hk3:k-1=(k-3)+2:=by omega
   rw [hk3,pow_add];exact ⟨2^(k-3),by ring⟩
  have hH_ge_H₀:H₀<=H:=by
   rw [hH_eq];have hlt:2*H₀ < 2^(Nat.log 2 (2*H₀)+1):=zQC (by norm_num) _;have hpow:2^(Nat.log 2 (2*H₀)+1)<=2^(k-1) :=zQU (by norm_num) (by dsimp [K₀] at hk;omega);omega
  have h2r'k:((2:E)^r')^k=(2:E)^r'*(H:E)^r':=by
   have hH_pos:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
   have h2k:(2:E)^k=2*(H:E):=by
    rw [hH_eq];push_cast;have hk1:k=(k-1)+1:=by omega
    conv_lhs=>rw [hk1,pow_succ]
    ring
   calc
    ((2:E)^r')^k=((2:E)^k)^r':=by
     rw [← zMf ((2:E)^r') k,← rpow_mul (by norm_num),mul_comm,rpow_mul (by norm_num),zMf]
    _ = (2*(H:E))^r':=by rw [h2k]
    _ = (2:E)^r'*(H:E)^r':=mul_rpow (by norm_num) hH_pos.le
  by_cases hH_big:(X:E)^(1/5+ε)<=(H:E)
  ·
   have hemp:badX=∅:=by
    rw [zQZ];intro v hv;rcases (hbad_mem v).mp hv with ⟨hv_lt,hno⟩;obtain ⟨j,hj,hsq⟩:=hGap X hX_ge_gap v H hv_lt hH_big;exact hno j hj hsq
   rw [hemp,zQV,zQal,mul_zero];exact zMq hC_pos.le (by linarith)
  ·
   push Not at hH_big
   let M_lo:ℕ:=Nat.log 2 N_gap;let M_hi:ℕ:=Nat.log 2 X
   have hcov_X:badX⊆zQa N_gap ∪
     (zQd M_lo M_hi).biUnion (fun m=>zZah (2^(m+1)) H):=by
    intro v hv;rcases (hbad_mem v).mp hv with ⟨hv_lt,hno⟩
    by_cases hsm:v < N_gap
    · exact zQY _ (zQh.mpr hsm)
    ·
     apply zQW
     push Not at hsm
     let m:=Nat.log 2 v;have hm_lo:M_lo<=m:=zQan hsm;have hm_hi:m<=M_hi:=zQan hv_lt.le;have hv_ge:2^m<=v:=zQK 2 (by omega);have hv_lt2:v < 2^(m+1):=zQC (by norm_num) v
     have hhalf:2^(m+1)/2=2^m:=by rw [pow_succ,Nat.mul_div_cancel _ (by norm_num)]
     exact zQk.mpr ⟨m,zQf.mpr ⟨hm_lo,hm_hi⟩,zMj.mpr ⟨zQe.mpr ⟨hhalf ▸ hv_ge,hv_lt2⟩,hno⟩⟩
   have hcard_split:(badX.card:E) ≤ (N_gap:E)+∑ m∈zQd M_lo M_hi,((zZah (2^(m+1)) H).card:E):=by
    have h1:badX.card<=(zQa N_gap).card + ((zQd M_lo M_hi).biUnion (fun m=>zZah (2^(m+1)) H)).card :=(zQi hcov_X).trans (zQaq _ _)
    have h2:((zQd M_lo M_hi).biUnion (fun m=>zZah (2^(m+1)) H)).card ≤ ∑ m∈zQd M_lo M_hi,(zZah (2^(m+1)) H).card:=zQD;rw [card_range] at h1;exact_mod_cast h1.trans (zQaQ h2 _)
   have hblock:∀ m∈zQd M_lo M_hi,((zZah (2^(m+1)) H).card:E)<=5*((2^(m+1):ℕ):E)/(H:E)^r':=by
    intro m hm;have hm_lo:M_lo<=m:=(zQf.mp hm).1
    have hNm_ge:N_gap<=2^(m+1):=by
     have h1:N_gap < 2^(M_lo+1):=zQC (by norm_num) N_gap;have h2:2^(M_lo+1)<=2^(m+1):=zQU (by norm_num) (by omega);omega
    by_cases hH_ge_Nm:((2^(m+1):ℕ):E)^(1/5+ε)<=(H:E)
    ·
     have hemp:zZah (2^(m+1)) H=∅:=by
      rw [zQZ];intro v hv;rcases zMj.mp hv with ⟨hv_ico,hno⟩;obtain ⟨j,hj,hsq⟩:=hGap (2^(m+1)) hNm_ge v H (zQe.mp hv_ico).2 hH_ge_Nm;exact hno j hj hsq
     rw [hemp,zQV,zQal];positivity
    ·
     push Not at hH_ge_Nm
     exact hDyad (2^(m+1)) H hH_ge_H₀ h4H hH_ge_Nm
   have hgeom:∑ m∈zQd M_lo M_hi,((2^(m+1):ℕ):E)<=4*(X:E):=by
    have hsub:zQd M_lo M_hi⊆zQa (M_hi+1):=by
     intro m hm;exact zQh.mpr (zQbH (zQf.mp hm).2)
    have hsum_range:∑ m∈zQa (M_hi+1),(2:E)^(m+1) = 2*((2:E)^(M_hi+1)-1):=by
     induction M_hi with
     | zero=>norm_num
     | succ n ih =>
      rw [sum_range_succ,ih,pow_succ];ring
    have hpow_le:(2:E)^M_hi<=(X:E):=by exact_mod_cast zQK 2 (by omega)
    calc
     ∑ m∈zQd M_lo M_hi,((2^(m+1):ℕ):E)
       ≤ ∑ m∈zQa (M_hi+1),((2^(m+1):ℕ):E) :=
      zQu hsub (fun _ _ _=>zQg _)
     _ = ∑ m∈zQa (M_hi+1),(2:E)^(m+1):=by apply zMi rfl;intro m _;push_cast;rfl
     _ = 2*((2:E)^(M_hi+1)-1):=hsum_range
     _ <= 4*(2:E)^M_hi:=by rw [pow_succ];linarith
     _ <= 4*(X:E):=by linarith
   have hsmall_term:(H:E)^r'*(N_gap:E)<=(X:E):=by
    have hX_pos:(0:E) < (X:E):=by exact_mod_cast (show 0 < X by omega)
    have hX_ge1:(1:E)<=(X:E):=by exact_mod_cast (show 1<=X by omega)
    have hHr':(H:E)^r'<=(X:E)^(2/3:E):=by
     calc
      (H:E)^r'<=((X:E)^(1/5+ε))^r' :=rpow_le_rpow (zQg H) hH_big.le (by linarith)
      _ = (X:E)^((1/5+ε)*r'):=(rpow_mul hX_pos.le _ _).symm
      _ <= (X:E)^(2/3:E) :=zMe hX_ge1 (by nlinarith)
    have hNgap_le:(N_gap:E)<=(X:E)^(1/3:E):=by
     have h1:(N_gap:E)^3<=(X:E):=by
      have hfl:x-1 < (⌊x⌋₊:E):=Nat.sub_one_lt_floor x;dsimp [X];push_cast;linarith
     have hrp:=rpow_le_rpow (by positivity) h1 (by norm_num:(0:E)<=1/3);rw [← zMf (N_gap:E) 3,← rpow_mul (zQg _)] at hrp;norm_num at hrp;exact hrp
    calc
     (H:E)^r'*(N_gap:E)<=(X:E)^(2/3:E)*(X:E)^(1/3:E) :=mul_le_mul hHr' hNgap_le (zQg _) (by positivity)
     _ = (X:E):=by rw [← zMg hX_pos];norm_num
   have hH_pos:(0:E) < (H:E):=by exact_mod_cast (show 0 < H by omega)
   have hHr'_pos:0 < (H:E)^r':=rpow_pos_of_pos hH_pos r'
   have hdyad_tot:(H:E)^r'*∑ m∈zQd M_lo M_hi,((zZah (2^(m+1)) H).card:E) ≤ 20*(X:E):=by
    calc
     (H:E)^r'*∑ m∈zQd M_lo M_hi,((zZah (2^(m+1)) H).card:E)
       ≤ (H:E)^r'*∑ m∈zQd M_lo M_hi,(5*((2^(m+1):ℕ):E)/(H:E)^r') :=
      zMa (zMl hblock) hHr'_pos.le
     _ = 5*∑ m∈zQd M_lo M_hi,((2^(m+1):ℕ):E):=by
      rw [zQz,zQz];apply zMi rfl;intro m _;field_simp [hHr'_pos.ne']
     _ <= 5*(4*(X:E)):=zMa hgeom (by norm_num)
     _ = 20*(X:E):=by ring
   calc
    ((2:E)^r')^k*(badX.card:E)
      = (2:E)^r'*((H:E)^r'*(badX.card:E)):=by rw [h2r'k];ring
    _ <= (2:E)^r'*((H:E)^r' * ((N_gap:E)+∑ m∈zQd M_lo M_hi,((zZah (2^(m+1)) H).card:E))) :=zMa (zMa hcard_split hHr'_pos.le) (by positivity)
    _ = (2:E)^r'*((H:E)^r'*(N_gap:E) + (H:E)^r'*∑ m∈zQd M_lo M_hi,((zZah (2^(m+1)) H).card:E)):=by ring
    _ <= (2:E)^r'*((X:E)+20*(X:E)) :=zMa (add_le_add hsmall_term hdyad_tot) (by positivity)
    _ = 21*(2:E)^r'*(X:E):=by ring
    _ <= 21*(2:E)^r'*(3*x) :=zMa hX_le_3x (by positivity)
    _ = (63*(2:E)^r')*x:=by ring
    _ <= C*x:=by
     apply zMb _ (by linarith)
     have:=zMn (10*((2:E)^r')^K₀) (100*(2:E)^r')
     linarith [show (0:E) < (2:E)^r' by positivity]
end
end zZca
theorem zZcu : OMA.zZc.H2 :=
  zZca.zZcA


/- Final Assembly -/

theorem result : OMA.zZd.H2 :=
  OMA.zZc.main zZcv zZcu

end Child1
theorem OMA.solution : type_of% @Erdos145.erdos_145.variants.lt_eleven_thirds := OMA.zZd.main Child0.result Child1.result
