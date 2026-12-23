import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1
import Mathlib
open ArithmeticFunction renaming moebius → 𝒝,zeta → 𝓷,one_apply → 𝓸,moebius_sq_eq_one_of_squarefree → 𝓹,moebius_mul_coe_zeta → 𝓺,moebius_apply_one → 𝓻,isMultiplicative_moebius → 𝓼,coe_mul_zeta_apply → 𝓽,abs_moebius_le_one → 𝓾
open Finset renaming mem_filter → 𝒜,mem_Icc → 𝒞,Icc → 𝒠,sum_congr → 𝒡,range → 𝒣,mul_sum → 𝒥,mem_product → 𝒧,mem_range → 𝒩,sum_filter → 𝒬,mem_coe → 𝒭,filter_subset → 𝒯,sum_le_sum_of_subset_of_nonneg → 𝒰,sum_nonneg → 𝒴,sum_mul → 𝒵,sum_comm → 𝒻,sum_le_sum → 𝒽,prod_coe_sort → 𝒾,prod_pos → 𝒿,subset_union_right → 𝓁,subset_union_left → 𝓂,sum_product' → 𝓇,card_le_card → 𝓈,mem_union → 𝓌,univ → 𝓍,mem_univ → 𝓏,card_bij → 𝓐,card_le_card_of_injOn → 𝓑,sum_bij → 𝓖,sum_prod_piFinset → 𝓙,prod_inv_distrib → 𝓜,disjoint_left → 𝓦,prod_le_prod → 𝓩,sum_eq_zero → 𝓪,mem_biUnion → 𝓫,prod_union → 𝓰,prod_congr → 𝓱,sum_const → 𝓳,mem_sdiff → 𝓴,sum_div → 𝓶,sum_singleton → 𝔓,sum_product → 𝔔,sum_pos' → 𝔕,sum_ite_eq' → 𝔖,sum_image → 𝔗,sum_fiberwise_of_maps_to → 𝔘,sum_erase_add → 𝔙,sum_bij' → 𝔚,sum_add_distrib → 𝔛,squarefree_prod_of_pairwise_isCoprime → 𝔜,range_eq_Ico → 𝔝,prod_val → 𝔞,prod_union_inter → 𝔟,prod_subset_one_on_sdiff → 𝔡,prod_subset → 𝔢,prod_one_add → 𝔣,prod_nonneg → 𝔤,prod_mul_distrib → 𝔥,prod_le_prod' → 𝔦,prod_dvd_prod_of_subset → 𝔧,prod_div_distrib → 𝔨,mem_union_right → 𝔩,mem_union_left → 𝔪,mem_singleton → 𝔫,mem_powerset → 𝔬,mem_erase → 𝔭,image_subset_iff → 𝔮,filter_union → 𝔯,filter_biUnion → 𝔰,filter → 𝔱,dvd_prod_of_mem → 𝔲,card_union_of_disjoint → 𝔳,card_union_le → 𝔴,card_range → 𝔵,card_product → 𝔶,card_pair → 𝔷,card_biUnion → 𝔸,card → 𝔹
open Fintype renaming mem_piFinset → 𝓡,piFinset → 𝓯
open Nat renaming mul_div_cancel' → 𝒢,prime_of_mem_primeFactors → 𝒤,le_of_dvd → 𝒦,dvd_of_mem_divisors → 𝒪,pos_of_mem_divisors → 𝒱,modEq_zero_iff_dvd → 𝒲,pos_of_ne_zero → 𝒳,mod_eq_of_lt → 𝒶,mem_divisors → 𝒷,squarefree_iff_factorization_le_one → 𝒸,add_mul_mod_self_right → 𝒹,support_factorization → 𝒺,mul_le_mul_right → 𝓀,div_pos → 𝓃,exists_prime_and_dvd → 𝓄,gcd_dvd_left → 𝓅,cast_nonneg → 𝓆,primeFactors_mul → 𝓉,pow_le_pow_left → 𝓊,prod_factorization_pow_eq_self → 𝓋,gcd_dvd_right → 𝓎,mul_mod_left → 𝓒,dvd_gcd → 𝓓,coprime_of_squarefree_mul → 𝓗,ordProj_dvd → 𝓘,mod_lt → 𝓚,mul_le_mul → 𝓛,mul_dvd_mul_iff_left → 𝓠,mul_div_cancel_left → 𝓣,gcd_pos_of_pos_left → 𝓥,squarefree_mul_iff → 𝓨,mul_pos → 𝓬,mem_primeFactors → 𝓭,div_le_div_right → 𝓮,le_findGreatest → 𝓲,dvd_lcm_right → 𝓵,dvd_lcm_left → 𝔁,dvd_antisymm → 𝔂,le_self_pow → 𝔃,lcm_ne_zero → 𝔄,div_add_mod → 𝔅,mul_div_le → 𝔆,mod_modEq → 𝔈,mod_self → 𝔋,mod_mod → 𝔌,cast_le → 𝔍,add_mod → 𝔎,sqrt → 𝔐
open Rat renaming cast_natCast → 𝔀,cast_sum → 𝔉,cast_inv → 𝔊
open Real renaming log → 𝒨,log_nonneg → 𝓔,log_le_log → 𝓿,log_pow → 𝔇,log_pos → 𝕀,log_le_sub_one_of_pos → 𝕁
open ZMod renaming natCast_eq_zero_iff → 𝒼,val_natCast_of_lt → 𝓢,natCast_zmod_val → 𝓧,val_lt → 𝔺,val → 𝔾,chineseRemainder → 𝔿


-- Credit: @mattdax
/-!
# Upper bound for the number of rough shifts

For a prime p to contribute to the moving-cutoff count, it is necessary that
p+2 have no prime factor q with q^10 ≤ p+2. Take M^24 ≤ X ≤ M^48 and sieve
at level R = M². On p > R^10 the product p(p+2) has no prime factor at most R.
The two-dimensional Selberg denominator is at least (log M / 2)². Even after
allowing all smaller p and the finite sieve error, the count times (log X)²
is bounded by 21000 X for all X ≥ 2^24.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos912.erdos_912.R2.H1.lean (via LTS Wiki)
-- The finite Selberg sieve and lower bound for its denominator are adapted from @nnkostov.
-- For this application only the first coordinate must be prime. The large range starts at R^10.
namespace TwinUpper

open Finset Filter Asymptotics
open scoped BigOperators Topology

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : α → β) {f : α → ℝ} {g : β → ℝ}
    (hmaps : ∀ a ∈ s, e a ∈ t)
    (hinj : Set.InjOn e (s : Set α))
    (hle : ∀ a ∈ s, f a ≤ g (e a))
    (hnn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := 𝒽 hle
    _ = ∑ b ∈ s.image e, g b := (𝔗 (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ b ∈ t, g b := 𝒰 (𝔮.mpr hmaps)
        (fun b hb _ => hnn b hb)

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := 𝔜 (fun p hp q hq h =>
    Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr h)) fun p hp =>
      (hS p hp).squarefree

/- ### Section 1: Multiplicative Sieve Functions and Counting Mod q -/

private def omegaD (d p : ℕ) : ℕ := if p ∣ d then 1 else 2

private def gD (d q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, omegaD d p

private noncomputable def rhoD (d q : ℕ) : ℝ := (gD d q : ℝ) / (q : ℝ)

private noncomputable def hD (d k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ))

noncomputable def weightW (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))

private lemma omegaD_pos (d p : ℕ) : 0 < omegaD d p := by
  unfold omegaD; split_ifs <;> norm_num

private lemma omegaD_le_two (d p : ℕ) : omegaD d p ≤ 2 := by
  unfold omegaD; split_ifs <;> norm_num

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [𝒸 (𝔄 ha.ne_zero hb.ne_zero)]
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply]
  exact sup_le ((𝒸 ha.ne_zero).mp ha p)
    ((𝒸 hb.ne_zero).mp hb p)

private lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [𝓭, 𝓌, ne_eq, 𝔄 ha hb, not_false_eq_true,
    and_true]
  refine ⟨fun ⟨hp, hpd⟩ => ?_, ?_⟩
  · have hmul : p ∣ a * b := hpd.trans (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, hpa, -⟩ | ⟨hp, hpb, -⟩)
    · exact ⟨hp, hpa.trans (𝔁 a b)⟩
    · exact ⟨hp, hpb.trans (𝓵 a b)⟩

private lemma gD_one (d : ℕ) : gD d 1 = 1 := by
  simp [gD]

private lemma gD_prime {d p : ℕ} (hp : p.Prime) : gD d p = omegaD d p := by
  simp [gD, hp.primeFactors]

private lemma gD_pos (d q : ℕ) : 0 < gD d q := by
  unfold gD
  exact 𝒿 fun p _ => omegaD_pos d p

private lemma gD_mul_coprime {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    gD d (a * b) = gD d a * gD d b := by
  unfold gD
  rw [𝓉 ha hb, 𝓰 hab.disjoint_primeFactors]

private lemma gD_lcm_mul_gcd {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gD d (Nat.lcm a b) * gD d (Nat.gcd a b) = gD d a * gD d b := by
  unfold gD
  rw [primeFactors_lcm_eq ha hb, Nat.primeFactors_gcd ha hb]
  exact 𝔟

private lemma gD_le_card_divisors {d q : ℕ} (hq : q ≠ 0) :
    gD d q ≤ q.divisors.card := by
  rw [Nat.card_divisors hq]
  exact 𝔦 fun p hp => (omegaD_le_two d p).trans
    (Nat.succ_le_succ (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (by simpa using hp))))

private lemma rhoD_pos {d q : ℕ} (hq : 0 < q) : 0 < rhoD d q := by
  unfold rhoD
  exact div_pos (by exact_mod_cast gD_pos d q) (by exact_mod_cast hq)

private lemma rhoD_one (d : ℕ) : rhoD d 1 = 1 := by
  simp [rhoD, gD_one]

private lemma rhoD_prime {d p : ℕ} (hp : p.Prime) :
    rhoD d p = (omegaD d p : ℝ) / (p : ℝ) := by
  simp [rhoD, gD_prime hp]

private lemma rhoD_lcm_eq {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rhoD d (Nat.lcm a b) = rhoD d a * rhoD d b / rhoD d (Nat.gcd a b) := by
  unfold rhoD
  have hgcd_pos : 0 < Nat.gcd a b := 𝓥 b ha
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hgl : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hgd : (gD d (Nat.lcm a b) : ℝ) * (gD d (Nat.gcd a b) : ℝ) =
      (gD d a : ℝ) * (gD d b : ℝ) := by
    exact_mod_cast gD_lcm_mul_gcd ha.ne' hb.ne'
  have hg_ne : (gD d (Nat.gcd a b) : ℝ) ≠ 0 := by exact_mod_cast (gD_pos d _).ne'
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hgcd_ne : (Nat.gcd a b : ℝ) ≠ 0 := by positivity
  have hlcm_ne : (Nat.lcm a b : ℝ) ≠ 0 := by positivity
  field_simp
  calc (gD d (Nat.lcm a b) : ℝ) * (a : ℝ) * (b : ℝ) * (gD d (Nat.gcd a b) : ℝ)
      = ((gD d (Nat.lcm a b) : ℝ) * (gD d (Nat.gcd a b) : ℝ)) * ((a : ℝ) * (b : ℝ)) := by ring
    _ = ((gD d a : ℝ) * (gD d b : ℝ)) * ((Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ)) := by
        rw [hgd, hgl]
    _ = (Nat.lcm a b : ℝ) * (gD d a : ℝ) * (gD d b : ℝ) * (Nat.gcd a b : ℝ) := by ring

private lemma hD_factor_pos {d p : ℕ} (hd : 2 ∣ d) (hp : p.Prime) :
    0 < (((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ)) := by
  have hω_pos : (0 : ℝ) < omegaD d p := by exact_mod_cast omegaD_pos d p
  refine div_pos ?_ hω_pos
  rcases eq_or_ne p 2 with rfl | hp2
  · have h2 : omegaD d 2 = 1 := by simp [omegaD, hd]
    rw [h2]; norm_num
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hω2 : omegaD d p ≤ 2 := omegaD_le_two d p
    have : (omegaD d p : ℝ) ≤ 2 := by exact_mod_cast hω2
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith

private lemma hD_pos {d k : ℕ} (hd : 2 ∣ d) : 0 < hD d k := by
  unfold hD
  exact 𝒿 fun p hp => hD_factor_pos hd (𝒤 hp)

private lemma hD_one (d : ℕ) : hD d 1 = 1 := by
  simp [hD]

private lemma hD_prime {d p : ℕ} (hp : p.Prime) :
    hD d p = ((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ) := by
  simp [hD, hp.primeFactors]

private lemma hD_mul_coprime {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    hD d (a * b) = hD d a * hD d b := by
  unfold hD
  rw [𝓉 ha hb, 𝓰 hab.disjoint_primeFactors]

private lemma sum_hD_divisors {d q : ℕ} (hq : Squarefree q) :
    ∑ k ∈ q.divisors, hD d k = (rhoD d q)⁻¹ := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hq,
    Nat.sum_divisors_filter_squarefree hq.ne_zero, Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors, 𝒡 rfl fun (t : Finset ℕ) ht => show hD d t.val.prod = ∏ p ∈ t, ((p : ℝ) - omegaD d p) / omegaD d p
      by rw [𝔞, hD]; erw [Nat.primeFactors_prod fun p hp => 𝒤 (𝔬.1 ht hp)],
    ← 𝔣, rhoD, gD, inv_div]
  conv_rhs => arg 1; rw [← Nat.prod_primeFactors_of_squarefree hq]
  push_cast
  rw [← 𝔨]
  refine 𝓱 rfl fun p _ => ?_
  have : (omegaD d p : ℝ) ≠ 0 := by exact_mod_cast (omegaD_pos d p).ne'
  field_simp
  ring

private def solCard (d q : ℕ) : ℕ :=
  ((𝒣 q).filter (fun x => q ∣ x * (x + d))).card

private lemma solCard_zmod (d q : ℕ) [NeZero q] :
    solCard d q = (𝓍.filter (fun x : ZMod q => x * (x + d) = 0)).card := by
  refine 𝓐 (fun x _ => (x : ZMod q)) (fun x hx => ?_)
    (fun x₁ hx₁ x₂ hx₂ heq => ?_) fun x hx => ⟨x.val, ?_, 𝓧 x⟩
  · have := (𝒼 _ q).2 (𝒜.1 hx).2
    push_cast at this
    simpa using this
  · have hv := congrArg 𝔾 heq
    rwa [𝓢 (𝒩.1 (𝒜.1 hx₁).1), 𝓢 (𝒩.1 (𝒜.1 hx₂).1)] at hv
  · refine 𝒜.2 ⟨𝒩.2 (𝔺 x), (𝒼 _ q).1 ?_⟩
    push_cast [𝓧]
    simpa using hx

private lemma solCard_prime {d p : ℕ} (hp : p.Prime) : solCard d p = omegaD d p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [solCard_zmod, show 𝓍.filter (fun x : ZMod p => x * (x + d) = 0) =
    {0, -(d : ZMod p)} by ext x; simp [add_eq_zero_iff_eq_neg], omegaD]
  split_ifs with hd
  · simp [(𝒼 d p).2 hd]
  · rw [𝔷]
    intro h
    exact hd ((𝒼 d p).1 (by simpa [eq_comm] using h))

private lemma solCard_mul_coprime {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    solCard d (a * b) = solCard d a * solCard d b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha.ne' hb.ne'⟩
  rw [solCard_zmod, solCard_zmod, solCard_zmod, ← 𝔶]
  let e := 𝔿 hab
  refine 𝓐 (fun x _ => e x) (fun x hx => ?_) (fun x₁ _ x₂ _ h => e.injective h) ?_
  · simpa [Prod.ext_iff] using congrArg e (𝒜.1 hx).2
  · rintro ⟨u, v⟩ huv
    simp only [𝒜, 𝓏, true_and, 𝒧] at huv
    refine ⟨e.symm (u, v), 𝒜.2 ⟨𝓏 _, e.injective ?_⟩,
      e.apply_symm_apply _⟩
    simpa [Prod.ext_iff] using huv

private lemma card_mod_solutions {d q : ℕ} (hq : Squarefree q) :
    ((𝒣 q).filter (fun x => q ∣ x * (x + d))).card = gD d q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases eq_or_ne q 1 with rfl | hq1
    · simp [gD_one]
    obtain ⟨p, hp, q', rfl⟩ := 𝓄 hq1
    have hq' := hq.of_mul_right
    have hc := 𝓗 hq
    have h0 := 𝒳 hq'.ne_zero
    exact (solCard_mul_coprime hp.pos h0 hc).trans (by
      rw [solCard_prime hp, solCard, ih q' (lt_mul_left h0 hp.one_lt) hq',
        gD_mul_coprime hp.ne_zero h0.ne' hc, gD_prime hp])

private lemma card_Icc_shift_eq_range {d q a : ℕ} (hq : 0 < q) :
    ((𝒠 (a * q + 1) (a * q + q)).filter (fun m => q ∣ m * (m + d))).card =
      ((𝒣 q).filter (fun x => q ∣ x * (x + d))).card := by
  refine 𝓐 (fun m _ => m % q) ?_ ?_ ?_
  · intro m hm
    simp only [𝒜, 𝒞] at hm
    simp only [𝒜, 𝒩]
    refine ⟨𝓚 m hq, ?_⟩
    have hcongr : m ≡ m % q [MOD q] := (𝔈 m q).symm
    have hmul := hcongr.mul (hcongr.add_right d)
    exact 𝒲.mp (hmul.symm.trans (𝒲.mpr hm.2))
  · intro m₁ hm₁ m₂ hm₂ hmod
    simp only [𝒜, 𝒞] at hm₁ hm₂
    have hm1_mod : m₁ % q = (m₁ - a * q) % q := by
      have h1 : m₁ = (m₁ - a * q) + a * q := by omega
      conv_lhs => rw [h1, 𝒹]
    have hm2_mod : m₂ % q = (m₂ - a * q) % q := by
      have h2 : m₂ = (m₂ - a * q) + a * q := by omega
      conv_lhs => rw [h2, 𝒹]
    have hmod' : (m₁ - a * q) % q = (m₂ - a * q) % q := by rw [← hm1_mod, ← hm2_mod, hmod]
    have hsub_eq : m₁ - a * q = m₂ - a * q := by
      have h1_le : m₁ - a * q ≤ q := by omega
      have h2_le : m₂ - a * q ≤ q := by omega
      have h1_pos : 0 < m₁ - a * q := by omega
      have h2_pos : 0 < m₂ - a * q := by omega
      rcases h1_le.eq_or_lt with h1q | h1q <;> rcases h2_le.eq_or_lt with h2q | h2q
      · omega
      · rw [h1q, 𝔋, 𝒶 h2q] at hmod'; omega
      · rw [h2q, 𝔋, 𝒶 h1q] at hmod'; omega
      · rw [𝒶 h1q, 𝒶 h2q] at hmod'; exact hmod'
    omega
  · intro y hy
    simp only [𝒜, 𝒩] at hy
    by_cases hy0 : y = 0
    · refine ⟨a * q + q, 𝒜.mpr ⟨𝒞.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have h1 : q ∣ a * q + q := ⟨a + 1, by ring⟩
        exact dvd_mul_of_dvd_left h1 _
      · rw [hy0, show a * q + q = (a + 1) * q by ring, 𝓒]
    · refine ⟨a * q + y, 𝒜.mpr ⟨𝒞.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have hcongr : a * q + y ≡ y [MOD q] := by
          rw [Nat.ModEq, 𝔎, 𝓒, zero_add, 𝔌]
        have hmul := hcongr.mul (hcongr.add_right d)
        exact 𝒲.mp (hmul.trans (𝒲.mpr hy.2))
      · rw [𝔎, 𝓒, zero_add, 𝔌, 𝒶 hy.1]

private lemma card_Icc_solutions_err {d q N : ℕ} (hq : Squarefree q) :
    |(((𝒠 1 N).filter (fun m => q ∣ m * (m + d))).card : ℝ) - (N : ℝ) * rhoD d q| ≤
      (gD d q : ℝ) := by
  have hq_pos : 0 < q := 𝒳 hq.ne_zero
  set k := N / q
  set r := N % q
  have hN_eq : N = k * q + r := by rw [mul_comm]; exact (𝔅 N q).symm
  have hr_lt : r < q := 𝓚 N hq_pos
  have hpart : 𝒠 1 N =
      ((𝒣 k).biUnion (fun a => 𝒠 (a * q + 1) (a * q + q))) ∪
        𝒠 (k * q + 1) (k * q + r) := by
    ext m
    simp only [𝒞, 𝓌, 𝓫, 𝒩]
    constructor
    · rintro ⟨hm1, hmN⟩
      by_cases hmk : m ≤ k * q
      · left
        refine ⟨(m - 1) / q, ?_, ?_, ?_⟩
        · have hm1_lt : m - 1 < k * q := by omega
          exact (Nat.div_lt_iff_lt_mul hq_pos).mpr hm1_lt
        · have hdm := Nat.div_mul_le_self (m - 1) q
          have hdm' : (m - 1) / q * q ≤ m - 1 := hdm
          omega
        · have hdm := 𝔅 (m - 1) q
          have hmod_lt : (m - 1) % q < q := 𝓚 (m - 1) hq_pos
          have hdm' : q * ((m - 1) / q) = (m - 1) / q * q := Nat.mul_comm _ _
          omega
      · right; omega
    · rintro (⟨a, hak, hm1, hm2⟩ | ⟨hm1, hm2⟩)
      · refine ⟨by omega, ?_⟩
        have h1 : a + 1 ≤ k := hak
        have h2 : (a + 1) * q ≤ k * q := 𝓀 q h1
        have h3 : (a + 1) * q = a * q + q := by ring
        omega
      · omega
  have hdisj_rem : Disjoint ((𝒣 k).biUnion (fun a => 𝒠 (a * q + 1) (a * q + q)))
      (𝒠 (k * q + 1) (k * q + r)) := by
    rw [𝓦]
    intro m hm1 hm2
    simp only [𝓫, 𝒩, 𝒞] at hm1 hm2
    rcases hm1 with ⟨a, hak, _, hma⟩
    have h1 : (a + 1) * q ≤ k * q := 𝓀 q hak
    have h2 : (a + 1) * q = a * q + q := by ring
    omega
  have hdisj_blocks : Set.PairwiseDisjoint (𝒣 k : Set ℕ)
      (fun a => 𝒠 (a * q + 1) (a * q + q)) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, 𝓦]
    intro m hm1 hm2
    simp only [𝒞] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (a₁ + 1) * q ≤ a₂ * q := 𝓀 q hlt
      have h2 : (a₁ + 1) * q = a₁ * q + q := by ring
      omega
    · have h1 : (a₂ + 1) * q ≤ a₁ * q := 𝓀 q hlt
      have h2 : (a₂ + 1) * q = a₂ * q + q := by ring
      omega
  have hcount_split : ((𝒠 1 N).filter (fun m => q ∣ m * (m + d))).card =
      k * gD d q + ((𝒠 (k * q + 1) (k * q + r)).filter (fun m => q ∣ m * (m + d))).card := by
    rw [hpart, 𝔯, 𝔳
      (disjoint_of_subset_left (𝒯 _ _)
        (disjoint_of_subset_right (𝒯 _ _) hdisj_rem))]
    congr 1
    rw [𝔰, 𝔸]
    · have hblock : ∀ a ∈ 𝒣 k,
          ((𝒠 (a * q + 1) (a * q + q)).filter (fun m => q ∣ m * (m + d))).card =
            gD d q := fun a _ => by
        rw [card_Icc_shift_eq_range hq_pos, card_mod_solutions hq]
      rw [𝒡 rfl hblock, 𝓳, 𝔵, smul_eq_mul]
    · intro a₁ ha₁ a₂ ha₂ hne
      exact disjoint_of_subset_left (𝒯 _ _)
        (disjoint_of_subset_right (𝒯 _ _) (hdisj_blocks ha₁ ha₂ hne))
  have hrem_le : ((𝒠 (k * q + 1) (k * q + r)).filter (fun m => q ∣ m * (m + d))).card ≤
      gD d q := by
    rw [← card_mod_solutions hq]
    refine 𝓑 (fun m => m % q) ?_ ?_
    · intro m hm
      have hm' := 𝒜.mp (𝒭.mp hm)
      refine 𝒭.mpr (𝒜.mpr ⟨𝒩.mpr (𝓚 m hq_pos), ?_⟩)
      have hcongr : m ≡ m % q [MOD q] := (𝔈 m q).symm
      have hmul := hcongr.mul (hcongr.add_right d)
      exact 𝒲.mp (hmul.symm.trans (𝒲.mpr hm'.2))
    · intro m₁ hm₁ m₂ hm₂ hmod
      have h1 := 𝒞.mp (𝒜.mp (𝒭.mp hm₁)).1
      have h2 := 𝒞.mp (𝒜.mp (𝒭.mp hm₂)).1
      dsimp only at hmod
      have hm1_mod : m₁ % q = m₁ - k * q := by
        have h1' : m₁ = (m₁ - k * q) + k * q := by omega
        conv_lhs => rw [h1', 𝒹, 𝒶 (by omega)]
      have hm2_mod : m₂ % q = m₂ - k * q := by
        have h2' : m₂ = (m₂ - k * q) + k * q := by omega
        conv_lhs => rw [h2', 𝒹, 𝒶 (by omega)]
      rw [hm1_mod, hm2_mod] at hmod
      omega
  have hN_rho : (N : ℝ) * rhoD d q = (k : ℝ) * gD d q + (r : ℝ) / q * gD d q := by
    unfold rhoD
    rw [hN_eq]
    push_cast
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    field_simp
  have hrem_nn : (0 : ℝ) ≤ (((𝒠 (k * q + 1) (k * q + r)).filter
      (fun m => q ∣ m * (m + d))).card : ℝ) := 𝓆 _
  have hrem_ub : (((𝒠 (k * q + 1) (k * q + r)).filter (fun m => q ∣ m * (m + d))).card : ℝ) ≤
      (gD d q : ℝ) := by exact_mod_cast hrem_le
  have hr_frac_nn : 0 ≤ (r : ℝ) / q * gD d q := by positivity
  have hr_frac_ub : (r : ℝ) / q * gD d q ≤ gD d q := by
    have : (r : ℝ) / q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr_lt.le)
    calc (r : ℝ) / q * gD d q ≤ 1 * gD d q := mul_le_mul_of_nonneg_right this (by positivity)
      _ = gD d q := one_mul _
  rw [hcount_split]
  push_cast
  rw [hN_rho, abs_le]
  constructor <;> linarith

/- ### Section 2: Selberg Upper-Bound Sieve -/

private def sqfreeUpTo (R : ℕ) : Finset ℕ := (𝒠 1 R).filter Squarefree

noncomputable def selbergS (d R : ℕ) : ℝ := ∑ k ∈ sqfreeUpTo R, (hD d k)⁻¹

private noncomputable def selbergLambda (d R r : ℕ) : ℝ :=
  ((𝒝 r : ℤ) : ℝ) / (selbergS d R * rhoD d r) *
    ∑ k ∈ (sqfreeUpTo R).filter (fun k => r ∣ k), (hD d k)⁻¹

private lemma one_mem_sqfreeUpTo {R : ℕ} (hR : 1 ≤ R) : 1 ∈ sqfreeUpTo R := by
  exact 𝒜.mpr ⟨𝒞.mpr ⟨le_rfl, hR⟩, squarefree_one⟩

private lemma selbergS_pos {d R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) : 0 < selbergS d R := by
  unfold selbergS
  refine 𝔕 (fun k _ => inv_nonneg.mpr (hD_pos hd).le) ?_
  exact ⟨1, one_mem_sqfreeUpTo hR, inv_pos.mpr (hD_pos hd)⟩

private lemma selbergLambda_one {d R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) : selbergLambda d R 1 = 1 := by
  unfold selbergLambda
  rw [𝓻, Int.cast_one, rhoD_one, mul_one]
  have hf : (sqfreeUpTo R).filter (fun k => 1 ∣ k) = sqfreeUpTo R := by
    ext k; simp
  rw [hf]
  change 1 / selbergS d R * selbergS d R = 1
  exact div_mul_cancel₀ 1 (selbergS_pos hd hR).ne'

private lemma sqfree_coprime_div {m k : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    k.Coprime (m / k) := 𝓗 (by rwa [𝒢 hkm])

private lemma moebius_sum_divisors_filter {m k : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    ∑ r ∈ m.divisors.filter (fun r => k ∣ r), ((𝒝 r : ℤ) : ℝ) =
      if m = k then ((𝒝 k : ℤ) : ℝ) else 0 := by
  have hk_pos : 0 < k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hkm; exact absurd hkm hm.ne_zero
    · exact 𝒳 hk0
  have hcop := sqfree_coprime_div hm hkm
  have hsum_z : ∑ r ∈ m.divisors.filter (fun r => k ∣ r), (𝒝 r : ℤ) =
      (𝒝 k : ℤ) *
        ∑ u ∈ (m / k).divisors, (𝒝 u : ℤ) := by
    rw [𝒥]
    refine 𝔚 (fun r _ => r / k) (fun u _ => k * u) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [𝒜, 𝒷] at hr
      have hdiv_pos : 0 < m / k := 𝓃 (𝒦 (𝒳 hm.ne_zero) hkm) hk_pos
      have hdvd_k : r / k ∣ m / k := by
        have hmul_dvd : k * (r / k) ∣ k * (m / k) := by
          rw [𝒢 hr.2, 𝒢 hkm]
          exact hr.1.1
        exact (𝓠 hk_pos).mp hmul_dvd
      exact 𝒷.mpr ⟨hdvd_k, hdiv_pos.ne'⟩
    · intro u hu
      simp only [𝒷] at hu
      refine 𝒜.mpr ⟨𝒷.mpr ⟨?_, hm.ne_zero⟩, dvd_mul_right k u⟩
      rw [← 𝒢 hkm]
      exact mul_dvd_mul_left k hu.1
    · intro r hr
      have hkr := (𝒜.mp hr).2
      exact 𝒢 hkr
    · intro u _
      exact 𝓣 u hk_pos
    · intro r hr
      have hrm := 𝒪 (𝒜.mp hr).1
      have hkr := (𝒜.mp hr).2
      have hdvd_k : r / k ∣ m / k := by
        have hmul_dvd : k * (r / k) ∣ k * (m / k) := by
          rw [𝒢 hkr, 𝒢 hkm]
          exact hrm
        exact (𝓠 hk_pos).mp hmul_dvd
      have hcop_u : k.Coprime (r / k) := hcop.coprime_dvd_right hdvd_k
      have hmk' : r = k * (r / k) := (𝒢 hkr).symm
      conv_lhs => rw [hmk']
      rw [𝓼.map_mul_of_coprime hcop_u]
  have hzeta : ∑ u ∈ (m / k).divisors, (𝒝 u : ℤ) = if m = k then 1 else 0 := by
    have hmul : (𝒝 * (𝓷 : ArithmeticFunction ℤ)) (m / k) =
        ∑ u ∈ (m / k).divisors, (𝒝 u : ℤ) := by
      rw [𝓽]
    rw [← hmul, 𝓺, 𝓸]
    have heq_one : m / k = 1 ↔ m = k := by
      constructor
      · intro h
        rw [← 𝒢 hkm, h, mul_one]
      · rintro rfl
        exact Nat.div_self hk_pos
    simp [heq_one]
  have hcast : (∑ r ∈ m.divisors.filter (fun r => k ∣ r), ((𝒝 r : ℤ) : ℝ)) =
      ((∑ r ∈ m.divisors.filter (fun r => k ∣ r), (𝒝 r : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hsum_z, hzeta]
  split_ifs with h <;> simp

private lemma selberg_z_eval {d R k : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) (hk : k ∈ sqfreeUpTo R) :
    ∑ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r * rhoD d r =
      ((𝒝 k : ℤ) : ℝ) / (selbergS d R * hD d k) := by
  have hterm : ∀ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r),
      selbergLambda d R r * rhoD d r =
        ∑ m ∈ (sqfreeUpTo R).filter (fun m => r ∣ m),
          ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) := by
    intro r hr
    have hr_sq := (𝒜.mp hr).1
    have hr_pos : 0 < r := (𝒞.mp (𝒜.mp hr_sq).1).1
    have hrho_ne : rhoD d r ≠ 0 := (rhoD_pos hr_pos).ne'
    have hsimp : selbergLambda d R r * rhoD d r =
        ((𝒝 r : ℤ) : ℝ) / selbergS d R *
          ∑ k ∈ (sqfreeUpTo R).filter (fun k => r ∣ k), (hD d k)⁻¹ := by
      unfold selbergLambda
      have hS_ne : selbergS d R ≠ 0 := (selbergS_pos hd hR).ne'
      field_simp
    rw [hsimp, 𝒥]
    refine 𝒡 rfl fun m _ => ?_
    ring
  rw [𝒡 rfl hterm]
  have hswap :
      ∑ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r),
        ∑ m ∈ (sqfreeUpTo R).filter (fun m => r ∣ m),
          ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) =
      ∑ m ∈ (sqfreeUpTo R).filter (fun m => k ∣ m),
        ∑ r ∈ m.divisors.filter (fun r => k ∣ r),
          ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) := by
    have h1 :
        ∑ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r),
          ∑ m ∈ (sqfreeUpTo R).filter (fun m => r ∣ m),
            ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) =
        ∑ r ∈ sqfreeUpTo R, ∑ m ∈ sqfreeUpTo R,
          if k ∣ r then if r ∣ m then
            ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0 else 0 := by
      rw [𝒬]
      refine 𝒡 rfl fun r _ => ?_
      split_ifs with hkr
      · rw [𝒬]
      · simp
    rw [h1, 𝒻, 𝒬]
    refine 𝒡 rfl fun m hm => ?_
    have hm_icc := 𝒞.mp (𝒜.mp hm).1
    have hm_sq := (𝒜.mp hm).2
    by_cases hkm : k ∣ m
    · rw [if_pos hkm]
      have hset :
          ∑ r ∈ sqfreeUpTo R,
            (if k ∣ r then if r ∣ m then
              ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0 else 0) =
          ∑ r ∈ m.divisors.filter (fun r => k ∣ r),
            ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) := by
        have hpt : ∀ r ∈ sqfreeUpTo R,
            (if k ∣ r then if r ∣ m then
              ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0 else 0) =
            (if k ∣ r ∧ r ∣ m then
              ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0) :=
          fun r _ => by split_ifs <;> tauto
        rw [𝒡 rfl hpt, ← 𝒬]
        refine 𝓖 (fun r _ => r) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
        · intro r hr
          obtain ⟨_, hkr, hrm⟩ := 𝒜.mp hr
          exact 𝒜.mpr ⟨𝒷.mpr ⟨hrm, hm_sq.ne_zero⟩, hkr⟩
        · intro r hr
          obtain ⟨hr_div, hkr⟩ := 𝒜.mp hr
          have hrd : r ∣ m := 𝒪 hr_div
          have hr_pos : 0 < r := 𝒱 hr_div
          have hr_le : r ≤ R := (𝒦 hm_icc.1 hrd).trans hm_icc.2
          exact ⟨r, 𝒜.mpr ⟨𝒜.mpr
            ⟨𝒞.mpr ⟨hr_pos, hr_le⟩, hm_sq.squarefree_of_dvd hrd⟩, hkr, hrd⟩, rfl⟩
      exact hset
    · rw [if_neg hkm]
      refine 𝓪 fun r _ => ?_
      split_ifs with hkr hrm
      · exact absurd (hkr.trans hrm) hkm
      · rfl
      · rfl
  rw [hswap]
  have hinner : ∀ m ∈ (sqfreeUpTo R).filter (fun m => k ∣ m),
      ∑ r ∈ m.divisors.filter (fun r => k ∣ r),
        ((𝒝 r : ℤ) : ℝ) / (selbergS d R * hD d m) =
      if m = k then ((𝒝 k : ℤ) : ℝ) / (selbergS d R * hD d k) else 0 := by
    intro m hm
    obtain ⟨hm_sqf, hkm⟩ := 𝒜.mp hm
    have hm_sq := (𝒜.mp hm_sqf).2
    rw [← 𝓶, moebius_sum_divisors_filter hm_sq hkm]
    split_ifs with hmk
    · rw [hmk]
    · simp
  rw [𝒡 rfl hinner]
  rw [𝔖]
  rw [if_pos (𝒜.mpr ⟨hk, dvd_refl k⟩)]

private lemma selberg_quad_eq {d R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) :
    ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
      selbergLambda d R r₁ * selbergLambda d R r₂ * rhoD d (Nat.lcm r₁ r₂) = (selbergS d R)⁻¹ := by
  have hstep1 :
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        selbergLambda d R r₁ * selbergLambda d R r₂ * rhoD d (Nat.lcm r₁ r₂) =
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R, ∑ k ∈ sqfreeUpTo R,
        (if k ∣ r₁ ∧ k ∣ r₂ then
          hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
        else 0) := by
    refine 𝒡 rfl fun r₁ hr₁ => 𝒡 rfl fun r₂ hr₂ => ?_
    have hr1_icc := 𝒞.mp (𝒜.mp hr₁).1
    have hr1_sq := (𝒜.mp hr₁).2
    have hr2_icc := 𝒞.mp (𝒜.mp hr₂).1
    have hg_sq : Squarefree (Nat.gcd r₁ r₂) := hr1_sq.squarefree_of_dvd (𝓅 r₁ r₂)
    have hdiv_sum :
        (rhoD d (Nat.gcd r₁ r₂))⁻¹ = ∑ k ∈ sqfreeUpTo R, if k ∣ r₁ ∧ k ∣ r₂ then hD d k else 0 := by
      rw [← sum_hD_divisors hg_sq, ← 𝒬]
      refine 𝓖 (fun k _ => k) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
      · intro k hk
        have hkd := 𝒪 hk
        have hk_pos : 0 < k := 𝒱 hk
        have hkg : k ≤ Nat.gcd r₁ r₂ := 𝒦 (𝓥 r₂ hr1_icc.1) hkd
        have hkR : k ≤ R := hkg.trans ((Nat.gcd_le_left r₂ hr1_icc.1).trans hr1_icc.2)
        exact 𝒜.mpr ⟨𝒜.mpr
          ⟨𝒞.mpr ⟨hk_pos, hkR⟩, hg_sq.squarefree_of_dvd hkd⟩,
          Nat.dvd_gcd_iff.mp hkd⟩
      · intro k hk
        obtain ⟨_, hkr₁, hkr₂⟩ := 𝒜.mp hk
        exact ⟨k, 𝒷.mpr ⟨𝓓 hkr₁ hkr₂, hg_sq.ne_zero⟩, rfl⟩
    rw [rhoD_lcm_eq hr1_icc.1 hr2_icc.1, div_eq_mul_inv, hdiv_sum]
    have hmul1 : selbergLambda d R r₁ * selbergLambda d R r₂ *
        (rhoD d r₁ * rhoD d r₂ * ∑ k ∈ sqfreeUpTo R, if k ∣ r₁ ∧ k ∣ r₂ then hD d k else 0) =
        ((selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)) *
          ∑ k ∈ sqfreeUpTo R, if k ∣ r₁ ∧ k ∣ r₂ then hD d k else 0 := by ring
    rw [hmul1, 𝒥]
    refine 𝒡 rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hstep1]
  have hswap1 :
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R, ∑ k ∈ sqfreeUpTo R,
        (if k ∣ r₁ ∧ k ∣ r₂ then
          hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
        else 0) =
      ∑ k ∈ sqfreeUpTo R, hD d k *
        (∑ r₁ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₁ * rhoD d r₁) *
        (∑ r₂ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₂ * rhoD d r₂) := by
    calc _ = ∑ r₁ ∈ sqfreeUpTo R, ∑ k ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          (if k ∣ r₁ ∧ k ∣ r₂ then
            hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
          else 0) := by
            refine 𝒡 rfl fun _ _ => 𝒻
      _ = ∑ k ∈ sqfreeUpTo R, ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          (if k ∣ r₁ ∧ k ∣ r₂ then
            hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
          else 0) := 𝒻
      _ = ∑ k ∈ sqfreeUpTo R, hD d k *
            (∑ r₁ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₁ * rhoD d r₁) *
            (∑ r₂ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₂ * rhoD d r₂) := by
          refine 𝒡 rfl fun k _ => ?_
          symm
          rw [𝒬]
          rw [show hD d k * (∑ a ∈ sqfreeUpTo R, if k ∣ a then selbergLambda d R a * rhoD d a else 0) =
              ∑ a ∈ sqfreeUpTo R, hD d k * (if k ∣ a then selbergLambda d R a * rhoD d a else 0) by
            rw [𝒥]]
          rw [𝒵]
          refine 𝒡 rfl fun r₁ _ => ?_
          rw [𝒥]
          refine 𝒡 rfl fun r₂ _ => ?_
          by_cases hk1 : k ∣ r₁ <;> by_cases hk2 : k ∣ r₂ <;> simp [hk1, hk2]
  rw [hswap1]
  have hterm_k : ∀ k ∈ sqfreeUpTo R,
      hD d k * (∑ r₁ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₁ * rhoD d r₁) *
        (∑ r₂ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₂ * rhoD d r₂) =
      (hD d k)⁻¹ / (selbergS d R) ^ 2 := by
    intro k hk
    rw [selberg_z_eval hd hR hk]
    have hk_sq := (𝒜.mp hk).2
    have hμ2 : ((𝒝 k : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast 𝓹 hk_sq
    have hS_ne : selbergS d R ≠ 0 := (selbergS_pos hd hR).ne'
    have hh_ne : hD d k ≠ 0 := (hD_pos hd).ne'
    calc hD d k * (((𝒝 k : ℤ) : ℝ) / (selbergS d R * hD d k)) *
          (((𝒝 k : ℤ) : ℝ) / (selbergS d R * hD d k))
        = ((𝒝 k : ℤ) : ℝ) ^ 2 * hD d k /
            ((selbergS d R) ^ 2 * (hD d k) ^ 2) := by ring
      _ = 1 * hD d k / ((selbergS d R) ^ 2 * (hD d k) ^ 2) := by rw [hμ2]
      _ = (hD d k)⁻¹ / (selbergS d R) ^ 2 := by field_simp
  rw [𝒡 rfl hterm_k, ← 𝓶]
  change selbergS d R / (selbergS d R) ^ 2 = (selbergS d R)⁻¹
  have hS_ne : selbergS d R ≠ 0 := (selbergS_pos hd hR).ne'
  field_simp

private lemma inv_rho_mul_hD_eq_sum_inv {d r : ℕ} (hd : 2 ∣ d) (hr : Squarefree r) :
    (rhoD d r * hD d r)⁻¹ = ∑ v ∈ r.divisors, (hD d v)⁻¹ := by
  rw [mul_inv, ← sum_hD_divisors hr, 𝒵, ← Nat.sum_div_divisors]
  refine 𝒡 rfl fun u hu => ?_
  have hud := 𝒪 hu
  have h0 := 𝒱 hu
  rw [show hD d r = hD d u * hD d (r / u) by
    conv_lhs => rw [← 𝒢 hud]
    exact hD_mul_coprime h0.ne' (𝓃 (𝒦 (𝒳 hr.ne_zero) hud)
      h0).ne' (sqfree_coprime_div hr hud)]
  have h1 : hD d u ≠ 0 := (hD_pos hd).ne'
  have h2 : hD d (r / u) ≠ 0 := (hD_pos hd).ne'
  field_simp

private lemma abs_selbergLambda_le_one {d R r : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R)
    (hr : r ∈ sqfreeUpTo R) : |selbergLambda d R r| ≤ 1 := by
  have hr_icc := 𝒞.mp (𝒜.mp hr).1
  have hr_sq := (𝒜.mp hr).2
  have hS_pos : 0 < selbergS d R := selbergS_pos hd hR
  have hrho_pos : 0 < rhoD d r := rhoD_pos hr_icc.1
  have hh_pos : 0 < hD d r := hD_pos hd
  let T := (sqfreeUpTo (R / r)).filter (fun t => r.Coprime t)
  have hsplit_sum :
      ∑ k ∈ (sqfreeUpTo R).filter (fun k => r ∣ k), (hD d k)⁻¹ =
        (hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹ := by
    rw [𝒥]
    refine 𝓖 (fun k _ => k / r) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk_sqf, hrk⟩ := 𝒜.mp hk
      have hk_icc := 𝒞.mp (𝒜.mp hk_sqf).1
      have hk_sq := (𝒜.mp hk_sqf).2
      have hcop := sqfree_coprime_div hk_sq hrk
      refine 𝒜.mpr ⟨𝒜.mpr ⟨𝒞.mpr ⟨?_, ?_⟩, ?_⟩, hcop⟩
      · exact 𝓃 (𝒦 hk_icc.1 hrk) hr_icc.1
      · exact 𝓮 hk_icc.2
      · exact hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hrk)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (𝒜.mp hk₁).2
      have h2 := (𝒜.mp hk₂).2
      rw [← 𝒢 h1, ← 𝒢 h2, heq]
    · intro t ht
      obtain ⟨ht_sqf, hcop⟩ := 𝒜.mp ht
      have ht_icc := 𝒞.mp (𝒜.mp ht_sqf).1
      have ht_sq := (𝒜.mp ht_sqf).2
      refine ⟨r * t, 𝒜.mpr ⟨𝒜.mpr ⟨𝒞.mpr ⟨?_, ?_⟩, ?_⟩,
        dvd_mul_right r t⟩, 𝓣 t hr_icc.1⟩
      · exact 𝓬 hr_icc.1 ht_icc.1
      · calc r * t ≤ r * (R / r) := Nat.mul_le_mul_left r ht_icc.2
          _ ≤ R := 𝔆 R r
      · exact 𝓨.mpr ⟨hcop, hr_sq, ht_sq⟩
    · intro k hk
      obtain ⟨hk_sqf, hrk⟩ := 𝒜.mp hk
      have hk_sq := (𝒜.mp hk_sqf).2
      have hcop := (sqfree_coprime_div hk_sq hrk).symm
      have hdiv_pos : 0 < k / r := 𝓃 (𝒦 (𝒳 hk_sq.ne_zero) hrk) hr_icc.1
      have hr_ne : r ≠ 0 := by omega
      have hmul : hD d k = hD d r * hD d (k / r) := by
        conv_lhs => rw [← 𝒢 hrk]
        exact hD_mul_coprime hr_ne hdiv_pos.ne' hcop.symm
      rw [hmul, mul_inv]
  have hprod_le : (∑ v ∈ r.divisors, (hD d v)⁻¹) * ∑ t ∈ T, (hD d t)⁻¹ ≤ selbergS d R := by
    rw [𝒵]
    simp_rw [𝒥]
    rw [← 𝓇]
    unfold selbergS
    refine sum_le_sum_of_injOn (fun vt => vt.1 * vt.2) ?_ ?_ ?_ fun x _ =>
      inv_nonneg.mpr (hD_pos hd).le
    · rintro ⟨v, t⟩ hvt
      obtain ⟨hv, ht⟩ := 𝒧.mp hvt
      obtain ⟨ht_sqf, hcop_rt⟩ := 𝒜.mp ht
      have ht_icc := 𝒞.mp (𝒜.mp ht_sqf).1
      have ht_sq := (𝒜.mp ht_sqf).2
      have hvr := 𝒪 hv
      have hv_pos := 𝒱 hv
      have hv_sq := hr_sq.squarefree_of_dvd hvr
      have hcop_vt := hcop_rt.coprime_dvd_left hvr
      refine 𝒭.mpr (𝒜.mpr ⟨𝒞.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact 𝓬 hv_pos ht_icc.1
      · calc v * t ≤ r * (R / r) := 𝓛 (𝒦 hr_icc.1 hvr) ht_icc.2
          _ ≤ R := 𝔆 R r
      · exact 𝓨.mpr ⟨hcop_vt, hv_sq, ht_sq⟩
    · rintro ⟨v₁, t₁⟩ hv1 ⟨v₂, t₂⟩ hv2 heq
      obtain ⟨hv1', ht1'⟩ := 𝒧.mp hv1
      obtain ⟨hv2', ht2'⟩ := 𝒧.mp hv2
      have hvr1 := 𝒪 hv1'
      have hvr2 := 𝒪 hv2'
      have hv1_pos := 𝒱 hv1'
      have hcop1 := (𝒜.mp ht1').2
      have hcop2 := (𝒜.mp ht2').2
      have hgcd1 : Nat.gcd (v₁ * t₁) r = v₁ := by
        refine 𝔂 ?_ (𝓓 (dvd_mul_right v₁ t₁) hvr1)
        exact (hcop1.coprime_dvd_left (𝓎 (v₁ * t₁) r)).dvd_of_dvd_mul_right
          (𝓅 (v₁ * t₁) r)
      have hgcd2 : Nat.gcd (v₂ * t₂) r = v₂ := by
        refine 𝔂 ?_ (𝓓 (dvd_mul_right v₂ t₂) hvr2)
        exact (hcop2.coprime_dvd_left (𝓎 (v₂ * t₂) r)).dvd_of_dvd_mul_right
          (𝓅 (v₂ * t₂) r)
      have heq' : v₁ * t₁ = v₂ * t₂ := heq
      have hv_eq : v₁ = v₂ := by rw [← hgcd1, ← hgcd2, heq']
      have ht_eq : t₁ = t₂ := by
        rw [← hv_eq] at heq'
        exact Nat.mul_left_cancel hv1_pos heq'
      exact Prod.ext hv_eq ht_eq
    · rintro ⟨v, t⟩ hvt
      obtain ⟨hv, ht⟩ := 𝒧.mp hvt
      have hv_pos := 𝒱 hv
      have ht_pos : 0 < t := (𝒞.mp (𝒜.mp (𝒜.mp ht).1).1).1
      have hcop_vt := (𝒜.mp ht).2.coprime_dvd_left (𝒪 hv)
      rw [hD_mul_coprime hv_pos.ne' ht_pos.ne' hcop_vt, mul_inv]
  unfold selbergLambda
  rw [hsplit_sum, abs_mul]
  have hμ_le : |((𝒝 r : ℤ) : ℝ)| ≤ 1 := by
    have : |(𝒝 r : ℤ)| ≤ 1 := 𝓾
    exact_mod_cast this
  have hS_pos' : 0 ≤ (selbergS d R * rhoD d r)⁻¹ := by positivity
  have hsum_nn : 0 ≤ (hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hh_pos.le) (𝒴 fun _ _ => inv_nonneg.mpr (hD_pos hd).le)
  calc |((𝒝 r : ℤ) : ℝ) / (selbergS d R * rhoD d r)| *
        |(hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹|
      = |((𝒝 r : ℤ) : ℝ)| / (selbergS d R * rhoD d r) *
          ((hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹) := by
          rw [abs_div, abs_of_pos (mul_pos hS_pos hrho_pos), abs_of_nonneg hsum_nn]
    _ ≤ 1 / (selbergS d R * rhoD d r) * ((hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹) := by
          gcongr
    _ = ((rhoD d r * hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹) / selbergS d R := by ring
    _ = ((∑ v ∈ r.divisors, (hD d v)⁻¹) * ∑ t ∈ T, (hD d t)⁻¹) / selbergS d R := by
          rw [inv_rho_mul_hD_eq_sum_inv hd hr_sq]
    _ ≤ selbergS d R / selbergS d R := div_le_div_of_nonneg_right hprod_le hS_pos.le
    _ = 1 := div_self hS_pos.ne'

private lemma harmonic_le_log_add_one (R : ℕ) :
    ∑ a ∈ 𝒠 1 R, (1 : ℝ) / (a : ℝ) ≤ 𝒨 R + 1 := by
  have := harmonic_le_one_add_log R
  simp_rw [harmonic_eq_sum_Icc, 𝔉, 𝔊, 𝔀] at this
  simpa [add_comm] using this

private lemma sum_divisors_card_le (R : ℕ) (hR : 1 ≤ R) :
    ∑ r ∈ 𝒠 1 R, (r.divisors.card : ℝ) ≤ (R : ℝ) * (𝒨 R + 1) := by
  have hswap : ∑ r ∈ 𝒠 1 R, (r.divisors.card : ℝ) =
      ∑ a ∈ 𝒠 1 R, (((𝒠 1 R).filter (fun r => a ∣ r)).card : ℝ) := by
    have h1 : ∀ r ∈ 𝒠 1 R, (r.divisors.card : ℝ) =
        ∑ a ∈ 𝒠 1 R, if a ∣ r then (1 : ℝ) else 0 := by
      intro r hr
      have hr_icc := 𝒞.mp hr
      rw [← 𝒬]
      have hcard : r.divisors.card = ((𝒠 1 R).filter (fun a => a ∣ r)).card := by
        refine congrArg 𝔹 ?_
        ext a
        simp only [𝒷, 𝒜, 𝒞]
        constructor
        · rintro ⟨har, hr0⟩
          have ha_pos : 0 < a := 𝒳 (fun h => by subst h; simp at har; omega)
          exact ⟨⟨ha_pos, (𝒦 hr_icc.1 har).trans hr_icc.2⟩, har⟩
        · rintro ⟨_, har⟩
          exact ⟨har, by omega⟩
      simp [hcard]
    rw [𝒡 rfl h1, 𝒻]
    refine 𝒡 rfl fun a _ => ?_
    simp
  rw [hswap]
  have hmult : ∀ a ∈ 𝒠 1 R,
      (((𝒠 1 R).filter (fun r => a ∣ r)).card : ℝ) ≤ (R : ℝ) / (a : ℝ) := by
    intro a ha
    have ha_pos : 0 < a := (𝒞.mp ha).1
    have hle : ((𝒠 1 R).filter (fun r => a ∣ r)).card ≤ (𝒠 1 (R / a)).card := by
      refine 𝓑 (fun r => r / a) ?_ ?_
      · intro r hr
        obtain ⟨hr_icc, har⟩ := 𝒜.mp (𝒭.mp hr)
        have hr_icc' := 𝒞.mp hr_icc
        exact 𝒭.mpr (𝒞.mpr
          ⟨𝓃 (𝒦 hr_icc'.1 har) ha_pos, 𝓮 hr_icc'.2⟩)
      · intro r₁ hr₁ r₂ hr₂ heq
        have heq' : r₁ / a = r₂ / a := heq
        have h1 := (𝒜.mp (𝒭.mp hr₁)).2
        have h2 := (𝒜.mp (𝒭.mp hr₂)).2
        have h1_mul := 𝒢 h1
        have h2_mul := 𝒢 h2
        rw [← h1_mul, ← h2_mul, heq']
    have hcard : (𝒠 1 (R / a)).card = R / a := by simp
    have hle' : ((𝒠 1 R).filter (fun r => a ∣ r)).card ≤ R / a := hle.trans_eq hcard
    calc (((𝒠 1 R).filter (fun r => a ∣ r)).card          : ℝ) ≤ ((R / a : ℕ) : ℝ) := by
          exact_mod_cast hle'
      _ ≤ (R : ℝ) / (a : ℝ) := Nat.cast_div_le
  calc ∑ a ∈ 𝒠 1 R, (((𝒠 1 R).filter (fun r => a ∣ r)).card : ℝ)
      ≤ ∑ a ∈ 𝒠 1 R, (R : ℝ) / (a : ℝ) := 𝒽 hmult
    _ = (R : ℝ) * ∑ a ∈ 𝒠 1 R, (1 : ℝ) / (a : ℝ) := by
        rw [𝒥]
        refine 𝒡 rfl fun a _ => by ring
    _ ≤ (R : ℝ) * (𝒨 R + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log_add_one R) (by positivity)

open scoped Classical in
lemma sieve_rough_bound {d N R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) :
    (((𝒠 1 N).filter (fun p => p.Prime ∧ ∀ q : ℕ, q.Prime → q ^ 10 ≤ p + d → ¬ q ∣ p + d)).card : ℝ) ≤
      ((R ^ 10 : ℕ) : ℝ) + (N : ℝ) / selbergS d R + ((R : ℝ) * (𝒨 R + 1)) ^ 2 := by
  let P := (𝒠 1 N).filter (fun p => p.Prime ∧ ∀ q : ℕ, q.Prime → q ^ 10 ≤ p + d → ¬ q ∣ p + d)
  let P_sm := P.filter (fun p => p ≤ R ^ 10)
  let P_lg := P.filter (fun p => R ^ 10 < p)
  have hP_split : P.card ≤ P_sm.card + P_lg.card := by
    have hsub : P ⊆ P_sm ∪ P_lg := fun p hp => by
      by_cases h : p ≤ R ^ 10
      · exact 𝔪 _ (𝒜.mpr ⟨hp, h⟩)
      · exact 𝔩 _ (𝒜.mpr ⟨hp, by omega⟩)
    exact (𝓈 hsub).trans (𝔴 P_sm P_lg)
  have hsm_le : P_sm.card ≤ R ^ 10 := by
    have hsub : P_sm ⊆ 𝒠 1 (R ^ 10) := fun p hp => by
      have hp1 := (𝒞.mp (𝒜.mp (𝒜.mp hp).1).1).1
      have hp2 := (𝒜.mp hp).2
      exact 𝒞.mpr ⟨hp1, hp2⟩
    calc P_sm.card ≤ (𝒠 1 (R ^ 10)).card := 𝓈 hsub
      _ = R ^ 10 := by simp
  have hlg_one : ∀ m ∈ P_lg,
      ∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)), selbergLambda d R r = 1 := by
    intro m hm
    obtain ⟨hmP, hmR⟩ := 𝒜.mp hm
    obtain ⟨_, hm_p, hmd_p⟩ := 𝒜.mp hmP
    have hRm : R < m := lt_of_le_of_lt (𝔃 (by decide : 10 ≠ 0) R) hmR
    have hfilt : (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)) = {1} := by
      ext r
      simp only [𝒜, 𝔫]
      constructor
      · rintro ⟨hr_sqf, hrm⟩
        have hr_icc := 𝒞.mp (𝒜.mp hr_sqf).1
        by_contra hr1
        have hr2 : 2 ≤ r := by omega
        obtain ⟨q, hq_prime, hqr⟩ := 𝓄 hr1
        have hq_le : q ≤ R := (𝒦 hr_icc.1 hqr).trans hr_icc.2
        have hqm : q ∣ m * (m + d) := hqr.trans hrm
        rcases hq_prime.dvd_mul.mp hqm with hq1 | hq2
        · rcases hm_p.eq_one_or_self_of_dvd q hq1 with h | h
          · exact hq_prime.ne_one h
          · omega
        · exact hmd_p q hq_prime ((𝓊 hq_le 10).trans (by omega)) hq2
      · rintro rfl
        exact ⟨one_mem_sqfreeUpTo hR, one_dvd _⟩
    rw [hfilt, 𝔓, selbergLambda_one hd hR]
  have hlg_le_sum : (P_lg.card : ℝ) ≤
      ∑ m ∈ 𝒠 1 N,
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)), selbergLambda d R r) ^ 2 := by
    have h1 : (P_lg.card : ℝ) = ∑ m ∈ P_lg,
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)), selbergLambda d R r) ^ 2 := by
      calc (P_lg.card : ℝ) = ∑ _m ∈ P_lg, (1 : ℝ) := by simp
        _ = ∑ m ∈ P_lg,
              (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)), selbergLambda d R r) ^ 2 := by
            refine 𝒡 rfl fun m hm => ?_
            rw [hlg_one m hm, one_pow]
    rw [h1]
    refine 𝒰 (fun m hm =>
      (𝒜.mp (𝒜.mp hm).1).1) (fun _ _ _ => sq_nonneg _)
  have hsq_expand :
      ∑ m ∈ 𝒠 1 N,
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)), selbergLambda d R r) ^ 2 =
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        selbergLambda d R r₁ * selbergLambda d R r₂ *
          (((𝒠 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ m * (m + d))).card : ℝ) := by
    have hpt : ∀ m ∈ 𝒠 1 N,
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ m * (m + d)), selbergLambda d R r) ^ 2 =
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          if Nat.lcm r₁ r₂ ∣ m * (m + d) then selbergLambda d R r₁ * selbergLambda d R r₂ else 0 := by
      intro m _
      rw [sq, 𝒵]
      simp_rw [𝒥]
      rw [𝒬]
      refine 𝒡 rfl fun r₁ _ => ?_
      rw [𝒬]
      by_cases h1 : r₁ ∣ m * (m + d)
      · rw [if_pos h1]
        refine 𝒡 rfl fun r₂ _ => ?_
        by_cases h2 : r₂ ∣ m * (m + d)
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 ((𝓵 r₁ r₂).trans h))]
      · rw [if_neg h1]
        symm
        refine 𝓪 fun r₂ _ => ?_
        rw [if_neg (fun h => h1 ((𝔁 r₁ r₂).trans h))]
    rw [𝒡 rfl hpt, 𝒻]
    refine 𝒡 rfl fun r₁ _ => ?_
    rw [𝒻]
    refine 𝒡 rfl fun r₂ _ => ?_
    rw [← 𝒬, 𝓳, nsmul_eq_mul, mul_comm]
  have hmain_err :
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        selbergLambda d R r₁ * selbergLambda d R r₂ *
          (((𝒠 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ m * (m + d))).card : ℝ) ≤
      (N : ℝ) / selbergS d R + ((R : ℝ) * (𝒨 R + 1)) ^ 2 := by
    have hdecomp :
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          selbergLambda d R r₁ * selbergLambda d R r₂ *
            (((𝒠 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ m * (m + d))).card : ℝ) =
        (N : ℝ) * (∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            selbergLambda d R r₁ * selbergLambda d R r₂ * rhoD d (Nat.lcm r₁ r₂)) +
          ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            selbergLambda d R r₁ * selbergLambda d R r₂ *
              ((((𝒠 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ m * (m + d))).card : ℝ) -
                (N : ℝ) * rhoD d (Nat.lcm r₁ r₂)) := by
      rw [𝒥]
      simp_rw [𝒥, ← 𝔛]
      refine 𝒡 rfl fun r₁ _ => 𝒡 rfl fun r₂ _ => ?_
      ring
    have herr_bound :
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          selbergLambda d R r₁ * selbergLambda d R r₂ *
            ((((𝒠 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ m * (m + d))).card : ℝ) -
              (N : ℝ) * rhoD d (Nat.lcm r₁ r₂)) ≤
          ((R : ℝ) * (𝒨 R + 1)) ^ 2 := by
      calc _ ≤ ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
              refine 𝒽 fun r₁ hr₁ => 𝒽 fun r₂ hr₂ => ?_
              have hr1_icc := 𝒞.mp (𝒜.mp hr₁).1
              have hr2_icc := 𝒞.mp (𝒜.mp hr₂).1
              have hr1_sq := (𝒜.mp hr₁).2
              have hr2_sq := (𝒜.mp hr₂).2
              have hlcm_sq := squarefree_lcm hr1_sq hr2_sq
              have h1 := abs_selbergLambda_le_one hd hR hr₁
              have h2 := abs_selbergLambda_le_one hd hR hr₂
              have herr := card_Icc_solutions_err (d := d) (N := N) hlcm_sq
              have hr1_ne : r₁ ≠ 0 := by omega
              have hr2_ne : r₂ ≠ 0 := by omega
              have hg_le : (gD d (Nat.lcm r₁ r₂) : ℝ) ≤ (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
                exact_mod_cast ((Nat.le_mul_of_pos_right _ (gD_pos d (Nat.gcd r₁ r₂))).trans_eq
                  (gD_lcm_mul_gcd hr1_ne hr2_ne)).trans
                    (𝓛 (gD_le_card_divisors hr1_ne) (gD_le_card_divisors hr2_ne))
              calc _ ≤ |selbergLambda d R r₁ * selbergLambda d R r₂ * _| := le_abs_self _
                _ ≤ 1 * 1 * (gD d (Nat.lcm r₁ r₂) : ℝ) := by
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) herr (abs_nonneg _)
                      (by norm_num)
                _ ≤ _ := by simpa using hg_le
        _ = (∑ r ∈ sqfreeUpTo R, (r.divisors.card : ℝ)) ^ 2 := by
              rw [sq, 𝒵]
              refine 𝒡 rfl fun r₁ _ => ?_
              rw [𝒥]
        _ ≤ (∑ r ∈ 𝒠 1 R, (r.divisors.card : ℝ)) ^ 2 := by
              refine pow_le_pow_left₀ (𝒴 fun _ _ => 𝓆 _) ?_ 2
              exact 𝒰 (𝒯 _ _)
                (fun _ _ _ => 𝓆 _)
        _ ≤ ((R : ℝ) * (𝒨 R + 1)) ^ 2 := by
              refine pow_le_pow_left₀ (𝒴 fun _ _ => 𝓆 _)
                (sum_divisors_card_le R hR) 2
    rw [hdecomp, selberg_quad_eq hd hR, ← div_eq_mul_inv]
    linarith
  have hP_real : (P.card : ℝ) ≤ (P_sm.card : ℝ) + (P_lg.card : ℝ) := by exact_mod_cast hP_split
  have hsm_real : (P_sm.card : ℝ) ≤ ((R ^ 10 : ℕ) : ℝ) := by exact_mod_cast hsm_le
  linarith [hP_real, hsm_real, hlg_le_sum, hsq_expand, hmain_err]

private lemma log_le_harmonic (M : ℕ) (hM : 1 ≤ M) :
    𝒨 M ≤ ∑ m ∈ 𝒠 1 M, (1 : ℝ) / (m : ℝ) := by
  have := log_add_one_le_harmonic M
  simp_rw [harmonic_eq_sum_Icc, 𝔉, 𝔊, 𝔀] at this
  exact (𝓿 (by positivity) (𝔍.2 M.le_succ)).trans (by simpa using this)

private lemma geom_sum_prime_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ e ∈ 𝒣 K, (1 : ℝ) / (p : ℝ) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ p))
    (inv_lt_one_of_one_lt₀ hp1)
  rw [← 𝔝] at h
  calc ∑ e ∈ 𝒣 K, (1 : ℝ) / (p : ℝ) ^ e = ∑ i ∈ 𝒣 K, ((p : ℝ)⁻¹) ^ i := by
        simp [inv_pow]
    _ ≤ _ := h
    _ = _ := by rw [pow_zero]; field_simp

private lemma exp_lt_of_prime_pow_le {p e M : ℕ} (hp : p.Prime) (hm : p ^ e ≤ M) :
    e < M + 1 := by
  have h2p : 2 ^ e ≤ p ^ e := 𝓊 hp.two_le e
  have hlt : e < 2 ^ e := Nat.lt_two_pow_self
  omega

private lemma prod_prime_pow_factorization_eq {m : ℕ} (hm : 0 < m) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ m.factorization p = m := by
  conv_rhs => rw [← 𝓋 hm.ne']
  rw [Finsupp.prod, 𝒺]
  refine (𝔢 hS fun p _ hp_not => ?_).symm
  rw [← 𝒺, Finsupp.mem_support_iff, ne_eq, not_not] at hp_not
  rw [hp_not, pow_zero]

private lemma rad_fiber_sum_le {d M k : ℕ} (hd : 2 ∣ d) (_hk : Squarefree k) (hcop : k.Coprime d) :
    ∑ ab ∈ ((𝒠 1 M).filter (fun a => a.Coprime d) ×ˢ
        (𝒠 1 M).filter (fun b => b.Coprime d)).filter
          (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = k),
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤ (hD d k)⁻¹ := by
  let E := (𝒣 (M + 1) ×ˢ 𝒣 (M + 1)).erase (0, 0)
  let F := (𝓯 (fun _ : k.primeFactors => E))
  have hprod_sum :
      ∑ f ∈ F, ∏ p : k.primeFactors,
        ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).1) * ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).2))) =
      ∏ p : k.primeFactors,
        ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) := by
    exact 𝓙 E (fun (p : k.primeFactors) (xy : ℕ × ℕ) =>
      ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))))
  have hsum_le_F :
      ∑ ab ∈ ((𝒠 1 M).filter (fun a => a.Coprime d) ×ˢ
          (𝒠 1 M).filter (fun b => b.Coprime d)).filter
            (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = k),
        (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤
      ∑ f ∈ F, ∏ p : k.primeFactors,
        ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).1) * ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).2))) := by
    have hk : ∀ a b : ℕ, 0 < a → 0 < b → ∏ p ∈ (a * b).primeFactors, p = k →
        k.primeFactors = a.primeFactors ∪ b.primeFactors := fun a b ha hb h => by
      rw [← h, Nat.primeFactors_prod_primeFactors, 𝓉 ha.ne' hb.ne']
    have heq : ∀ a₁ a₂ : ℕ, a₁ ≠ 0 → a₂ ≠ 0 → a₁.primeFactors ⊆ k.primeFactors →
        a₂.primeFactors ⊆ k.primeFactors →
        (∀ p : k.primeFactors, a₁.factorization p = a₂.factorization p) → a₁ = a₂ :=
      fun a₁ a₂ h1 h2 s1 s2 h => Nat.eq_of_factorization_eq h1 h2 fun p => by
        by_cases hp : p ∈ k.primeFactors
        · exact h ⟨p, hp⟩
        · rw [Finsupp.notMem_support_iff.1 fun h' => hp (s1 (by simpa using h')),
            Finsupp.notMem_support_iff.1 fun h' => hp (s2 (by simpa using h'))]
    have hq : ∀ a : ℕ, 0 < a → a.primeFactors ⊆ k.primeFactors →
        (1 : ℝ) / a = ∏ p : k.primeFactors, 1 / (p.1 : ℝ) ^ a.factorization p.1 := fun a ha hs => by
      conv_lhs => rw [← prod_prime_pow_factorization_eq ha _ hs, ← 𝒾]
      push_cast
      simp
    refine sum_le_sum_of_injOn
      (fun ab (p : k.primeFactors) => (ab.1.factorization p.1, ab.2.factorization p.1))
      ?_ ?_ ?_ (fun _ _ => 𝔤 fun _ _ => by positivity)
    · rintro ⟨a, b⟩ hab
      simp only [𝒜, 𝒧, 𝒞] at hab
      obtain ⟨⟨⟨⟨ha1, haM⟩, _⟩, ⟨⟨hb1, hbM⟩, _⟩⟩, hrad⟩ := hab
      refine 𝒭.mpr (𝓡.mpr fun p => 𝔭.mpr ⟨?_, ?_⟩)
      · intro h0
        have hp : p.1 ∈ a.primeFactors ∪ b.primeFactors := hk a b ha1 hb1 hrad ▸ p.2
        rcases 𝓌.1 hp with h | h
        · exact Finsupp.mem_support_iff.1 (by simpa using h) (congrArg Prod.fst h0)
        · exact Finsupp.mem_support_iff.1 (by simpa using h) (congrArg Prod.snd h0)
      · have hp_prime := 𝒤 p.2
        have hpa : p.1 ^ a.factorization p.1 ≤ M :=
          (𝒦 ha1 (𝓘 a p.1)).trans haM
        have hpb : p.1 ^ b.factorization p.1 ≤ M :=
          (𝒦 hb1 (𝓘 b p.1)).trans hbM
        exact 𝒧.mpr ⟨𝒩.mpr (exp_lt_of_prime_pow_le hp_prime hpa),
          𝒩.mpr (exp_lt_of_prime_pow_le hp_prime hpb)⟩
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 he
      simp only [𝒭, 𝒜, 𝒧, 𝒞] at h1 h2
      obtain ⟨⟨⟨⟨ha11, _⟩, _⟩, ⟨⟨hb11, _⟩, _⟩⟩, hrad1⟩ := h1
      obtain ⟨⟨⟨⟨ha21, _⟩, _⟩, ⟨⟨hb21, _⟩, _⟩⟩, hrad2⟩ := h2
      have e1 := hk _ _ ha11 hb11 hrad1
      have e2 := hk _ _ ha21 hb21 hrad2
      exact Prod.ext (heq _ _ (by omega) (by omega) (e1 ▸ 𝓂)
        (e2 ▸ 𝓂) fun p => congrArg Prod.fst (congrFun he p))
        (heq _ _ (by omega) (by omega) (e1 ▸ 𝓁)
        (e2 ▸ 𝓁) fun p => congrArg Prod.snd (congrFun he p))
    · rintro ⟨a, b⟩ hab
      simp only [𝒜, 𝒧, 𝒞] at hab
      obtain ⟨⟨⟨⟨ha1, _⟩, _⟩, ⟨⟨hb1, _⟩, _⟩⟩, hrad⟩ := hab
      have e := hk _ _ ha1 hb1 hrad
      rw [𝔥, ← hq a ha1 (e ▸ 𝓂),
        ← hq b hb1 (e ▸ 𝓁), one_div_mul_one_div]
  have hfactor_le : ∀ p : k.primeFactors,
      ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) ≤
        (((p.1 : ℝ) - (omegaD d p.1 : ℝ)) / (omegaD d p.1 : ℝ))⁻¹ := by
    intro p
    have hp_prime := 𝒤 p.2
    have hpdvd : p.1 ∣ k := Nat.dvd_of_mem_primeFactors p.2
    have hp_ndvd : ¬ p.1 ∣ d := fun h => hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ 𝓓 hpdvd h)
    have hp2_ne : p.1 ≠ 2 := fun h => hp_ndvd (h ▸ hd)
    have hp3 : 3 ≤ p.1 := by have := hp_prime.two_le; omega
    have hω_eq : omegaD d p.1 = 2 := by simp [omegaD, hp_ndvd]
    have hE_sum :
        ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) =
          (∑ e ∈ 𝒣 (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e) ^ 2 - 1 := by
      have h00 : (0, 0) ∈ 𝒣 (M + 1) ×ˢ 𝒣 (M + 1) := by simp
      have hfull := 𝔙 (𝒣 (M + 1) ×ˢ 𝒣 (M + 1))
        (fun xy => (1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) h00
      have he00 : ((1 : ℝ) / ((p.1 : ℝ) ^ 0) * ((1 : ℝ) / ((p.1 : ℝ) ^ 0))) = 1 := by norm_num
      have hprod_eq :
          ∑ xy ∈ 𝒣 (M + 1) ×ˢ 𝒣 (M + 1),
            ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) =
          (∑ e ∈ 𝒣 (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e) ^ 2 := by
        rw [𝔔, sq, 𝒵]
        refine 𝒡 rfl fun e₁ _ => ?_
        rw [𝒥]
      dsimp only [E]
      linarith
    have hgeom := geom_sum_prime_le hp_prime (M + 1)
    have hsq_le : (∑ e ∈ 𝒣 (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e) ^ 2 - 1 ≤
        ((p.1 : ℝ) / ((p.1 : ℝ) - 1)) ^ 2 - 1 := by
      have hnn : 0 ≤ ∑ e ∈ 𝒣 (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e := 𝒴 fun _ _ => by positivity
      linarith [pow_le_pow_left₀ hnn hgeom 2]
    have hp_real : (3 : ℝ) ≤ p.1 := by exact_mod_cast hp3
    have halg : ((p.1 : ℝ) / ((p.1 : ℝ) - 1)) ^ 2 - 1 ≤
        (((p.1 : ℝ) - (omegaD d p.1 : ℝ)) / (omegaD d p.1 : ℝ))⁻¹ := by
      rw [hω_eq]
      push_cast
      rw [inv_div]
      have hne1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      have hpos2 : (0 : ℝ) < (p.1 : ℝ) - 2 := by linarith
      rw [div_pow, div_sub_one (pow_ne_zero 2 hne1), div_le_div_iff₀ (by positivity) hpos2]
      have hid : 2 * ((p.1 : ℝ) - 1) ^ 2 - ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) * ((p.1 : ℝ) - 2) =
          (p.1 : ℝ) := by ring
      linarith
    exact hE_sum.symm ▸ hsq_le.trans halg
  have hprod_le :
      ∏ p : k.primeFactors,
        ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) ≤
      (hD d k)⁻¹ := by
    have hle := 𝓩 (s := (𝓍 : Finset k.primeFactors))
      (fun (p : k.primeFactors) _ => 𝒴 fun _ _ => by positivity)
      (fun (p : k.primeFactors) _ => hfactor_le p)
    have hinv : ∏ p : k.primeFactors,
        (((p.1 : ℝ) - (omegaD d p.1 : ℝ)) / (omegaD d p.1 : ℝ))⁻¹ = (hD d k)⁻¹ := by
      rw [𝓜, 𝒾 k.primeFactors
        (fun p => (((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ)))]
      rfl
    exact hle.trans_eq hinv
  exact hsum_le_F.trans (hprod_sum ▸ hprod_le)

private lemma harmonic_coprime_lower {d M : ℕ} (hd : 0 < d) :
    ∑ m ∈ 𝒠 1 M, (1 : ℝ) / (m : ℝ) ≤
      weightW d * ∑ a ∈ (𝒠 1 M).filter (fun a => a.Coprime d), (1 : ℝ) / (a : ℝ) := by
  let A := (𝒠 1 M).filter (fun a => a.Coprime d)
  let G := 𝓯 (fun _ : d.primeFactors => 𝒣 (M + 1))
  have hG_sum :
      (∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p)) *
        (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) =
      ∑ fa ∈ G ×ˢ A,
        (∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (fa.1 p)) * ((1 : ℝ) / (fa.2 : ℝ)) := by
    rw [𝒵]
    simp_rw [𝒥]
    exact (𝓇 _ _ _).symm
  have hm_decomp : ∀ m ∈ 𝒠 1 M,
      let k_d := ∏ p : d.primeFactors, p.1 ^ m.factorization p.1
      k_d ∣ m ∧ (m / k_d) ∈ A ∧
        (∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ m.factorization p.1) *
          ((1 : ℝ) / ((m / k_d : ℕ) : ℝ)) = (1 : ℝ) / (m : ℝ) := by
    intro m hm
    have hm1 := (𝒞.mp hm).1
    have hmM := (𝒞.mp hm).2
    let k_d := ∏ p : d.primeFactors, p.1 ^ m.factorization p.1
    have hk_dvd : k_d ∣ m := by
      have hsub : 𝔱 (fun p => p ∈ d.primeFactors) m.primeFactors ⊆ m.primeFactors := 𝒯 _ _
      have h1 : k_d = ∏ p ∈ m.primeFactors.filter (fun p => p ∈ d.primeFactors), p ^ m.factorization p := by
        dsimp only [k_d]
        rw [𝒾 d.primeFactors (fun p => p ^ m.factorization p)]
        refine (𝔡 (fun p hp => (𝒜.mp hp).2) ?_
          fun _ _ => rfl).symm
        intro p hp
        have hp_m : p ∉ m.primeFactors := fun h =>
          (𝓴.mp hp).2 (𝒜.mpr ⟨h, (𝓴.mp hp).1⟩)
        have hf0 : m.factorization p = 0 := by
          by_contra h
          exact hp_m (𝒺 m ▸ Finsupp.mem_support_iff.mpr h)
        rw [hf0, pow_zero]
      rw [h1]
      calc _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := 𝔧 _ _ _ (𝒯 _ _)
        _ = m := by
            have hm_ne : m ≠ 0 := by omega
            have hprod := 𝓋 hm_ne
            rwa [Finsupp.prod, 𝒺] at hprod
    have hk_pos : 0 < k_d := 𝒿 fun p _ => pow_pos (𝒤 p.2).pos _
    have ha_pos : 0 < m / k_d := 𝓃 (𝒦 hm1 hk_dvd) hk_pos
    have ha_le : m / k_d ≤ M := (Nat.div_le_self m k_d).trans hmM
    have ha_cop : (m / k_d).Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra h
      obtain ⟨p, hp_prime, hp_dvd⟩ := 𝓄 (by omega : Nat.gcd (m / k_d) d ≠ 1)
      have hpa := hp_dvd.trans (𝓅 _ _)
      have hpd := hp_dvd.trans (𝓎 _ _)
      have hp_mem : p ∈ d.primeFactors := 𝓭.mpr ⟨hp_prime, hpd, hd.ne'⟩
      have hpe_dvd : p ^ m.factorization p ∣ k_d := 𝔲 (fun (x : d.primeFactors) => x.1 ^ m.factorization x.1)
          (𝓏 ⟨p, hp_mem⟩)
      have hpe1 : p ^ (m.factorization p + 1) ∣ m := by
        have hlhs : p ^ (m.factorization p + 1) = p ^ m.factorization p * p := pow_succ p _
        have hrhs : m = k_d * (m / k_d) := (𝒢 hk_dvd).symm
        conv_rhs => rw [hrhs]
        rw [hlhs]
        exact mul_dvd_mul hpe_dvd hpa
      have hm_ne : m ≠ 0 := by omega
      have hcontra := (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hm_ne).mp hpe1
      omega
    refine ⟨hk_dvd, 𝒜.mpr ⟨𝒞.mpr ⟨ha_pos, ha_le⟩, ha_cop⟩, ?_⟩
    have hm_eq : (m : ℝ) = (k_d : ℝ) * ((m / k_d : ℕ) : ℝ) := by
      exact_mod_cast (𝒢 hk_dvd).symm
    rw [hm_eq]
    have hkd_real : (k_d : ℝ) = ∏ p : d.primeFactors, (p.1 : ℝ) ^ m.factorization p.1 := by
      dsimp only [k_d]; push_cast; rfl
    rw [hkd_real]
    simp_rw [one_div]
    rw [𝓜, mul_inv]
  have hsum_le : ∑ m ∈ 𝒠 1 M, (1 : ℝ) / (m : ℝ) ≤
      ∑ fa ∈ G ×ˢ A,
        (∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (fa.1 p)) * ((1 : ℝ) / (fa.2 : ℝ)) := by
    refine sum_le_sum_of_injOn
      (fun m => (fun p : d.primeFactors => m.factorization p.1,
        m / ∏ p : d.primeFactors, p.1 ^ m.factorization p.1))
      ?_ ?_ ?_ (fun _ _ => by positivity)
    · intro m hm
      obtain ⟨_, haA, _⟩ := hm_decomp m hm
      have hm1 := (𝒞.mp hm).1
      have hmM := (𝒞.mp hm).2
      refine 𝒭.mpr (𝒧.mpr ⟨𝓡.mpr fun p => ?_, haA⟩)
      have hp_prime := 𝒤 p.2
      have hpe : p.1 ^ m.factorization p.1 ≤ M :=
        (𝒦 hm1 (𝓘 m p.1)).trans hmM
      exact 𝒩.mpr (exp_lt_of_prime_pow_le hp_prime hpe)
    · intro m₁ hm1 m₂ hm2 heq
      obtain ⟨hd1, _, _⟩ := hm_decomp m₁ hm1
      obtain ⟨hd2, _, _⟩ := hm_decomp m₂ hm2
      have hf_eq := congrArg Prod.fst heq
      have ha_eq := congrArg Prod.snd heq
      dsimp only at hf_eq ha_eq
      have hk_eq : (∏ p : d.primeFactors, p.1 ^ m₁.factorization p.1) =
          ∏ p : d.primeFactors, p.1 ^ m₂.factorization p.1 := by
        refine 𝓱 rfl fun p _ => ?_
        have hfq := congrFun hf_eq p
        rw [hfq]
      calc m₁ = (∏ p : d.primeFactors, p.1 ^ m₁.factorization p.1) *
            (m₁ / ∏ p : d.primeFactors, p.1 ^ m₁.factorization p.1) := (𝒢 hd1).symm
        _ = (∏ p : d.primeFactors, p.1 ^ m₂.factorization p.1) *
            (m₂ / ∏ p : d.primeFactors, p.1 ^ m₂.factorization p.1) := congrArg₂ (· * ·) hk_eq ha_eq
        _ = m₂ := 𝒢 hd2
    · intro m hm
      obtain ⟨_, _, heq⟩ := hm_decomp m hm
      exact le_of_eq heq.symm
  have hG_le : ∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p) ≤ weightW d := by
    have hprod_sum : ∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p) =
        ∏ p : d.primeFactors, ∑ e ∈ 𝒣 (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e := 𝓙 (𝒣 (M + 1)) (fun (p : d.primeFactors) (e : ℕ) => (1 : ℝ) / (p.1 : ℝ) ^ e)
    rw [hprod_sum]
    have hle := 𝓩 (s := (𝓍 : Finset d.primeFactors))
      (fun (p : d.primeFactors) _ => 𝒴 fun _ _ => by positivity)
      (fun (p : d.primeFactors) _ => geom_sum_prime_le (𝒤 p.2) (M + 1))
    unfold weightW
    rw [← 𝒾 d.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact hle
  calc ∑ m ∈ 𝒠 1 M, (1 : ℝ) / (m : ℝ)
      ≤ ∑ fa ∈ G ×ˢ A, _ := hsum_le
    _ = (∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p)) *
          (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) := hG_sum.symm
    _ ≤ weightW d * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
        mul_le_mul_of_nonneg_right hG_le (𝒴 fun _ _ => by positivity)

lemma selbergS_lower {d R : ℕ} (hd : 2 ∣ d) (hd_pos : 0 < d) (hR : 1 ≤ R) :
    (𝒨 (𝔐 R) / weightW d) ^ 2 ≤ selbergS d R := by
  let M := 𝔐 R
  have hM1 : 1 ≤ M := Nat.le_sqrt.mpr (by simpa using hR)
  have hMM_R : M * M ≤ R := Nat.sqrt_le R
  let A := (𝒠 1 M).filter (fun a => a.Coprime d)
  have hw_pos : 0 < weightW d := by
    unfold weightW
    refine 𝒿 fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (𝒤 hp).one_lt
    exact div_pos (by linarith) (by linarith)
  have hlog_le : 𝒨 M / weightW d ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    rw [div_le_iff₀ hw_pos, mul_comm]
    exact (log_le_harmonic M hM1).trans (harmonic_coprime_lower hd_pos)
  have hlog_nn : 0 ≤ 𝒨 M / weightW d := by
    exact div_nonneg (𝓔 (by exact_mod_cast hM1)) hw_pos.le
  have hsq_le : (𝒨 M / weightW d) ^ 2 ≤
      ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    calc (𝒨 M / weightW d) ^ 2 ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
          rw [sq, 𝒵]
          simp_rw [𝒥]
          rw [← 𝓇]
          refine 𝒡 rfl fun ab _ => by ring
  let rad : ℕ × ℕ → ℕ := fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p
  let Kset := (sqfreeUpTo R).filter (fun k => k.Coprime d)
  have hmap : ∀ ab ∈ A ×ˢ A, rad ab ∈ Kset := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := 𝒧.mp hab
    have ha_icc := 𝒞.mp (𝒜.mp ha).1
    have hb_icc := 𝒞.mp (𝒜.mp hb).1
    have ha_cop := (𝒜.mp ha).2
    have hb_cop := (𝒜.mp hb).2
    have hprod_pos : 0 < a * b := 𝓬 ha_icc.1 hb_icc.1
    have hrad_pos : 0 < rad (a, b) := 𝒿 fun p hp => (𝒤 hp).pos
    have hrad_dvd : rad (a, b) ∣ a * b := Nat.prod_primeFactors_dvd (a * b)
    have hrad_le : rad (a, b) ≤ R := by
      calc rad (a, b) ≤ a * b := 𝒦 hprod_pos hrad_dvd
        _ ≤ M * M := 𝓛 ha_icc.2 hb_icc.2
        _ ≤ R := hMM_R
    have hrad_sq : Squarefree (rad (a, b)) :=
      squarefree_prod_primes fun p hp => 𝒤 hp
    have hrad_cop : (rad (a, b)).Coprime d := (ha_cop.mul_left hb_cop).coprime_dvd_left hrad_dvd
    exact 𝒜.mpr ⟨𝒜.mpr ⟨𝒞.mpr ⟨hrad_pos, hrad_le⟩,
      hrad_sq⟩, hrad_cop⟩
  have hfiber :
      ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
        ∑ k ∈ Kset, ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = k),
          (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    exact (𝔘 hmap _).symm
  have hle_K : ∑ k ∈ Kset, ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = k),
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤ ∑ k ∈ Kset, (hD d k)⁻¹ := by
    refine 𝒽 fun k hk => ?_
    obtain ⟨hk_sqf, hk_cop⟩ := 𝒜.mp hk
    exact rad_fiber_sum_le hd (𝒜.mp hk_sqf).2 hk_cop
  have hle_S : ∑ k ∈ Kset, (hD d k)⁻¹ ≤ selbergS d R := 𝒰 (𝒯 _ _)
      (fun k _ _ => inv_nonneg.mpr (hD_pos hd).le)
  exact hsq_le.trans (hfiber ▸ hle_K.trans hle_S)
end TwinUpper

namespace TwinUpper
open Filter Finset
open scoped Classical

private lemma level {X : ℕ} (hX : 2 ^ 24 ≤ X) :
    ∃ M : ℕ, 2 ≤ M ∧ M ^ 24 ≤ X ∧ X ≤ M ^ 48 := by
  let P := fun m : ℕ => m ^ 24 ≤ X
  let M := Nat.findGreatest P X
  have hl : 2 ≤ M := 𝓲 (P := P) (by omega : 2 ≤ X) hX
  have hm : M ^ 24 ≤ X := Nat.findGreatest_spec (P := P) (by omega : 2 ≤ X) hX
  have hu : X < (M + 1) ^ 24 := by
    by_contra! h
    have h' : M + 1 ≤ X := (𝔃 (by decide : 24 ≠ 0) (M + 1)).trans h
    exact Nat.not_succ_le_self M (𝓲 (P := P) h' h)
  exact ⟨M, hl, hm, hu.le.trans (calc
    (M + 1) ^ 24 ≤ (M ^ 2) ^ 24 := 𝓊 (by nlinarith) 24
    _ = M ^ 48 := by rw [← pow_mul])⟩

private lemma measure {X M S : ℝ} (hm : 2 ≤ M) (hl : M ^ 24 ≤ X) (hu : X ≤ M ^ 48)
    (hs : (𝒨 M / 2) ^ 2 ≤ S) :
    ((M ^ 2) ^ 10 + X / S + (M ^ 2 * (𝒨 (M ^ 2) + 1)) ^ 2) *
        (𝒨 X) ^ 2 ≤ 21000 * X := by
  have hm' : 1 ≤ M := by linarith
  have hx : 1 ≤ X := (one_le_pow₀ hm').trans hl
  have hx0 : 0 < X := by linarith
  have hM : 0 < M := by linarith
  have hlog : 0 < 𝒨 M := 𝕀 (by linarith)
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hu' : 𝒨 X ≤ 48 * 𝒨 M := by
    have h := 𝓿 hx0 hu
    rw [𝔇] at h
    norm_num at h
    exact h
  have hs' : (𝒨 X) ^ 2 ≤ 9216 * S := by
    have h := pow_le_pow_left₀ (𝓔 hx) hu' 2
    linarith
  have ht : X / S * 𝒨 X ^ 2 ≤ 9216 * X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left hs' hx0.le]
  have hlog' : 𝒨 M ≤ M - 1 := 𝕁 hM
  have hq : 𝒨 X ^ 2 ≤ (48 * M) ^ 2 :=
    pow_le_pow_left₀ (𝓔 hx) (by linarith) _
  have hsm : (M ^ 2) ^ 10 * 𝒨 X ^ 2 ≤ 2304 * X := by
    calc
      _ ≤ (M ^ 2) ^ 10 * (48 * M) ^ 2 := by gcongr
      _ = 2304 * M ^ 22 := by ring
      _ ≤ 2304 * X := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hm' (by decide : 22 ≤ 24)).trans hl)
          (by norm_num)
  have he : (M ^ 2 * (𝒨 (M ^ 2) + 1)) ^ 2 * 𝒨 X ^ 2 ≤ 9216 * X := by
    rw [𝔇]
    norm_num
    calc
      _ ≤ (M ^ 2 * (2 * M)) ^ 2 * (48 * M) ^ 2 := by gcongr; linarith
      _ = 9216 * M ^ 8 := by ring
      _ ≤ 9216 * X := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hm' (by decide : 8 ≤ 24)).trans hl)
          (by norm_num)
  linarith

theorem rough_upper : ∀ᶠ X : ℕ in atTop,
    (((𝒣 X).filter (fun p =>
      decide (Nat.Prime p ∧ ∀ d : Fin (p+3),
        2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)).card : ℝ) * 𝒨 X ^ 2 ≤ 21000 * (X : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 ^ 24)] with X hX
  obtain ⟨M, hm, hl, hu⟩ := level hX
  have hR : 1 ≤ M ^ 2 := one_le_pow₀ (by omega)
  have hs := selbergS_lower (d := 2) (by decide) (by decide) hR
  have hw : weightW 2 = 2 := by
    norm_num [weightW, Nat.prime_two.primeFactors]
  rw [Nat.sqrt_eq', hw] at hs
  have h := sieve_rough_bound (N := X) (d := 2) (by decide) hR
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ h) (sq_nonneg _)) ?_
  · apply 𝔍.mpr
    apply 𝓈
    intro p hp
    obtain ⟨hpX, hp⟩ := 𝒜.mp hp
    obtain ⟨hp', hf⟩ := decide_eq_true_eq.mp hp
    refine 𝒜.mpr ⟨𝒞.mpr ⟨hp'.pos,
      (𝒩.mp hpX).le⟩, hp', ?_⟩
    intro q hq hle hdiv
    have hq' := 𝒦 (by omega : 0 < p + 2) hdiv
    exact hf ⟨q, by omega⟩ hq.two_le hle hdiv
  · push_cast
    apply measure (by exact_mod_cast hm) (by exact_mod_cast hl) (by exact_mod_cast hu) hs

end TwinUpper

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1.H1 := TwinUpper.rough_upper
