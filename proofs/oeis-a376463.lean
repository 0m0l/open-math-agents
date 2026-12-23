import OMAStatements.S_oeis_a376463
open Finset renaming range → 𝒜,mem_range → 𝒞,Icc → 𝒢,mem_Icc → 𝒥,mem_filter → 𝒦,mem_coe → 𝒪,sum_congr → 𝒬,mul_sum → 𝒳,sum_sub_distrib → 𝒹,sum_eq_single → 𝒿,sum_eq_zero → 𝓂,prod_insert → 𝓃,sum_filter_add_sum_filter_not → 𝓈,mem_insert_of_mem → 𝓉,Ico → 𝓊,sum_nbij → 𝓌,mem_product → 𝓘,mem_insert_self → 𝓙,sum_range_succ → 𝓠,mem_insert → 𝓣,mem_sigma → 𝓦,induction_on → 𝓨,prod_congr → 𝓭,sum_comm → 𝓲,mem_Ico → 𝓵,prod_mul_distrib → 𝓻,sum_add_distrib → 𝓼,sum_insert → 𝔉,prod_nbij → 𝔏,sum_range_reflect → 𝔔,sum_range_succ' → 𝔞,disjoint_left → 𝔣,prod_product → 𝔧,sum_product → 𝔩,fold_max_le → 𝔪,sum_sigma' → 𝔭,prod_union → 𝔮,sum_empty → 𝔯,mem_union → 𝔰,mem_image → 𝔱,sum_mul → 𝔷,sum_union → 𝕟,sum_subset → 𝕠,sum_mul_sum → 𝕡,sum_Ico_succ_top → 𝕢,range_zero → 𝕣,range_mono → 𝕤,prod_range_succ → 𝕥,prod_filter_mul_prod_filter_not → 𝕦,prod_empty → 𝕧,mem_univ → 𝕨,eq_of_subset_of_card_le → 𝕩,card_image_of_injOn → 𝕪
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝒽
open Int renaming modEq_iff_dvd → 𝔶,cast_natCast → 𝔸,ofNat_dvd → 𝔾,cast_pow → 𝕁
open Nat renaming sub_add_cancel → 𝒩,eq_zero_or_pos → 𝒰,factorial_ne_zero → 𝒱,not_dvd_of_pos_of_lt → 𝒴,mul_le_mul_right → 𝒵,mul_pos → 𝒷,pow_pos → 𝒻,choose_symm → 𝓀,choose_eq_zero_of_lt → 𝓁,choose_mul_factorial_mul_factorial → 𝓆,eq_of_mul_eq_mul_right → 𝓍,pow_dvd_pow → 𝓐,zero_le → 𝓑,mul_add_div → 𝓓,choose_succ_right_eq → 𝓔,div_mul_le_self → 𝓖,div_eq_of_lt → 𝓗,mul_div_cancel → 𝓚,factorial_succ → 𝓛,div_add_mod → 𝓢,add_sub_of_le → 𝓥,choose_symm_add → 𝓩,le_of_dvd → 𝓫,cast_zero → 𝓬,choose_pos → 𝓮,div_lt_iff_lt_mul → 𝓰,cast_one → 𝓷,cast_mul → 𝓸,pos_of_ne_zero → 𝓹,one_pos → 𝓺,mod_eq_of_lt → 𝓽,cast_sub → 𝔁,div_div_eq_div_mul → 𝔂,le_div_iff_mul_le → 𝔄,sub_mul → 𝔅,mod_lt → 𝔊,sub_self → 𝔐,le_of_mul_le_mul_right → 𝔙,mul_dvd_mul_iff_right → 𝔛,add_one_mul_choose_eq → 𝔜,add_sub_cancel_left → 𝔢,cast_add → 𝔤,dvd_of_mod_eq_zero → 𝔦,mul_dvd_mul_right → 𝔨,dvd_sub → 𝔫,Coprime → 𝔬,factorial_zero → 𝔲,cast_injective → 𝔳,factorial_pos → 𝔴,dvd_add_right → 𝔵,choose_mul → 𝔹,zero_add → 𝕀
open Polynomial renaming X → 𝒯,eval_finsetSum → 𝒲,eval_monomial → 𝒶,C → 𝒸,finsetSum_coeff → 𝒾,coeff_C_mul → 𝓅,derivative → 𝓇,monomial → 𝓋,coeff_one → 𝓎,coeff_add → 𝓏,eval_comp → 𝓒,coeff_sub → 𝓜,coeff_X → 𝓧,coeff_X_pow → 𝓪,eval_add → 𝓯,coeff_X_pow_mul' → 𝓱,coeff_monomial → 𝓳,eval_X → 𝓴,monomial_comp → 𝓶,sum_comp → 𝓾,eval_sub → 𝓿,eval_mul → 𝔀,coeff_zero_eq_eval_zero → 𝔃,coeff → 𝔇,derivative_monomial → 𝔈,natDegree_sum_le → 𝔍,coeff_derivative → 𝔎,coeff_X_mul → 𝔒,mem_roots → 𝔓,eval_pow → 𝔖,eval_one → 𝔗,eval_neg → 𝔘,IsRoot → 𝔟,eval → 𝔥,sub_comp → 𝕂,pow_comp → 𝕃,natDegree_monomial_le → 𝕄,natDegree_C_mul_le → 𝕆,mul_comp → 𝕊,monomial_zero_left → 𝕌,eval_eq_sum_range' → 𝕍,eval_eq_sum_range → 𝕎,eval_C → 𝕏,derivative_comp → 𝕐,derivative_C → 𝕒,comp_assoc → 𝕓,coeff_neg → 𝕔,coeff_mul → 𝕕,coeff_eq_zero_of_natDegree_lt → 𝕖,coeff_X_pow_self → 𝕗,coeff_X_mul_zero → 𝕘,X_dvd_iff → 𝕙,X_comp → 𝕚,C_mul_X_pow_eq_monomial → 𝕛,C_comp → 𝕜
open Set renaming infinite_range_of_injective → 𝔑,range → 𝔡
open ZMod renaming natCast_eq_zero_iff → 𝔚,val_lt → 𝕫,pow_card_sub_one_eq_one → 𝕬,natCast_zmod_val → 𝕭,natCast_eq_natCast_iff' → 𝕮,intCast_zmod_eq_zero_iff_dvd → 𝕯,card_units → 𝕰


namespace OMA.S_oeis_a376463

namespace Proof

open Finset BigOperators

/-! ### Part 1: Elementary p-adic divisibility in ℚ -/

private def DivP (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ 0 < b ∧ q * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ)

private lemma DivP.zero (p k : ℕ) (hp : p.Prime) : DivP p k 0 :=
  ⟨0, 1, by simpa using hp.not_dvd_one, 𝓺          , by simp⟩

private lemma DivP.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : k₁ ≤ k₂) (hq : DivP p k₂ q) :
    DivP p k₁ q := by
  rcases hq with ⟨a, b, hpb, hb, heq⟩
  refine ⟨(p : ℤ) ^ (k₂ - k₁) * a, b, hpb, hb, ?_⟩
  rw [heq]; push_cast
  rw [← mul_assoc, ← pow_add, 𝓥                 h]

private lemma DivP.add {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x + y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    𝒷           hb₁ hb₂, ?_⟩
  push_cast
  calc (x + y) * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (b₂ : ℚ) + (y * (b₂ : ℚ)) * (b₁ : ℚ) := by ring
    _ = (p : ℚ) ^ k * (a₁ : ℚ) * (b₂ : ℚ) + (p : ℚ) ^ k * (a₂ : ℚ) * (b₁ : ℚ) := by
          rw [heq₁, heq₂]
    _ = (p : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + (a₂ : ℚ) * (b₁ : ℚ)) := by ring

private lemma DivP.neg {p k : ℕ} {x : ℚ} (hx : DivP p k x) : DivP p k (-x) := by
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  exact ⟨-a, b, hpb, hb, by push_cast; linarith⟩

private lemma DivP.sub {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hp hy.neg

private lemma DivP.mul {p k₁ k₂ : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k₁ x) (hy : DivP p k₂ y) : DivP p (k₁ + k₂) (x * y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    𝒷           hb₁ hb₂, ?_⟩
  push_cast
  calc x * y * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (y * (b₂ : ℚ)) := by ring
    _ = ((p : ℚ) ^ k₁ * (a₁ : ℚ)) * ((p : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [heq₁, heq₂]
    _ = (p : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma DivP.pow {p k : ℕ} {x : ℚ} (hp : p.Prime) (hx : DivP p k x) :
    ∀ n : ℕ, DivP p (n * k) (x ^ n)
  | 0 => ⟨1, 1, by simpa using hp.not_dvd_one, 𝓺          , by simp⟩
  | n + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (hx.pow hp n).mul hp hx

private lemma DivP.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, DivP p k (f i)) : DivP p k (∑ i ∈ s, f i) := by
  classical
  induction s using 𝓨                   with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [𝔉                 ha]
      exact (hf a (𝓙                      a s)).add hp
        (ih fun i hi => hf i (𝓉                        hi))

private lemma DivP.int_zero (p : ℕ) (hp : p.Prime) (a : ℤ) : DivP p 0 (a : ℚ) :=
  ⟨a, 1, by simpa using hp.not_dvd_one, 𝓺          , by simp⟩

private lemma DivP.nat_zero (p : ℕ) (hp : p.Prime) (n : ℕ) : DivP p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, by simpa using hp.not_dvd_one, 𝓺          , by simp⟩

private lemma DivP.of_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : ((p : ℤ) ^ k) ∣ a) : DivP p k (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, 1, by simpa using hp.not_dvd_one, 𝓺          , by push_cast; ring⟩

private lemma DivP.of_nat_dvd {p k : ℕ} (hp : p.Prime) {n : ℕ}
    (h : p ^ k ∣ n) : DivP p k (n : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨(c : ℤ), 1, by simpa using hp.not_dvd_one, 𝓺          , by push_cast; ring⟩

private lemma DivP.to_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : DivP p k (a : ℚ)) : ((p : ℤ) ^ k) ∣ a := by
  rcases h with ⟨c, b, hpb, _, heq⟩
  have hz : a * (b : ℤ) = (p : ℤ) ^ k * c := by exact_mod_cast heq
  have hdvd : ((p : ℤ) ^ k) ∣ a * (b : ℤ) := ⟨c, hz⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have h1 : 𝔬           p b := hp.coprime_iff_not_dvd.mpr hpb
    exact_mod_cast (h1.pow_left k).isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma DivP.to_nat_modEq {p k : ℕ} (hp : p.Prime) {a b : ℕ}
    (h : DivP p k ((a : ℚ) - (b : ℚ))) : Nat.ModEq (p ^ k) a b := by
  have hz : ((p : ℤ) ^ k) ∣ ((a : ℤ) - (b : ℤ)) :=
    DivP.to_int_dvd hp (by push_cast; exact h)
  rw [← Int.natCast_modEq_iff, 𝔶                ]
  have : ((b : ℤ) - (a : ℤ)) = -((a : ℤ) - (b : ℤ)) := by ring
  rw [this]; exact dvd_neg.mpr hz

private lemma DivP.inv_nat {p : ℕ} {n : ℕ} (hpn : ¬ p ∣ n) (hn : 0 < n) :
    DivP p 0 ((n : ℚ)⁻¹) := by
  refine ⟨1, n, hpn, hn, ?_⟩
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hne]

private lemma DivP.div_nat_of_padic {p k e : ℕ} (hp : p.Prime) {x : ℚ} {n : ℕ}
    (hn : n ≠ 0) (hx : DivP p (k + e) x) (hvn : padicValNat p n ≤ e) :
    DivP p k (x / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p n
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu⟩
  have hu0 : 0 < u := by
    rcases 𝒰                  u with rfl | h
    · simp at hu; exact absurd hu hn
    · exact h
  have hpu : ¬ p ∣ u := by
    intro hdiv
    have hpow : p ^ (v + 1) ∣ n := by
      rcases hdiv with ⟨w, rfl⟩
      exact ⟨w, by rw [hu, pow_succ]; ring⟩
    have := padicValNat_dvd_iff_le hn |>.mp hpow
    omega
  have hxv : DivP p (k + v) x := hx.mono (Nat.add_le_add_left hvn k)
  rcases hxv with ⟨a, b, hpb, hb, heq⟩
  refine ⟨a, b * u, fun h => (hp.dvd_mul.mp h).elim hpb hpu, 𝒷           hb hu0, ?_⟩
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hune : (u : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hnq : (n : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  rw [hnq]
  have h1 : x * (b : ℚ) = (p : ℚ) ^ k * (p : ℚ) ^ v * (a : ℚ) := by
    rw [heq, pow_add]
  have h2 : (x / ((p : ℚ) ^ v * (u : ℚ))) * ((b * u : ℕ) : ℚ) =
      (x * (b : ℚ)) / (p : ℚ) ^ v := by
    push_cast; field_simp
  rw [h2, h1]
  field_simp

private lemma DivP.unit_inv {p : ℕ} (_hp : p.Prime) {x : ℚ}
    (hx : DivP p 1 (x - 1)) : DivP p 0 x⁻¹ := by
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx_eq : x = ((b : ℤ) + (p : ℤ) * a : ℚ) / (b : ℚ) := by
    rw [eq_div_iff hbne]; push_cast at heq ⊢; linarith
  have hnum_not_dvd : ¬ (p : ℤ) ∣ ((b : ℤ) + (p : ℤ) * a) := by
    intro h
    have h1 : (p : ℤ) ∣ (b : ℤ) := by
      have := dvd_sub h (dvd_mul_right (p : ℤ) a)
      simpa using this
    exact hpb (𝔾.mp             h1)
  have hnum_ne : ((b : ℤ) + (p : ℤ) * a) ≠ 0 := by
    intro h0; rw [h0] at hnum_not_dvd; exact hnum_not_dvd (dvd_zero _)
  set m := ((b : ℤ) + (p : ℤ) * a).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hnum_ne
  have hpm : ¬ p ∣ m := fun h => hnum_not_dvd (Int.natCast_dvd.mpr h)
  rcases lt_or_gt_of_ne hnum_ne with hneg | hpos
  · refine ⟨-(b : ℤ), m, hpm, hm_pos, ?_⟩
    have hm_eq : (m : ℚ) = -((b : ℤ) + (p : ℤ) * a : ℚ) := by
      have : (m : ℤ) = -((b : ℤ) + (p : ℤ) * a) := Int.ofNat_natAbs_of_nonpos hneg.le
      exact_mod_cast this
    rw [hx_eq, hm_eq]
    have hne : ((b : ℤ) + (p : ℤ) * a : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    field_simp; push_cast; ring
  · refine ⟨(b : ℤ), m, hpm, hm_pos, ?_⟩
    have hm_eq : (m : ℚ) = ((b : ℤ) + (p : ℤ) * a : ℚ) := by
      have : (m : ℤ) = (b : ℤ) + (p : ℤ) * a := Int.ofNat_natAbs_of_nonneg hpos.le
      exact_mod_cast this
    rw [hx_eq, hm_eq]
    have hne : ((b : ℤ) + (p : ℤ) * a : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    field_simp; push_cast; ring

private lemma DivP.prod_one_add {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, DivP p k (f i)) :
    DivP p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  classical
  induction s using 𝓨                   with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [𝓃                  ha]
      have h1 := hf a (𝓙                      a s)
      have h2 := ih fun i hi => hf i (𝓉                        hi)
      have hdecomp : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 =
          f a + ((∏ i ∈ s, (1 + f i)) - 1) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
      rw [hdecomp]
      exact (h1.add hp h2).add hp ((h1.mul hp h2).mono (Nat.le_add_right k k))

private lemma DivP.of_prod_eq_of_unit {p k : ℕ} (hp : p.Prime) {x y u : ℚ}
    (hxy : DivP p k (x - y)) (hu : DivP p 0 u) : DivP p k (u * x - u * y) := by
  rw [← mul_sub]
  simpa [zero_add] using hu.mul hp hxy

private lemma five_mul_padicValNat_le {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : n ≠ 0) :
    5 * padicValNat p n ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  set k := padicValNat p n
  have h1 : p ^ k ≤ n := 𝓫             (𝓹                  hn) pow_padicValNat_dvd
  have h2 : ∀ m : ℕ, 5 * m ≤ p ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp; omega
        | succ m =>
            have hpm : 5 ≤ p ^ (m + 1) := by
              calc 5 ≤ p := hp5
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ']
            nlinarith
  exact le_trans (h2 k) h1

private lemma padicValNat_le_pred {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    padicValNat p n ≤ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set k := padicValNat p n
  have h1 : p ^ k ≤ n := 𝓫             (by omega) pow_padicValNat_dvd
  have h2 : k + 1 ≤ p ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ']
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
  omega

private lemma padicValNat_pow_sub_one_le {p t : ℕ} (hp : p.Prime) (ht : 2 ≤ t) :
    padicValNat p t ≤ t - 1 :=
  padicValNat_le_pred hp (by omega)

/-! ### Part 2: Power sums mod p and Wolstenholme's theorem -/

private lemma zmod_sum_pow_eq_zero {p d : ℕ} (hp : p.Prime)
    (hd : d = 0 ∨ ¬ (p - 1) ∣ d) :
    (∑ c ∈ 𝒜            p, (c : ZMod p) ^ d) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hd with rfl | hndvd
  · simp
  · have hd0 : d ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
    have hsum_eq : (∑ c ∈ 𝒜            p, (c : ZMod p) ^ d) =
        ∑ x : ZMod p, x ^ d := by
      refine 𝓌               (fun c => (c : ZMod p)) ?_ ?_ ?_ ?_
      · intro c _; exact 𝕨               _
      · intro a ha b hb hab
        simp only [𝒪             , 𝒞               ] at ha hb
        have := (𝕮                            a b p).mp hab
        rwa [𝓽                ha, 𝓽                hb] at this
      · intro x _
        refine ⟨x.val, 𝒞.mpr                (𝕫           x), 𝕭                     x⟩
      · intro c _; rfl
    rw [hsum_eq]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, 𝕰              ]
    have hgd_ne : (g : ZMod p) ^ d ≠ 1 := by
      intro h1
      have hg1 : g ^ d = 1 := Units.ext (by simpa using h1)
      exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hg1)
    have hmul : (g : ZMod p) ^ d * (∑ x : ZMod p, x ^ d) = ∑ x : ZMod p, x ^ d := by
      rw [𝒳             ]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.isUnit.ne_zero) _ _ fun x => ?_
      change (g : ZMod p) ^ d * x ^ d = ((g : ZMod p) * x) ^ d
      rw [mul_pow]
    have hfac : ((g : ZMod p) ^ d - 1) * (∑ x : ZMod p, x ^ d) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgd_ne)

private lemma sum_range_pow_dvd {p d : ℕ} (hp : p.Prime)
    (hd : d = 0 ∨ ¬ (p - 1) ∣ d) :
    p ∣ ∑ c ∈ 𝒜            p, c ^ d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← 𝔚                       ]
  push_cast
  exact zmod_sum_pow_eq_zero hp hd

private lemma sum_inv_sq_divP {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    DivP p 1 (∑ j ∈ 𝓊          1 p, ((j : ℚ) ^ 2)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  -- For each j in [1, p), (j : Q)^(-2) - (j : Q)^(p - 3) is divisible by p
  have hterm : ∀ j ∈ 𝓊          1 p,
      DivP p 1 (((j : ℚ) ^ 2)⁻¹ - (j : ℚ) ^ (p - 3)) := by
    intro j hj
    rw [𝓵             ] at hj
    have hjp : ¬ p ∣ j := 𝒴                        hj.1 hj.2
    have hne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hdiff : ((j : ℚ) ^ 2)⁻¹ - (j : ℚ) ^ (p - 3) =
        (1 - (j : ℚ) ^ (p - 1)) * ((j : ℚ) ^ 2)⁻¹ := by
      have hp3 : 2 + (p - 3) = p - 1 := by omega
      field_simp
      rw [← pow_add, hp3]
    rw [hdiff]
    have hflt : (p : ℤ) ∣ (1 - (j : ℤ) ^ (p - 1)) := by
      have hz : ((1 - (j : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
        push_cast
        have hj0 : (j : ZMod p) ≠ 0 := by
          intro h0; exact hjp ((𝔚                        j p).mp h0)
        rw [𝕬                            hj0, sub_self]
      exact (𝕯                                 _ p).mp hz
    have h1 : DivP p 1 (1 - (j : ℚ) ^ (p - 1)) := by
      have := DivP.of_int_dvd (k := 1) hp (by simpa using hflt)
      simpa using this
    have h2 : DivP p 0 (((j : ℚ) ^ 2)⁻¹) := by
      have hsq : ¬ p ∣ j ^ 2 := fun h => hjp (hp.dvd_of_dvd_pow h)
      have := DivP.inv_nat hsq (𝒻           (by omega))
      simpa using this
    simpa using h1.mul hp h2
  have hsum_diff : DivP p 1 ((∑ j ∈ 𝓊          1 p, ((j : ℚ) ^ 2)⁻¹) -
      (∑ j ∈ 𝓊          1 p, (j : ℚ) ^ (p - 3))) := by
    rw [← 𝒹                     ]
    exact DivP.sum hp _ _ hterm
  have hndvd : ¬ (p - 1) ∣ (p - 3) := by
    intro h
    have hle := 𝓫             (by omega) h
    omega
  have hpow_dvd : p ∣ ∑ j ∈ 𝒜            p, j ^ (p - 3) :=
    sum_range_pow_dvd hp (Or.inr hndvd)
  have hrange_eq : ∑ j ∈ 𝒜            p, j ^ (p - 3) =
      ∑ j ∈ 𝓊          1 p, j ^ (p - 3) := by
    have h1 : 𝒜            p = insert 0 (𝓊          1 p) := by
      ext x; simp only [𝒞               , 𝓣                , 𝓵             ]; omega
    rw [h1, 𝔉                 (by simp), zero_pow (by omega), zero_add]
  have hpow_divP : DivP p 1 (∑ j ∈ 𝓊          1 p, (j : ℚ) ^ (p - 3)) := by
    have := DivP.of_nat_dvd (k := 1) hp (by simpa [hrange_eq] using hpow_dvd)
    simpa using this
  have hfinal := hsum_diff.add hp hpow_divP
  simpa using hfinal

private lemma wolstenholme_half {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    DivP p 1 (∑ j ∈ 𝒢          1 ((p - 1) / 2), ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have h2 : 2 * h = p - 1 := by omega
  -- Sum over Ico 1 p of 1/(j*(p-j)) equals 2 * sum over Icc 1 h
  have hsym : (∑ j ∈ 𝓊          1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) =
      2 * (∑ j ∈ 𝒢          1 h, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
    have hsplit : 𝓊          1 p = 𝒢          1 h ∪ 𝒢          (h + 1) (p - 1) := by
      ext x; simp only [𝓵             , 𝔰               , 𝒥             ]; omega
    have hdisj : Disjoint (𝒢          1 h) (𝒢          (h + 1) (p - 1)) := by
      rw [𝔣                   ]
      intro x hx1 hx2; simp only [𝒥             ] at hx1 hx2; omega
    rw [hsplit, 𝕟                hdisj, two_mul]
    congr 1
    refine 𝓌               (fun j => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [𝒥             ] at hj ⊢; omega
    · intro a ha b hb hab; simp only [𝒪             , 𝒥             ] at ha hb; dsimp only at hab; omega
    · intro y hy; simp only [𝒪             , 𝒥             ] at hy
      exact ⟨p - y, by simp only [𝒪             , 𝒥             ]; omega, by dsimp only; omega⟩
    · intro j hj; simp only [𝒥             ] at hj
      have hsub : p - (p - j) = j := by omega
      rw [hsub, mul_comm]
  -- Compare 1/(j*(p-j)) with -1/j^2 mod p
  have hdiff : DivP p 1 ((∑ j ∈ 𝓊          1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) +
      (∑ j ∈ 𝓊          1 p, ((j : ℚ) ^ 2)⁻¹)) := by
    rw [← 𝓼                     ]
    refine DivP.sum hp _ _ fun j hj => ?_
    rw [𝓵             ] at hj
    have hjp : ¬ p ∣ j := 𝒴                        hj.1 hj.2
    have hpjp : ¬ p ∣ (p - j) := 𝒴                        (by omega) (by omega)
    have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hpjne : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < p - j by omega).ne'
    have hid : ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹ + ((j : ℚ) ^ 2)⁻¹ =
        (p : ℚ) * (((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ))⁻¹) := by
      have hpj : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
        rw [𝔁            hj.2.le]
      field_simp
      rw [hpj]; ring
    rw [hid]
    have hden : ¬ p ∣ (j ^ 2 * (p - j)) :=
      fun h => (hp.dvd_mul.mp h).elim (fun h1 => hjp (hp.dvd_of_dvd_pow h1)) hpjp
    have hinv : DivP p 0 (((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ))⁻¹) := by
      have := DivP.inv_nat hden (𝒷           (𝒻           (by omega)) (by omega))
      simpa using this
    have hp1 : DivP p 1 (p : ℚ) := DivP.of_nat_dvd (k := 1) hp (by simp)
    simpa using hp1.mul hp hinv
  have hfull : DivP p 1 (∑ j ∈ 𝓊          1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
    have := hdiff.sub hp (sum_inv_sq_divP hp hp5)
    simpa using this
  rw [hsym] at hfull
  have h2ndvd : ¬ p ∣ 2 := 𝒴                        (by omega) (by omega)
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat h2ndvd (by omega)
  have := hinv2.mul hp hfull
  simpa [zero_add, ← mul_assoc] using this

/-! ### Part 3: Elementary Proof of Kazandzidis's Theorem -/

private lemma bernoulli_mul_p_divP {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, DivP p 0 ((p : ℚ) * bernoulli r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      have hfaul := sum_range_pow p r
      -- Split off the i = r term from sum_range_pow
      rw [𝓠                    ] at hfaul
      have hlast : bernoulli r * ((r + 1).choose r : ℚ) * (p : ℚ) ^ (r + 1 - r) / (r + 1 : ℚ) =
          (p : ℚ) * bernoulli r := by
        have hch : (r + 1).choose r = r + 1 := by
          rw [𝓩                  , Nat.choose_one_right]
        have hrne : (r + 1 : ℚ) ≠ 0 := by positivity
        rw [𝔢                      , pow_one, hch]
        field_simp; push_cast; ring
      rw [hlast] at hfaul
      have heq : (p : ℚ) * bernoulli r =
          (∑ k ∈ 𝒜            p, (k : ℚ) ^ r) -
          ∑ i ∈ 𝒜            r,
            bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ (r + 1 - i) / (r + 1 : ℚ) := by
        linarith
      rw [heq]
      refine (DivP.sum hp _ _ fun k _ => ?_).sub hp (DivP.sum hp _ _ fun i hi => ?_)
      · exact (DivP.nat_zero p hp k).pow hp r |>.mono (𝓑           _)
      · rw [𝒞               ] at hi
        set t := r + 1 - i
        have ht2 : 2 ≤ t := by omega
        -- Rewrite ((r+1).choose i)/(r+1) = (r.choose (t-1))/t
        have hch : ((r + 1).choose i : ℚ) / (r + 1 : ℚ) =
            (r.choose (t - 1) : ℚ) / (t : ℚ) := by
          have htne : (t : ℚ) ≠ 0 := by positivity
          have hrne : (r + 1 : ℚ) ≠ 0 := by positivity
          rw [div_eq_div_iff hrne htne]
          have hnat : (r + 1).choose i * t = r.choose (t - 1) * (r + 1) := by
            have hsym : (r + 1).choose i = (r + 1).choose t := by
              rw [← 𝓀               (by omega : i ≤ r + 1)]
            rw [hsym]
            have h1 : t = (t - 1) + 1 := by omega
            have := 𝔜                         r (t - 1)
            rw [← h1] at this
            linarith
          exact_mod_cast hnat
        have hterm_eq : bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ t / (r + 1 : ℚ) =
            (((p : ℚ) * bernoulli i) * (r.choose (t - 1) : ℚ) * (p : ℚ) ^ (t - 1)) / (t : ℚ) := by
          have ht1 : t = (t - 1) + 1 := by omega
          have hpow : (p : ℚ) ^ t = (p : ℚ) * (p : ℚ) ^ (t - 1) := by
            conv_lhs => rw [ht1, pow_succ']
          calc bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ t / (r + 1 : ℚ)
              = bernoulli i * (((r + 1).choose i : ℚ) / (r + 1 : ℚ)) * (p : ℚ) ^ t := by ring
            _ = bernoulli i * ((r.choose (t - 1) : ℚ) / (t : ℚ)) * ((p : ℚ) * (p : ℚ) ^ (t - 1)) := by
                  rw [hch, hpow]
            _ = (((p : ℚ) * bernoulli i) * (r.choose (t - 1) : ℚ) * (p : ℚ) ^ (t - 1)) / (t : ℚ) := by
                  ring
        rw [hterm_eq]
        have hnum : DivP p (t - 1)
            (((p : ℚ) * bernoulli i) * (r.choose (t - 1) : ℚ) * (p : ℚ) ^ (t - 1)) := by
          have h1 := ih i hi
          have h2 := DivP.nat_zero p hp (r.choose (t - 1))
          have h3 : DivP p (t - 1) ((p : ℚ) ^ (t - 1)) := by
            have := DivP.of_nat_dvd (k := t - 1) hp (dvd_refl (p ^ (t - 1)))
            simpa using this
          simpa using (h1.mul hp h2).mul hp h3
        exact DivP.div_nat_of_padic (k := 0) (e := t - 1) hp (by omega)
          (by simpa using hnum) (padicValNat_pow_sub_one_le hp ht2)

private lemma odd_pow_sub_dvd (x y : ℤ) :
    ∀ m : ℕ, 1 ≤ m → (x * y * (x + y)) ∣ ((x + y) ^ (2 * m + 1) - x ^ (2 * m + 1) - y ^ (2 * m + 1)) := by
  intro m hm
  have hodd_dvd : ∀ k : ℕ, (x + y) ∣ (x ^ (2 * k + 1) + y ^ (2 * k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨1, by ring⟩
    | succ k ih =>
        rcases ih with ⟨q, hq⟩
        refine ⟨(x ^ 2) * q + y ^ (2 * k + 1) * (y - x), ?_⟩
        have h1 : x ^ (2 * (k + 1) + 1) + y ^ (2 * (k + 1) + 1) =
            x ^ 2 * (x ^ (2 * k + 1) + y ^ (2 * k + 1)) +
            y ^ (2 * k + 1) * (y ^ 2 - x ^ 2) := by ring
        rw [h1, hq]; ring
  induction m, hm using Nat.le_induction with
  | base => exact ⟨3, by ring⟩
  | succ m hm ih =>
      rcases ih with ⟨q, hq⟩
      rcases hodd_dvd m with ⟨u, hu⟩
      rcases hodd_dvd (m - 1) with ⟨v, hv⟩
      have hm2 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      have hdecomp : (x + y) ^ (2 * (m + 1) + 1) - x ^ (2 * (m + 1) + 1) - y ^ (2 * (m + 1) + 1) =
          (x + y) ^ 2 * ((x + y) ^ (2 * m + 1) - x ^ (2 * m + 1) - y ^ (2 * m + 1)) +
          x * y * (2 * (x ^ (2 * m + 1) + y ^ (2 * m + 1)) +
            x * y * (x ^ (2 * (m - 1) + 1) + y ^ (2 * (m - 1) + 1))) := by
        have hpow_x : x ^ (2 * (m - 1) + 1) * x ^ 2 = x ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow_y : y ^ (2 * (m - 1) + 1) * y ^ 2 = y ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hxp : x ^ (2 * (m + 1) + 1) = x ^ 2 * x ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hyp : y ^ (2 * (m + 1) + 1) = y ^ 2 * y ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hxyp : (x + y) ^ (2 * (m + 1) + 1) = (x + y) ^ 2 * (x + y) ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hxyp, hxp, hyp]
        have hmid1 : x ^ 2 * y ^ 2 * x ^ (2 * (m - 1) + 1) = y ^ 2 * x ^ (2 * m + 1) := by
          calc x ^ 2 * y ^ 2 * x ^ (2 * (m - 1) + 1)
              = y ^ 2 * (x ^ (2 * (m - 1) + 1) * x ^ 2) := by ring
            _ = y ^ 2 * x ^ (2 * m + 1) := by rw [hpow_x]
        have hmid2 : x ^ 2 * y ^ 2 * y ^ (2 * (m - 1) + 1) = x ^ 2 * y ^ (2 * m + 1) := by
          calc x ^ 2 * y ^ 2 * y ^ (2 * (m - 1) + 1)
              = x ^ 2 * (y ^ (2 * (m - 1) + 1) * y ^ 2) := by ring
            _ = x ^ 2 * y ^ (2 * m + 1) := by rw [hpow_y]
        linear_combination -hmid1 - hmid2
      rw [hdecomp, hq, hu, hv]
      exact ⟨(x + y) ^ 2 * q + 2 * u + x * y * v, by ring⟩

private noncomputable def faulhaberPoly (r : ℕ) : Polynomial ℚ :=
  ∑ i ∈ 𝒜            (r + 1),
    𝓋                   (r + 1 - i) (bernoulli i * ((r + 1).choose i : ℚ) / (r + 1 : ℚ))

private lemma faulhaberPoly_eval (r n : ℕ) :
    (faulhaberPoly r).eval (n : ℚ) = ∑ k ∈ 𝒜            n, (k : ℚ) ^ r := by
  rw [faulhaberPoly, 𝒲                        , sum_range_pow]
  refine 𝒬                rfl fun i _ => ?_
  rw [𝒶                       ]; ring

private lemma faulhaberPoly_coeff (r m : ℕ) :
    (faulhaberPoly r).coeff m =
      if 1 ≤ m ∧ m ≤ r + 1 then
        bernoulli (r + 1 - m) * ((r + 1).choose (r + 1 - m) : ℚ) / (r + 1 : ℚ)
      else 0 := by
  rw [faulhaberPoly, 𝒾                         ]
  simp only [𝓳                        ]
  split_ifs with h
  · rw [𝒿                    (r + 1 - m)]
    · rw [if_pos (by omega)]
    · intro i hi hne; rw [𝒞               ] at hi; rw [if_neg (by omega)]
    · intro hnot; rw [𝒞               ] at hnot; omega
  · refine 𝓂                  fun i hi => ?_
    rw [𝒞               ] at hi
    rw [if_neg (by omega)]

private noncomputable def sdPoly (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ 𝒜            (d + 1), 𝒸            ((d.choose j : ℚ)) * faulhaberPoly (d + j)

private lemma sdPoly_eval (d n : ℕ) :
    (sdPoly d).eval (n : ℚ) = ∑ k ∈ 𝒜            n, ((k : ℚ) * ((k : ℚ) + 1)) ^ d := by
  rw [sdPoly, 𝒲                        ]
  simp_rw [𝔀                  , 𝕏                , faulhaberPoly_eval, 𝒳             ]
  rw [𝓲              ]
  refine 𝒬                rfl fun k _ => ?_
  have h1 : ((k : ℚ) * ((k : ℚ) + 1)) ^ d = (k : ℚ) ^ d * ((k : ℚ) + 1) ^ d := mul_pow _ _ _
  rw [h1, add_pow]
  simp only [one_pow, mul_one, 𝒳             ]
  refine 𝒬                rfl fun j _ => ?_
  rw [pow_add]; ring

private lemma sdPoly_odd (d : ℕ) : (sdPoly d).comp (-𝒯           ) = -(sdPoly d) := by
  set G : Polynomial ℚ := sdPoly d + (sdPoly d).comp (-𝒯           )
  suffices hG : G = 0 by
    exact eq_neg_of_add_eq_zero_right hG
  have hstep : ∀ n : ℕ, G.eval ((n : ℚ) + 1) = G.eval (n : ℚ) := by
    -- Wait: check G(n) = 0 by showing G(X+1) - G(X) = 0 on all naturals?
    -- Actually G(X+1) - G(X) evaluates at n to:
    --   (sdPoly d (n+1) - sdPoly d n) + (sdPoly d (-n-1) - sdPoly d (-n))
    -- Use P(X) := sdPoly d (X+1) - sdPoly d X - (X*(X+1))^d = 0 on all naturals!
    intro n
    have hdiff_poly : (sdPoly d).comp (𝒯            + 1) - sdPoly d =
        (𝒯            * (𝒯            + 1)) ^ d := by
      set H : Polynomial ℚ := (sdPoly d).comp (𝒯            + 1) - sdPoly d -
        (𝒯            * (𝒯            + 1)) ^ d
      suffices H = 0 from sub_eq_zero.mp this
      by_contra hne
      have hroots : ∀ m : ℕ, H.IsRoot (m : ℚ) := by
        intro m
        rw [𝔟.def                ]
        simp only [H, 𝓿                  , 𝓒                   , 𝓯                  ,
          𝓴                , 𝔗                  , 𝔖                  , 𝔀                  ]
        have hm1 : ((m : ℚ) + 1) = (((m + 1 : ℕ) : ℚ)) := by push_cast; ring
        rw [hm1, sdPoly_eval, sdPoly_eval, 𝓠                    ]
        push_cast; ring
      have hinf : (𝔡         (fun m : ℕ => (m : ℚ))).Infinite :=
        𝔑                               𝔳                 
      have hsub : 𝔡         (fun m : ℕ => (m : ℚ)) ⊆ (H.roots.toFinset : Set ℚ) := by
        rintro _ ⟨m, rfl⟩
        simpa [𝔓                    hne] using hroots m
      exact hinf ((H.roots.toFinset.finite_toSet).subset hsub)
    have h1 := congrArg (𝔥               (n : ℚ)) hdiff_poly
    have h2 := congrArg (𝔥               (-(n : ℚ) - 1)) hdiff_poly
    simp only [𝓿                  , 𝓒                   , 𝓯                  , 𝓴                ,
      𝔗                  , 𝔖                  , 𝔀                  ] at h1 h2
    have h3 : (-(n : ℚ) - 1) + 1 = -(n : ℚ) := by ring
    have h4 : (-(n : ℚ) - 1) * -(n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by ring
    rw [h3, h4] at h2
    simp only [G, 𝓯                  , 𝓒                   , 𝔘                  , 𝓴                ]
    have h5 : -((n : ℚ) + 1) = -(n : ℚ) - 1 := by ring
    rw [h5]
    linarith
  have hzero_nat : ∀ n : ℕ, G.eval (n : ℚ) = 0 := by
    intro n
    induction n with
    | zero =>
        simp only [G, 𝓯                  , 𝓒                   , 𝔘                  ,
          𝓴                , 𝓬            , neg_zero]
        have h0 := sdPoly_eval d 0
        simp only [𝓬            , 𝕣                , 𝔯               ] at h0
        linarith
    | succ n ih =>
        push_cast
        rw [hstep n, ih]
  by_contra hne
  have hinf : (𝔡         (fun m : ℕ => (m : ℚ))).Infinite :=
    𝔑                               𝔳                 
  have hsub : 𝔡         (fun m : ℕ => (m : ℚ)) ⊆ (G.roots.toFinset : Set ℚ) := by
    rintro _ ⟨m, rfl⟩
    simp [𝔓                    hne, 𝔟.def                , hzero_nat m]
  exact hinf ((G.roots.toFinset.finite_toSet).subset hsub)

private lemma coeff_comp_C_mul_X (P : Polynomial ℚ) (c : ℚ) (n : ℕ) :
    (P.comp (𝒸            c * 𝒯           )).coeff n = P.coeff n * c ^ n := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [𝓾                  , 𝒾                         ]
  simp only [𝕊                  , 𝕜                , 𝕃                  , 𝕚                ,
    mul_pow, ← map_pow, ← mul_assoc, ← map_mul, 𝓅                     , 𝓪                     ]
  by_cases hn : n < P.natDegree + 1
  · rw [𝒿                    n]
    · simp
    · intro k _ hkn; rw [if_neg (Ne.symm hkn), mul_zero]
    · intro h; exact absurd (𝒞.mpr                hn) h
  · rw [𝓂                 ]
    · rw [𝕖                                        (by omega), zero_mul]
    · intro k hk; rw [𝒞               ] at hk; rw [if_neg (by omega), mul_zero]

private lemma sdPoly_coeff_even (d m : ℕ) : (sdPoly d).coeff (2 * m) = 0 := by
  have h := congrArg (fun P => 𝔇                P (2 * m)) (sdPoly_odd d)
  have hneg : (-𝒯            : Polynomial ℚ) = 𝒸            (-1) * 𝒯            := by simp
  rw [hneg, coeff_comp_C_mul_X, 𝕔                   ] at h
  simp only [Even.neg_pow (even_two_mul m), one_pow, mul_one] at h
  linarith

private lemma sdPoly_natDegree_le (d : ℕ) : (sdPoly d).natDegree ≤ 2 * d + 1 := by
  rw [sdPoly]
  refine (𝔍                           _ _).trans ?_
  rw [𝔪                 ]
  refine ⟨𝓑           _, fun j hj => ?_⟩
  rw [𝒞               ] at hj
  refine (𝕆                             _ _).trans ?_
  rw [faulhaberPoly]
  refine (𝔍                           _ _).trans ?_
  rw [𝔪                 ]
  refine ⟨𝓑           _, fun i hi => ?_⟩
  exact (𝕄                                _).trans (by omega)

private lemma sdPoly_diff_divP {p d a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 2 ≤ d) (hba : b ≤ a) (hb0 : 0 < b) (hba' : b < a) :
    DivP p (3 + padicValNat p (a * b * (a - b)))
      ((p : ℚ) ^ (2 * d) / (d : ℚ) *
        ((sdPoly d).eval (a : ℚ) - (sdPoly d).eval (b : ℚ) - (sdPoly d).eval ((a - b : ℕ) : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  set P := sdPoly d
  have hdeg : P.natDegree ≤ 2 * d + 1 := sdPoly_natDegree_le d
  have heval_sum : ∀ x : ℚ, P.eval x =
      ∑ m ∈ 𝒜            (2 * d + 2), P.coeff m * x ^ m := by
    intro x
    rw [𝕍                             (Nat.lt_succ_of_le hdeg)]
  rw [heval_sum (a : ℚ), heval_sum (b : ℚ), heval_sum ((a - b : ℕ) : ℚ)]
  have hcomb : (∑ m ∈ 𝒜            (2 * d + 2), P.coeff m * (a : ℚ) ^ m) -
      (∑ m ∈ 𝒜            (2 * d + 2), P.coeff m * (b : ℚ) ^ m) -
      (∑ m ∈ 𝒜            (2 * d + 2), P.coeff m * ((a - b : ℕ) : ℚ) ^ m) =
      ∑ m ∈ 𝒜            (2 * d + 2),
        P.coeff m * ((a : ℚ) ^ m - (b : ℚ) ^ m - ((a - b : ℕ) : ℚ) ^ m) := by
    simp_rw [← 𝒹                     , ← mul_sub]
  rw [hcomb, 𝒳             ]
  refine DivP.sum hp _ _ fun m hm => ?_
  rw [𝒞               ] at hm
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h0 : P.coeff (k + k) = 0 := by rw [← two_mul]; exact sdPoly_coeff_even d k
    rw [h0, zero_mul, mul_zero]; exact DivP.zero p _ hp
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hlin : (a : ℚ) ^ (2 * 0 + 1) - (b : ℚ) ^ (2 * 0 + 1) - ((a - b : ℕ) : ℚ) ^ (2 * 0 + 1) = 0 := by
        simp only [mul_zero, zero_add, pow_one, 𝔁            hba]; ring
      rw [hlin, mul_zero, mul_zero]; exact DivP.zero p _ hp
    · -- k >= 1, so m = 2*k + 1 >= 3 and 2*k + 1 <= 2*d + 1
      have hpow_dvd : (((a * b * (a - b) : ℕ) : ℤ)) ∣
          ((a : ℤ) ^ (2 * k + 1) - (b : ℤ) ^ (2 * k + 1) - ((a - b : ℕ) : ℤ) ^ (2 * k + 1)) := by
        have h1 := odd_pow_sub_dvd (b : ℤ) ((a - b : ℕ) : ℤ) k (by omega)
        have hba_z : (b : ℤ) + ((a - b : ℕ) : ℤ) = (a : ℤ) := by
          exact_mod_cast 𝓥                 hba
        rw [hba_z] at h1
        have hmul_eq : (b : ℤ) * ((a - b : ℕ) : ℤ) * (a : ℤ) = ((a * b * (a - b) : ℕ) : ℤ) := by
          push_cast; ring
        rwa [hmul_eq] at h1
      have hab_pos : a * b * (a - b) ≠ 0 := by
        have : 0 < a := by omega
        have : 0 < a - b := by omega
        positivity
      set v := padicValNat p (a * b * (a - b))
      have hpow_divP : DivP p v
          ((a : ℚ) ^ (2 * k + 1) - (b : ℚ) ^ (2 * k + 1) - ((a - b : ℕ) : ℚ) ^ (2 * k + 1)) := by
        have hdvd1 : ((p : ℤ) ^ v) ∣ ((a * b * (a - b) : ℕ) : ℤ) := by
          exact_mod_cast (pow_padicValNat_dvd (p := p) (n := a * b * (a - b)))
        have := DivP.of_int_dvd hp (dvd_trans hdvd1 hpow_dvd)
        simpa using this
      -- Now show DivP p 3 ((p^(2d)/d) * P.coeff (2k+1))
      suffices hcoeff : DivP p 3 ((p : ℚ) ^ (2 * d) / (d : ℚ) * P.coeff (2 * k + 1)) by
        have := hcoeff.mul hp hpow_divP
        simpa [mul_assoc] using this
      -- Expand P.coeff (2k+1) = sum_{j=0}^d C(d,j) * (faulhaberPoly (d+j)).coeff (2k+1)
      have hpcoeff : P.coeff (2 * k + 1) =
          ∑ j ∈ 𝒜            (d + 1),
            (d.choose j : ℚ) * (faulhaberPoly (d + j)).coeff (2 * k + 1) := by
        simp only [P, sdPoly, 𝒾                         , 𝓅                     ]
      rw [hpcoeff, 𝒳             ]
      refine DivP.sum hp _ _ fun j hj => ?_
      rw [𝒞               ] at hj
      rw [faulhaberPoly_coeff]
      split_ifs with hrange
      · -- 1 <= 2k+1 <= d+j+1
        set m' := 2 * k + 1
        set r' := d + j
        -- Rewrite ((r'+1).choose (r'+1-m')) / (r'+1) = (r'.choose (m'-1)) / m'
        have hch : ((r' + 1).choose (r' + 1 - m') : ℚ) / (r' + 1 : ℚ) =
            (r'.choose (m' - 1) : ℚ) / (m' : ℚ) := by
          have hmne : (m' : ℚ) ≠ 0 := by positivity
          have hrne : (r' + 1 : ℚ) ≠ 0 := by positivity
          rw [div_eq_div_iff hrne hmne]
          have hnat : (r' + 1).choose (r' + 1 - m') * m' = r'.choose (m' - 1) * (r' + 1) := by
            rw [𝓀               hrange.2]
            have h1 : m' = (m' - 1) + 1 := by omega
            have := 𝔜                         r' (m' - 1)
            rw [← h1] at this
            linarith
          exact_mod_cast hnat
        have hterm_eq : (p : ℚ) ^ (2 * d) / (d : ℚ) *
            ((d.choose j : ℚ) *
              (bernoulli (r' + 1 - m') * ((r' + 1).choose (r' + 1 - m') : ℚ) / (r' + 1 : ℚ))) =
            ((p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
              bernoulli (r' + 1 - m')) / ((d * m' : ℕ) : ℚ) := by
          rw [mul_div_assoc (bernoulli _), hch]; push_cast; ring
        rw [hterm_eq]
        -- Case split on r'+1 = m' (where bernoulli 0 = 1) vs r'+1 > m'
        by_cases htop : r' + 1 = m'
        · have hb0' : bernoulli (r' + 1 - m') = 1 := by rw [htop, 𝔐           , bernoulli_zero]
          rw [hb0', mul_one]
          have hvp : padicValNat p (d * m') ≤ 2 * d - 3 := by
            rw [padicValNat.mul (by omega) (by omega)]
            have hvd := five_mul_padicValNat_le hp hp5 (show d ≠ 0 by omega)
            have hvm := five_mul_padicValNat_le hp hp5 (show m' ≠ 0 by omega)
            omega
          have hnum : DivP p (2 * d)
              ((p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ)) := by
            have h1 : DivP p (2 * d) ((p : ℚ) ^ (2 * d)) := by
              simpa using DivP.of_nat_dvd (k := 2 * d) hp (dvd_refl (p ^ (2 * d)))
            have h2 := DivP.nat_zero p hp (d.choose j)
            have h3 := DivP.nat_zero p hp (r'.choose (m' - 1))
            simpa using (h1.mul hp h2).mul hp h3
          exact DivP.div_nat_of_padic (k := 3) (e := 2 * d - 3) hp (by positivity)
            (by rw [show 3 + (2 * d - 3) = 2 * d by omega]; exact hnum) hvp
        · -- r'+1 > m', so m' <= r' <= 2*d; pull one p into p * bernoulli
          have hm_le : m' ≤ 2 * d := by omega
          have hpow : (p : ℚ) ^ (2 * d) = (p : ℚ) ^ (2 * d - 1) * (p : ℚ) := by
            conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
          have hnum : DivP p (2 * d - 1)
              ((p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
                bernoulli (r' + 1 - m')) := by
            have hrew : (p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
                bernoulli (r' + 1 - m') =
                (p : ℚ) ^ (2 * d - 1) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
                ((p : ℚ) * bernoulli (r' + 1 - m')) := by rw [hpow]; ring
            rw [hrew]
            have h1 : DivP p (2 * d - 1) ((p : ℚ) ^ (2 * d - 1)) := by
              simpa using DivP.of_nat_dvd (k := 2 * d - 1) hp (dvd_refl (p ^ (2 * d - 1)))
            have h2 := DivP.nat_zero p hp (d.choose j)
            have h3 := DivP.nat_zero p hp (r'.choose (m' - 1))
            have h4 := bernoulli_mul_p_divP hp (r' + 1 - m')
            simpa using ((h1.mul hp h2).mul hp h3).mul hp h4
          have hvp : padicValNat p (d * m') ≤ 2 * d - 4 := by
            rw [padicValNat.mul (by omega) (by omega)]
            by_cases hd2 : d = 2
            · -- d = 2, m' = 2k+1 >= 3 and m' <= 2*d = 4, so m' = 3!
              have hm3 : m' = 3 := by omega
              rw [hd2, hm3]
              have hnd2 : ¬ p ∣ 2 := 𝒴                        (by omega) (by omega)
              have hnd3 : ¬ p ∣ 3 := 𝒴                        (by omega) (by omega)
              rw [padicValNat.eq_zero_of_not_dvd hnd2, padicValNat.eq_zero_of_not_dvd hnd3]
            · have hvd := five_mul_padicValNat_le hp hp5 (show d ≠ 0 by omega)
              have hvm := five_mul_padicValNat_le hp hp5 (show m' ≠ 0 by omega)
              omega
          exact DivP.div_nat_of_padic (k := 3) (e := 2 * d - 4) hp (by positivity)
            (by rw [show 3 + (2 * d - 4) = 2 * d - 1 by omega]; exact hnum) hvp
      · rw [mul_zero, mul_zero]; exact DivP.zero p 3 hp

private noncomputable def expPoly (M : ℕ) : Polynomial ℚ :=
  ∑ m ∈ 𝒜            (M + 1), 𝓋                   m (((m.factorial : ℚ))⁻¹)

private noncomputable def logPoly (M : ℕ) : Polynomial ℚ :=
  ∑ d ∈ 𝒢          1 M, 𝓋                   d (((-1 : ℚ) ^ (d - 1)) / (d : ℚ))

private lemma expPoly_eval_add_sub_mul {p M : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : DivP p 2 x) (hy : DivP p 2 y) :
    DivP p M ((expPoly M).eval x * (expPoly M).eval y - (expPoly M).eval (x + y)) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [expPoly, 𝒲                        , 𝒶                       ]
  have hadd : ∑ n ∈ 𝒜            (M + 1), ((n.factorial : ℚ))⁻¹ * (x + y) ^ n =
      ∑ n ∈ 𝒜            (M + 1), ∑ i ∈ 𝒜            (n + 1),
        (((i.factorial : ℚ))⁻¹ * x ^ i) * ((((n - i).factorial : ℚ))⁻¹ * y ^ (n - i)) := by
    refine 𝒬                rfl fun n _ => ?_
    rw [add_pow, 𝒳             ]
    refine 𝒬                rfl fun i hi => ?_
    rw [𝒞               ] at hi
    have hch : (n.choose i : ℚ) = (n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ)) := by
      have h1 := 𝓆                                      (Nat.lt_succ_iff.mp hi)
      have hne1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     i
      have hne2 : ((n - i).factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     (n - i)
      rw [eq_div_iff (mul_ne_zero hne1 hne2)]
      have h1' : n.choose i * (i.factorial * (n - i).factorial) = n.factorial := by
        rw [← mul_assoc]; exact h1
      exact_mod_cast h1'
    have hne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     n
    rw [hch]; field_simp
  -- Rewrite as difference over product Finset.range (M+1) x^ Finset.range (M+1)
  have hmul_eq : (∑ i ∈ 𝒜            (M + 1), ((i.factorial : ℚ))⁻¹ * x ^ i) *
      (∑ j ∈ 𝒜            (M + 1), ((j.factorial : ℚ))⁻¹ * y ^ j) =
      ∑ ij ∈ 𝒜            (M + 1) ×ˢ 𝒜            (M + 1),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    rw [𝕡                 , 𝔩                 ]
  have hadd_eq : (∑ n ∈ 𝒜            (M + 1), ∑ i ∈ 𝒜            (n + 1),
      (((i.factorial : ℚ))⁻¹ * x ^ i) * ((((n - i).factorial : ℚ))⁻¹ * y ^ (n - i))) =
      ∑ ij ∈ (𝒜            (M + 1) ×ˢ 𝒜            (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    rw [𝔭                ]
    refine 𝓌               (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, i⟩ h
      simp only [𝓦               , 𝒞               , 𝒦                , 𝓘                 ] at h ⊢
      omega
    · intro ⟨n₁, i₁⟩ h₁ ⟨n₂, i₂⟩ h₂ heq
      simp only [𝒪             , 𝓦               , 𝒞               ] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq heq.1)
    · intro ⟨i, j⟩ h
      simp only [𝒪             , 𝒦                , 𝓘                 , 𝒞               ] at h
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [𝒪             , 𝓦               , 𝒞               ]; omega
      · simp
    · intro ⟨n, i⟩ _; rfl
  rw [hadd, hmul_eq, hadd_eq]
  have hsub : (∑ ij ∈ 𝒜            (M + 1) ×ˢ 𝒜            (M + 1),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2)) -
      (∑ ij ∈ (𝒜            (M + 1) ×ˢ 𝒜            (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2)) =
      ∑ ij ∈ (𝒜            (M + 1) ×ˢ 𝒜            (M + 1)).filter (fun ij => ¬ ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    have := 𝓈                                   
      (𝒜            (M + 1) ×ˢ 𝒜            (M + 1)) (fun ij => ij.1 + ij.2 ≤ M)
      (fun ij => (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2))
    linarith
  rw [hsub]
  refine DivP.sum hp _ _ fun ⟨i, j⟩ hij => ?_
  simp only [𝒦                , 𝓘                 , 𝒞               ] at hij
  have hrew : (((i.factorial : ℚ))⁻¹ * x ^ i) * (((j.factorial : ℚ))⁻¹ * y ^ j) =
      (x ^ i * y ^ j) / ((i.factorial * j.factorial : ℕ) : ℚ) := by push_cast; ring
  rw [hrew]
  have hnum : DivP p (2 * (i + j)) (x ^ i * y ^ j) := by
    have := (hx.pow hp i).mul hp (hy.pow hp j)
    rwa [show i * 2 + j * 2 = 2 * (i + j) by ring] at this
  have hvp : padicValNat p (i.factorial * j.factorial) ≤ i + j := by
    rw [padicValNat.mul (𝒱                     i) (𝒱                     j)]
    exact Nat.add_le_add (padicValNat_factorial_le p i) (padicValNat_factorial_le p j)
  exact (DivP.div_nat_of_padic (k := i + j) (e := i + j) hp
    (Nat.mul_ne_zero (𝒱                     i) (𝒱                     j))
    (by rwa [two_mul] at hnum) hvp).mono (by omega)

private lemma expPoly_eval_sum {ι : Type*} {p M : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, DivP p 2 (f i)) :
    DivP p M ((∏ i ∈ s, (expPoly M).eval (f i)) - (expPoly M).eval (∑ i ∈ s, f i)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using 𝓨                   with
  | empty =>
      simp only [𝕧                , 𝔯               ]
      have h0 : (expPoly M).eval 0 = 1 := by
        simp only [expPoly, 𝒲                        , 𝒶                       ]
        rw [𝒿                    0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; simp at h
      rw [h0, sub_self]; exact DivP.zero p M hp
  | @insert a s ha ih =>
      rw [𝓃                  ha, 𝔉                 ha]
      have hfa := hf a (𝓙                      a s)
      have hfs : DivP p 2 (∑ i ∈ s, f i) := DivP.sum hp s f fun i hi =>
        hf i (𝓉                        hi)
      have hih := ih fun i hi => hf i (𝓉                        hi)
      have hEa : DivP p 0 ((expPoly M).eval (f a)) := by
        simp only [expPoly, 𝒲                        , 𝒶                       ]
        refine DivP.sum hp _ _ fun m _ => ?_
        have hrew : ((m.factorial : ℚ))⁻¹ * (f a) ^ m = (f a) ^ m / (m.factorial : ℚ) := by ring
        rw [hrew]
        exact (DivP.div_nat_of_padic (k := m) (e := m) hp (𝒱                     m)
          (by simpa [two_mul, mul_two] using hfa.pow hp m) (padicValNat_factorial_le p m)).mono
          (𝓑           m)
      have hstep := expPoly_eval_add_sub_mul (M := M) hp hfa hfs
      have hdecomp : (expPoly M).eval (f a) * (∏ i ∈ s, (expPoly M).eval (f i)) -
          (expPoly M).eval (f a + ∑ i ∈ s, f i) =
          (expPoly M).eval (f a) * ((∏ i ∈ s, (expPoly M).eval (f i)) - (expPoly M).eval (∑ i ∈ s, f i)) +
          ((expPoly M).eval (f a) * (expPoly M).eval (∑ i ∈ s, f i) -
            (expPoly M).eval (f a + ∑ i ∈ s, f i)) := by ring
      rw [hdecomp]
      have hterm1 : DivP p M ((expPoly M).eval (f a) *
          ((∏ i ∈ s, (expPoly M).eval (f i)) - (expPoly M).eval (∑ i ∈ s, f i))) := by
        simpa [zero_add] using hEa.mul hp hih
      exact hterm1.add hp hstep

private lemma expPoly_comp_logPoly_coeff {M : ℕ} (hM : 1 ≤ M) :
    ∀ n ≤ M, ((expPoly M).comp (logPoly M)).coeff n = (1 + 𝒯            : Polynomial ℚ).coeff n := by
  set P := (expPoly M).comp (logPoly M)
  have hL0 : (logPoly M).eval 0 = 0 := by
    simp only [logPoly, 𝒲                        , 𝒶                       ]
    refine 𝓂                  fun d hd => ?_
    rw [𝒥             ] at hd
    rw [zero_pow (by omega), mul_zero]
  have hP0 : P.coeff 0 = 1 := by
    rw [𝔃                                 , 𝓒                   , hL0]
    simp only [expPoly, 𝒲                        , 𝒶                       ]
    rw [𝒿                    0]
    · simp
    · intro m _ hm0; simp [zero_pow hm0]
    · intro h; simp at h
  -- Derivatives: (1 + X) * (logPoly M)' = 1 - (-X)^M
  have hLderiv : (1 + 𝒯           ) * 𝓇                     (logPoly M) =
      1 - (-𝒯            : Polynomial ℚ) ^ M := by
    have hdL : 𝓇                     (logPoly M) =
        ∑ d ∈ 𝒜            M, 𝓋                   d ((-1 : ℚ) ^ d) := by
      rw [logPoly, map_sum]
      refine 𝓌               (fun d => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [𝒥             , 𝒞               ] at hd ⊢; omega
      · intro a ha b hb hab; simp only [𝒪             , 𝒥             ] at ha hb; dsimp only at hab; omega
      · intro k hk; simp only [𝒪             , 𝒞               ] at hk
        exact ⟨k + 1, by simp only [𝒪             , 𝒥             ]; omega, by dsimp only; omega⟩
      · intro d hd; simp only [𝒥             ] at hd
        rw [𝔈                             ]
        have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast (show 0 < d by omega).ne'
        congr 1; field_simp
    rw [hdL]
    have hcoeff_sum : ∀ k : ℕ,
        (∑ d ∈ 𝒜            M, 𝓋                   d ((-1 : ℚ) ^ d)).coeff k =
        if k < M then (-1 : ℚ) ^ k else 0 := by
      intro k
      rw [𝒾                         ]
      simp only [𝓳                        ]
      split_ifs with hk
      · rw [𝒿                    k]
        · simp
        · intro d _ hdk; simp [hdk]
        · intro h; exact absurd (𝒞.mpr                hk) h
      · exact 𝓂                  fun d hd => if_neg (by rw [𝒞               ] at hd; omega)
    have hcoeff_negX : ∀ k : ℕ,
        ((-𝒯            : Polynomial ℚ) ^ M).coeff k = if k = M then (-1 : ℚ) ^ M else 0 := by
      intro k
      rw [show (-𝒯            : Polynomial ℚ) = 𝒸            (-1) * 𝒯            by simp,
        mul_pow, ← map_pow, 𝓅                     , 𝓪                     ]
      split_ifs with h1 <;> try omega
      · simp
      · simp
    ext k
    rw [add_mul, one_mul, 𝓏                   , 𝓜                   , 𝓎                   ,
      hcoeff_sum, hcoeff_negX]
    cases k with
    | zero =>
        rw [𝕘                          , add_zero, if_pos (by omega), if_pos rfl,
          if_neg (by omega), pow_zero, sub_zero]
    | succ k =>
        rw [𝔒                     , hcoeff_sum, if_neg (Nat.succ_ne_zero k), zero_sub]
        split_ifs with h1 h2 h3 <;> try omega
        · rw [pow_succ]; ring
        · have : k + 1 = M := by omega
          subst this; rw [pow_succ]; ring
        · ring
  -- Also (expPoly M)' = expPoly M - monomial M (1/M!)
  have hEderiv : 𝓇                     (expPoly M) =
      expPoly M - 𝓋                   M (((M.factorial : ℚ))⁻¹) := by
    rw [expPoly, map_sum, 𝔞                     ]
    simp only [𝔲                 , 𝓷           , inv_one, 𝕌                            ,
      𝕒                      , add_zero]
    rw [𝓠                     (fun m => 𝓋                   m (((m.factorial : ℚ))⁻¹)) M,
      add_sub_cancel_right]
    refine 𝒬                rfl fun m _ => ?_
    rw [𝔈                             ]
    simp only [Nat.add_sub_cancel, 𝓛                 , 𝓸           , 𝔤           , 𝓷           ]
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    congr 1; field_simp
  -- (1 + X) * P' = (P - (logPoly M)^M / M!) * (1 - (-X)^M)
  have hode : (1 + 𝒯           ) * 𝓇                     P =
      (P - 𝒸            (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M) *
        (1 - (-𝒯            : Polynomial ℚ) ^ M) := by
    have hchain : 𝓇                     P =
        ((𝓇                     (expPoly M)).comp (logPoly M)) * 𝓇                     (logPoly M) := by
      rw [mul_comm]; exact 𝕐                          (expPoly M) (logPoly M)
    rw [hchain, ← mul_assoc, mul_comm (1 + 𝒯           ) _, mul_assoc, hLderiv, hEderiv]
    simp only [𝕂                  , 𝓶                       ]
    rfl
  -- Coefficient recursion for k < M: (k + 1) * P.coeff (k + 1) = (1 - k) * P.coeff k
  have hX_dvd_L : 𝒯            ∣ logPoly M := by
    rw [𝕙                   , 𝔃                                 , hL0]
  have hXM_dvd : 𝒯            ^ M ∣ (logPoly M) ^ M := pow_dvd_pow_of_dvd hX_dvd_L M
  have hrec : ∀ k < M, ((k + 1 : ℕ) : ℚ) * P.coeff (k + 1) = (1 - (k : ℚ)) * P.coeff k := by
    intro k hk
    have hcoeff := congrArg (fun Q => 𝔇                Q k) hode
    have hLHS : ((1 + 𝒯           ) * 𝓇                     P).coeff k =
        ((k + 1 : ℕ) : ℚ) * P.coeff (k + 1) + (k : ℚ) * P.coeff k := by
      rw [add_mul, one_mul, 𝓏                   , 𝔎                          ]
      cases k with
      | zero => simp
      | succ k =>
          rw [𝔒                     , 𝔎                          ]
          push_cast; ring
    have hRHS : ((P - 𝒸            (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M) *
        (1 - (-𝒯            : Polynomial ℚ) ^ M)).coeff k = P.coeff k := by
      have hterm1 : (𝒸            (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M).coeff k = 0 := by
        rcases hXM_dvd with ⟨Q, hQ⟩
        rw [hQ, ← mul_assoc, mul_comm (𝒸            _) (𝒯            ^ M), mul_assoc,
          𝓱                          ]
        exact if_neg (by omega)
      have hterm2 : ∀ A : Polynomial ℚ, (A * (-𝒯            : Polynomial ℚ) ^ M).coeff k = 0 := by
        intro A
        rw [show (-𝒯            : Polynomial ℚ) = 𝒸            (-1) * 𝒯            by simp,
          mul_pow, ← map_pow, mul_comm (𝒸            _) (𝒯            ^ M), ← mul_assoc,
          mul_comm A (𝒯            ^ M), mul_assoc, 𝓱                          ]
        exact if_neg (by omega)
      rw [mul_sub, mul_one, 𝓜                   , hterm2, sub_zero, 𝓜                   , hterm1, sub_zero]
    rw [hLHS, hRHS] at hcoeff
    linarith
  intro n hn
  induction n with
  | zero => simp [hP0]
  | succ n ih =>
      have hrec_n := hrec n (by omega)
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      cases n with
      | zero =>
          simp only [𝓬            , sub_zero, one_mul, hP0] at hrec_n
          have hP1 : P.coeff 1 = 1 := by
            have : (1 : ℚ) * P.coeff 1 = 1 := by simpa using hrec_n
            linarith
          rw [hP1, 𝓏                   , 𝓎                   , 𝓧                 ]
          norm_num
      | succ n =>
          have ih' := ih (by omega)
          cases n with
          | zero =>
              simp only [𝕀           , 𝓷           , sub_self, zero_mul] at hrec_n
              have h0 : P.coeff 2 = 0 := (mul_eq_zero.mp hrec_n).resolve_left hne
              rw [h0, 𝓏                   , 𝓎                   , 𝓧                 ]
              norm_num
          | succ n =>
              have hprev : P.coeff (n + 2) = 0 := by
                rw [ih', 𝓏                   , 𝓎                   , 𝓧                 ]
                simp
              rw [hprev, mul_zero] at hrec_n
              have h0 : P.coeff (n + 3) = 0 := (mul_eq_zero.mp hrec_n).resolve_left hne
              rw [h0, 𝓏                   , 𝓎                   , 𝓧                 ]
              simp

private lemma expPoly_logPoly_divP {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {x : ℚ} (hx : DivP p 2 x) :
    DivP p M ((expPoly M).eval ((logPoly M).eval x) - (1 + x)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Write x = p^2 * u with DivP p 0 u
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  set u : ℚ := (a : ℚ) / (b : ℚ)
  have hu : DivP p 0 u := ⟨a, b, hpb, hb, by
    have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    simp [u, hbne]⟩
  have hxu : x = (p : ℚ) ^ 2 * u := by
    have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    apply mul_right_cancel₀ hbne
    rw [heq]; simp [u]; field_simp
  set P := (expPoly M).comp (logPoly M)
  -- Show (P.coeff n * p^(2*n)) has DivP p n for ALL n!
  have hscaled : ∀ n : ℕ, DivP p n (P.coeff n * (p : ℚ) ^ (2 * n)) := by
    -- Let F := (logPoly M).comp (C (p^2) * X) / p; show DivP p n (F.coeff n) for all n
    set F : Polynomial ℚ :=
      ∑ d ∈ 𝒢          1 M,
        𝓋                   d (((-1 : ℚ) ^ (d - 1)) * (p : ℚ) ^ (2 * d - 1) / (d : ℚ))
    have hF_coeff : ∀ n : ℕ, DivP p n (F.coeff n) := by
      intro n
      dsimp only [F]
      rw [𝒾                         ]
      simp only [𝓳                        ]
      by_cases hn : n ∈ 𝒢          1 M
      · rw [𝒿                    n]
        · rw [if_pos rfl]
          rw [𝒥             ] at hn
          have hnum : DivP p (2 * n - 1) (((-1 : ℚ) ^ (n - 1)) * (p : ℚ) ^ (2 * n - 1)) := by
            have h1 := DivP.int_zero p hp ((-1 : ℤ) ^ (n - 1))
            have h2 : DivP p (2 * n - 1) ((p : ℚ) ^ (2 * n - 1)) := by
              simpa using DivP.of_nat_dvd (k := 2 * n - 1) hp (dvd_refl (p ^ (2 * n - 1)))
            simpa using h1.mul hp h2
          exact DivP.div_nat_of_padic (k := n) (e := n - 1) hp (by omega)
            (by rwa [show n + (n - 1) = 2 * n - 1 by omega]) (padicValNat_le_pred hp hn.1)
        · intro d _ hdn; exact if_neg hdn
        · intro h; exact absurd hn h
      · rw [𝓂                 ]
        · exact DivP.zero p n hp
        · intro d hd; exact if_neg (fun h => by subst h; exact hn hd)
    have hF_pow : ∀ m n : ℕ, DivP p n ((F ^ m).coeff n) := by
      intro m
      induction m with
      | zero =>
          intro n; simp only [pow_zero, 𝓎                   ]
          split_ifs with h
          · subst h; exact DivP.nat_zero p hp 1
          · exact DivP.zero p n hp
      | succ m ih =>
          intro n
          rw [pow_succ, 𝕕                   ,
            𝒽                                             (fun a b => (F ^ m).coeff a * F.coeff b)]
          refine DivP.sum hp _ _ fun i hi => ?_
          rw [𝒞               ] at hi
          have hadd : i + (n - i) = n := by omega
          have hmul := (ih i).mul hp (hF_coeff (n - i))
          rwa [hadd] at hmul
    -- Relate P.comp (C (p^2) * X) to sum_{m=0}^M (p^m / m!) * F^m
    have hL_comp : (logPoly M).comp (𝒸            ((p : ℚ) ^ 2) * 𝒯           ) =
        𝒸            (p : ℚ) * F := by
      simp only [logPoly, F, 𝓾                  , 𝓶                       ,
        𝒳             ]
      refine 𝒬                rfl fun d hd => ?_
      rw [𝒥             ] at hd
      rw [mul_pow, ← map_pow, ← 𝕛                                 ,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      have hd1 : 2 * d = (2 * d - 1) + 1 := by omega
      have hpow : ((p : ℚ) ^ 2) ^ d = (p : ℚ) * (p : ℚ) ^ (2 * d - 1) := by
        conv_lhs => rw [← pow_mul, hd1, pow_succ']
      rw [hpow]; ring
    have hP_comp : P.comp (𝒸            ((p : ℚ) ^ 2) * 𝒯           ) =
        ∑ m ∈ 𝒜            (M + 1),
          𝒸            ((p : ℚ) ^ m / (m.factorial : ℚ)) * F ^ m := by
      dsimp only [P]
      rw [𝕓                    , hL_comp]
      simp only [expPoly, 𝓾                  , 𝓶                       ]
      refine 𝒬                rfl fun m _ => ?_
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, div_eq_inv_mul]
    intro n
    have hcoeff_eq : P.coeff n * (p : ℚ) ^ (2 * n) =
        (P.comp (𝒸            ((p : ℚ) ^ 2) * 𝒯           )).coeff n := by
      rw [coeff_comp_C_mul_X, pow_mul]
    rw [hcoeff_eq, hP_comp, 𝒾                         ]
    refine DivP.sum hp _ _ fun m _ => ?_
    rw [𝓅                     ]
    have hfac : DivP p 0 ((p : ℚ) ^ m / (m.factorial : ℚ)) := by
      have hnum : DivP p m ((p : ℚ) ^ m) := by
        simpa using DivP.of_nat_dvd (k := m) hp (dvd_refl (p ^ m))
      exact DivP.div_nat_of_padic (k := 0) (e := m) hp (𝒱                     m)
        (by simpa using hnum) (padicValNat_factorial_le p m)
    simpa [zero_add] using hfac.mul hp (hF_pow m n)
  -- Evaluate P at x = p^2 * u and subtract (1 + x)
  have heval : (expPoly M).eval ((logPoly M).eval x) - (1 + x) =
      (P - (1 + 𝒯           )).eval x := by
    simp [P, 𝓿                  , 𝓒                   ]
  rw [heval, 𝕎                           ]
  refine DivP.sum hp _ _ fun n _ => ?_
  by_cases hn : n ≤ M
  · rw [𝓜                   , expPoly_comp_logPoly_coeff hM n hn, sub_self, zero_mul]
    exact DivP.zero p M hp
  · have hnM : M < n := Nat.lt_of_not_le hn
    have h1x : (1 + 𝒯            : Polynomial ℚ).coeff n = 0 := by
      rw [𝓏                   , 𝓎                   , 𝓧                 ]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [𝓜                   , h1x, sub_zero, hxu, mul_pow, ← pow_mul, ← mul_assoc]
    have hterm := (hscaled n).mul hp (hu.pow hp n)
    simpa [mul_zero, add_zero] using hterm.mono hnM.le

private lemma kazandzidis_aux_phi {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb0 : 0 < b) (hba : b < a) :
    let h := (p - 1) / 2
    let Phi (n : ℕ) : ℚ :=
      ∏ k ∈ 𝒜            n, ∏ j ∈ 𝒢          1 h,
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))
    DivP p (3 + padicValNat p (a * b * (a - b))) (Phi a - Phi b * Phi (a - b)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h Phi
  set K := 3 + padicValNat p (a * b * (a - b))
  set M := K
  have hM : 1 ≤ M := by omega
  let term (k j : ℕ) : ℚ :=
    (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ))
  have hterm_divP : ∀ k j, j ∈ 𝒢          1 h → DivP p 2 (term k j) := by
    intro k j hj
    rw [𝒥             ] at hj
    have hjp : ¬ p ∣ j := 𝒴                        hj.1 (by omega)
    have hpjp : ¬ p ∣ (p - j) := 𝒴                        (by omega) (by omega)
    have hden : ¬ p ∣ (j * (p - j)) := fun hd => (hp.dvd_mul.mp hd).elim hjp hpjp
    have hinv : DivP p 0 (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
      simpa using DivP.inv_nat hden (𝒷           hj.1 (by omega))
    have hnum : DivP p 2 ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) := by
      have h1 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have h2 := DivP.nat_zero p hp (k * (k + 1))
      simpa [𝓸           , 𝔤           ] using h1.mul hp h2
    have hrew : term k j = ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) *
        (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by simp [term, div_eq_mul_inv]
    rw [hrew]; simpa using hnum.mul hp hinv
  -- Show for any n, Phi n ≡ expPoly M (sum_{k<n} sum_{j=1..h} logPoly M (term k j)) (mod p^M)
  have hPhi_approx : ∀ n : ℕ,
      DivP p M (Phi n - (expPoly M).eval
        (∑ k ∈ 𝒜            n, ∑ j ∈ 𝒢          1 h, (logPoly M).eval (term k j))) := by
    intro n
    have hprod_eq : Phi n =
        ∏ kj ∈ 𝒜            n ×ˢ 𝒢          1 h, (1 + term kj.1 kj.2) := by
      simp only [Phi, term, 𝔧                  ]
    have hsum_eq : (∑ k ∈ 𝒜            n, ∑ j ∈ 𝒢          1 h, (logPoly M).eval (term k j)) =
        ∑ kj ∈ 𝒜            n ×ˢ 𝒢          1 h, (logPoly M).eval (term kj.1 kj.2) := by
      rw [𝔩                 ]
    rw [hprod_eq, hsum_eq]
    -- Step 1: replace each (1 + term) by expPoly M (logPoly M (term))
    have hlog_divP : ∀ kj ∈ 𝒜            n ×ˢ 𝒢          1 h,
        DivP p 2 ((logPoly M).eval (term kj.1 kj.2)) := by
      intro ⟨k, j⟩ hkj
      rw [𝓘                 ] at hkj
      have ht := hterm_divP k j hkj.2
      simp only [logPoly, 𝒲                        , 𝒶                       ]
      refine DivP.sum hp _ _ fun d hd => ?_
      rw [𝒥             ] at hd
      have hrew : (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d =
          ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) / (d : ℚ) := by ring
      rw [hrew]
      have hnum : DivP p (2 * d) ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) := by
        have h1 := DivP.int_zero p hp ((-1 : ℤ) ^ (d - 1))
        have h2 := ht.pow hp d
        simpa [mul_comm] using h1.mul hp h2
      have hvp : padicValNat p d ≤ 2 * d - 2 := by
        have := padicValNat_le_pred hp hd.1; omega
      exact DivP.div_nat_of_padic (k := 2) (e := 2 * d - 2) hp (by omega)
        (by rwa [show 2 + (2 * d - 2) = 2 * d by omega]) hvp
    have hstep1 : DivP p M ((∏ kj ∈ 𝒜            n ×ˢ 𝒢          1 h, (1 + term kj.1 kj.2)) -
        ∏ kj ∈ 𝒜            n ×ˢ 𝒢          1 h,
          (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
      -- Induction on any finset S ⊆ range n ×ˢ Icc 1 h
      have hgen : ∀ (S : Finset (ℕ × ℕ)),
          (∀ kj ∈ S, DivP p 2 (term kj.1 kj.2)) →
          DivP p M ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
            ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
        classical
        intro S
        induction S using 𝓨                   with
        | empty => intro _; simp [DivP.zero p M hp]
        | @insert x S hx ih =>
            intro hS
            rw [𝓃                  hx, 𝓃                  hx]
            have htx := hS x (𝓙                      x S)
            have hdx := (expPoly_logPoly_divP hp hM htx).neg
            have h1x : DivP p 0 (1 + term x.1 x.2) :=
              (DivP.nat_zero p hp 1).add hp (htx.mono (𝓑           2))
            have hprod_0 : DivP p 0 (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
              have hprod_gen : ∀ (T : Finset (ℕ × ℕ)),
                  (∀ kj ∈ T, DivP p 2 (term kj.1 kj.2)) →
                  DivP p 0 (∏ kj ∈ T, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
                intro T
                induction T using 𝓨                   with
                | empty => intro _; simpa using DivP.nat_zero p hp 1
                | @insert y U hy ihU =>
                    intro hU
                    rw [𝓃                  hy]
                    have hy2 := hU y (𝓙                      y U)
                    have hdiff := expPoly_logPoly_divP hp hM hy2
                    have hbase : DivP p 0 (1 + term y.1 y.2) :=
                      (DivP.nat_zero p hp 1).add hp (hy2.mono (𝓑           2))
                    have hy0 : DivP p 0 ((expPoly M).eval ((logPoly M).eval (term y.1 y.2))) := by
                      simpa using (hdiff.mono (𝓑           M)).add hp hbase
                    simpa using hy0.mul hp (ihU fun z hz => hU z (𝓉                        hz))
              exact hprod_gen S fun kj hkj => hS kj (𝓉                        hkj)
            have hih := ih fun kj hkj => hS kj (𝓉                        hkj)
            have hdecomp : (1 + term x.1 x.2) * (∏ kj ∈ S, (1 + term kj.1 kj.2)) -
                (expPoly M).eval ((logPoly M).eval (term x.1 x.2)) *
                  (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) =
                (1 + term x.1 x.2) *
                  ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
                    ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) +
                ((1 + term x.1 x.2) - (expPoly M).eval ((logPoly M).eval (term x.1 x.2))) *
                  (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by ring
            rw [hdecomp]
            have hdx' : DivP p M ((1 + term x.1 x.2) -
                (expPoly M).eval ((logPoly M).eval (term x.1 x.2))) := by
              simpa [neg_sub] using hdx
            have ht1 : DivP p M ((1 + term x.1 x.2) *
                ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
                  ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2)))) := by
              simpa [zero_add] using h1x.mul hp hih
            have ht2 : DivP p M (((1 + term x.1 x.2) -
                (expPoly M).eval ((logPoly M).eval (term x.1 x.2))) *
                (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2)))) := by
              simpa [add_zero] using hdx'.mul hp hprod_0
            exact ht1.add hp ht2
      exact hgen _ fun ⟨k, j⟩ hkj => hterm_divP k j (𝓘.mp                  hkj).2
    have hstep2 := expPoly_eval_sum (M := M) hp _ _ hlog_divP
    have := hstep1.add hp hstep2
    simpa using this
  -- Define L(n) = sum_{k<n} sum_{j=1..h} logPoly M (term k j)
  let L (n : ℕ) : ℚ :=
    ∑ k ∈ 𝒜            n, ∑ j ∈ 𝒢          1 h, (logPoly M).eval (term k j)
  have hL_divP2 : ∀ n, DivP p 2 (L n) := by
    intro n
    refine DivP.sum hp _ _ fun k _ => DivP.sum hp _ _ fun j hj => ?_
    have ht := hterm_divP k j hj
    simp only [logPoly, 𝒲                        , 𝒶                       ]
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [𝒥             ] at hd
    have hrew : (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d =
        ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) / (d : ℚ) := by ring
    rw [hrew]
    have hnum : DivP p (2 * d) ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) := by
      simpa [mul_comm] using (DivP.int_zero p hp ((-1 : ℤ) ^ (d - 1))).mul hp (ht.pow hp d)
    have hvp : padicValNat p d ≤ 2 * d - 2 := by
      have := padicValNat_le_pred hp hd.1; omega
    exact DivP.div_nat_of_padic (k := 2) (e := 2 * d - 2) hp (by omega)
      (by rwa [show 2 + (2 * d - 2) = 2 * d by omega]) hvp
  -- Key step: show DivP p K (L a - L b - L (a - b))
  have hDelta : DivP p K (L a - L b - L (a - b)) := by
    have hL_expand : ∀ n : ℕ, L n =
        ∑ d ∈ 𝒢          1 M,
          ((-1 : ℚ) ^ (d - 1) *
            (∑ j ∈ 𝒢          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
            ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (n : ℚ))) := by
      intro n
      simp only [L, logPoly, 𝒲                        , 𝒶                       ]
      rw [𝓲              ]
      have h1 : ∀ j ∈ 𝒢          1 h,
          (∑ k ∈ 𝒜            n, ∑ d ∈ 𝒢          1 M, (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d) =
          ∑ d ∈ 𝒢          1 M, ∑ k ∈ 𝒜            n, (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d :=
        fun _ _ => 𝓲              
      rw [𝒬                rfl h1, 𝓲              ]
      refine 𝒬                rfl fun d _ => ?_
      rw [sdPoly_eval, 𝒳             , 𝔷             ]
      refine 𝒬                rfl fun j _ => ?_
      rw [𝒳             , 𝒳             ]
      refine 𝒬                rfl fun k _ => ?_
      simp only [term, div_pow, mul_pow]
      ring
    rw [hL_expand a, hL_expand b, hL_expand (a - b)]
    simp_rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [𝒥             ] at hd
    have hfac : ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒢          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (a : ℚ))) -
        ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒢          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (b : ℚ))) -
        ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒢          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval ((a - b : ℕ) : ℚ))) =
        (-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒢          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) *
            ((sdPoly d).eval (a : ℚ) - (sdPoly d).eval (b : ℚ) -
              (sdPoly d).eval ((a - b : ℕ) : ℚ))) := by ring
    rw [hfac]
    have hsign : DivP p 0 ((-1 : ℚ) ^ (d - 1)) := by
      simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (d - 1))
    by_cases hd1 : d = 1
    · subst hd1
      -- d = 1: sdPoly 1 (a) - sdPoly 1 (b) - sdPoly 1 (a-b) = a * b * (a - b)
      have hsd1 : ∀ n : ℕ, (sdPoly 1).eval (n : ℚ) = ((n : ℚ) ^ 3 - (n : ℚ)) / 3 := by
        intro n
        rw [sdPoly_eval]
        induction n with
        | zero => simp
        | succ n ih =>
            rw [𝓠                    , ih]; push_cast; ring
      have hdiff1 : (sdPoly 1).eval (a : ℚ) - (sdPoly 1).eval (b : ℚ) -
          (sdPoly 1).eval ((a - b : ℕ) : ℚ) = ((a * b * (a - b) : ℕ) : ℚ) := by
        rw [hsd1 a, hsd1 b, hsd1 (a - b)]
        have hba' : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := 𝔁            hba.le
        push_cast; rw [hba']; ring
      rw [hdiff1]
      simp only [𝔐           , pow_zero, one_mul, pow_one, mul_one, 𝓷           , div_one]
      have hw := wolstenholme_half hp hp5
      have hp2 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have hab : DivP p (padicValNat p (a * b * (a - b))) ((a * b * (a - b) : ℕ) : ℚ) :=
        DivP.of_nat_dvd hp pow_padicValNat_dvd
      have hprod := (hw.mul hp hp2).mul hp hab
      simpa [K, mul_assoc, add_comm, add_left_comm] using hprod
    · -- d >= 2: use sdPoly_diff_divP!
      have hd2 : 2 ≤ d := by omega
      have hsum_j : DivP p 0 (∑ j ∈ 𝒢          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) := by
        refine DivP.sum hp _ _ fun j hj => ?_
        rw [𝒥             ] at hj
        have hjp : ¬ p ∣ j := 𝒴                        hj.1 (by omega)
        have hpjp : ¬ p ∣ (p - j) := 𝒴                        (by omega) (by omega)
        have hden : ¬ p ∣ ((j * (p - j)) ^ d) := fun hdiv =>
          (hp.dvd_mul.mp (hp.dvd_of_dvd_pow hdiv)).elim hjp hpjp
        have := DivP.inv_nat hden (𝒻           (𝒷           hj.1 (by omega)))
        simpa using this
      have hsd := sdPoly_diff_divP hp hp5 hd2 hba.le hb0 hba
      simpa [K, zero_add] using (hsign.mul hp hsum_j).mul hp hsd
  -- Combine: Phi a ≡ expPoly(L a), Phi b * Phi (a-b) ≡ expPoly(L b + L (a-b)),
  -- and expPoly(L a) ≡ expPoly(L b + L (a-b)) * expPoly(Delta) ≡ expPoly(L b + L (a-b))!
  set Delta := L a - (L b + L (a - b))
  have hDelta' : DivP p K Delta := by simpa [Delta, sub_sub] using hDelta
  have hLa_eq : L a = (L b + L (a - b)) + Delta := by ring
  have hEDelta : DivP p K ((expPoly M).eval Delta - 1) := by
    simp only [expPoly, 𝒲                        , 𝒶                       ]
    rw [𝔞                     ]
    simp only [𝔲                 , 𝓷           , inv_one, pow_zero, mul_one, add_sub_cancel_right]
    refine DivP.sum hp _ _ fun m _ => ?_
    cases m with
    | zero =>
        simp only [𝕀           , Nat.factorial_one, 𝓷           , inv_one, pow_one, one_mul]
        exact hDelta'
    | succ m =>
        -- m + 2 >= 2: (Delta / p)^(m+2) * (p^(m+2) / (m+2)!) has DivP p ((m+2)*(K-1)) >= K
        set k := m + 2
        have hrew : ((k.factorial : ℚ))⁻¹ * Delta ^ k = Delta ^ k / (k.factorial : ℚ) := by ring
        rw [hrew]
        have hnum : DivP p (k * K) (Delta ^ k) := hDelta'.pow hp k
        have hvp : padicValNat p k.factorial ≤ k := padicValNat_factorial_le p k
        have hle : K + k ≤ k * K := by
          have hk2 : 2 ≤ k := by omega
          have hK3 : 3 ≤ K := by omega
          nlinarith
        exact DivP.div_nat_of_padic (k := K) (e := k) hp (𝒱                     k)
          (hnum.mono hle) hvp
  have hE_divP0 : ∀ y : ℚ, DivP p 2 y → DivP p 0 ((expPoly M).eval y) := by
    intro y hy
    simp only [expPoly, 𝒲                        , 𝒶                       ]
    refine DivP.sum hp _ _ fun m _ => ?_
    have hrew : ((m.factorial : ℚ))⁻¹ * y ^ m = y ^ m / (m.factorial : ℚ) := by ring
    rw [hrew]
    exact (DivP.div_nat_of_padic (k := m) (e := m) hp (𝒱                     m)
      (by simpa [two_mul, mul_two] using hy.pow hp m) (padicValNat_factorial_le p m)).mono
      (𝓑           m)
  have hPhi_divP0 : ∀ n, DivP p 0 (Phi n) := by
    intro n
    have h1 : DivP p 0 (Phi n - (expPoly M).eval (L n)) := (hPhi_approx n).mono (𝓑           M)
    have h2 := hE_divP0 (L n) (hL_divP2 n)
    simpa using h1.add hp h2
  have h1 : DivP p K (Phi a - (expPoly M).eval (L a)) := hPhi_approx a
  have h2 : DivP p K (Phi b - (expPoly M).eval (L b)) := hPhi_approx b
  have h3 : DivP p K (Phi (a - b) - (expPoly M).eval (L (a - b))) := hPhi_approx (a - b)
  have h4 := expPoly_eval_add_sub_mul (M := M) hp (hL_divP2 b) (hL_divP2 (a - b))
  have h5 := expPoly_eval_add_sub_mul (M := M) hp
    ((hL_divP2 b).add hp (hL_divP2 (a - b))) (hDelta'.mono (by omega : 2 ≤ K))
  rw [← hLa_eq] at h5
  have h6 : DivP p K ((expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta -
      (expPoly M).eval (L b + L (a - b))) := by
    have := (hE_divP0 _ ((hL_divP2 b).add hp (hL_divP2 (a - b)))).mul hp hEDelta
    simpa [mul_sub] using this
  have h7 : DivP p K (Phi b * Phi (a - b) -
      (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) := by
    have hd : Phi b * Phi (a - b) - (expPoly M).eval (L b) * (expPoly M).eval (L (a - b)) =
        Phi b * (Phi (a - b) - (expPoly M).eval (L (a - b))) +
        (Phi b - (expPoly M).eval (L b)) * (expPoly M).eval (L (a - b)) := by ring
    rw [hd]
    have ha1 : DivP p K (Phi b * (Phi (a - b) - (expPoly M).eval (L (a - b)))) := by
      simpa [zero_add] using (hPhi_divP0 b).mul hp h3
    have ha2 : DivP p K ((Phi b - (expPoly M).eval (L b)) * (expPoly M).eval (L (a - b))) := by
      simpa [add_zero] using h2.mul hp (hE_divP0 _ (hL_divP2 (a - b)))
    exact ha1.add hp ha2
  have h5' : DivP p K ((expPoly M).eval (L a) -
      (expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta) := by
    simpa [neg_sub] using h5.neg
  have h4' : DivP p K ((expPoly M).eval (L b + L (a - b)) -
      (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) := by
    simpa [neg_sub] using h4.neg
  have hfinal : Phi a - Phi b * Phi (a - b) =
      (Phi a - (expPoly M).eval (L a)) +
      ((expPoly M).eval (L a) - (expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta) +
      ((expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta -
        (expPoly M).eval (L b + L (a - b))) +
      ((expPoly M).eval (L b + L (a - b)) - (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) -
      (Phi b * Phi (a - b) - (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) := by ring
  rw [hfinal]
  exact (((h1.add hp h5').add hp h6).add hp h4').sub hp h7

private lemma factorial_mul_p_eq (p : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (n : ℕ) :
    (((n * p).factorial : ℚ)) =
      (n.factorial : ℚ) * (p : ℚ) ^ n * (((p - 1).factorial : ℚ) ^ n) *
      (∏ k ∈ 𝒜            n, ∏ j ∈ 𝒢          1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))) := by
  have hp_pos : 0 < p := hp.pos
  set h := (p - 1) / 2
  have h2 : 2 * h = p - 1 := by omega
  have hpair : ∀ k : ℕ,
      (∏ j ∈ 𝒢          1 (p - 1), ((k * p + j : ℕ) : ℚ)) =
      ((p - 1).factorial : ℚ) *
      ∏ j ∈ 𝒢          1 h,
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ))) := by
    intro k
    have hsplit : 𝒢          1 (p - 1) = 𝒢          1 h ∪ 𝒢          (h + 1) (p - 1) := by
      ext x; simp only [𝒥             , 𝔰               ]; omega
    have hdisj : Disjoint (𝒢          1 h) (𝒢          (h + 1) (p - 1)) := by
      rw [𝔣                   ]; intro x hx1 hx2; simp only [𝒥             ] at hx1 hx2; omega
    have hfac_split : ((p - 1).factorial : ℚ) =
        ∏ j ∈ 𝒢          1 h, ((j : ℚ) * ((p - j : ℕ) : ℚ)) := by
      have hprod_Icc : ((p - 1).factorial : ℚ) = ∏ j ∈ 𝒢          1 (p - 1), (j : ℚ) := by
        have : ∀ m : ℕ, (m.factorial : ℚ) = ∏ j ∈ 𝒢          1 m, (j : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [𝓛                 , 𝓸           , ih]
              have hIcc : 𝒢          1 (m + 1) = insert (m + 1) (𝒢          1 m) := by
                ext x; simp only [𝒥             , 𝓣                ]; omega
              rw [hIcc, 𝓃                  (by simp)]
        exact this (p - 1)
      rw [hprod_Icc, hsplit, 𝔮                 hdisj, 𝓻                      ]
      congr 1
      refine 𝔏                (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [𝒥             ] at hj ⊢; omega
      · intro a ha b hb hab; simp only [𝒪             , 𝒥             ] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [𝒪             , 𝒥             ] at hy
        exact ⟨p - y, by simp only [𝒪             , 𝒥             ]; omega, by dsimp only; omega⟩
      · intro j hj; simp only [𝒥             ] at hj; congr 1; omega
    rw [hsplit, 𝔮                 hdisj, hfac_split, ← 𝓻                      ]
    have hsecond : (∏ j ∈ 𝒢          (h + 1) (p - 1), ((k * p + j : ℕ) : ℚ)) =
        ∏ j ∈ 𝒢          1 h, ((k * p + (p - j) : ℕ) : ℚ) := by
      refine 𝔏                (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [𝒥             ] at hj ⊢; omega
      · intro a ha b hb hab; simp only [𝒪             , 𝒥             ] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [𝒪             , 𝒥             ] at hy
        exact ⟨p - y, by simp only [𝒪             , 𝒥             ]; omega, by dsimp only; omega⟩
      · intro j hj; simp only [𝒥             ] at hj; congr 2; omega
    rw [hsecond, ← 𝓻                      ]
    refine 𝓭                 rfl fun j hj => ?_
    rw [𝒥             ] at hj
    have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hpjne : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < p - j by omega).ne'
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := 𝔁            (by omega)
    push_cast
    field_simp
    rw [hsub]; ring
  induction n with
  | zero => simp
  | succ n ih =>
      -- ((n+1)*p)! = (n*p)! * (prod_{j=1}^{p-1} (n*p + j)) * ((n+1)*p)
      have hstep : (((n + 1) * p).factorial : ℚ) =
          ((n * p).factorial : ℚ) * (∏ j ∈ 𝒢          1 (p - 1), ((n * p + j : ℕ) : ℚ)) *
          (((n + 1) * p : ℕ) : ℚ) := by
        have hblock : ∀ m : ℕ, ((n * p + m).factorial : ℚ) =
            ((n * p).factorial : ℚ) * ∏ j ∈ 𝒢          1 m, ((n * p + j : ℕ) : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [← add_assoc, 𝓛                 , 𝓸           , ihm]
              have hIcc : 𝒢          1 (m + 1) = insert (m + 1) (𝒢          1 m) := by
                ext x; simp only [𝒥             , 𝓣                ]; omega
              rw [hIcc, 𝓃                  (by simp)]; push_cast; ring
        have h1 := hblock p
        have hIp : 𝒢          1 p = insert p (𝒢          1 (p - 1)) := by
          ext x; simp only [𝒥             , 𝓣                ]; omega
        rw [hIp, 𝓃                  (by simp; omega)] at h1
        have hmul : (n + 1) * p = n * p + p := by ring
        rw [hmul, h1]; ring
      rw [hstep, ih, hpair n, 𝕥                     , 𝓛                 , 𝓸           ,
        pow_succ, pow_succ]
      push_cast; ring

private theorem kazandzidis {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb0 : 0 < b) (hba : b < a) :
    DivP p (3 + padicValNat p (a * b * (a - b)) + padicValNat p (a.choose b))
      (((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  let Phi (n : ℕ) : ℚ :=
    ∏ k ∈ 𝒜            n, ∏ j ∈ 𝒢          1 h,
      (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))
  -- Exact identity: C(ap, bp) * Phi b * Phi (a-b) = C(a, b) * Phi a
  have hident : ((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b)) =
      (a.choose b : ℚ) * Phi a := by
    have h1 : ((a * p).choose (b * p) : ℚ) * (((b * p).factorial : ℚ) * (((a - b) * p).factorial : ℚ)) =
        ((a * p).factorial : ℚ) := by
      have hnat := 𝓆                                      (𝒵                    p hba.le)
      rw [← 𝔅          , mul_assoc] at hnat
      exact_mod_cast hnat
    have h2 : (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) =
        (a.factorial : ℚ) := by
      have hnat := 𝓆                                      hba.le
      rw [mul_assoc] at hnat
      exact_mod_cast hnat
    rw [factorial_mul_p_eq p hp hp_odd a, factorial_mul_p_eq p hp hp_odd b,
      factorial_mul_p_eq p hp hp_odd (a - b)] at h1
    have hpow_p : (p : ℚ) ^ a = (p : ℚ) ^ b * (p : ℚ) ^ (a - b) := by
      rw [← pow_add, 𝓥                 hba.le]
    have hpow_f : (((p - 1).factorial : ℚ) ^ a) =
        (((p - 1).factorial : ℚ) ^ b) * (((p - 1).factorial : ℚ) ^ (a - b)) := by
      rw [← pow_add, 𝓥                 hba.le]
    rw [← h2, hpow_p, hpow_f] at h1
    have hne1 : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     b
    have hne2 : ((a - b).factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     (a - b)
    have hne3 : (p : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hne4 : (p : ℚ) ^ (a - b) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hne5 : (((p - 1).factorial : ℚ) ^ b) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast 𝒱                     (p - 1))
    have hne6 : (((p - 1).factorial : ℚ) ^ (a - b)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast 𝒱                     (p - 1))
    set C := (b.factorial : ℚ) * ((a - b).factorial : ℚ) * (p : ℚ) ^ b * (p : ℚ) ^ (a - b) *
      (((p - 1).factorial : ℚ) ^ b) * (((p - 1).factorial : ℚ) ^ (a - b))
    have hCne : C ≠ 0 := by positivity
    have h1' : (((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b))) * C =
        ((a.choose b : ℚ) * Phi a) * C := by
      calc (((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b))) * C
          = ((a * p).choose (b * p) : ℚ) *
              (((b.factorial : ℚ) * (p : ℚ) ^ b * ((p - 1).factorial : ℚ) ^ b * Phi b) *
               (((a - b).factorial : ℚ) * (p : ℚ) ^ (a - b) * ((p - 1).factorial : ℚ) ^ (a - b) *
                 Phi (a - b))) := by simp only [C]; ring
        _ = (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) *
              ((p : ℚ) ^ b * (p : ℚ) ^ (a - b)) *
              (((p - 1).factorial : ℚ) ^ b * ((p - 1).factorial : ℚ) ^ (a - b)) * Phi a := h1
        _ = ((a.choose b : ℚ) * Phi a) * C := by simp only [C]; ring
    exact mul_right_cancel₀ hCne h1'
  -- Phi b * Phi (a-b) is a p-adic unit (equiv 1 mod p^2)
  have hPhi_unit : ∀ n, DivP p 1 (Phi n - 1) := by
    intro n
    have hprod_eq : Phi n = ∏ kj ∈ 𝒜            n ×ˢ 𝒢          1 h,
        (1 + (p : ℚ) ^ 2 * ((kj.1 : ℚ) * ((kj.1 : ℚ) + 1)) /
          ((kj.2 : ℚ) * ((p - kj.2 : ℕ) : ℚ))) := by
      simp only [Phi, 𝔧                  ]
    rw [hprod_eq]
    refine (DivP.prod_one_add (k := 2) hp _ _ fun ⟨k, j⟩ hkj => ?_).mono (by omega)
    rw [𝓘                 , 𝒥             ] at hkj
    have hjp : ¬ p ∣ j := 𝒴                        hkj.2.1 (by omega)
    have hpjp : ¬ p ∣ (p - j) := 𝒴                        (by omega) (by omega)
    have hden : ¬ p ∣ (j * (p - j)) := fun hd => (hp.dvd_mul.mp hd).elim hjp hpjp
    have hinv : DivP p 0 (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
      simpa using DivP.inv_nat hden (𝒷           hkj.2.1 (by omega))
    have hnum : DivP p 2 ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) := by
      have h1 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have h2 := DivP.nat_zero p hp (k * (k + 1))
      simpa [𝓸           , 𝔤           ] using h1.mul hp h2
    rw [div_eq_mul_inv]; simpa using hnum.mul hp hinv
  have hprod_unit : DivP p 0 ((Phi b * Phi (a - b))⁻¹) := by
    have h1 := hPhi_unit b
    have h2 := hPhi_unit (a - b)
    have h3 : DivP p 1 (Phi b * Phi (a - b) - 1) := by
      have hd : Phi b * Phi (a - b) - 1 =
          (Phi b - 1) + (Phi (a - b) - 1) + (Phi b - 1) * (Phi (a - b) - 1) := by ring
      rw [hd]
      exact (h1.add hp h2).add hp ((h1.mul hp h2).mono (by omega))
    exact DivP.unit_inv hp h3
  have hPhi_ne : Phi b * Phi (a - b) ≠ 0 := by
    intro h0
    rcases hprod_unit with ⟨_, _, _, _, heq⟩
    have h1 := hPhi_unit b
    have h2 := hPhi_unit (a - b)
    have h3 : DivP p 1 (Phi b * Phi (a - b) - 1) := by
      have hd : Phi b * Phi (a - b) - 1 =
          (Phi b - 1) + (Phi (a - b) - 1) + (Phi b - 1) * (Phi (a - b) - 1) := by ring
      rw [hd]; exact (h1.add hp h2).add hp ((h1.mul hp h2).mono (by omega))
    rw [h0, zero_sub] at h3
    have h4 := DivP.to_int_dvd hp (a := -1) (by simpa using h3)
    have h5 : p ∣ 1 := by
      have : (p : ℤ) ∣ 1 := by simpa using dvd_neg.mp h4
      exact 𝔾.mp             this
    exact hp.not_dvd_one h5
  have hdiff_eq : ((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ) =
      (a.choose b : ℚ) * (Phi a - Phi b * Phi (a - b)) * (Phi b * Phi (a - b))⁻¹ := by
    have : (((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ)) * (Phi b * Phi (a - b)) =
        (a.choose b : ℚ) * (Phi a - Phi b * Phi (a - b)) := by
      rw [sub_mul, hident, mul_sub]
    rw [← this, mul_inv_cancel_right₀ hPhi_ne]
  rw [hdiff_eq]
  have hcab : DivP p (padicValNat p (a.choose b)) (a.choose b : ℚ) :=
    DivP.of_nat_dvd hp pow_padicValNat_dvd
  have hphi := kazandzidis_aux_phi hp hp5 hb0 hba
  have hres := (hcab.mul hp hphi).mul hp hprod_unit
  simpa [add_comm, add_left_comm, add_assoc] using hres

/-! ### Part 4: Duality Identity for Crystal Ball Numbers T(n, k) -/

/-! ### Part 5: Generating Function Identities in PowerSeries ℤ -/

private noncomputable def Q_ps : PowerSeries ℤ := PowerSeries.mk (fun _ => 1)

private noncomputable def Y_ps : PowerSeries ℤ := PowerSeries.X * Q_ps

private lemma one_sub_X_mul_Q : (1 - (PowerSeries.X : PowerSeries ℤ)) * Q_ps = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  conv_lhs => arg 2; arg 2; rw [← pow_one (PowerSeries.X : PowerSeries ℤ)]
  rw [PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [Q_ps]
  | succ n => simp [Q_ps]

private lemma coeff_Q_pow (m k : ℕ) :
    PowerSeries.coeff k (Q_ps ^ (m + 1)) = ((m + k).choose m : ℤ) := by
  induction m generalizing k with
  | zero => simp [Q_ps]
  | succ m ih =>
      rw [pow_succ, PowerSeries.coeff_mul,
        𝒽                                            
          (fun a b => PowerSeries.coeff a (Q_ps ^ (m + 1)) * PowerSeries.coeff b Q_ps)]
      simp_rw [ih]
      simp only [Q_ps, PowerSeries.coeff_mk, mul_one]
      clear ih
      induction k with
      | zero => simp
      | succ k ihk =>
          rw [𝓠                    , ihk]
          have hch : (m + 1 + (k + 1)).choose (m + 1) =
              (m + 1 + k).choose (m + 1) + (m + (k + 1)).choose m := by
            have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
            have h2 : m + (k + 1) = m + 1 + k := by omega
            rw [h1, h2, Nat.choose_succ_succ, add_comm]
          exact_mod_cast hch.symm

private lemma coeff_one_sub_X_pow (m k : ℕ) :
    PowerSeries.coeff k ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ m) =
      (-1 : ℤ) ^ k * (m.choose k : ℤ) := by
  rw [sub_eq_add_neg, add_comm (1 : PowerSeries ℤ), add_pow, map_sum]
  have hterm : ∀ j : ℕ,
      PowerSeries.coeff k ((-PowerSeries.X : PowerSeries ℤ) ^ j * 1 ^ (m - j) * (m.choose j : PowerSeries ℤ)) =
      if k = j then (-1 : ℤ) ^ j * (m.choose j : ℤ) else 0 := by
    intro j
    have hneg : (-PowerSeries.X : PowerSeries ℤ) ^ j =
        PowerSeries.C ((-1 : ℤ) ^ j) * PowerSeries.X ^ j := by
      rw [show (-PowerSeries.X : PowerSeries ℤ) = PowerSeries.C (-1) * PowerSeries.X by simp,
        mul_pow, ← map_pow]
    have hcast : ((m.choose j : ℕ) : PowerSeries ℤ) = PowerSeries.C (m.choose j : ℤ) := by
      simp [map_natCast]
    rw [one_pow, mul_one, hneg, hcast, mul_comm (PowerSeries.C ((-1 : ℤ) ^ j) * PowerSeries.X ^ j),
      ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h <;> ring
  simp_rw [hterm]
  by_cases hkm : k ≤ m
  · rw [𝒿                    k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro h; exact absurd (𝒞.mpr                (by omega)) h
  · rw [𝓁                        (by omega), 𝓬            , mul_zero]
    refine 𝓂                  fun j hj => ?_
    rw [𝒞               ] at hj; simp [show k ≠ j by omega]

private noncomputable def L_ps (n : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ 𝒜            (n + 1),
    PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) * Y_ps ^ j


private lemma L_ps_eq_half1 (n : ℕ) :
    L_ps n = Q_ps ^ n *
      (∑ k ∈ 𝒜            (n + 1), PowerSeries.C ((n.choose k ^ 2 : ℕ) : ℤ) * PowerSeries.X ^ k) := by
  suffices h : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ n * L_ps n =
      ∑ k ∈ 𝒜            (n + 1), PowerSeries.C ((n.choose k ^ 2 : ℕ) : ℤ) * PowerSeries.X ^ k by
    calc L_ps n = (Q_ps * (1 - PowerSeries.X)) ^ n * L_ps n := by
            rw [mul_comm Q_ps, one_sub_X_mul_Q, one_pow, one_mul]
      _ = Q_ps ^ n * ((1 - PowerSeries.X) ^ n * L_ps n) := by rw [mul_pow, mul_assoc]
      _ = _ := by rw [h]
  rw [L_ps, 𝒳             ]
  have hterm : ∀ j ∈ 𝒜            (n + 1),
      (1 - (PowerSeries.X : PowerSeries ℤ)) ^ n *
        (PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) * Y_ps ^ j) =
      PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
        (PowerSeries.X ^ j * (1 - PowerSeries.X) ^ (n - j)) := by
    intro j hj
    rw [𝒞               ] at hj
    have hpow : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ n =
        (1 - PowerSeries.X) ^ (n - j) * (1 - PowerSeries.X) ^ j := by
      rw [← pow_add, 𝒩                  (by omega)]
    have hY : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ j * Y_ps ^ j = PowerSeries.X ^ j := by
      rw [Y_ps, mul_pow, ← mul_assoc, mul_comm ((1 - PowerSeries.X) ^ j), mul_assoc,
        ← mul_pow, one_sub_X_mul_Q, one_pow, mul_one]
    calc (1 - PowerSeries.X) ^ n * (PowerSeries.C _ * Y_ps ^ j)
        = PowerSeries.C _ * ((1 - PowerSeries.X) ^ (n - j) * ((1 - PowerSeries.X) ^ j * Y_ps ^ j)) := by
            rw [hpow]; ring
      _ = PowerSeries.C _ * (PowerSeries.X ^ j * (1 - PowerSeries.X) ^ (n - j)) := by
            rw [hY]; ring
  rw [𝒬                rfl hterm]
  ext k
  rw [map_sum, map_sum]
  have hRHS : (∑ m ∈ 𝒜            (n + 1),
      PowerSeries.coeff k (PowerSeries.C ((n.choose m ^ 2 : ℕ) : ℤ) * PowerSeries.X ^ m)) =
      if k ≤ n then ((n.choose k ^ 2 : ℕ) : ℤ) else 0 := by
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with hkn
    · rw [𝒿                    k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro h; exact absurd (𝒞.mpr                (by omega)) h
    · exact 𝓂                  fun m hm => by
        rw [𝒞               ] at hm; simp [show k ≠ m by omega]
  rw [hRHS]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_one_sub_X_pow]
  split_ifs with hkn
  · -- k <= n: prove sum_{j=0}^k (-1)^(k-j) C(n,j) C(n+j,j) C(n-j, k-j) = C(n,k)^2
    have hcoeff_X_add_one : ∀ (m r : ℕ),
        ((𝒯            + 1 : Polynomial ℤ) ^ m).coeff r = (m.choose r : ℤ) := by
      intro m r
      rw [add_pow, 𝒾                         ]
      by_cases hrm : r ≤ m
      · rw [𝒿                    r]
        · simp only [one_pow, mul_one]
          have hcast : ((m.choose r : ℕ) : Polynomial ℤ) = 𝒸            (m.choose r : ℤ) := by
            simp [map_natCast]
          rw [hcast, mul_comm, 𝓅                     , 𝕗                          , mul_one]
        · intro j _ hjr
          have hcast : ((m.choose j : ℕ) : Polynomial ℤ) = 𝒸            (m.choose j : ℤ) := by
            simp [map_natCast]
          rw [one_pow, mul_one, hcast, mul_comm, 𝓅                     , 𝓪                     ,
            if_neg (Ne.symm hjr), mul_zero]
        · intro h; exact absurd (𝒞.mpr                (by omega)) h
      · rw [𝓁                        (by omega), 𝓬            ]
        refine 𝓂                  fun j hj => ?_
        rw [𝒞               ] at hj
        have hcast : ((m.choose j : ℕ) : Polynomial ℤ) = 𝒸            (m.choose j : ℤ) := by
          simp [map_natCast]
        rw [one_pow, mul_one, hcast, mul_comm, 𝓅                     , 𝓪                     ,
          if_neg (by omega), mul_zero]
    have h1 : (∑ j ∈ 𝒜            (n + 1),
        ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
          if j ≤ k then (-1 : ℤ) ^ (k - j) * ((n - j).choose (k - j) : ℤ) else 0) =
        ∑ j ∈ 𝒜            (k + 1),
          ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
            ((-1 : ℤ) ^ (k - j) * ((n - j).choose (k - j) : ℤ)) := by
      trans (∑ j ∈ 𝒜            (k + 1),
        ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
          if j ≤ k then (-1 : ℤ) ^ (k - j) * ((n - j).choose (k - j) : ℤ) else 0)
      · symm
        refine 𝕠                 (𝕤                 (by omega)) fun j _ hnot => ?_
        rw [𝒞               ] at hnot
        rw [if_neg (by omega), mul_zero]
      · refine 𝒬                rfl fun j hj => ?_
        rw [𝒞               ] at hj; rw [if_pos (by omega)]
    have h2 : (∑ j ∈ 𝒜            (k + 1),
        ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
          ((-1 : ℤ) ^ (k - j) * ((n - j).choose (k - j) : ℤ))) =
        (n.choose k : ℤ) * ∑ j ∈ 𝒜            (k + 1),
          (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((n + j).choose n : ℤ) := by
      rw [𝒳             ]
      refine 𝒬                rfl fun j hj => ?_
      rw [𝒞               ] at hj
      have hch : n.choose j * (n - j).choose (k - j) = n.choose k * k.choose j :=
        (𝔹              (n := n) (by omega : j ≤ k)).symm
      have hsym : (n + j).choose j = (n + j).choose n := by
        rw [𝓩                  , add_comm]
      have hch_z : (n.choose j : ℤ) * ((n - j).choose (k - j) : ℤ) =
          (n.choose k : ℤ) * (k.choose j : ℤ) := by exact_mod_cast hch
      rw [hsym]; push_cast
      calc (n.choose j : ℤ) * ((n + j).choose n : ℤ) * ((-1 : ℤ) ^ (k - j) * ((n - j).choose (k - j) : ℤ))
          = ((n.choose j : ℤ) * ((n - j).choose (k - j) : ℤ)) *
              ((-1 : ℤ) ^ (k - j) * ((n + j).choose n : ℤ)) := by ring
        _ = ((n.choose k : ℤ) * (k.choose j : ℤ)) *
              ((-1 : ℤ) ^ (k - j) * ((n + j).choose n : ℤ)) := by rw [hch_z]
        _ = (n.choose k : ℤ) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((n + j).choose n : ℤ)) := by
              ring
    have h3 : (∑ j ∈ 𝒜            (k + 1),
        (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((n + j).choose n : ℤ)) = (n.choose k : ℤ) := by
      have hpoly : ((𝒯            + 1 : Polynomial ℤ) ^ n) * 𝒯            ^ k =
          ∑ j ∈ 𝒜            (k + 1),
            𝒸            ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) *
              (𝒯            + 1 : Polynomial ℤ) ^ (n + j) := by
        have hX : (𝒯            : Polynomial ℤ) = (𝒯            + 1) + 𝒸            (-1) := by
          simp only [map_neg, map_one]; ring
        conv_lhs => arg 2; rw [hX, add_pow]
        rw [𝒳             ]
        refine 𝒬                rfl fun j _ => ?_
        have hcast : ((k.choose j : ℕ) : Polynomial ℤ) = 𝒸            (k.choose j : ℤ) := by
          simp [map_natCast]
        rw [hcast, ← map_pow, map_mul, pow_add]; ring
      have hcoeff := congrArg (fun P => 𝔇                P n) hpoly
      rw [mul_comm, 𝓱                          , if_pos hkn, hcoeff_X_add_one,
        𝓀               hkn, 𝒾                         ] at hcoeff
      rw [hcoeff]
      refine 𝒬                rfl fun j _ => ?_
      rw [𝓅                     , hcoeff_X_add_one]
    rw [h1, h2, h3]; push_cast; ring
  · refine 𝓂                  fun j hj => ?_
    rw [𝒞               ] at hj
    split_ifs with hjk
    · rw [𝓁                        (show n - j < k - j by omega)]; simp
    · simp

private lemma L_ps_eq_half2 (n : ℕ) :
    L_ps n = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ (n + 1) *
      PowerSeries.mk (fun k => (((n + k).choose k ^ 2 : ℕ) : ℤ)) := by
  suffices h : Q_ps ^ (n + 1) * L_ps n =
      PowerSeries.mk (fun k => (((n + k).choose k ^ 2 : ℕ) : ℤ)) by
    calc L_ps n = ((1 - PowerSeries.X) * Q_ps) ^ (n + 1) * L_ps n := by
            rw [one_sub_X_mul_Q, one_pow, one_mul]
      _ = (1 - PowerSeries.X) ^ (n + 1) * (Q_ps ^ (n + 1) * L_ps n) := by rw [mul_pow, mul_assoc]
      _ = _ := by rw [h]
  rw [L_ps, 𝒳             ]
  have hterm : ∀ j ∈ 𝒜            (n + 1),
      Q_ps ^ (n + 1) *
        (PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) * Y_ps ^ j) =
      PowerSeries.C ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
        (PowerSeries.X ^ j * Q_ps ^ (n + j + 1)) := by
    intro j _
    rw [Y_ps, mul_pow]
    have hpow : Q_ps ^ (n + 1) * Q_ps ^ j = Q_ps ^ (n + j + 1) := by
      rw [← pow_add]; congr 1; omega
    calc Q_ps ^ (n + 1) * (PowerSeries.C _ * (PowerSeries.X ^ j * Q_ps ^ j))
        = PowerSeries.C _ * (PowerSeries.X ^ j * (Q_ps ^ (n + 1) * Q_ps ^ j)) := by ring
      _ = PowerSeries.C _ * (PowerSeries.X ^ j * Q_ps ^ (n + j + 1)) := by rw [hpow]
  rw [𝒬                rfl hterm]
  ext k
  rw [map_sum, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_Q_pow]
  have hdrop : ∀ j ∈ 𝒜            (n + 1),
      ((n.choose j * (n + j).choose j : ℕ) : ℤ) *
        (if j ≤ k then ((n + j + (k - j)).choose (n + j) : ℤ) else 0) =
      ((n + k).choose k : ℤ) * ((n.choose j * k.choose j : ℕ) : ℤ) := by
    intro j _
    split_ifs with hjk
    · have hadd : n + j + (k - j) = n + k := by omega
      rw [hadd]
      have hch : (n + k).choose (n + j) * (n + j).choose n = (n + k).choose n * k.choose j := by
        have := 𝔹              (n := n + k) (by omega : n ≤ n + j)
        rw [show n + k - n = k by omega, show n + j - n = j by omega] at this
        exact this
      have hsym1 : (n + j).choose j = (n + j).choose n := by rw [𝓩                  , add_comm]
      have hsym2 : (n + k).choose k = (n + k).choose n := by rw [𝓩                  , add_comm]
      have hnat : n.choose j * (n + j).choose j * (n + k).choose (n + j) =
          (n + k).choose k * (n.choose j * k.choose j) := by
        rw [hsym1, hsym2]
        calc n.choose j * (n + j).choose n * (n + k).choose (n + j)
            = n.choose j * ((n + k).choose (n + j) * (n + j).choose n) := by ring
          _ = n.choose j * ((n + k).choose n * k.choose j) := by rw [hch]
          _ = (n + k).choose n * (n.choose j * k.choose j) := by ring
      exact_mod_cast hnat
    · rw [𝓁                        (by omega : k < j)]; simp
  rw [𝒬                rfl hdrop, ← 𝒳             ]
  -- Vandermonde: sum_{j=0}^n C(n, j) * C(k, j) = C(n + k, k)
  have hvand : (∑ j ∈ 𝒜            (n + 1), n.choose j * k.choose j) = (n + k).choose k := by
    have hv := Nat.add_choose_eq k n n
    rw [𝒽                                             (fun a b => k.choose a * n.choose b)] at hv
    have hsym : (k + n).choose n = (n + k).choose k := by
      rw [add_comm k n, 𝓩                  , add_comm]
    rw [hsym] at hv
    rw [hv]
    refine 𝒬                rfl fun j hj => ?_
    rw [𝒞               ] at hj
    rw [𝓀               (by omega : j ≤ n), mul_comm]
  have hvand_z : (∑ j ∈ 𝒜            (n + 1), ((n.choose j * k.choose j : ℕ) : ℤ)) =
      ((n + k).choose k : ℤ) := by exact_mod_cast hvand
  rw [hvand_z]; push_cast; ring


private lemma T_eq_T_dual (n k : ℕ) :
    T n k = ∑ j ∈ 𝒜            (k + 1),
      (-1 : ℤ) ^ (k - j) * (n.choose (k - j) : ℤ) * ((n + j).choose j : ℤ) ^ 2 := by
  let F : PowerSeries ℤ :=
    ∑ m ∈ 𝒜            (n + 1), PowerSeries.C ((n.choose m ^ 2 : ℕ) : ℤ) * PowerSeries.X ^ m
  let H : PowerSeries ℤ := PowerSeries.mk (fun j => (((n + j).choose j ^ 2 : ℕ) : ℤ))
  have hF_coeff : ∀ i : ℕ, PowerSeries.coeff i F = ((n.choose i : ℕ) : ℤ) ^ 2 := by
    intro i
    dsimp only [F]
    rw [map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hin : i ≤ n
    · rw [𝒿                    i]
      · simp
      · intro m _ hmi; simp [Ne.symm hmi]
      · intro h; exact absurd (𝒞.mpr                (by omega)) h
    · rw [𝓁                        (by omega)]
      simp only [𝓬            , ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      refine 𝓂                  fun m hm => ?_
      rw [𝒞               ] at hm; simp [show i ≠ m by omega]
  have hps : Q_ps ^ (n + 1) * F = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ n * H := by
    have h1 : L_ps n * Q_ps = Q_ps ^ (n + 1) * F := by
      rw [L_ps_eq_half1 n, pow_succ]; ring
    have h2 : L_ps n * Q_ps = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ n * H := by
      rw [L_ps_eq_half2 n, pow_succ]
      calc (1 - PowerSeries.X) ^ n * (1 - PowerSeries.X) * H * Q_ps
          = (1 - PowerSeries.X) ^ n * ((1 - PowerSeries.X) * Q_ps) * H := by ring
        _ = (1 - PowerSeries.X) ^ n * H := by rw [one_sub_X_mul_Q, mul_one]
    rw [← h1, h2]
  have hcoeff := congrArg (PowerSeries.coeff k) hps
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    𝒽                                            
      (fun a b => PowerSeries.coeff a (Q_ps ^ (n + 1)) * PowerSeries.coeff b F),
    𝒽                                            
      (fun a b => PowerSeries.coeff a ((1 - PowerSeries.X) ^ n) * PowerSeries.coeff b H)] at hcoeff
  have hL : (∑ i ∈ 𝒜            (k + 1),
      PowerSeries.coeff i (Q_ps ^ (n + 1)) * PowerSeries.coeff (k - i) F) = T n k := by
    rw [← 𝔔                        (fun i =>
      PowerSeries.coeff i (Q_ps ^ (n + 1)) * PowerSeries.coeff (k - i) F) (k + 1)]
    unfold T
    refine 𝒬                rfl fun i hi => ?_
    rw [𝒞               ] at hi
    have h1 : k + 1 - 1 - i = k - i := by omega
    have h2 : k - (k - i) = i := by omega
    rw [h1, h2, coeff_Q_pow, hF_coeff, show n + (k - i) = n + k - i by omega]
    have hsym : (n + k - i).choose n = (n + k - i).choose (k - i) := by
      rw [← 𝓀               (by omega : n ≤ n + k - i), show n + k - i - n = k - i by omega]
    rw [hsym]; ring
  have hR : (∑ j ∈ 𝒜            (k + 1),
      PowerSeries.coeff j ((1 - PowerSeries.X) ^ n) * PowerSeries.coeff (k - j) H) =
      ∑ j ∈ 𝒜            (k + 1),
        (-1 : ℤ) ^ (k - j) * (n.choose (k - j) : ℤ) * ((n + j).choose j : ℤ) ^ 2 := by
    rw [← 𝔔                        (fun j =>
      PowerSeries.coeff j ((1 - PowerSeries.X) ^ n) * PowerSeries.coeff (k - j) H) (k + 1)]
    refine 𝒬                rfl fun j hj => ?_
    rw [𝒞               ] at hj
    have h1 : k + 1 - 1 - j = k - j := by omega
    have h2 : k - (k - j) = j := by omega
    rw [h1, h2, coeff_one_sub_X_pow]
    simp only [H, PowerSeries.coeff_mk, Nat.cast_pow]
  rw [← hL, hcoeff, hR]

/-! ### Part 5: Shifted Unit Inverse-Square Sums & Multi-Scale Telescoping -/

private lemma sum_inv_sq_units_divP {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    DivP p e (∑ u ∈ (𝒜            (p ^ e)).filter (fun u => ¬ p ∣ u),
      (((u : ℚ) ^ 2)⁻¹)) := by
  set M := p ^ e
  set U := (𝒜            M).filter (fun u => ¬ p ∣ u)
  have hM_pos : 0 < M := 𝒻           hp.pos
  have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : e ≠ 0)
  have hcop2 : 𝔬           2 M := by
    have h1 : 𝔬           2 p := (hp.coprime_iff_not_dvd.mpr (by
      intro hd; have := 𝓫             (by decide) hd; omega)).symm
    exact h1.pow_right e
  have hmaps : Set.MapsTo (fun u => (2 * u) % M) (U : Set ℕ) (U : Set ℕ) := by
    intro u hu
    simp only [𝒪             , U, 𝒦                , 𝒞               ] at hu ⊢
    refine ⟨𝔊          _ hM_pos, ?_⟩
    intro hd
    have hdiv : p ∣ 2 * u := by
      have h1 : 2 * u = M * (2 * u / M) + (2 * u) % M := (𝓢               (2 * u) M).symm
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hp_dvd_M _) hd
    rcases hp.dvd_mul.mp hdiv with h2 | hu'
    · have := 𝓫             (by decide) h2; omega
    · exact hu.2 hu'
  have hinj : Set.InjOn (fun u => (2 * u) % M) (U : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [𝒪             , U, 𝒦                , 𝒞               ] at hu₁ hu₂
    have hmod : Nat.ModEq M (2 * u₁) (2 * u₂) := heq
    have hcancel : Nat.ModEq M u₁ u₂ := Nat.ModEq.cancel_left_of_coprime hcop2.symm hmod
    rw [Nat.ModEq, 𝓽                hu₁.1, 𝓽                hu₂.1] at hcancel
    exact hcancel
  have hsurj : Set.SurjOn (fun u => (2 * u) % M) (U : Set ℕ) (U : Set ℕ) := by
    have himg : U.image (fun u => (2 * u) % M) = U :=
      𝕩                             
        (fun b hb => by
          rcases 𝔱.mp                hb with ⟨a, ha, rfl⟩
          exact 𝒪.mp              (hmaps (𝒪.mpr              ha)))
        (by rw [𝕪                          hinj])
    intro b hb
    have hb' : b ∈ U.image (fun u => (2 * u) % M) := himg.symm ▸ 𝒪.mp              hb
    rcases 𝔱.mp                hb' with ⟨a, ha, rfl⟩
    exact ⟨a, 𝒪.mpr              ha, rfl⟩
  have hsum_eq : (∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) =
      ∑ u ∈ U, (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) := by
    symm
    refine 𝓌               (fun u => (2 * u) % M) ?_ hinj hsurj fun _ _ => rfl
    intro u hu; exact hmaps hu
  set S : ℚ := ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)
  have hdiff : DivP p e ((1 / 4 : ℚ) * S - S) := by
    have h14 : (1 / 4 : ℚ) * S = ∑ u ∈ U, ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) := by
      simp only [S, 𝒳             ]
      refine 𝒬                rfl fun u _ => ?_
      push_cast; ring
    rw [show (1 / 4 : ℚ) * S - S =
        (∑ u ∈ U, ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹)) - ∑ u ∈ U, (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) by
      rw [h14, ← hsum_eq]]
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun u hu => ?_
    have hv_mem : (2 * u) % M ∈ U := by
      have := hmaps (𝒪.mpr              hu); exact 𝒪.mp              this
    simp only [U, 𝒦                , 𝒞               ] at hu hv_mem
    have hu_pos : 0 < u := by
      rcases 𝒰                  u with rfl | hpos
      · exact absurd (dvd_zero p) hu.2
      · exact hpos
    have hv_pos : 0 < (2 * u) % M := by
      rcases 𝒰                  ((2 * u) % M) with h0 | hpos
      · exact absurd (h0 ▸ dvd_zero p) hv_mem.2
      · exact hpos
    have h2u_ne : ((2 * u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < 2 * u by omega).ne'
    have hv_ne : (((2 * u) % M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hrew : ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) - (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) =
        (((((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) *
          ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) * (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [Int.cast_sub, 𝕁           , 𝕁           , 𝔸               , 𝔸               ]
      field_simp
    rw [hrew]
    have hdivM : ((p : ℤ) ^ e) ∣ ((((2 * u) % M : ℕ) : ℤ) - ((2 * u : ℕ) : ℤ)) := by
      have hq : 2 * u = M * (2 * u / M) + (2 * u) % M := (𝓢               (2 * u) M).symm
      refine ⟨-(((2 * u) / M : ℕ) : ℤ), ?_⟩
      have hqz : ((2 * u : ℕ) : ℤ) =
          (p : ℤ) ^ e * ((2 * u / M : ℕ) : ℤ) + (((2 * u) % M : ℕ) : ℤ) := by
        exact_mod_cast hq
      linarith
    have hdivSq : ((p : ℤ) ^ e) ∣ ((((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2) := by
      have hfac : (((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2 =
          ((((2 * u) % M : ℕ) : ℤ) - ((2 * u : ℕ) : ℤ)) *
          ((((2 * u) % M : ℕ) : ℤ) + ((2 * u : ℕ) : ℤ)) := by ring
      rw [hfac]; exact dvd_mul_of_dvd_left hdivM _
    have hnum : DivP p e (((((2 * u) % M : ℕ) : ℤ) ^ 2 - ((2 * u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) :=
      DivP.of_int_dvd hp hdivSq
    have hnd1 : ¬ p ∣ (2 * u) ^ 2 := by
      intro h
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h2 | hu'
      · have := 𝓫             (by decide) h2; omega
      · exact hu.2 hu'
    have hnd2 : ¬ p ∣ ((2 * u) % M) ^ 2 := fun h => hv_mem.2 (hp.dvd_of_dvd_pow h)
    have hinv1 : DivP p 0 ((((2 * u : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat hnd1 (𝒻           (by omega))
    have hinv2 : DivP p 0 (((((2 * u) % M : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat hnd2 (𝒻           hv_pos)
    simpa [add_zero] using (hnum.mul hp hinv1).mul hp hinv2
  have hS_eq : S = (-4 : ℚ) * ((3 : ℚ)⁻¹) * ((1 / 4 : ℚ) * S - S) := by ring
  rw [hS_eq]
  have hp3 : ¬ p ∣ 3 := by intro hd; have := 𝓫             (by decide) hd; omega
  have hc : DivP p 0 ((-4 : ℚ) * ((3 : ℚ)⁻¹)) := by
    have h1 : DivP p 0 (-4 : ℚ) := by simpa using DivP.int_zero p hp (-4 : ℤ)
    have h2 : DivP p 0 ((3 : ℚ)⁻¹) := by simpa using DivP.inv_nat hp3 (by decide)
    simpa using h1.mul hp h2
  simpa [zero_add] using hc.mul hp hdiff


private lemma sum_inv_sq_shifted_divP {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 1 ≤ t) (a : ℕ) :
    DivP p t (∑ u ∈ (𝒜            (p ^ t)).filter (fun u => ¬ p ∣ u),
      ((((a * p ^ t + u : ℕ) : ℚ) ^ 2)⁻¹)) := by
  set L := p ^ t
  set U := (𝒜            L).filter (fun u => ¬ p ∣ u)
  have hbase := sum_inv_sq_units_divP hp hp5 ht
  have hp_dvd_L : p ∣ L := dvd_pow_self p (by omega : t ≠ 0)
  have hdiff : DivP p t
      ((∑ u ∈ U, ((((a * L + u : ℕ) : ℚ) ^ 2)⁻¹)) - ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun u hu => ?_
    simp only [U, 𝒦                , 𝒞               ] at hu
    have hu_pos : 0 < u := by
      rcases 𝒰                  u with rfl | hpos
      · exact absurd (dvd_zero p) hu.2
      · exact hpos
    have hau_pos : 0 < a * L + u := by omega
    have hau_nd : ¬ p ∣ (a * L + u) := fun hd =>
      hu.2 ((𝔵                 (dvd_mul_of_dvd_right hp_dvd_L a)).mp hd)
    have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hau_ne : ((a * L + u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hau_pos.ne'
    have hrew : ((((a * L + u : ℕ) : ℚ) ^ 2)⁻¹) - (((u : ℚ) ^ 2)⁻¹) =
        ((((u : ℤ) ^ 2 - ((a * L + u : ℕ) : ℤ) ^ 2 : ℤ)) : ℚ) *
          ((((a * L + u : ℕ) : ℚ) ^ 2)⁻¹) * (((u : ℚ) ^ 2)⁻¹) := by
      push_cast; field_simp
    rw [hrew]
    have hdvd : ((p : ℤ) ^ t) ∣ ((u : ℤ) ^ 2 - ((a * L + u : ℕ) : ℤ) ^ 2) := by
      refine ⟨-(a : ℤ) * ((a : ℤ) * (p : ℤ) ^ t + 2 * (u : ℤ)), ?_⟩
      dsimp only [L]; push_cast; ring
    have hnum := DivP.of_int_dvd hp hdvd
    have hinv1 : DivP p 0 ((((a * L + u : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat (fun h => hau_nd (hp.dvd_of_dvd_pow h)) (𝒻           hau_pos)
    have hinv2 : DivP p 0 (((u : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat (fun h => hu.2 (hp.dvd_of_dvd_pow h)) (𝒻           hu_pos)
    simpa [add_zero] using (hnum.mul hp hinv1).mul hp hinv2
  have heq : (∑ u ∈ U, ((((a * L + u : ℕ) : ℚ) ^ 2)⁻¹)) =
      ((∑ u ∈ U, ((((a * L + u : ℕ) : ℚ) ^ 2)⁻¹)) - ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹)) +
        ∑ u ∈ U, (((u : ℚ) ^ 2)⁻¹) := by ring
  rw [heq]; exact hdiff.add hp hbase

private lemma sum_units_scale_split {p q B t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (htq : t ≤ q)
    (F : ℕ → ℚ) :
    (∑ j ∈ (𝒜            (B * p ^ q)).filter (fun j => ¬ p ∣ j), F j) =
      ∑ a ∈ 𝒜            (B * p ^ (q - t)),
        ∑ u ∈ (𝒜            (p ^ t)).filter (fun u => ¬ p ∣ u), F (a * p ^ t + u) := by
  rw [𝔭                ]
  have hpt_pos : 0 < p ^ t := 𝒻           hp.pos
  have hp_dvd_pt : p ∣ p ^ t := dvd_pow_self p (by omega : t ≠ 0)
  have hmul_pow : B * p ^ (q - t) * p ^ t = B * p ^ q := by
    rw [mul_assoc, ← pow_add, 𝒩                  htq]
  refine (𝓌               (fun x : Sigma (fun _ : ℕ => ℕ) => x.1 * p ^ t + x.2) ?_ ?_ ?_ ?_).symm
  · intro ⟨a, u⟩ hx
    simp only [𝓦               , 𝒞               , 𝒦                ] at hx ⊢
    refine ⟨?_, fun hd => hx.2.2 ((𝔵                 (dvd_mul_of_dvd_right hp_dvd_pt a)).mp hd)⟩
    have h1 : a * p ^ t + u < (a + 1) * p ^ t := by nlinarith
    have h2 : (a + 1) * p ^ t ≤ B * p ^ (q - t) * p ^ t := 𝒵                    _ hx.1
    omega
  · intro ⟨a₁, u₁⟩ hx₁ ⟨a₂, u₂⟩ hx₂ heq
    simp only [𝒪             , 𝓦               , 𝒞               , 𝒦                ] at hx₁ hx₂
    dsimp only at heq
    have hdiv1 : (a₁ * p ^ t + u₁) / p ^ t = a₁ := by
      rw [mul_comm, 𝓓               hpt_pos, 𝓗                hx₁.2.1, add_zero]
    have hdiv2 : (a₂ * p ^ t + u₂) / p ^ t = a₂ := by
      rw [mul_comm, 𝓓               hpt_pos, 𝓗                hx₂.2.1, add_zero]
    have ha : a₁ = a₂ := by rw [← hdiv1, ← hdiv2, heq]
    have hu : u₁ = u₂ := by subst ha; omega
    exact Sigma.ext ha (heq_of_eq hu)
  · intro j hj
    simp only [𝒪             , 𝒦                , 𝒞               ] at hj
    refine ⟨⟨j / p ^ t, j % p ^ t⟩, ?_, ?_⟩
    · simp only [𝒪             , 𝓦               , 𝒞               , 𝒦                ]
      refine ⟨(𝓰                     hpt_pos).mpr (by rw [hmul_pow]; exact hj.1),
        𝔊          j hpt_pos, fun hd => hj.2 ?_⟩
      have h1 : j = p ^ t * (j / p ^ t) + j % p ^ t := (𝓢               j (p ^ t)).symm
      rw [h1]; exact dvd_add (dvd_mul_of_dvd_left hp_dvd_pt _) hd
    · dsimp only; rw [mul_comm]; exact 𝓢               j (p ^ t)
  · intro _ _; rfl

private lemma sum_Ico_tele (h : ℕ → ℚ) :
    ∀ m : ℕ, 1 ≤ m → (∑ t ∈ 𝓊          1 m, (h t - h (t + 1))) = h 1 - h m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm1 : 1 ≤ m
      · rw [𝕢                       hm1, ih hm1]; ring
      · have hm0 : m = 0 := by omega
        subst hm0; simp

private lemma multiscale_inv_sq_divP {p q B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : 1 ≤ q)
    (g : ℕ → ℚ) (f : ℕ → ℕ → ℚ)
    (h0 : ∀ j < B * p ^ q, ¬ p ∣ j → DivP p q (g j - f 1 (j / p)))
    (hstep : ∀ t, 1 ≤ t → t < q → ∀ a < B * p ^ (q - t), DivP p (q - t) (f t a - f (t + 1) (a / p)))
    (htop : ∀ a < B, DivP p 0 (f q a)) :
    DivP p q (∑ j ∈ (𝒜            (B * p ^ q)).filter (fun j => ¬ p ∣ j),
      g j * (((j : ℚ) ^ 2)⁻¹)) := by
  set S := (𝒜            (B * p ^ q)).filter (fun j => ¬ p ∣ j)
  have hdecomp : ∀ j : ℕ, g j =
      (g j - f 1 (j / p)) +
        (∑ t ∈ 𝓊          1 q, (f t (j / p ^ t) - f (t + 1) (j / p ^ (t + 1)))) +
        f q (j / p ^ q) := by
    intro j
    have htele := sum_Ico_tele (fun t => f t (j / p ^ t)) q hq
    rw [htele, pow_one]; ring
  have hsum_eq : (∑ j ∈ S, g j * (((j : ℚ) ^ 2)⁻¹)) =
      (∑ j ∈ S, (g j - f 1 (j / p)) * (((j : ℚ) ^ 2)⁻¹)) +
        (∑ t ∈ 𝓊          1 q,
          ∑ j ∈ S, (f t (j / p ^ t) - f (t + 1) (j / p ^ (t + 1))) * (((j : ℚ) ^ 2)⁻¹)) +
        (∑ j ∈ S, f q (j / p ^ q) * (((j : ℚ) ^ 2)⁻¹)) := by
    have h1 : (∑ j ∈ S, g j * (((j : ℚ) ^ 2)⁻¹)) =
        ∑ j ∈ S, ((g j - f 1 (j / p)) * (((j : ℚ) ^ 2)⁻¹) +
          (∑ t ∈ 𝓊          1 q, (f t (j / p ^ t) - f (t + 1) (j / p ^ (t + 1))) * (((j : ℚ) ^ 2)⁻¹)) +
          f q (j / p ^ q) * (((j : ℚ) ^ 2)⁻¹)) := by
      refine 𝒬                rfl fun j _ => ?_
      conv_lhs => rw [hdecomp j, add_mul, add_mul, 𝔷             ]
    rw [h1, 𝓼                     , 𝓼                     , 𝓲              ]
  rw [hsum_eq]
  have hpart1 : DivP p q (∑ j ∈ S, (g j - f 1 (j / p)) * (((j : ℚ) ^ 2)⁻¹)) := by
    refine DivP.sum hp _ _ fun j hj => ?_
    simp only [S, 𝒦                , 𝒞               ] at hj
    have hj_pos : 0 < j := by
      rcases 𝒰                  j with rfl | hpos
      · exact absurd (dvd_zero p) hj.2
      · exact hpos
    have hinv : DivP p 0 (((j : ℚ) ^ 2)⁻¹) := by
      simpa using DivP.inv_nat (fun h => hj.2 (hp.dvd_of_dvd_pow h)) (𝒻           hj_pos)
    simpa [add_zero] using (h0 j hj.1 hj.2).mul hp hinv
  have hpart2 : DivP p q (∑ t ∈ 𝓊          1 q,
      ∑ j ∈ S, (f t (j / p ^ t) - f (t + 1) (j / p ^ (t + 1))) * (((j : ℚ) ^ 2)⁻¹)) := by
    refine DivP.sum hp _ _ fun t ht => ?_
    rw [𝓵             ] at ht
    rw [sum_units_scale_split hp ht.1 ht.2.le]
    refine DivP.sum hp _ _ fun a ha => ?_
    rw [𝒞               ] at ha
    have hpt_pos : 0 < p ^ t := 𝒻           hp.pos
    have hconst : (∑ u ∈ (𝒜            (p ^ t)).filter (fun u => ¬ p ∣ u),
        (f t ((a * p ^ t + u) / p ^ t) - f (t + 1) ((a * p ^ t + u) / p ^ (t + 1))) *
          ((((a * p ^ t + u : ℕ) : ℚ) ^ 2)⁻¹)) =
        (f t a - f (t + 1) (a / p)) *
          ∑ u ∈ (𝒜            (p ^ t)).filter (fun u => ¬ p ∣ u),
            ((((a * p ^ t + u : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [𝒳             ]
      refine 𝒬                rfl fun u hu => ?_
      simp only [𝒦                , 𝒞               ] at hu
      have hd1 : (a * p ^ t + u) / p ^ t = a := by
        rw [mul_comm, 𝓓               hpt_pos, 𝓗                hu.1, add_zero]
      have hd2 : (a * p ^ t + u) / p ^ (t + 1) = a / p := by
        rw [pow_succ, ← 𝔂                     , hd1]
      rw [hd1, hd2]
    rw [hconst]
    have hf1 := hstep t ht.1 ht.2 a ha
    have hf2 := sum_inv_sq_shifted_divP hp hp5 ht.1 a
    have hmul := hf1.mul hp hf2
    rwa [𝒩                  ht.2.le] at hmul
  have hpart3 : DivP p q (∑ j ∈ S, f q (j / p ^ q) * (((j : ℚ) ^ 2)⁻¹)) := by
    rw [sum_units_scale_split hp hq (le_refl q), 𝔐           , pow_zero, mul_one]
    refine DivP.sum hp _ _ fun a ha => ?_
    rw [𝒞               ] at ha
    have hpq_pos : 0 < p ^ q := 𝒻           hp.pos
    have hconst : (∑ u ∈ (𝒜            (p ^ q)).filter (fun u => ¬ p ∣ u),
        f q ((a * p ^ q + u) / p ^ q) * ((((a * p ^ q + u : ℕ) : ℚ) ^ 2)⁻¹)) =
        f q a * ∑ u ∈ (𝒜            (p ^ q)).filter (fun u => ¬ p ∣ u),
          ((((a * p ^ q + u : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [𝒳             ]
      refine 𝒬                rfl fun u hu => ?_
      simp only [𝒦                , 𝒞               ] at hu
      have hd1 : (a * p ^ q + u) / p ^ q = a := by
        rw [mul_comm, 𝓓               hpq_pos, 𝓗                hu.1, add_zero]
      rw [hd1]
    rw [hconst]
    simpa [zero_add] using (htop a ha).mul hp (sum_inv_sq_shifted_divP hp hp5 hq a)
  exact (hpart1.add hp hpart2).add hp hpart3

/-! ### Part 6: Elementary Division & Binomial Step-Reduction Lemmas mod p^e -/

private lemma choose_mul_succ_left (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := 𝓆                                      hkn
    have h2 := 𝓆                                      (by omega : k + 1 ≤ n + 1)
    rw [show n + 1 - (k + 1) = n - k by omega] at h2
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := 𝓛                  n
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := 𝓛                  k
    have heq : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := hfac1.symm
        _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by rw [hfac2]
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact 𝓍                          (𝒷           (𝔴                 k) (𝔴                 (n - k))) heq
  · rw [𝓁                        (by omega), 𝓁                        (by omega)]; simp

private lemma div_sub_one_of_not_dvd {p k : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ k) :
    (k - 1) / p = k / p := by
  have h1 : k = p * (k / p) + k % p := (𝓢               k p).symm
  have hmod_pos : 0 < k % p := 𝓹                  fun h0 => hnd (𝔦                      h0)
  have hmod_lt : k % p < p := 𝔊          k hp
  have hsub : k - 1 = p * (k / p) + (k % p - 1) := by omega
  conv_lhs => rw [hsub, 𝓓               hp, 𝓗                (by omega : k % p - 1 < p), add_zero]

private lemma div_mul_sub_of_not_dvd {p K k : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ k) (hk : k < K * p) :
    (K * p - k) / p = K - 1 - k / p := by
  have h1 : k = p * (k / p) + k % p := (𝓢               k p).symm
  have hmod_pos : 0 < k % p := 𝓹                  fun h0 => hnd (𝔦                      h0)
  have hmod_lt : k % p < p := 𝔊          k hp
  have hk_div : k / p < K := (𝓰                     hp).mpr hk
  have hsub : K * p - k = p * (K - 1 - k / p) + (p - k % p) := by
    have : p * (K - 1 - k / p) + p * (k / p) + p = K * p := by
      have hsum : (K - 1 - k / p) + (k / p) + 1 = K := by omega
      calc p * (K - 1 - k / p) + p * (k / p) + p
          = p * ((K - 1 - k / p) + (k / p) + 1) := by ring
        _ = p * K := by rw [hsum]
        _ = K * p := by ring
    omega
  conv_lhs => rw [hsub, 𝓓               hp, 𝓗                (by omega : p - k % p < p), add_zero]

private lemma div_mul_sub_one_sub {p K a : ℕ} (hp : 0 < p) (ha : a < K * p) :
    (K * p - 1 - a) / p = K - 1 - a / p := by
  have h1 : a = p * (a / p) + a % p := (𝓢               a p).symm
  have hmod_lt : a % p < p := 𝔊          a hp
  have ha_div : a / p < K := (𝓰                     hp).mpr ha
  have hsub : K * p - 1 - a = p * (K - 1 - a / p) + (p - 1 - a % p) := by
    have : p * (K - 1 - a / p) + p * (a / p) + p = K * p := by
      have hsum : (K - 1 - a / p) + (a / p) + 1 = K := by omega
      calc p * (K - 1 - a / p) + p * (a / p) + p
          = p * ((K - 1 - a / p) + (a / p) + 1) := by ring
        _ = p * K := by rw [hsum]
        _ = K * p := by ring
    omega
  conv_lhs => rw [hsub, 𝓓               hp, 𝓗                (by omega : p - 1 - a % p < p), add_zero]

private lemma sub_mul_div_right {k a p : ℕ} (hp : 0 < p) (hle : a * p ≤ k) :
    (k - a * p) / p = k / p - a := by
  have h1 : k = p * a + (k - a * p) := by rw [mul_comm]; exact (𝓥                 hle).symm
  conv_rhs => rw [h1, 𝓓               hp, 𝔢                      ]

private lemma choose_sub_one_eq_prod (N k : ℕ) (hk : k < N) :
    (-1 : ℚ) ^ k * ((N - 1).choose k : ℚ) =
      ∏ j ∈ 𝒢          1 k, ((j : ℚ) - (N : ℚ)) / (j : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hIcc : 𝒢          1 (k + 1) = insert (k + 1) (𝒢          1 k) := by
        ext x; simp only [𝒥             , 𝓣                ]; omega
      rw [hIcc, 𝓃                  (by simp), ← ih (by omega)]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hnat : (N - 1).choose (k + 1) * (k + 1) = (N - 1).choose k * (N - 1 - k) := by
        have := 𝓔                        (N - 1) k
        linarith
      have hq : (((N - 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (((N - 1).choose k : ℕ) : ℚ) * ((N - 1 - k : ℕ) : ℚ) := by exact_mod_cast hnat
      have hsub : ((N - 1 - k : ℕ) : ℚ) = (N : ℚ) - ((k + 1 : ℕ) : ℚ) := by
        rw [show N - 1 - k = N - (k + 1) by omega, 𝔁            (by omega : k + 1 ≤ N)]
      rw [hsub] at hq
      rw [pow_succ]; field_simp
      rw [hq]; ring

private lemma choose_add_eq_prod_rat (N k : ℕ) :
    ((N + k).choose k : ℚ) = ∏ j ∈ 𝒢          1 k, ((N : ℚ) + (j : ℚ)) / (j : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hIcc : 𝒢          1 (k + 1) = insert (k + 1) (𝒢          1 k) := by
        ext x; simp only [𝒥             , 𝓣                ]; omega
      rw [hIcc, 𝓃                  (by simp), ← ih]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hnat : (N + (k + 1)).choose (k + 1) * (k + 1) = (N + k).choose k * (N + k + 1) := by
        have h2 := choose_mul_succ_left (N + k) k
        rw [show N + (k + 1) = N + k + 1 by omega]; linarith
      have hq : (((N + (k + 1)).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (((N + k).choose k : ℕ) : ℚ) * ((N + k + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq ⊢; field_simp; linarith

private lemma prod_Icc_p_split (p k : ℕ) (hp : p.Prime) (f : ℕ → ℚ) :
    (∏ j ∈ 𝒢          1 k, f j) =
      (∏ i ∈ 𝒢          1 (k / p), f (i * p)) *
        (∏ j ∈ (𝒢          1 k).filter (fun j => ¬ p ∣ j), f j) := by
  rw [← 𝕦                                      (𝒢          1 k) (fun j => p ∣ j)]
  congr 1
  symm
  refine 𝔏                (fun i => i * p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [𝒥             , 𝒦                ] at hi ⊢
    refine ⟨⟨by nlinarith [hp.pos], ?_⟩, dvd_mul_left p i⟩
    have := 𝒵                    p hi.2
    exact this.trans (𝓖                   k p)
  · intro a _ b _ hab
    exact 𝓍                          hp.pos hab
  · intro j hj
    simp only [𝒪             , 𝒦                , 𝒥             ] at hj
    rcases hj.2 with ⟨i, rfl⟩
    refine ⟨i, ?_, by ring⟩
    simp only [𝒪             , 𝒥             ]
    refine ⟨?_, ?_⟩
    · rcases 𝒰                  i with rfl | hpos
      · simp at hj
      · exact hpos
    · exact (𝔄                     hp.pos).mpr (by linarith [hj.1.2])
  · intro _ _; rfl

private lemma choose_sub_one_step {p e M k : ℕ} (hp : p.Prime)
    (hdiv : p ^ e ∣ M * p) (hk : k < M * p) :
    DivP p e ((-1 : ℚ) ^ k * ((M * p - 1).choose k : ℚ) -
      (-1 : ℚ) ^ (k / p) * ((M - 1).choose (k / p) : ℚ)) := by
  have hkM : k / p < M := (𝓰                     hp.pos).mpr hk
  rw [choose_sub_one_eq_prod (M * p) k hk, choose_sub_one_eq_prod M (k / p) hkM,
    prod_Icc_p_split p k hp]
  have hmul_part : (∏ i ∈ 𝒢          1 (k / p),
      (((i * p : ℕ) : ℚ) - ((M * p : ℕ) : ℚ)) / ((i * p : ℕ) : ℚ)) =
      ∏ i ∈ 𝒢          1 (k / p), ((i : ℚ) - (M : ℚ)) / (i : ℚ) := by
    refine 𝓭                 rfl fun i _ => ?_
    have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast; field_simp
  rw [hmul_part]
  set P := ∏ i ∈ 𝒢          1 (k / p), ((i : ℚ) - (M : ℚ)) / (i : ℚ)
  set Q := ∏ j ∈ (𝒢          1 k).filter (fun j => ¬ p ∣ j), ((j : ℚ) - ((M * p : ℕ) : ℚ)) / (j : ℚ)
  have hP0 : DivP p 0 P := by
    dsimp only [P]; rw [← choose_sub_one_eq_prod M (k / p) hkM]
    simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (k / p) * ((M - 1).choose (k / p) : ℤ))
  have hQ1 : DivP p e (Q - 1) := by
    have hQeq : Q = ∏ j ∈ (𝒢          1 k).filter (fun j => ¬ p ∣ j),
        (1 + (-(((M * p : ℕ) : ℚ)) * ((j : ℚ)⁻¹))) := by
      dsimp only [Q]
      refine 𝓭                 rfl fun j hj => ?_
      simp only [𝒦                , 𝒥             ] at hj
      have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
      field_simp; ring
    rw [hQeq]
    refine DivP.prod_one_add hp _ _ fun j hj => ?_
    simp only [𝒦                , 𝒥             ] at hj
    have hnum : DivP p e (-(((M * p : ℕ) : ℚ))) := (DivP.of_nat_dvd hp hdiv).neg
    have hinv : DivP p 0 ((j : ℚ)⁻¹) := DivP.inv_nat hj.2 (by omega)
    simpa [add_zero] using hnum.mul hp hinv
  have hrew : P * Q - P = P * (Q - 1) := by ring
  rw [hrew]
  simpa [zero_add] using hP0.mul hp hQ1

private lemma choose_sub_one_sq_step {p e M k : ℕ} (hp : p.Prime)
    (hdiv : p ^ e ∣ M * p) (hk : k < M * p) :
    DivP p e ((((M * p - 1).choose k : ℚ) ^ 2) - (((M - 1).choose (k / p) : ℚ) ^ 2)) := by
  have h1 := choose_sub_one_step hp hdiv hk
  set a : ℚ := (-1 : ℚ) ^ k * ((M * p - 1).choose k : ℚ)
  set b : ℚ := (-1 : ℚ) ^ (k / p) * ((M - 1).choose (k / p) : ℚ)
  have hsq : (((M * p - 1).choose k : ℚ) ^ 2) - (((M - 1).choose (k / p) : ℚ) ^ 2) =
      (a - b) * (a + b) := by
    dsimp only [a, b]
    have h1a : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1b : ((-1 : ℚ) ^ (k / p)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -(((M * p - 1).choose k : ℚ) ^ 2) * h1a +
      (((M - 1).choose (k / p) : ℚ) ^ 2) * h1b
  rw [hsq]
  have hab0 : DivP p 0 (a + b) := by
    have ha0 : DivP p 0 a := by
      simpa [a] using DivP.int_zero p hp ((-1 : ℤ) ^ k * ((M * p - 1).choose k : ℤ))
    have hb0 : DivP p 0 b := by
      simpa [b] using DivP.int_zero p hp ((-1 : ℤ) ^ (k / p) * ((M - 1).choose (k / p) : ℤ))
    exact ha0.add hp hb0
  simpa [add_zero] using h1.mul hp hab0

private lemma choose_add_step {p e M k : ℕ} (hp : p.Prime) (hdiv : p ^ e ∣ M * p) :
    DivP p e (((M * p + k).choose k : ℚ) - ((M + k / p).choose (k / p) : ℚ)) := by
  rw [choose_add_eq_prod_rat (M * p) k, choose_add_eq_prod_rat M (k / p), prod_Icc_p_split p k hp]
  have hmul_part : (∏ i ∈ 𝒢          1 (k / p),
      (((M * p : ℕ) : ℚ) + ((i * p : ℕ) : ℚ)) / ((i * p : ℕ) : ℚ)) =
      ∏ i ∈ 𝒢          1 (k / p), ((M : ℚ) + (i : ℚ)) / (i : ℚ) := by
    refine 𝓭                 rfl fun i _ => ?_
    have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast; field_simp
  rw [hmul_part]
  set P := ∏ i ∈ 𝒢          1 (k / p), ((M : ℚ) + (i : ℚ)) / (i : ℚ)
  set Q := ∏ j ∈ (𝒢          1 k).filter (fun j => ¬ p ∣ j), (((M * p : ℕ) : ℚ) + (j : ℚ)) / (j : ℚ)
  have hP0 : DivP p 0 P := by
    dsimp only [P]; rw [← choose_add_eq_prod_rat M (k / p)]
    exact DivP.nat_zero p hp _
  have hQ1 : DivP p e (Q - 1) := by
    have hQeq : Q = ∏ j ∈ (𝒢          1 k).filter (fun j => ¬ p ∣ j),
        (1 + (((M * p : ℕ) : ℚ) * ((j : ℚ)⁻¹))) := by
      dsimp only [Q]
      refine 𝓭                 rfl fun j hj => ?_
      simp only [𝒦                , 𝒥             ] at hj
      have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
      field_simp; ring
    rw [hQeq]
    refine DivP.prod_one_add hp _ _ fun j hj => ?_
    simp only [𝒦                , 𝒥             ] at hj
    have hnum : DivP p e (((M * p : ℕ) : ℚ)) := DivP.of_nat_dvd hp hdiv
    have hinv : DivP p 0 ((j : ℚ)⁻¹) := DivP.inv_nat hj.2 (by omega)
    simpa [add_zero] using hnum.mul hp hinv
  have hrew : P * Q - P = P * (Q - 1) := by ring
  rw [hrew]
  simpa [zero_add] using hP0.mul hp hQ1

/-! ### Part 7: Kazandzidis Valuation & Wrapper Lemmas -/

private lemma DivP.prod_congr_2 {p k : ℕ} {a₁ a₂ b₁ b₂ : ℚ} (hp : p.Prime)
    (ha1 : DivP p 0 a₁) (hb2 : DivP p 0 b₂)
    (h1 : DivP p k (a₁ - b₁)) (h2 : DivP p k (a₂ - b₂)) :
    DivP p k (a₁ * a₂ - b₁ * b₂) := by
  have : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂ := by ring
  rw [this]
  exact DivP.add hp (by simpa [zero_add] using ha1.mul hp h2)
    (by simpa [add_zero] using h1.mul hp hb2)

private lemma DivP.sq_congr {p k : ℕ} {a b : ℚ} (hp : p.Prime)
    (ha : DivP p 0 a) (hb : DivP p 0 b) (h : DivP p k (a - b)) :
    DivP p k (a ^ 2 - b ^ 2) := by
  simpa [sq] using DivP.prod_congr_2 hp ha hb h h

private lemma DivP.mul_pow_sub_pow {p k d : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p d x) (hy : DivP p d y) (hxy : DivP p k (x - y)) :
    DivP p (k + d) (x ^ 2 - y ^ 2) := by
  have h1 : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [h1]; exact hxy.mul hp (hx.add hp hy)

private lemma DivP.prod_congr_weighted {p k d : ℕ} {a₁ a₂ b₁ b₂ : ℚ} (hp : p.Prime)
    (ha1 : DivP p d a₁) (hb2 : DivP p 0 b₂)
    (h1 : DivP p k (a₁ - b₁)) (h2 : DivP p (k - d) (a₂ - b₂)) (hdk : d ≤ k) :
    DivP p k (a₁ * a₂ - b₁ * b₂) := by
  have : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂ := by ring
  rw [this]
  have t1 : DivP p k (a₁ * (a₂ - b₂)) := by
    have := ha1.mul hp h2
    rwa [𝓥                 hdk] at this
  have t2 : DivP p k ((a₁ - b₁) * b₂) := by simpa [add_zero] using h1.mul hp hb2
  exact t1.add hp t2

private lemma padicValNat_choose_ge {p M j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    padicValNat p M - padicValNat p j ≤ padicValNat p (M.choose j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMpos : 0 < M := by omega
  have hmul : j * M.choose j = M * (M - 1).choose (j - 1) := by
    have h1 := choose_mul_succ_left (M - 1) (j - 1)
    rw [𝒩                  hMpos, 𝒩                  hj1] at h1
    linarith
  have hc1 : M.choose j ≠ 0 := (𝓮              hjM).ne'
  have hc2 : (M - 1).choose (j - 1) ≠ 0 := (𝓮              (by omega)).ne'
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (by omega) hc1, padicValNat.mul hMpos.ne' hc2] at hv
  omega

private lemma padicValNat_choose_add_ge {p M j : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (hj1 : 1 ≤ j) :
    padicValNat p M - padicValNat p j ≤ padicValNat p ((M - 1 + j).choose j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : j * (M - 1 + j).choose j = M * (M - 1 + j).choose (j - 1) := by
    have h2 := 𝓔                        (M - 1 + j) (j - 1)
    rw [𝒩                  hj1, show M - 1 + j - (j - 1) = M by omega] at h2
    linarith
  have hc1 : (M - 1 + j).choose j ≠ 0 := (𝓮              (by omega)).ne'
  have hc2 : (M - 1 + j).choose (j - 1) ≠ 0 := (𝓮              (by omega)).ne'
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (by omega) hc1, padicValNat.mul (by omega) hc2] at hv
  omega

private lemma choose_not_dvd_divP {p e N j : ℕ} (hp : p.Prime) (hdiv : p ^ e ∣ N)
    (hj : ¬ p ∣ j) :
    DivP p e (N.choose j : ℚ) := by
  rcases 𝒰                  j with rfl | hjpos
  · exact absurd (dvd_zero p) hj
  · rcases lt_or_ge N j with hlt | hge
    · rw [𝓁                        hlt, 𝓬            ]; exact DivP.zero p e hp
    · have hNpos : 0 < N := by omega
      have hmul : j * N.choose j = N * (N - 1).choose (j - 1) := by
        have h1 := choose_mul_succ_left (N - 1) (j - 1)
        rw [𝒩                  hNpos, 𝒩                  hjpos] at h1
        linarith
      have hq : (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) * ((j : ℚ)⁻¹) := by
        have h1 : (j : ℚ) * (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) := by
          exact_mod_cast hmul
        have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
        field_simp; linarith
      rw [hq]
      have h1 : DivP p e (N : ℚ) := DivP.of_nat_dvd hp hdiv
      have h2 : DivP p 0 ((N - 1).choose (j - 1) : ℚ) := DivP.nat_zero p hp _
      have h3 : DivP p 0 ((j : ℚ)⁻¹) := DivP.inv_nat hj hjpos
      simpa [add_zero] using (h1.mul hp h2).mul hp h3

private lemma choose_sub_one_add_not_dvd_divP {p e N j : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    (hdiv : p ^ e ∣ N) (hj : ¬ p ∣ j) :
    DivP p e ((N - 1 + j).choose j : ℚ) := by
  rcases 𝒰                  j with rfl | hjpos
  · exact absurd (dvd_zero p) hj
  · have hmul : j * (N - 1 + j).choose j = N * (N - 1 + j).choose (j - 1) := by
      have h2 := 𝓔                        (N - 1 + j) (j - 1)
      rw [𝒩                  hjpos, show N - 1 + j - (j - 1) = N by omega] at h2
      linarith
    have hq : ((N - 1 + j).choose j : ℚ) =
        (N : ℚ) * ((N - 1 + j).choose (j - 1) : ℚ) * ((j : ℚ)⁻¹) := by
      have h1 : (j : ℚ) * ((N - 1 + j).choose j : ℚ) =
          (N : ℚ) * ((N - 1 + j).choose (j - 1) : ℚ) := by exact_mod_cast hmul
      have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
      field_simp; linarith
    rw [hq]
    have h1 : DivP p e (N : ℚ) := DivP.of_nat_dvd hp hdiv
    have h2 : DivP p 0 ((N - 1 + j).choose (j - 1) : ℚ) := DivP.nat_zero p hp _
    have h3 : DivP p 0 ((j : ℚ)⁻¹) := DivP.inv_nat hj hjpos
    simpa [add_zero] using (h1.mul hp h2).mul hp h3

private def defE (p r m : ℕ) : ℕ :=
  if m = 0 then 0 else r - 1 - min (r - 1) (padicValNat p m)

private lemma defE_le (p r m : ℕ) : defE p r m ≤ r - 1 := by
  unfold defE; split_ifs <;> omega

private lemma pow_sub_defE_dvd {p r m : ℕ} (hp : p.Prime) :
    p ^ (r - 1 - defE p r m) ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  unfold defE
  split_ifs with hm
  · subst hm; exact dvd_zero _
  · have hle : r - 1 - (r - 1 - min (r - 1) (padicValNat p m)) ≤ padicValNat p m := by omega
    exact (padicValNat_dvd_iff_le hm).mpr hle

private lemma min_val_sub_of_dvd {p s M b : ℕ} (hp : p.Prime)
    (hM : p ^ s ∣ M) (hb : b ≤ M) (hb0 : 0 < b) (hbM : b < M) :
    min s (padicValNat p (M - b)) = min s (padicValNat p b) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd1 : p ^ min s (padicValNat p b) ∣ (M - b) := by
    have h1 : p ^ min s (padicValNat p b) ∣ M :=
      (𝓐               p (min_le_left _ _)).trans hM
    have h2 : p ^ min s (padicValNat p b) ∣ b :=
      (padicValNat_dvd_iff_le hb0.ne').mpr (min_le_right _ _)
    exact 𝔫           h1 h2
  have hd2 : p ^ min s (padicValNat p (M - b)) ∣ b := by
    have h1 : p ^ min s (padicValNat p (M - b)) ∣ M :=
      (𝓐               p (min_le_left _ _)).trans hM
    have h2 : p ^ min s (padicValNat p (M - b)) ∣ (M - b) :=
      (padicValNat_dvd_iff_le (by omega : M - b ≠ 0)).mpr (min_le_right _ _)
    have h3 : M - (M - b) = b := Nat.sub_sub_self hb
    conv_rhs => rw [← h3]
    exact 𝔫           h1 h2
  have hle1 : min s (padicValNat p b) ≤ padicValNat p (M - b) :=
    (padicValNat_dvd_iff_le (by omega : M - b ≠ 0)).mp hd1
  have hle2 : min s (padicValNat p (M - b)) ≤ padicValNat p b :=
    (padicValNat_dvd_iff_le hb0.ne').mp hd2
  omega

private lemma defE_sub_eq {p r M m : ℕ} (hp : p.Prime) (hM : p ^ (r - 1) ∣ M)
    (hmM : m ≤ M) : defE p r (M - m) = defE p r m := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_lt_of_le (𝓑           m) with rfl | hm0
  · simp only [Nat.sub_zero, defE, ↓reduceIte]
    split_ifs with hM0
    · rfl
    · have hv : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hM0).mp hM
      omega
  · rcases eq_or_lt_of_le hmM with hmM_eq | hm_lt
    · rw [hmM_eq, 𝔐           ]
      have hMne : M ≠ 0 := by omega
      have hv : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMne).mp hM
      simp only [defE, ↓reduceIte, if_neg hMne]; omega
    · simp only [defE, if_neg (by omega : M - m ≠ 0), if_neg hm0.ne']
      rw [min_val_sub_of_dvd hp hM hmM hm0 hm_lt]

private lemma defE_add_le_max {p r a b : ℕ} (hp : p.Prime) :
    defE p r (a + b) ≤ max (defE p r a) (defE p r b) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := r - 1 - max (defE p r a) (defE p r b)
  have ha : p ^ s ∣ a := (𝓐               p (by omega : s ≤ r - 1 - defE p r a)).trans (pow_sub_defE_dvd hp)
  have hb : p ^ s ∣ b := (𝓐               p (by omega : s ≤ r - 1 - defE p r b)).trans (pow_sub_defE_dvd hp)
  have hab : p ^ s ∣ (a + b) := dvd_add ha hb
  conv_lhs => unfold defE
  split_ifs with h0
  · exact 𝓑           _
  · have hv : s ≤ padicValNat p (a + b) := (padicValNat_dvd_iff_le h0).mp hab
    have hle : max (defE p r a) (defE p r b) ≤ r - 1 := max_le (defE_le p r a) (defE_le p r b)
    omega

private lemma defE_sub_le_max {p r a b : ℕ} (hp : p.Prime) (_hba : b ≤ a) :
    defE p r (a - b) ≤ max (defE p r a) (defE p r b) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := r - 1 - max (defE p r a) (defE p r b)
  have ha : p ^ s ∣ a := (𝓐               p (by omega : s ≤ r - 1 - defE p r a)).trans (pow_sub_defE_dvd hp)
  have hb : p ^ s ∣ b := (𝓐               p (by omega : s ≤ r - 1 - defE p r b)).trans (pow_sub_defE_dvd hp)
  have hab : p ^ s ∣ (a - b) := 𝔫           ha hb
  conv_lhs => unfold defE
  split_ifs with h0
  · exact 𝓑           _
  · have hv : s ≤ padicValNat p (a - b) := (padicValNat_dvd_iff_le h0).mp hab
    have hle : max (defE p r a) (defE p r b) ≤ r - 1 := max_le (defE_le p r a) (defE_le p r b)
    omega

private lemma choose_divP_defE {p r M j : ℕ} (hp : p.Prime) (hM : p ^ (r - 1) ∣ M)
    (hjM : j ≤ M) : DivP p (defE p r j) (M.choose j : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒰                  j with rfl | hj0
  · simpa [defE] using DivP.nat_zero p hp (M.choose 0)
  · have hMpos : 0 < M := by omega
    have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
    have hvc := padicValNat_choose_ge hp hj0 hjM
    have hle : defE p r j ≤ padicValNat p (M.choose j) := by
      unfold defE; rw [if_neg hj0.ne']; omega
    exact DivP.of_nat_dvd hp ((padicValNat_dvd_iff_le (𝓮              hjM).ne').mpr hle)

private lemma choose_sub_one_add_divP_defE {p r M j : ℕ} (hp : p.Prime) (hMpos : 1 ≤ M)
    (hM : p ^ (r - 1) ∣ M) : DivP p (defE p r j) ((M - 1 + j).choose j : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒰                  j with rfl | hj0
  · simpa [defE] using DivP.nat_zero p hp ((M - 1).choose 0)
  · have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hM
    have hvc := padicValNat_choose_add_ge hp hMpos hj0
    have hle : defE p r j ≤ padicValNat p ((M - 1 + j).choose j) := by
      unfold defE; rw [if_neg hj0.ne']; omega
    exact DivP.of_nat_dvd hp ((padicValNat_dvd_iff_le (𝓮              (by omega)).ne').mpr hle)

private lemma choose_mul_p_diff_e {p r M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M) (hjM : j ≤ M) :
    DivP p (3 * r - defE p r j) (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒰                  j with rfl | hj0
  · simp; exact DivP.zero p _ hp
  · rcases eq_or_lt_of_le hjM with rfl | hjlt
    · simp; exact DivP.zero p _ hp
    · have hk := kazandzidis hp hp5 hj0 hjlt
      have hmul : padicValNat p (M * j * (M - j)) =
          padicValNat p M + padicValNat p j + padicValNat p (M - j) := by
        rw [padicValNat.mul (𝒷           (by omega) hj0).ne' (by omega),
          padicValNat.mul (by omega) (by omega)]
      rw [hmul] at hk
      have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hM
      have hvc := padicValNat_choose_ge hp hj0 hjM
      have hmin := min_val_sub_of_dvd hp hM hjM hj0 hjlt
      have hle : 3 * r - defE p r j ≤
          3 + (padicValNat p M + padicValNat p j + padicValNat p (M - j)) +
            padicValNat p (M.choose j) := by
        unfold defE; rw [if_neg hj0.ne']
        have h1 : min (r - 1) (padicValNat p j) ≤ padicValNat p (M - j) := by omega
        omega
      exact hk.mono hle

private lemma choose_add_mul_p_diff_e {p r M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hMpos : 1 ≤ M) (hM : p ^ (r - 1) ∣ M) :
    DivP p (3 * r - 2 * defE p r j) ((((M + j) * p).choose (j * p) : ℚ) - ((M + j).choose j : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒰                  j with rfl | hj0
  · simp; exact DivP.zero p _ hp
  · have hlt : j < M + j := by omega
    have hk := kazandzidis hp hp5 hj0 hlt
    rw [show M + j - j = M by omega] at hk
    have hmul : padicValNat p ((M + j) * j * M) =
        padicValNat p (M + j) + padicValNat p j + padicValNat p M := by
      rw [padicValNat.mul (𝒷           (by omega) hj0).ne' (by omega),
        padicValNat.mul (by omega) (by omega)]
    rw [hmul] at hk
    have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hM
    have hd_mj : p ^ min (r - 1) (padicValNat p j) ∣ (M + j) :=
      dvd_add ((𝓐               p (min_le_left _ _)).trans hM)
        ((padicValNat_dvd_iff_le hj0.ne').mpr (min_le_right _ _))
    have hvmj : min (r - 1) (padicValNat p j) ≤ padicValNat p (M + j) :=
      (padicValNat_dvd_iff_le (by omega)).mp hd_mj
    have hle : 3 * r - 2 * defE p r j ≤
        3 + (padicValNat p (M + j) + padicValNat p j + padicValNat p M) +
          padicValNat p ((M + j).choose j) := by
      unfold defE; rw [if_neg hj0.ne']; omega
    exact hk.mono hle

private lemma choose_sub_one_mul_p_diff_e {p r M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M) (hjlt : j < M) :
    DivP p (3 * r - 2 * defE p r j) (((M * p - 1).choose (j * p) : ℚ) - ((M - 1).choose j : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒰                  j with rfl | hj0
  · simp; exact DivP.zero p _ hp
  · have hMpos : 0 < M := by omega
    have hMppos : 0 < M * p := 𝒷           hMpos hp.pos
    have hrel1 : ((M * p - 1).choose (j * p) : ℚ) =
        (((M - j : ℕ) : ℚ) / (M : ℚ)) * ((M * p).choose (j * p) : ℚ) := by
      have hnat : (M * p) * (M * p - 1).choose (j * p) = (M * p - j * p) * (M * p).choose (j * p) := by
        have hjmul : j * p + 1 ≤ M * p := by
          have h1 : (j + 1) * p ≤ M * p := 𝒵                    p hjlt
          have h2 : (j + 1) * p = j * p + p := by ring
          omega
        have hsym1 : (M * p - 1).choose (j * p) = (M * p - 1).choose (M * p - 1 - j * p) :=
          (𝓀               (by omega : j * p ≤ M * p - 1)).symm
        have hsym2 : (M * p).choose (j * p) = (M * p).choose (M * p - j * p) :=
          (𝓀               (by omega : j * p ≤ M * p)).symm
        have hc := choose_mul_succ_left (M * p - 1) (M * p - 1 - j * p)
        rw [𝒩                  hMppos, show M * p - 1 - j * p + 1 = M * p - j * p by omega] at hc
        rw [hsym1, hsym2]; linarith
      have hsub : M * p - j * p = (M - j) * p := (𝔅           M j p).symm
      rw [hsub] at hnat
      have hq : ((M : ℚ) * ((M * p - 1).choose (j * p) : ℚ)) * (p : ℚ) =
          (((M - j : ℕ) : ℚ) * ((M * p).choose (j * p) : ℚ)) * (p : ℚ) := by
        have h1 : ((M * p * (M * p - 1).choose (j * p) : ℕ) : ℚ) =
            (((M - j) * p * (M * p).choose (j * p) : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at h1; linarith
      have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hq' := mul_right_cancel₀ hpne hq
      have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
      field_simp; linarith
    have hrel2 : ((M - 1).choose j : ℚ) = (((M - j : ℕ) : ℚ) / (M : ℚ)) * (M.choose j : ℚ) := by
      have hnat : M * (M - 1).choose j = (M - j) * M.choose j := by
        have hsym1 : (M - 1).choose j = (M - 1).choose (M - 1 - j) :=
          (𝓀               (by omega : j ≤ M - 1)).symm
        have hsym2 : M.choose j = M.choose (M - j) := (𝓀               (by omega : j ≤ M)).symm
        have hc := choose_mul_succ_left (M - 1) (M - 1 - j)
        rw [𝒩                  hMpos, show M - 1 - j + 1 = M - j by omega] at hc
        rw [hsym1, hsym2]; linarith
      have hq : (M : ℚ) * ((M - 1).choose j : ℚ) = ((M - j : ℕ) : ℚ) * (M.choose j : ℚ) := by
        exact_mod_cast hnat
      have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
      field_simp; linarith
    rw [hrel1, hrel2, ← mul_sub]
    have hrew : (((M - j : ℕ) : ℚ) / (M : ℚ)) * (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) =
        (((M - j : ℕ) : ℚ) * (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ))) / (M : ℚ) := by
      ring
    rw [hrew]
    have hk := kazandzidis hp hp5 hj0 hjlt
    have hmul : padicValNat p (M * j * (M - j)) =
        padicValNat p M + padicValNat p j + padicValNat p (M - j) := by
      rw [padicValNat.mul (𝒷           (by omega) hj0).ne' (by omega),
        padicValNat.mul (by omega) (by omega)]
    rw [hmul] at hk
    have hmj_div : DivP p (padicValNat p (M - j)) ((M - j : ℕ) : ℚ) :=
      DivP.of_nat_dvd hp pow_padicValNat_dvd
    have hprod := hmj_div.mul hp hk
    have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM
    have hvc := padicValNat_choose_ge hp hj0 hjlt.le
    have hmin := min_val_sub_of_dvd hp hM hjlt.le hj0 hjlt
    have hle : (3 * r - 2 * defE p r j) + padicValNat p M ≤
        padicValNat p (M - j) +
          (3 + (padicValNat p M + padicValNat p j + padicValNat p (M - j)) +
            padicValNat p (M.choose j)) := by
      unfold defE; rw [if_neg hj0.ne']
      have h1 : min (r - 1) (padicValNat p j) ≤ padicValNat p (M - j) := by omega
      omega
    exact DivP.div_nat_of_padic hp hMpos.ne' (hprod.mono hle) (le_refl _)

private lemma choose_sub_one_add_mul_p_diff_e {p r M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hMpos : 1 ≤ M) (hM : p ^ (r - 1) ∣ M) :
    DivP p (3 * r - defE p r j)
      (((M * p - 1 + j * p).choose (j * p) : ℚ) - ((M - 1 + j).choose j : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝒰                  j with rfl | hj0
  · simp; exact DivP.zero p _ hp
  · have hlt : j < M + j := by omega
    have hrel1 : ((M * p - 1 + j * p).choose (j * p) : ℚ) =
        ((M : ℚ) / ((M + j : ℕ) : ℚ)) * (((M + j) * p).choose (j * p) : ℚ) := by
      have hnat : ((M + j) * p) * (M * p - 1 + j * p).choose (j * p) =
          (M * p) * ((M + j) * p).choose (j * p) := by
        have hpos1 : 1 ≤ (M + j) * p := 𝒷           (by omega) hp.pos
        have hpos2 : 1 ≤ M * p := 𝒷           hMpos hp.pos
        have hadd : (M + j) * p = M * p + j * p := by ring
        have h1 : M * p - 1 + j * p = (M + j) * p - 1 := by omega
        rw [h1]
        have hsym1 : ((M + j) * p - 1).choose (j * p) = ((M + j) * p - 1).choose (M * p - 1) := by
          have hs := 𝓀               (by omega : M * p - 1 ≤ (M + j) * p - 1)
          rw [show (M + j) * p - 1 - (M * p - 1) = j * p by omega] at hs
          exact hs
        have hsym2 : ((M + j) * p).choose (j * p) = ((M + j) * p).choose (M * p) := by
          have hs := 𝓀               (by omega : M * p ≤ (M + j) * p)
          rw [show (M + j) * p - M * p = j * p by omega] at hs
          exact hs
        have hc := choose_mul_succ_left ((M + j) * p - 1) (M * p - 1)
        rw [𝒩                  hpos1, 𝒩                  hpos2] at hc
        rw [hsym1, hsym2]; linarith
      have hq : (((M + j : ℕ) : ℚ) * ((M * p - 1 + j * p).choose (j * p) : ℚ)) * (p : ℚ) =
          ((M : ℚ) * (((M + j) * p).choose (j * p) : ℚ)) * (p : ℚ) := by
        have h1 : (((M + j) * p * (M * p - 1 + j * p).choose (j * p) : ℕ) : ℚ) =
            ((M * p * ((M + j) * p).choose (j * p) : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at h1 ⊢; linarith
      have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hq' := mul_right_cancel₀ hpne hq
      have hne : ((M + j : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; linarith
    have hrel2 : ((M - 1 + j).choose j : ℚ) =
        ((M : ℚ) / ((M + j : ℕ) : ℚ)) * ((M + j).choose j : ℚ) := by
      have hnat : (M + j) * (M - 1 + j).choose j = M * (M + j).choose j := by
        have h1 : M - 1 + j = M + j - 1 := by omega
        rw [h1]
        have hsym1 : (M + j - 1).choose j = (M + j - 1).choose (M - 1) := by
          have hs := 𝓀               (by omega : M - 1 ≤ M + j - 1)
          rw [show M + j - 1 - (M - 1) = j by omega] at hs
          exact hs
        have hsym2 : (M + j).choose j = (M + j).choose M := by
          have hs := 𝓀               (by omega : M ≤ M + j)
          rw [show M + j - M = j by omega] at hs
          exact hs
        have hc := choose_mul_succ_left (M + j - 1) (M - 1)
        rw [𝒩                  (by omega : 1 ≤ M + j), 𝒩                  hMpos] at hc
        rw [hsym1, hsym2]; linarith
      have hq : ((M + j : ℕ) : ℚ) * ((M - 1 + j).choose j : ℚ) =
          (M : ℚ) * ((M + j).choose j : ℚ) := by exact_mod_cast hnat
      have hne : ((M + j : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; linarith
    rw [hrel1, hrel2, ← mul_sub]
    have hrew : ((M : ℚ) / ((M + j : ℕ) : ℚ)) * ((((M + j) * p).choose (j * p) : ℚ) - ((M + j).choose j : ℚ)) =
        ((M : ℚ) * ((((M + j) * p).choose (j * p) : ℚ) - ((M + j).choose j : ℚ))) / ((M + j : ℕ) : ℚ) := by
      ring
    rw [hrew]
    have hk := kazandzidis hp hp5 hj0 hlt
    rw [show M + j - j = M by omega] at hk
    have hmul : padicValNat p ((M + j) * j * M) =
        padicValNat p (M + j) + padicValNat p j + padicValNat p M := by
      rw [padicValNat.mul (𝒷           (by omega) hj0).ne' (by omega),
        padicValNat.mul (by omega) (by omega)]
    rw [hmul] at hk
    have hMdiv : DivP p (padicValNat p M) (M : ℚ) := DivP.of_nat_dvd hp pow_padicValNat_dvd
    have hprod := hMdiv.mul hp hk
    have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hM
    have hle : (3 * r - defE p r j) + padicValNat p (M + j) ≤
        padicValNat p M +
          (3 + (padicValNat p (M + j) + padicValNat p j + padicValNat p M) +
            padicValNat p ((M + j).choose j)) := by
      unfold defE; rw [if_neg hj0.ne']; omega
    exact DivP.div_nat_of_padic hp (by omega) (hprod.mono hle) (le_refl _)

/-! ### Part 8: Step Reduction & Kazandzidis Bounds for Crystal Ball Numbers T(n, k) -/

private lemma sum_range_p_split (p K : ℕ) (hp : p.Prime) (F : ℕ → ℚ) :
    (∑ i ∈ 𝒜            (K * p + 1), F i) =
      (∑ a ∈ 𝒜            (K + 1), F (a * p)) +
        (∑ i ∈ (𝒜            (K * p)).filter (fun i => ¬ p ∣ i), F i) := by
  rw [← 𝓈                                    (𝒜            (K * p + 1)) (fun i => p ∣ i)]
  congr 1
  · symm
    refine 𝓌               (fun a => a * p) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [𝒞               , 𝒦                ] at ha ⊢
      exact ⟨by nlinarith [hp.pos], dvd_mul_left p a⟩
    · intro a _ b _ hab; exact 𝓍                          hp.pos hab
    · intro i hi
      simp only [𝒪             , 𝒦                , 𝒞               ] at hi
      rcases hi.2 with ⟨a, rfl⟩
      refine ⟨a, ?_, by ring⟩
      simp only [𝒪             , 𝒞               ]
      have : p * a < K * p + 1 := hi.1
      nlinarith [hp.pos]
    · intro _ _; rfl
  · refine 𝒬                ?_ fun _ _ => rfl
    ext i
    simp only [𝒦                , 𝒞               ]
    constructor
    · rintro ⟨hi, hnd⟩
      refine ⟨?_, hnd⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact absurd (dvd_mul_left p K) hnd
      · exact hlt
    · rintro ⟨hi, hnd⟩; exact ⟨by omega, hnd⟩

private lemma T_step {p e M k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hdiv : p ^ e ∣ M * p) (hk : k ≤ M * p) :
    DivP p e ((T (M * p) k : ℚ) - (T M (k / p) : ℚ)) := by
  unfold T; push_cast
  rw [← 𝓈                                    (𝒜            (k + 1)) (fun i => p ∣ i)]
  have hndiv : DivP p e (∑ i ∈ (𝒜            (k + 1)).filter (fun i => ¬ p ∣ i),
      ((M * p).choose i : ℚ) ^ 2 * ((M * p + k - i).choose (k - i) : ℚ)) := by
    refine DivP.sum hp _ _ fun i hi => ?_
    simp only [𝒦                , 𝒞               ] at hi
    have hc := choose_not_dvd_divP hp hdiv hi.2
    have hsq : DivP p e (((M * p).choose i : ℚ) ^ 2) :=
      (hc.pow hp 2).mono (by omega : e ≤ 2 * e)
    simpa [add_zero] using hsq.mul hp (DivP.nat_zero p hp _)
  have hdiv_eq : (∑ i ∈ (𝒜            (k + 1)).filter (fun i => p ∣ i),
      ((M * p).choose i : ℚ) ^ 2 * ((M * p + k - i).choose (k - i) : ℚ)) =
      ∑ a ∈ 𝒜            (k / p + 1),
        ((M * p).choose (a * p) : ℚ) ^ 2 * ((M * p + (k - a * p)).choose (k - a * p) : ℚ) := by
    symm
    refine 𝓌               (fun a => a * p) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [𝒞               , 𝒦                ] at ha ⊢
      have hle : a * p ≤ k := (𝒵                    p (by omega : a ≤ k / p)).trans (𝓖                   k p)
      exact ⟨by omega, dvd_mul_left p a⟩
    · intro a _ b _ hab; exact 𝓍                          hp.pos hab
    · intro i hi
      simp only [𝒪             , 𝒦                , 𝒞               ] at hi
      rcases hi.2 with ⟨a, rfl⟩
      refine ⟨a, ?_, by ring⟩
      simp only [𝒪             , 𝒞               ]
      have : a ≤ k / p := (𝔄                     hp.pos).mpr (by linarith [hi.1])
      omega
    · intro a ha
      rw [𝒞               ] at ha
      have hle : a * p ≤ k := (𝒵                    p (by omega : a ≤ k / p)).trans (𝓖                   k p)
      have : M * p + k - a * p = M * p + (k - a * p) := by omega
      rw [this]
  have hdiv_diff : DivP p e
      ((∑ a ∈ 𝒜            (k / p + 1),
          ((M * p).choose (a * p) : ℚ) ^ 2 * ((M * p + (k - a * p)).choose (k - a * p) : ℚ)) -
        ∑ a ∈ 𝒜            (k / p + 1),
          (M.choose a : ℚ) ^ 2 * ((M + k / p - a).choose (k / p - a) : ℚ)) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun a ha => ?_
    rw [𝒞               ] at ha
    have hle : a * p ≤ k := (𝒵                    p (by omega : a ≤ k / p)).trans (𝓖                   k p)
    have haM : a ≤ M := by
      have : k / p ≤ M := Nat.div_le_of_le_mul (by linarith [hk])
      omega
    have hM_dvd : p ^ (e - 1) ∣ M := by
      have h1 : p ^ e = p ^ (e - 1) * p := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [h1] at hdiv
      exact (𝔛                         hp.pos).mp hdiv
    have hc1 : DivP p e (((M * p).choose (a * p) : ℚ) - (M.choose a : ℚ)) := by
      have hc := choose_mul_p_diff_e hp hp5 he hM_dvd haM
      have hde : defE p e a ≤ e - 1 := defE_le p e a
      exact hc.mono (by omega : e ≤ 3 * e - defE p e a)
    have hc1sq := DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hc1
    have hdiv_sub : (k - a * p) / p = k / p - a := sub_mul_div_right hp.pos hle
    have hc2 : DivP p e (((M * p + (k - a * p)).choose (k - a * p) : ℚ) -
        ((M + k / p - a).choose (k / p - a) : ℚ)) := by
      have h := choose_add_step hp hdiv (k := k - a * p)
      rw [hdiv_sub, show M + (k / p - a) = M + k / p - a by omega] at h
      exact h
    exact DivP.prod_congr_2 hp (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
      (DivP.nat_zero p hp _) hc1sq hc2
  rw [hdiv_eq]
  have hrew : ((∑ a ∈ 𝒜            (k / p + 1),
        ((M * p).choose (a * p) : ℚ) ^ 2 * ((M * p + (k - a * p)).choose (k - a * p) : ℚ)) +
      (∑ i ∈ (𝒜            (k + 1)).filter (fun i => ¬ p ∣ i),
        ((M * p).choose i : ℚ) ^ 2 * ((M * p + k - i).choose (k - i) : ℚ))) -
      (∑ a ∈ 𝒜            (k / p + 1),
        (M.choose a : ℚ) ^ 2 * ((M + k / p - a).choose (k / p - a) : ℚ)) =
      ((∑ a ∈ 𝒜            (k / p + 1),
          ((M * p).choose (a * p) : ℚ) ^ 2 * ((M * p + (k - a * p)).choose (k - a * p) : ℚ)) -
        (∑ a ∈ 𝒜            (k / p + 1),
          (M.choose a : ℚ) ^ 2 * ((M + k / p - a).choose (k / p - a) : ℚ))) +
      (∑ i ∈ (𝒜            (k + 1)).filter (fun i => ¬ p ∣ i),
        ((M * p).choose i : ℚ) ^ 2 * ((M * p + k - i).choose (k - i) : ℚ)) := by ring
  rw [hrew]; exact hdiv_diff.add hp hndiv

private lemma T_sub_one_step {p e M k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hMpos : 1 ≤ M) (hdiv : p ^ e ∣ M * p) (hk : k < M * p) :
    DivP p e ((T (M * p - 1) k : ℚ) - (T (M - 1) (k / p) : ℚ)) := by
  rw [T_eq_T_dual (M * p - 1) k, T_eq_T_dual (M - 1) (k / p)]
  push_cast
  rw [← 𝓈                                    (𝒜            (k + 1)) (fun j => p ∣ j)]
  have hndiv : DivP p e (∑ j ∈ (𝒜            (k + 1)).filter (fun j => ¬ p ∣ j),
      (-1 : ℚ) ^ (k - j) * ((M * p - 1).choose (k - j) : ℚ) * ((M * p - 1 + j).choose j : ℚ) ^ 2) := by
    refine DivP.sum hp _ _ fun j hj => ?_
    simp only [𝒦                , 𝒞               ] at hj
    have hc := choose_sub_one_add_not_dvd_divP hp (by nlinarith [hp.pos]) hdiv hj.2
    have hsq : DivP p e (((M * p - 1 + j).choose j : ℚ) ^ 2) :=
      (hc.pow hp 2).mono (by omega : e ≤ 2 * e)
    have hpre : DivP p 0 ((-1 : ℚ) ^ (k - j) * ((M * p - 1).choose (k - j) : ℚ)) := by
      simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (k - j) * ((M * p - 1).choose (k - j) : ℤ))
    simpa [zero_add] using hpre.mul hp hsq
  have hdiv_eq : (∑ j ∈ (𝒜            (k + 1)).filter (fun j => p ∣ j),
      (-1 : ℚ) ^ (k - j) * ((M * p - 1).choose (k - j) : ℚ) * ((M * p - 1 + j).choose j : ℚ) ^ 2) =
      ∑ a ∈ 𝒜            (k / p + 1),
        (-1 : ℚ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℚ) *
          ((M * p - 1 + a * p).choose (a * p) : ℚ) ^ 2 := by
    symm
    refine 𝓌               (fun a => a * p) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [𝒞               , 𝒦                ] at ha ⊢
      have hle : a * p ≤ k := (𝒵                    p (by omega : a ≤ k / p)).trans (𝓖                   k p)
      exact ⟨by omega, dvd_mul_left p a⟩
    · intro a _ b _ hab; exact 𝓍                          hp.pos hab
    · intro j hj
      simp only [𝒪             , 𝒦                , 𝒞               ] at hj
      rcases hj.2 with ⟨a, rfl⟩
      refine ⟨a, ?_, by ring⟩
      simp only [𝒪             , 𝒞               ]
      have : a ≤ k / p := (𝔄                     hp.pos).mpr (by linarith [hj.1])
      omega
    · intro _ _; rfl
  have hM_dvd : p ^ (e - 1) ∣ M := by
    have h1 : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    rw [h1] at hdiv
    exact (𝔛                         hp.pos).mp hdiv
  have hdiv_diff : DivP p e
      ((∑ a ∈ 𝒜            (k / p + 1),
          (-1 : ℚ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℚ) *
            ((M * p - 1 + a * p).choose (a * p) : ℚ) ^ 2) -
        ∑ a ∈ 𝒜            (k / p + 1),
          (-1 : ℚ) ^ (k / p - a) * ((M - 1).choose (k / p - a) : ℚ) *
            ((M - 1 + a).choose a : ℚ) ^ 2) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun a ha => ?_
    rw [𝒞               ] at ha
    have hle : a * p ≤ k := (𝒵                    p (by omega : a ≤ k / p)).trans (𝓖                   k p)
    have hdiv_sub : (k - a * p) / p = k / p - a := sub_mul_div_right hp.pos hle
    have hc1 : DivP p e ((-1 : ℚ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℚ) -
        (-1 : ℚ) ^ (k / p - a) * ((M - 1).choose (k / p - a) : ℚ)) := by
      have h := choose_sub_one_step hp hdiv (k := k - a * p) (by omega)
      rwa [hdiv_sub] at h
    have hc2 : DivP p e (((M * p - 1 + a * p).choose (a * p) : ℚ) - ((M - 1 + a).choose a : ℚ)) := by
      have h := choose_sub_one_add_mul_p_diff_e hp hp5 he hMpos hM_dvd (j := a)
      have hde := defE_le p e a
      exact h.mono (by omega : e ≤ 3 * e - defE p e a)
    have hc2sq := DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hc2
    have ha1_0 : DivP p 0 ((-1 : ℚ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℚ)) := by
      simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℤ))
    have hb2_0 : DivP p 0 (((M - 1 + a).choose a : ℚ) ^ 2) := by
      simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
    exact DivP.prod_congr_2 hp ha1_0 hb2_0 hc1 hc2sq
  rw [hdiv_eq]
  have hrew : ((∑ a ∈ 𝒜            (k / p + 1),
        (-1 : ℚ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℚ) *
          ((M * p - 1 + a * p).choose (a * p) : ℚ) ^ 2) +
      (∑ j ∈ (𝒜            (k + 1)).filter (fun j => ¬ p ∣ j),
        (-1 : ℚ) ^ (k - j) * ((M * p - 1).choose (k - j) : ℚ) * ((M * p - 1 + j).choose j : ℚ) ^ 2)) -
      (∑ a ∈ 𝒜            (k / p + 1),
        (-1 : ℚ) ^ (k / p - a) * ((M - 1).choose (k / p - a) : ℚ) * ((M - 1 + a).choose a : ℚ) ^ 2) =
      ((∑ a ∈ 𝒜            (k / p + 1),
          (-1 : ℚ) ^ (k - a * p) * ((M * p - 1).choose (k - a * p) : ℚ) *
            ((M * p - 1 + a * p).choose (a * p) : ℚ) ^ 2) -
        (∑ a ∈ 𝒜            (k / p + 1),
          (-1 : ℚ) ^ (k / p - a) * ((M - 1).choose (k / p - a) : ℚ) * ((M - 1 + a).choose a : ℚ) ^ 2)) +
      (∑ j ∈ (𝒜            (k + 1)).filter (fun j => ¬ p ∣ j),
        (-1 : ℚ) ^ (k - j) * ((M * p - 1).choose (k - j) : ℚ) * ((M * p - 1 + j).choose j : ℚ) ^ 2) := by ring
  rw [hrew]; exact hdiv_diff.add hp hndiv

/-! ### Part 9: Full 3r - 2e Supercongruences for T(N, m*p), T(N-1, m*p), T(N-1, N-1-m*p) -/

private lemma T_mul_p_diff {p n r m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m ≤ n * p ^ (r - 1)) :
    DivP p (3 * r - 2 * defE p r m) ((T (n * p ^ r) (m * p) : ℚ) - (T (n * p ^ (r - 1)) m : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hMpos : 1 ≤ M := 𝒷           hn (𝒻           hp.pos)
  have hNpos : 1 ≤ N := by rw [hN_eq]; exact 𝒷           hMpos hp.pos
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hN_dvd : p ^ r ∣ N := dvd_mul_left _ n
  unfold T; push_cast
  rw [sum_range_p_split p m hp]
  have hdiv_part : DivP p (3 * r - 2 * defE p r m)
      ((∑ a ∈ 𝒜            (m + 1), (N.choose (a * p) : ℚ) ^ 2 * ((N + m * p - a * p).choose (m * p - a * p) : ℚ)) -
        ∑ a ∈ 𝒜            (m + 1), (M.choose a : ℚ) ^ 2 * ((M + m - a).choose (m - a) : ℚ)) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun a ha => ?_
    rw [𝒞               ] at ha
    have haM : a ≤ M := by omega
    have hap_le : a * p ≤ m * p := 𝒵                    p (by omega)
    have hrew1 : N + m * p - a * p = (M + (m - a)) * p := by
      rw [hN_eq]
      have h1 : (M + (m - a)) * p = M * p + (m - a) * p := by ring
      have h2 : (m - a) * p = m * p - a * p := 𝔅           m a p
      omega
    have hrew2 : m * p - a * p = (m - a) * p := (𝔅           m a p).symm
    have hrew3 : M + m - a = M + (m - a) := by omega
    rw [hrew1, hrew2, hrew3]
    set ea := defE p r a
    set ema := defE p r (m - a)
    set em := defE p r m
    have hca_d : DivP p ea (M.choose a : ℚ) := choose_divP_defE hp hM_dvd haM
    have hca_diff : DivP p (3 * r - ea) ((N.choose (a * p) : ℚ) - (M.choose a : ℚ)) := by
      rw [hN_eq]; exact choose_mul_p_diff_e hp hp5 hr hM_dvd haM
    have hca_N_d : DivP p ea (N.choose (a * p) : ℚ) := by
      have hde := defE_le p r a
      have : (N.choose (a * p) : ℚ) = ((N.choose (a * p) : ℚ) - (M.choose a : ℚ)) + (M.choose a : ℚ) := by ring
      rw [this]; exact (hca_diff.mono (by omega : ea ≤ 3 * r - ea)).add hp hca_d
    have hca_sq_diff : DivP p (3 * r) ((N.choose (a * p) : ℚ) ^ 2 - (M.choose a : ℚ) ^ 2) := by
      have h := DivP.mul_pow_sub_pow hp hca_N_d hca_d hca_diff
      have hde := defE_le p r a
      exact h.mono (by omega : 3 * r ≤ 3 * r - ea + ea)
    have hca_N_sq_d : DivP p (2 * ea) ((N.choose (a * p) : ℚ) ^ 2) := by
      simpa [sq, two_mul] using hca_N_d.mul hp hca_N_d
    have hcb_diff : DivP p (3 * r - 2 * ema)
        ((((M + (m - a)) * p).choose ((m - a) * p) : ℚ) - ((M + (m - a)).choose (m - a) : ℚ)) :=
      choose_add_mul_p_diff_e hp hp5 hr hMpos hM_dvd
    have hema_le : ema ≤ max em ea := defE_sub_le_max hp (by omega : a ≤ m)
    have hde_m := defE_le p r m
    have hde_a := defE_le p r a
    have hbound : 3 * r - 2 * em - 2 * ea ≤ 3 * r - 2 * ema := by omega
    by_cases h2ea : 2 * ea ≤ 3 * r - 2 * em
    · exact DivP.prod_congr_weighted hp hca_N_sq_d (DivP.nat_zero p hp _)
        (hca_sq_diff.mono (by omega : 3 * r - 2 * em ≤ 3 * r))
        (hcb_diff.mono hbound) h2ea
    · have h1 : DivP p (3 * r - 2 * em)
          ((N.choose (a * p) : ℚ) ^ 2 * ((((M + (m - a)) * p).choose ((m - a) * p) : ℚ) - ((M + (m - a)).choose (m - a) : ℚ))) := by
        simpa [add_zero] using (hca_N_sq_d.mono (by omega : 3 * r - 2 * em ≤ 2 * ea)).mul hp
          ((DivP.nat_zero p hp _).sub hp (DivP.nat_zero p hp _))
      have h2 : DivP p (3 * r - 2 * em)
          (((N.choose (a * p) : ℚ) ^ 2 - (M.choose a : ℚ) ^ 2) * ((M + (m - a)).choose (m - a) : ℚ)) := by
        simpa [add_zero] using (hca_sq_diff.mono (by omega)).mul hp (DivP.nat_zero p hp _)
      have hsplit : (N.choose (a * p) : ℚ) ^ 2 * (((M + (m - a)) * p).choose ((m - a) * p) : ℚ) -
          (M.choose a : ℚ) ^ 2 * ((M + (m - a)).choose (m - a) : ℚ) =
          (N.choose (a * p) : ℚ) ^ 2 * ((((M + (m - a)) * p).choose ((m - a) * p) : ℚ) - ((M + (m - a)).choose (m - a) : ℚ)) +
          ((N.choose (a * p) : ℚ) ^ 2 - (M.choose a : ℚ) ^ 2) * ((M + (m - a)).choose (m - a) : ℚ) := by ring
      rw [hsplit]; exact h1.add hp h2
  have hndiv_part : DivP p (3 * r - 2 * defE p r m)
      (∑ i ∈ (𝒜            (m * p)).filter (fun i => ¬ p ∣ i),
        (N.choose i : ℚ) ^ 2 * ((N + m * p - i).choose (m * p - i) : ℚ)) := by
    rcases 𝒰                  m with rfl | hm0
    · simp; exact DivP.zero p _ hp
    · set em := defE p r m
      have hde_m := defE_le p r m
      set q := r - em
      have hq1 : 1 ≤ q := by omega
      have hq_le_r : q ≤ r := by omega
      have hpq_dvd : p ^ q ∣ m * p := by
        have h1 : p ^ (r - 1 - em) ∣ m := pow_sub_defE_dvd hp
        have h2 : q = (r - 1 - em) + 1 := by omega
        rw [h2, pow_succ]; exact 𝔨                     h1 p
      rcases hpq_dvd with ⟨B, hB⟩
      have hB_eq : m * p = B * p ^ q := by rw [hB, mul_comm]
      let g : ℕ → ℚ := fun i =>
        ((N - 1).choose (i - 1) : ℚ) ^ 2 * ((N + m * p - i).choose (m * p - i) : ℚ)
      let f : ℕ → ℕ → ℚ := fun t a =>
        ((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 *
          ((n * p ^ (r - t) + (m * p / p ^ t - 1 - a)).choose (m * p / p ^ t - 1 - a) : ℚ)
      have hterm_eq : (∑ i ∈ (𝒜            (m * p)).filter (fun i => ¬ p ∣ i),
          (N.choose i : ℚ) ^ 2 * ((N + m * p - i).choose (m * p - i) : ℚ)) =
          (N : ℚ) ^ 2 * ∑ i ∈ (𝒜            (B * p ^ q)).filter (fun i => ¬ p ∣ i),
            g i * (((i : ℚ) ^ 2)⁻¹) := by
        rw [show (𝒜            (m * p)).filter (fun i => ¬ p ∣ i) =
          (𝒜            (B * p ^ q)).filter (fun i => ¬ p ∣ i) by rw [hB_eq]]
        rw [𝒳             ]
        refine 𝒬                rfl fun i hi => ?_
        simp only [𝒦                , 𝒞               ] at hi
        have hipos : 0 < i := by
          rcases 𝒰                  i with rfl | hpos
          · exact absurd (dvd_zero p) hi.2
          · exact hpos
        have hmul : i * N.choose i = N * (N - 1).choose (i - 1) := by
          have h1 := choose_mul_succ_left (N - 1) (i - 1)
          rw [𝒩                  hNpos, 𝒩                  hipos] at h1
          linarith
        have hch : (N.choose i : ℚ) = (N : ℚ) * ((N - 1).choose (i - 1) : ℚ) / (i : ℚ) := by
          have h1 : (i : ℚ) * (N.choose i : ℚ) = (N : ℚ) * ((N - 1).choose (i - 1) : ℚ) := by
            exact_mod_cast hmul
          have hine : (i : ℚ) ≠ 0 := by exact_mod_cast hipos.ne'
          field_simp; linarith
        dsimp only [g]; rw [hch]; ring
      rw [hterm_eq]
      have hN2 : DivP p (2 * r) ((N : ℚ) ^ 2) := by
        have h1 : DivP p r (N : ℚ) := DivP.of_nat_dvd hp hN_dvd
        simpa [sq, two_mul] using h1.mul hp h1
      have hms : DivP p q (∑ i ∈ (𝒜            (B * p ^ q)).filter (fun i => ¬ p ∣ i),
          g i * (((i : ℚ) ^ 2)⁻¹)) := by
        refine multiscale_inv_sq_divP hp hp5 hq1 g f ?_ ?_ ?_
        · intro i hi hnd
          have himp : i < m * p := by rw [hB_eq]; exact hi
          have hdiv1 : (i - 1) / p = i / p := div_sub_one_of_not_dvd hp.pos hnd
          have hdiv2 : (m * p - i) / p = m - 1 - i / p := div_mul_sub_of_not_dvd hp.pos hnd himp
          dsimp only [g, f]
          rw [pow_one, 𝓚                  m hp.pos]
          have hc1 : DivP p q (((N - 1).choose (i - 1) : ℚ) ^ 2 - ((M - 1).choose (i / p) : ℚ) ^ 2) := by
            have hiN : i < N := lt_of_lt_of_le himp (by rw [hN_eq]; exact 𝒵                    p hm)
            have h := choose_sub_one_sq_step hp (e := r) (M := M) (k := i - 1)
              (by rwa [← hN_eq]) (by rw [← hN_eq]; omega)
            rw [hdiv1, ← hN_eq] at h; exact h.mono hq_le_r
          have hc2 : DivP p q (((N + m * p - i).choose (m * p - i) : ℚ) -
              ((M + (m - 1 - i / p)).choose (m - 1 - i / p) : ℚ)) := by
            have h := choose_add_step hp (e := r) (M := M) (k := m * p - i) (by rwa [← hN_eq])
            rw [hdiv2, ← hN_eq, show N + (m * p - i) = N + m * p - i by omega] at h
            exact h.mono hq_le_r
          exact DivP.prod_congr_2 hp
            (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
            (DivP.nat_zero p hp _) hc1 hc2
        · intro t ht1 htq a ha
          dsimp only [f]
          set Mt := n * p ^ (r - (t + 1))
          have hNt : n * p ^ (r - t) = Mt * p := by
            dsimp only [Mt]
            have : r - t = (r - (t + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          have hdiv_t : p ^ (q - t) ∣ Mt * p := by
            rw [← hNt]; exact (𝓐               p (by omega : q - t ≤ r - t)).trans (dvd_mul_left _ n)
          have hmp_div : m * p / p ^ t = B * p ^ (q - t) := by
            rw [hB_eq, show p ^ q = p ^ (q - t) * p ^ t by rw [← pow_add, 𝒩                  htq.le],
              ← mul_assoc, 𝓚                  _ (𝒻           hp.pos)]
          have hmp_div1 : m * p / p ^ (t + 1) = (m * p / p ^ t) / p := by
            rw [pow_succ, ← 𝔂                     ]
          have hmp_mul : m * p / p ^ t = (m * p / p ^ (t + 1)) * p := by
            rw [hmp_div1, hmp_div, show q - t = (q - (t + 1)) + 1 by omega, pow_succ,
              ← mul_assoc, 𝓚                  _ hp.pos]
          have ha_lt : a < Mt * p := by
            rw [← hNt]
            have : m * p / p ^ t ≤ n * p ^ (r - t) := by
              rw [hmp_div]
              have h1 : B * p ^ q ≤ n * p ^ r := by
                change B * p ^ q ≤ N
                rw [← hB_eq, hN_eq]; exact 𝒵                    p hm
              have h2 : B * p ^ (q - t) * p ^ t ≤ n * p ^ (r - t) * p ^ t := by
                have e1 : B * p ^ (q - t) * p ^ t = B * p ^ q := by
                  rw [mul_assoc, ← pow_add, 𝒩                  htq.le]
                have e2 : n * p ^ (r - t) * p ^ t = n * p ^ r := by
                  rw [mul_assoc, ← pow_add, 𝒩                  (by omega : t ≤ r)]
                rw [e1, e2]; exact h1
              exact 𝔙                          h2 (𝒻           hp.pos)
            omega
          have hsub_div : (m * p / p ^ t - 1 - a) / p = m * p / p ^ (t + 1) - 1 - a / p := by
            rw [hmp_mul]
            exact div_mul_sub_one_sub hp.pos (by rw [← hmp_mul, hmp_div]; exact ha)
          have hc1 : DivP p (q - t) (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 -
              ((Mt - 1).choose (a / p) : ℚ) ^ 2) := by
            rw [hNt]; exact choose_sub_one_sq_step hp hdiv_t ha_lt
          have hc2 : DivP p (q - t)
              (((n * p ^ (r - t) + (m * p / p ^ t - 1 - a)).choose (m * p / p ^ t - 1 - a) : ℚ) -
                ((Mt + (m * p / p ^ (t + 1) - 1 - a / p)).choose (m * p / p ^ (t + 1) - 1 - a / p) : ℚ)) := by
            rw [hNt, ← hsub_div]; exact choose_add_step hp hdiv_t
          exact DivP.prod_congr_2 hp
            (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
            (DivP.nat_zero p hp _) hc1 hc2
        · intro a _
          dsimp only [f]
          have h1 : DivP p 0 (((n * p ^ (r - q) - 1).choose a : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          simpa [add_zero] using h1.mul hp (DivP.nat_zero p hp _)
      have htot := hN2.mul hp hms
      exact htot.mono (by omega : 3 * r - 2 * em ≤ 2 * r + q)
  have hrew : ((∑ a ∈ 𝒜            (m + 1),
        (N.choose (a * p) : ℚ) ^ 2 * ((N + m * p - a * p).choose (m * p - a * p) : ℚ)) +
      (∑ i ∈ (𝒜            (m * p)).filter (fun i => ¬ p ∣ i),
        (N.choose i : ℚ) ^ 2 * ((N + m * p - i).choose (m * p - i) : ℚ))) -
      (∑ a ∈ 𝒜            (m + 1), (M.choose a : ℚ) ^ 2 * ((M + m - a).choose (m - a) : ℚ)) =
      ((∑ a ∈ 𝒜            (m + 1),
          (N.choose (a * p) : ℚ) ^ 2 * ((N + m * p - a * p).choose (m * p - a * p) : ℚ)) -
        (∑ a ∈ 𝒜            (m + 1), (M.choose a : ℚ) ^ 2 * ((M + m - a).choose (m - a) : ℚ))) +
      (∑ i ∈ (𝒜            (m * p)).filter (fun i => ¬ p ∣ i),
        (N.choose i : ℚ) ^ 2 * ((N + m * p - i).choose (m * p - i) : ℚ)) := by ring
  rw [hrew]; exact hdiv_part.add hp hndiv_part

private lemma T_sub_one_mul_p_diff {p n r m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m < n * p ^ (r - 1)) :
    DivP p (3 * r - 2 * defE p r m)
      ((T (n * p ^ r - 1) (m * p) : ℚ) - (T (n * p ^ (r - 1) - 1) m : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hMpos : 1 ≤ M := 𝒷           hn (𝒻           hp.pos)
  have hNpos : 1 ≤ N := by rw [hN_eq]; exact 𝒷           hMpos hp.pos
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hN_dvd : p ^ r ∣ N := dvd_mul_left _ n
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rw [T_eq_T_dual (N - 1) (m * p), T_eq_T_dual (M - 1) m]
  push_cast
  rw [sum_range_p_split p m hp]
  have hdiv_part : DivP p (3 * r - 2 * defE p r m)
      ((∑ a ∈ 𝒜            (m + 1),
          (-1 : ℚ) ^ (m * p - a * p) * ((N - 1).choose (m * p - a * p) : ℚ) *
            ((N - 1 + a * p).choose (a * p) : ℚ) ^ 2) -
        ∑ a ∈ 𝒜            (m + 1),
          (-1 : ℚ) ^ (m - a) * ((M - 1).choose (m - a) : ℚ) * ((M - 1 + a).choose a : ℚ) ^ 2) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun a ha => ?_
    rw [𝒞               ] at ha
    have hsub : m * p - a * p = (m - a) * p := (𝔅           m a p).symm
    have hsign : (-1 : ℚ) ^ ((m - a) * p) = (-1 : ℚ) ^ (m - a) := by
      rw [mul_comm, pow_mul, hp_odd.neg_one_pow]
    rw [hsub, hsign]
    set ea := defE p r a
    set ema := defE p r (m - a)
    set em := defE p r m
    have hde_m := defE_le p r m
    have hde_a := defE_le p r a
    have hca_d : DivP p ea ((M - 1 + a).choose a : ℚ) := choose_sub_one_add_divP_defE hp hMpos hM_dvd
    have hca_diff : DivP p (3 * r - ea)
        (((N - 1 + a * p).choose (a * p) : ℚ) - ((M - 1 + a).choose a : ℚ)) := by
      rw [hN_eq]; exact choose_sub_one_add_mul_p_diff_e hp hp5 hr hMpos hM_dvd
    have hca_N_d : DivP p ea ((N - 1 + a * p).choose (a * p) : ℚ) := by
      have : ((N - 1 + a * p).choose (a * p) : ℚ) =
          (((N - 1 + a * p).choose (a * p) : ℚ) - ((M - 1 + a).choose a : ℚ)) +
            ((M - 1 + a).choose a : ℚ) := by ring
      rw [this]; exact (hca_diff.mono (by omega : ea ≤ 3 * r - ea)).add hp hca_d
    have hca_sq_diff : DivP p (3 * r)
        (((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 - ((M - 1 + a).choose a : ℚ) ^ 2) := by
      have h := DivP.mul_pow_sub_pow hp hca_N_d hca_d hca_diff
      exact h.mono (by omega : 3 * r ≤ 3 * r - ea + ea)
    have hca_N_sq_d : DivP p (2 * ea) (((N - 1 + a * p).choose (a * p) : ℚ) ^ 2) := by
      simpa [sq, two_mul] using hca_N_d.mul hp hca_N_d
    have hcb_diff : DivP p (3 * r - 2 * ema)
        (((N - 1).choose ((m - a) * p) : ℚ) - ((M - 1).choose (m - a) : ℚ)) := by
      rw [hN_eq]; exact choose_sub_one_mul_p_diff_e hp hp5 hr hM_dvd (by omega)
    have hema_le : ema ≤ max em ea := defE_sub_le_max hp (by omega : a ≤ m)
    have hrew : (-1 : ℚ) ^ (m - a) * ((N - 1).choose ((m - a) * p) : ℚ) *
          ((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 -
        (-1 : ℚ) ^ (m - a) * ((M - 1).choose (m - a) : ℚ) * ((M - 1 + a).choose a : ℚ) ^ 2 =
        (-1 : ℚ) ^ (m - a) *
          (((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 * ((N - 1).choose ((m - a) * p) : ℚ) -
            ((M - 1 + a).choose a : ℚ) ^ 2 * ((M - 1).choose (m - a) : ℚ)) := by ring
    rw [hrew]
    have hsign0 : DivP p 0 ((-1 : ℚ) ^ (m - a)) := by
      simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (m - a))
    have hinner : DivP p (3 * r - 2 * em)
        (((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 * ((N - 1).choose ((m - a) * p) : ℚ) -
          ((M - 1 + a).choose a : ℚ) ^ 2 * ((M - 1).choose (m - a) : ℚ)) := by
      by_cases h2ea : 2 * ea ≤ 3 * r - 2 * em
      · exact DivP.prod_congr_weighted hp hca_N_sq_d (DivP.nat_zero p hp _)
          (hca_sq_diff.mono (by omega : 3 * r - 2 * em ≤ 3 * r))
          (hcb_diff.mono (by omega : 3 * r - 2 * em - 2 * ea ≤ 3 * r - 2 * ema)) h2ea
      · have h1 : DivP p (3 * r - 2 * em)
            (((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 *
              (((N - 1).choose ((m - a) * p) : ℚ) - ((M - 1).choose (m - a) : ℚ))) := by
          simpa [add_zero] using (hca_N_sq_d.mono (by omega : 3 * r - 2 * em ≤ 2 * ea)).mul hp
            ((DivP.nat_zero p hp _).sub hp (DivP.nat_zero p hp _))
        have h2 : DivP p (3 * r - 2 * em)
            ((((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 - ((M - 1 + a).choose a : ℚ) ^ 2) *
              ((M - 1).choose (m - a) : ℚ)) := by
          simpa [add_zero] using (hca_sq_diff.mono (by omega)).mul hp (DivP.nat_zero p hp _)
        have hsp : ((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 * ((N - 1).choose ((m - a) * p) : ℚ) -
            ((M - 1 + a).choose a : ℚ) ^ 2 * ((M - 1).choose (m - a) : ℚ) =
            ((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 *
              (((N - 1).choose ((m - a) * p) : ℚ) - ((M - 1).choose (m - a) : ℚ)) +
            (((N - 1 + a * p).choose (a * p) : ℚ) ^ 2 - ((M - 1 + a).choose a : ℚ) ^ 2) *
              ((M - 1).choose (m - a) : ℚ) := by ring
        rw [hsp]; exact h1.add hp h2
    simpa [zero_add] using hsign0.mul hp hinner
  have hndiv_part : DivP p (3 * r - 2 * defE p r m)
      (∑ j ∈ (𝒜            (m * p)).filter (fun j => ¬ p ∣ j),
        (-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ) *
          ((N - 1 + j).choose j : ℚ) ^ 2) := by
    rcases 𝒰                  m with rfl | hm0
    · simp; exact DivP.zero p _ hp
    · set em := defE p r m
      have hde_m := defE_le p r m
      set q := r - em
      have hq1 : 1 ≤ q := by omega
      have hq_le_r : q ≤ r := by omega
      have hpq_dvd : p ^ q ∣ m * p := by
        have h1 : p ^ (r - 1 - em) ∣ m := pow_sub_defE_dvd hp
        have h2 : q = (r - 1 - em) + 1 := by omega
        rw [h2, pow_succ]; exact 𝔨                     h1 p
      rcases hpq_dvd with ⟨B, hB⟩
      have hB_eq : m * p = B * p ^ q := by rw [hB, mul_comm]
      let g : ℕ → ℚ := fun j =>
        (-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ) *
          ((N + (j - 1)).choose (j - 1) : ℚ) ^ 2
      let f : ℕ → ℕ → ℚ := fun t a =>
        (-1 : ℚ) ^ (m * p / p ^ t - 1 - a) *
          ((n * p ^ (r - t) - 1).choose (m * p / p ^ t - 1 - a) : ℚ) *
          ((n * p ^ (r - t) + a).choose a : ℚ) ^ 2
      have hterm_eq : (∑ j ∈ (𝒜            (m * p)).filter (fun j => ¬ p ∣ j),
          (-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ) *
            ((N - 1 + j).choose j : ℚ) ^ 2) =
          (N : ℚ) ^ 2 * ∑ j ∈ (𝒜            (B * p ^ q)).filter (fun j => ¬ p ∣ j),
            g j * (((j : ℚ) ^ 2)⁻¹) := by
        rw [show (𝒜            (m * p)).filter (fun j => ¬ p ∣ j) =
          (𝒜            (B * p ^ q)).filter (fun j => ¬ p ∣ j) by rw [hB_eq]]
        rw [𝒳             ]
        refine 𝒬                rfl fun j hj => ?_
        simp only [𝒦                , 𝒞               ] at hj
        have hjpos : 0 < j := by
          rcases 𝒰                  j with rfl | hpos
          · exact absurd (dvd_zero p) hj.2
          · exact hpos
        have hmul : j * (N - 1 + j).choose j = N * (N + (j - 1)).choose (j - 1) := by
          have heq_arg : N - 1 + j = N + (j - 1) := by omega
          have h2 := 𝓔                        (N + (j - 1)) (j - 1)
          rw [𝒩                  hjpos, show N + (j - 1) - (j - 1) = N by omega] at h2
          rw [heq_arg]; linarith
        have hch : ((N - 1 + j).choose j : ℚ) = (N : ℚ) * ((N + (j - 1)).choose (j - 1) : ℚ) / (j : ℚ) := by
          have h1 : (j : ℚ) * ((N - 1 + j).choose j : ℚ) =
              (N : ℚ) * ((N + (j - 1)).choose (j - 1) : ℚ) := by exact_mod_cast hmul
          have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
          field_simp; linarith
        dsimp only [g]; rw [hch]; ring
      rw [hterm_eq]
      have hN2 : DivP p (2 * r) ((N : ℚ) ^ 2) := by
        have h1 : DivP p r (N : ℚ) := DivP.of_nat_dvd hp hN_dvd
        simpa [sq, two_mul] using h1.mul hp h1
      have hms : DivP p q (∑ j ∈ (𝒜            (B * p ^ q)).filter (fun j => ¬ p ∣ j),
          g j * (((j : ℚ) ^ 2)⁻¹)) := by
        refine multiscale_inv_sq_divP hp hp5 hq1 g f ?_ ?_ ?_
        · intro j hj hnd
          have hjmp : j < m * p := by rw [hB_eq]; exact hj
          have hdiv1 : (j - 1) / p = j / p := div_sub_one_of_not_dvd hp.pos hnd
          have hdiv2 : (m * p - j) / p = m - 1 - j / p := div_mul_sub_of_not_dvd hp.pos hnd hjmp
          dsimp only [g, f]
          rw [pow_one, 𝓚                  m hp.pos]
          have hc1 : DivP p q ((-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ) -
              (-1 : ℚ) ^ (m - 1 - j / p) * ((M - 1).choose (m - 1 - j / p) : ℚ)) := by
            have hmp_le_N : m * p ≤ N := by rw [hN_eq]; exact 𝒵                    p hm.le
            have hjpos : 0 < j := 𝓹                  fun h0 => hnd (by subst h0; exact dvd_zero p)
            have h := choose_sub_one_step hp (e := r) (M := M) (k := m * p - j)
              (by rwa [← hN_eq]) (by rw [← hN_eq]; omega)
            rw [hdiv2, ← hN_eq] at h; exact h.mono hq_le_r
          have hc2 : DivP p q (((N + (j - 1)).choose (j - 1) : ℚ) ^ 2 -
              ((M + j / p).choose (j / p) : ℚ) ^ 2) := by
            have h := choose_add_step hp (e := r) (M := M) (k := j - 1) (by rwa [← hN_eq])
            rw [hdiv1, ← hN_eq] at h
            exact DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) (h.mono hq_le_r)
          have ha1_0 : DivP p 0 ((-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ)) := by
            simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℤ))
          have hb2_0 : DivP p 0 (((M + j / p).choose (j / p) : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          exact DivP.prod_congr_2 hp ha1_0 hb2_0 hc1 hc2
        · intro t ht1 htq a ha
          dsimp only [f]
          set Mt := n * p ^ (r - (t + 1))
          have hNt : n * p ^ (r - t) = Mt * p := by
            dsimp only [Mt]
            have : r - t = (r - (t + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          have hdiv_t : p ^ (q - t) ∣ Mt * p := by
            rw [← hNt]; exact (𝓐               p (by omega : q - t ≤ r - t)).trans (dvd_mul_left _ n)
          have hmp_div : m * p / p ^ t = B * p ^ (q - t) := by
            rw [hB_eq, show p ^ q = p ^ (q - t) * p ^ t by rw [← pow_add, 𝒩                  htq.le],
              ← mul_assoc, 𝓚                  _ (𝒻           hp.pos)]
          have hmp_div1 : m * p / p ^ (t + 1) = (m * p / p ^ t) / p := by
            rw [pow_succ, ← 𝔂                     ]
          have hmp_mul : m * p / p ^ t = (m * p / p ^ (t + 1)) * p := by
            rw [hmp_div1, hmp_div, show q - t = (q - (t + 1)) + 1 by omega, pow_succ,
              ← mul_assoc, 𝓚                  _ hp.pos]
          have hsub_lt : m * p / p ^ t - 1 - a < Mt * p := by
            rw [← hNt]
            have hle_m : m * p / p ^ t ≤ n * p ^ (r - t) := by
              rw [hmp_div]
              have h1 : B * p ^ q ≤ n * p ^ r := by
                change B * p ^ q ≤ N
                rw [← hB_eq, hN_eq]; exact 𝒵                    p hm.le
              have h2 : B * p ^ (q - t) * p ^ t ≤ n * p ^ (r - t) * p ^ t := by
                have e1 : B * p ^ (q - t) * p ^ t = B * p ^ q := by
                  rw [mul_assoc, ← pow_add, 𝒩                  htq.le]
                have e2 : n * p ^ (r - t) * p ^ t = n * p ^ r := by
                  rw [mul_assoc, ← pow_add, 𝒩                  (by omega : t ≤ r)]
                rw [e1, e2]; exact h1
              exact 𝔙                          h2 (𝒻           hp.pos)
            have : 1 ≤ m * p / p ^ t := by rw [hmp_div]; omega
            omega
          have hsub_div : (m * p / p ^ t - 1 - a) / p = m * p / p ^ (t + 1) - 1 - a / p := by
            rw [hmp_mul]
            exact div_mul_sub_one_sub hp.pos (by rw [← hmp_mul, hmp_div]; exact ha)
          have hc1 : DivP p (q - t)
              ((-1 : ℚ) ^ (m * p / p ^ t - 1 - a) *
                  ((n * p ^ (r - t) - 1).choose (m * p / p ^ t - 1 - a) : ℚ) -
                (-1 : ℚ) ^ (m * p / p ^ (t + 1) - 1 - a / p) *
                  ((Mt - 1).choose (m * p / p ^ (t + 1) - 1 - a / p) : ℚ)) := by
            rw [hNt, ← hsub_div]; exact choose_sub_one_step hp hdiv_t hsub_lt
          have hc2 : DivP p (q - t)
              (((n * p ^ (r - t) + a).choose a : ℚ) ^ 2 - ((Mt + a / p).choose (a / p) : ℚ) ^ 2) := by
            rw [hNt]
            exact DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _)
              (choose_add_step hp hdiv_t)
          have ha1_0 : DivP p 0
              ((-1 : ℚ) ^ (m * p / p ^ t - 1 - a) *
                ((n * p ^ (r - t) - 1).choose (m * p / p ^ t - 1 - a) : ℚ)) := by
            simpa using DivP.int_zero p hp
              ((-1 : ℤ) ^ (m * p / p ^ t - 1 - a) *
                ((n * p ^ (r - t) - 1).choose (m * p / p ^ t - 1 - a) : ℤ))
          have hb2_0 : DivP p 0 (((Mt + a / p).choose (a / p) : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          exact DivP.prod_congr_2 hp ha1_0 hb2_0 hc1 hc2
        · intro a _
          dsimp only [f]
          have h1 : DivP p 0
              ((-1 : ℚ) ^ (m * p / p ^ q - 1 - a) *
                ((n * p ^ (r - q) - 1).choose (m * p / p ^ q - 1 - a) : ℚ)) := by
            simpa using DivP.int_zero p hp
              ((-1 : ℤ) ^ (m * p / p ^ q - 1 - a) *
                ((n * p ^ (r - q) - 1).choose (m * p / p ^ q - 1 - a) : ℤ))
          have h2 : DivP p 0 (((n * p ^ (r - q) + a).choose a : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          simpa [add_zero] using h1.mul hp h2
      have htot := hN2.mul hp hms
      exact htot.mono (by omega : 3 * r - 2 * em ≤ 2 * r + q)
  have hrew : ((∑ a ∈ 𝒜            (m + 1),
        (-1 : ℚ) ^ (m * p - a * p) * ((N - 1).choose (m * p - a * p) : ℚ) *
          ((N - 1 + a * p).choose (a * p) : ℚ) ^ 2) +
      (∑ j ∈ (𝒜            (m * p)).filter (fun j => ¬ p ∣ j),
        (-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ) *
          ((N - 1 + j).choose j : ℚ) ^ 2)) -
      (∑ a ∈ 𝒜            (m + 1),
        (-1 : ℚ) ^ (m - a) * ((M - 1).choose (m - a) : ℚ) * ((M - 1 + a).choose a : ℚ) ^ 2) =
      ((∑ a ∈ 𝒜            (m + 1),
          (-1 : ℚ) ^ (m * p - a * p) * ((N - 1).choose (m * p - a * p) : ℚ) *
            ((N - 1 + a * p).choose (a * p) : ℚ) ^ 2) -
        (∑ a ∈ 𝒜            (m + 1),
          (-1 : ℚ) ^ (m - a) * ((M - 1).choose (m - a) : ℚ) * ((M - 1 + a).choose a : ℚ) ^ 2)) +
      (∑ j ∈ (𝒜            (m * p)).filter (fun j => ¬ p ∣ j),
        (-1 : ℚ) ^ (m * p - j) * ((N - 1).choose (m * p - j) : ℚ) *
          ((N - 1 + j).choose j : ℚ) ^ 2) := by ring
  rw [hrew]; exact hdiv_part.add hp hndiv_part

private lemma half1_supercong {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    DivP p (3 * r) ((a (n * p ^ r) : ℚ) - (a (n * p ^ (r - 1)) : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hMpos : 1 ≤ M := 𝒷           hn (𝒻           hp.pos)
  have hNpos : 1 ≤ N := by rw [hN_eq]; exact 𝒷           hMpos hp.pos
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hN_dvd : p ^ r ∣ N := dvd_mul_left _ n
  unfold a; push_cast
  rw [hN_eq, sum_range_p_split p M hp, ← hN_eq]
  have hdiv_part : DivP p (3 * r)
      ((∑ m ∈ 𝒜            (M + 1),
          (N.choose (m * p) : ℚ) ^ 2 * ((N + m * p).choose (m * p) : ℚ) ^ 2 * (T N (m * p) : ℚ)) -
        ∑ m ∈ 𝒜            (M + 1),
          (M.choose m : ℚ) ^ 2 * ((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ)) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun m hm => ?_
    rw [𝒞               ] at hm
    have hm' : m ≤ M := by omega
    set em := defE p r m
    have hde_m := defE_le p r m
    have hc1_d : DivP p em (M.choose m : ℚ) := choose_divP_defE hp hM_dvd hm'
    have hc1_diff : DivP p (3 * r - em) ((N.choose (m * p) : ℚ) - (M.choose m : ℚ)) := by
      rw [hN_eq]; exact choose_mul_p_diff_e hp hp5 hr hM_dvd hm'
    have hc1_N_d : DivP p em (N.choose (m * p) : ℚ) := by
      have : (N.choose (m * p) : ℚ) = ((N.choose (m * p) : ℚ) - (M.choose m : ℚ)) + (M.choose m : ℚ) := by ring
      rw [this]; exact (hc1_diff.mono (by omega : em ≤ 3 * r - em)).add hp hc1_d
    have hc1_sq_diff : DivP p (3 * r) ((N.choose (m * p) : ℚ) ^ 2 - (M.choose m : ℚ) ^ 2) := by
      have h := DivP.mul_pow_sub_pow hp hc1_N_d hc1_d hc1_diff
      exact h.mono (by omega : 3 * r ≤ 3 * r - em + em)
    have hc1_N_sq_d : DivP p (2 * em) ((N.choose (m * p) : ℚ) ^ 2) := by
      simpa [sq, two_mul] using hc1_N_d.mul hp hc1_N_d
    have hc2_diff : DivP p (3 * r - 2 * em) (((N + m * p).choose (m * p) : ℚ) - ((M + m).choose m : ℚ)) := by
      rw [hN_eq, ← add_mul]; exact choose_add_mul_p_diff_e hp hp5 hr hMpos hM_dvd
    have hc2_sq_diff := DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hc2_diff
    have hT_diff : DivP p (3 * r - 2 * em) ((T N (m * p) : ℚ) - (T M (m) : ℚ)) :=
      T_mul_p_diff hp hp5 hn hr hm'
    have h2T_diff : DivP p (3 * r - 2 * em)
        (((N + m * p).choose (m * p) : ℚ) ^ 2 * (T N (m * p) : ℚ) -
          ((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ)) :=
      DivP.prod_congr_2 hp
        (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
        (DivP.int_zero p hp _) hc2_sq_diff hT_diff
    have hassoc : (N.choose (m * p) : ℚ) ^ 2 * ((N + m * p).choose (m * p) : ℚ) ^ 2 * (T N (m * p) : ℚ) -
        (M.choose m : ℚ) ^ 2 * ((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ) =
        (N.choose (m * p) : ℚ) ^ 2 * (((N + m * p).choose (m * p) : ℚ) ^ 2 * (T N (m * p) : ℚ)) -
        (M.choose m : ℚ) ^ 2 * (((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ)) := by ring
    rw [hassoc]
    have hM2_0 : DivP p 0 (((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ)) := by
      have h1 : DivP p 0 (((M + m).choose m : ℚ) ^ 2) := by
        simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
      simpa [add_zero] using h1.mul hp (DivP.int_zero p hp _)
    exact DivP.prod_congr_weighted hp hc1_N_sq_d hM2_0 hc1_sq_diff h2T_diff (by omega : 2 * em ≤ 3 * r)
  have hndiv_part : DivP p (3 * r)
      (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        (N.choose k : ℚ) ^ 2 * ((N + k).choose k : ℚ) ^ 2 * (T N (k) : ℚ)) := by
    let g : ℕ → ℚ := fun k =>
      ((N - 1).choose (k - 1) : ℚ) ^ 2 * ((N + k).choose k : ℚ) ^ 2 * (T N (k) : ℚ)
    let f : ℕ → ℕ → ℚ := fun t a =>
      ((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 * ((n * p ^ (r - t) + a).choose a : ℚ) ^ 2 *
        (T (n * p ^ (r - t)) a : ℚ)
    have hterm_eq : (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        (N.choose k : ℚ) ^ 2 * ((N + k).choose k : ℚ) ^ 2 * (T N (k) : ℚ)) =
        (N : ℚ) ^ 2 * ∑ k ∈ (𝒜            (n * p ^ r)).filter (fun k => ¬ p ∣ k),
          g k * (((k : ℚ) ^ 2)⁻¹) := by
      rw [𝒳             ]
      refine 𝒬                rfl fun k hk => ?_
      simp only [𝒦                , 𝒞               ] at hk
      have hkpos : 0 < k := by
        rcases 𝒰                  k with rfl | hpos
        · exact absurd (dvd_zero p) hk.2
        · exact hpos
      have hmul : k * N.choose k = N * (N - 1).choose (k - 1) := by
        have h1 := choose_mul_succ_left (N - 1) (k - 1)
        rw [𝒩                  hNpos, 𝒩                  hkpos] at h1
        linarith
      have hch : (N.choose k : ℚ) = (N : ℚ) * ((N - 1).choose (k - 1) : ℚ) / (k : ℚ) := by
        have h1 : (k : ℚ) * (N.choose k : ℚ) = (N : ℚ) * ((N - 1).choose (k - 1) : ℚ) := by
          exact_mod_cast hmul
        have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast hkpos.ne'
        field_simp; linarith
      dsimp only [g]; rw [hch]; ring
    rw [hterm_eq]
    have hN2 : DivP p (2 * r) ((N : ℚ) ^ 2) := by
      have h1 : DivP p r (N : ℚ) := DivP.of_nat_dvd hp hN_dvd
      simpa [sq, two_mul] using h1.mul hp h1
    have hms : DivP p r (∑ k ∈ (𝒜            (n * p ^ r)).filter (fun k => ¬ p ∣ k),
        g k * (((k : ℚ) ^ 2)⁻¹)) := by
      refine multiscale_inv_sq_divP hp hp5 hr g f ?_ ?_ ?_
      · intro k hk hnd
        have hdiv1 : (k - 1) / p = k / p := div_sub_one_of_not_dvd hp.pos hnd
        dsimp only [g, f]
        have hc1 : DivP p r (((N - 1).choose (k - 1) : ℚ) ^ 2 - ((M - 1).choose (k / p) : ℚ) ^ 2) := by
          have h := choose_sub_one_sq_step hp (e := r) (M := M) (k := k - 1)
            (by rwa [← hN_eq]) (by rw [← hN_eq]; omega)
          rwa [hdiv1, ← hN_eq] at h
        have hc2 : DivP p r (((N + k).choose k : ℚ) ^ 2 - ((M + k / p).choose (k / p) : ℚ) ^ 2) := by
          have h := choose_add_step hp (e := r) (M := M) (k := k) (by rwa [← hN_eq])
          rw [← hN_eq] at h
          exact DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) h
        have hT : DivP p r ((T N k : ℚ) - (T M (k / p) : ℚ)) := by
            rw [hN_eq]; exact T_step hp hp5 hr (by rwa [← hN_eq]) (by rw [← hN_eq]; omega)
        have h12 := DivP.prod_congr_2 hp
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          hc1 hc2
        have ha12_0 : DivP p 0 (((N - 1).choose (k - 1) : ℚ) ^ 2 * ((N + k).choose k : ℚ) ^ 2) := by
          have h1 : DivP p 0 (((N - 1).choose (k - 1) : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          have h2 : DivP p 0 (((N + k).choose k : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          simpa [add_zero] using h1.mul hp h2
        exact DivP.prod_congr_2 hp ha12_0 (DivP.int_zero p hp _) h12 hT
      · intro t ht1 htr a ha
        dsimp only [f]
        set Mt := n * p ^ (r - (t + 1))
        have hNt : n * p ^ (r - t) = Mt * p := by
          dsimp only [Mt]
          have : r - t = (r - (t + 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        have hdiv_t : p ^ (r - t) ∣ Mt * p := by rw [← hNt]; exact dvd_mul_left _ n
        have ha_lt : a < Mt * p := by rw [← hNt]; exact ha
        have hc1 : DivP p (r - t)
            (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 - ((Mt - 1).choose (a / p) : ℚ) ^ 2) := by
          rw [hNt]; exact choose_sub_one_sq_step hp hdiv_t ha_lt
        have hc2 : DivP p (r - t)
            (((n * p ^ (r - t) + a).choose a : ℚ) ^ 2 - ((Mt + a / p).choose (a / p) : ℚ) ^ 2) := by
          rw [hNt]
          exact DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _)
            (choose_add_step hp hdiv_t)
        have hT : DivP p (r - t) ((T (n * p ^ (r - t)) a : ℚ) - (T Mt (a / p) : ℚ)) := by
            rw [hNt]; exact T_step hp hp5 (by omega) hdiv_t ha_lt.le
        have h12 := DivP.prod_congr_2 hp
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          hc1 hc2
        have ha12_0 : DivP p 0
            (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 * ((n * p ^ (r - t) + a).choose a : ℚ) ^ 2) := by
          have h1 : DivP p 0 (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          have h2 : DivP p 0 (((n * p ^ (r - t) + a).choose a : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          simpa [add_zero] using h1.mul hp h2
        exact DivP.prod_congr_2 hp ha12_0 (DivP.int_zero p hp _) h12 hT
      · intro a _
        dsimp only [f]
        have h1 : DivP p 0 (((n * p ^ (r - r) - 1).choose a : ℚ) ^ 2) := by
          simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
        have h2 : DivP p 0 (((n * p ^ (r - r) + a).choose a : ℚ) ^ 2) := by
          simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
        simpa [add_zero] using (h1.mul hp h2).mul hp (DivP.int_zero p hp _)
    have htot := hN2.mul hp hms
    rwa [show 2 * r + r = 3 * r by ring] at htot
  have hrew : ((∑ m ∈ 𝒜            (M + 1),
        (N.choose (m * p) : ℚ) ^ 2 * ((N + m * p).choose (m * p) : ℚ) ^ 2 * (T N (m * p) : ℚ)) +
      (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        (N.choose k : ℚ) ^ 2 * ((N + k).choose k : ℚ) ^ 2 * (T N (k) : ℚ))) -
      (∑ m ∈ 𝒜            (M + 1),
        (M.choose m : ℚ) ^ 2 * ((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ)) =
      ((∑ m ∈ 𝒜            (M + 1),
          (N.choose (m * p) : ℚ) ^ 2 * ((N + m * p).choose (m * p) : ℚ) ^ 2 * (T N (m * p) : ℚ)) -
        (∑ m ∈ 𝒜            (M + 1),
          (M.choose m : ℚ) ^ 2 * ((M + m).choose m : ℚ) ^ 2 * (T M (m) : ℚ))) +
      (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        (N.choose k : ℚ) ^ 2 * ((N + k).choose k : ℚ) ^ 2 * (T N (k) : ℚ)) := by ring
  rw [hrew]; exact hdiv_part.add hp hndiv_part

private lemma half2_supercong {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    DivP p (3 * r) ((a (n * p ^ r - 1) : ℚ) - (a (n * p ^ (r - 1) - 1) : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hMpos : 1 ≤ M := 𝒷           hn (𝒻           hp.pos)
  have hNpos : 1 ≤ N := by rw [hN_eq]; exact 𝒷           hMpos hp.pos
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hN_dvd : p ^ r ∣ N := dvd_mul_left _ n
  unfold a; push_cast
  rw [𝒩                  hNpos, 𝒩                  hMpos]
  rw [← 𝓈                                    (𝒜            N) (fun k => p ∣ k)]
  have hdiv_eq : (∑ k ∈ (𝒜            N).filter (fun k => p ∣ k),
      ((N - 1).choose k : ℚ) ^ 2 * ((N - 1 + k).choose k : ℚ) ^ 2 * (T (N - 1) (k) : ℚ)) =
      ∑ m ∈ 𝒜            M,
        ((N - 1).choose (m * p) : ℚ) ^ 2 * ((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 *
          (T (N - 1) (m * p) : ℚ) := by
    symm
    refine 𝓌               (fun m => m * p) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [𝒞               , 𝒦                ] at hm ⊢
      exact ⟨by rw [hN_eq]; exact Nat.mul_lt_mul_of_pos_right hm hp.pos, dvd_mul_left p m⟩
    · intro a _ b _ hab; exact 𝓍                          hp.pos hab
    · intro k hk
      simp only [𝒪             , 𝒦                , 𝒞               ] at hk
      rcases hk.2 with ⟨m, rfl⟩
      refine ⟨m, ?_, by ring⟩
      simp only [𝒪             , 𝒞               ]
      rw [hN_eq] at hk; exact (Nat.mul_lt_mul_right hp.pos).mp (by linarith [hk.1])
    · intro _ _; rfl
  rw [hdiv_eq]
  have hdiv_part : DivP p (3 * r)
      ((∑ m ∈ 𝒜            M,
          ((N - 1).choose (m * p) : ℚ) ^ 2 * ((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 *
            (T (N - 1) (m * p) : ℚ)) -
        ∑ m ∈ 𝒜            M,
          ((M - 1).choose m : ℚ) ^ 2 * ((M - 1 + m).choose m : ℚ) ^ 2 *
            (T (M - 1) (m) : ℚ)) := by
    rw [← 𝒹                     ]
    refine DivP.sum hp _ _ fun m hm => ?_
    rw [𝒞               ] at hm
    set em := defE p r m
    have hde_m := defE_le p r m
    have hc2_d : DivP p em ((M - 1 + m).choose m : ℚ) := choose_sub_one_add_divP_defE hp hMpos hM_dvd
    have hc2_diff : DivP p (3 * r - em)
        (((N - 1 + m * p).choose (m * p) : ℚ) - ((M - 1 + m).choose m : ℚ)) := by
      rw [hN_eq]; exact choose_sub_one_add_mul_p_diff_e hp hp5 hr hMpos hM_dvd
    have hc2_N_d : DivP p em ((N - 1 + m * p).choose (m * p) : ℚ) := by
      have : ((N - 1 + m * p).choose (m * p) : ℚ) =
          (((N - 1 + m * p).choose (m * p) : ℚ) - ((M - 1 + m).choose m : ℚ)) +
            ((M - 1 + m).choose m : ℚ) := by ring
      rw [this]; exact (hc2_diff.mono (by omega : em ≤ 3 * r - em)).add hp hc2_d
    have hc2_sq_diff : DivP p (3 * r)
        (((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 - ((M - 1 + m).choose m : ℚ) ^ 2) := by
      have h := DivP.mul_pow_sub_pow hp hc2_N_d hc2_d hc2_diff
      exact h.mono (by omega : 3 * r ≤ 3 * r - em + em)
    have hc2_N_sq_d : DivP p (2 * em) (((N - 1 + m * p).choose (m * p) : ℚ) ^ 2) := by
      simpa [sq, two_mul] using hc2_N_d.mul hp hc2_N_d
    have hc1_diff : DivP p (3 * r - 2 * em)
        (((N - 1).choose (m * p) : ℚ) - ((M - 1).choose m : ℚ)) := by
      rw [hN_eq]; exact choose_sub_one_mul_p_diff_e hp hp5 hr hM_dvd hm
    have hc1_sq_diff := DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) hc1_diff
    have hT_diff : DivP p (3 * r - 2 * em)
        ((T (N - 1) (m * p) : ℚ) - (T (M - 1) (m) : ℚ)) :=
      T_sub_one_mul_p_diff hp hp5 hn hr hm
    have h1T_diff : DivP p (3 * r - 2 * em)
        (((N - 1).choose (m * p) : ℚ) ^ 2 * (T (N - 1) (m * p) : ℚ) -
          ((M - 1).choose m : ℚ) ^ 2 * (T (M - 1) (m) : ℚ)) :=
      DivP.prod_congr_2 hp
        (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
        (DivP.int_zero p hp _) hc1_sq_diff hT_diff
    have hrearr : ((N - 1).choose (m * p) : ℚ) ^ 2 * ((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 *
          (T (N - 1) (m * p) : ℚ) -
        ((M - 1).choose m : ℚ) ^ 2 * ((M - 1 + m).choose m : ℚ) ^ 2 *
          (T (M - 1) (m) : ℚ) =
        ((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 *
          (((N - 1).choose (m * p) : ℚ) ^ 2 * (T (N - 1) (m * p) : ℚ)) -
        ((M - 1 + m).choose m : ℚ) ^ 2 *
          (((M - 1).choose m : ℚ) ^ 2 * (T (M - 1) (m) : ℚ)) := by ring
    rw [hrearr]
    have hM1_0 : DivP p 0 (((M - 1).choose m : ℚ) ^ 2 * (T (M - 1) (m) : ℚ)) := by
      have h1 : DivP p 0 (((M - 1).choose m : ℚ) ^ 2) := by
        simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
      simpa [add_zero] using h1.mul hp (DivP.int_zero p hp _)
    exact DivP.prod_congr_weighted hp hc2_N_sq_d hM1_0 hc2_sq_diff h1T_diff (by omega : 2 * em ≤ 3 * r)
  have hndiv_part : DivP p (3 * r)
      (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        ((N - 1).choose k : ℚ) ^ 2 * ((N - 1 + k).choose k : ℚ) ^ 2 * (T (N - 1) (k) : ℚ)) := by
    let g : ℕ → ℚ := fun k =>
      ((N - 1).choose k : ℚ) ^ 2 * ((N + (k - 1)).choose (k - 1) : ℚ) ^ 2 * (T (N - 1) (k) : ℚ)
    let f : ℕ → ℕ → ℚ := fun t a =>
      ((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 * ((n * p ^ (r - t) + a).choose a : ℚ) ^ 2 *
        (T (n * p ^ (r - t) - 1) a : ℚ)
    have hterm_eq : (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        ((N - 1).choose k : ℚ) ^ 2 * ((N - 1 + k).choose k : ℚ) ^ 2 * (T (N - 1) (k) : ℚ)) =
        (N : ℚ) ^ 2 * ∑ k ∈ (𝒜            (n * p ^ r)).filter (fun k => ¬ p ∣ k),
          g k * (((k : ℚ) ^ 2)⁻¹) := by
      rw [𝒳             ]
      refine 𝒬                rfl fun k hk => ?_
      simp only [𝒦                , 𝒞               ] at hk
      have hkpos : 0 < k := by
        rcases 𝒰                  k with rfl | hpos
        · exact absurd (dvd_zero p) hk.2
        · exact hpos
      have hmul : k * (N - 1 + k).choose k = N * (N + (k - 1)).choose (k - 1) := by
        have heq_arg : N - 1 + k = N + (k - 1) := by omega
        have h2 := 𝓔                        (N + (k - 1)) (k - 1)
        rw [𝒩                  hkpos, show N + (k - 1) - (k - 1) = N by omega] at h2
        rw [heq_arg]; linarith
      have hch : ((N - 1 + k).choose k : ℚ) = (N : ℚ) * ((N + (k - 1)).choose (k - 1) : ℚ) / (k : ℚ) := by
        have h1 : (k : ℚ) * ((N - 1 + k).choose k : ℚ) =
            (N : ℚ) * ((N + (k - 1)).choose (k - 1) : ℚ) := by exact_mod_cast hmul
        have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast hkpos.ne'
        field_simp; linarith
      dsimp only [g]; rw [hch]; ring
    rw [hterm_eq]
    have hN2 : DivP p (2 * r) ((N : ℚ) ^ 2) := by
      have h1 : DivP p r (N : ℚ) := DivP.of_nat_dvd hp hN_dvd
      simpa [sq, two_mul] using h1.mul hp h1
    have hms : DivP p r (∑ k ∈ (𝒜            (n * p ^ r)).filter (fun k => ¬ p ∣ k),
        g k * (((k : ℚ) ^ 2)⁻¹)) := by
      refine multiscale_inv_sq_divP hp hp5 hr g f ?_ ?_ ?_
      · intro k hk hnd
        have hdiv1 : (k - 1) / p = k / p := div_sub_one_of_not_dvd hp.pos hnd
        dsimp only [g, f]
        have hc1 : DivP p r (((N - 1).choose k : ℚ) ^ 2 - ((M - 1).choose (k / p) : ℚ) ^ 2) := by
          have h := choose_sub_one_sq_step hp (e := r) (M := M) (k := k)
            (by rwa [← hN_eq]) (by rw [← hN_eq]; exact hk)
          rwa [← hN_eq] at h
        have hc2 : DivP p r (((N + (k - 1)).choose (k - 1) : ℚ) ^ 2 - ((M + k / p).choose (k / p) : ℚ) ^ 2) := by
          have h := choose_add_step hp (e := r) (M := M) (k := k - 1) (by rwa [← hN_eq])
          rw [hdiv1, ← hN_eq] at h
          exact DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _) h
        have hT : DivP p r ((T (N - 1) k : ℚ) - (T (M - 1) (k / p) : ℚ)) := by
            rw [hN_eq]; exact T_sub_one_step hp hp5 hr hMpos (by rwa [← hN_eq]) (by rw [← hN_eq]; omega)
        have h12 := DivP.prod_congr_2 hp
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          hc1 hc2
        have ha12_0 : DivP p 0 (((N - 1).choose k : ℚ) ^ 2 * ((N + (k - 1)).choose (k - 1) : ℚ) ^ 2) := by
          have h1 : DivP p 0 (((N - 1).choose k : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          have h2 : DivP p 0 (((N + (k - 1)).choose (k - 1) : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          simpa [add_zero] using h1.mul hp h2
        exact DivP.prod_congr_2 hp ha12_0 (DivP.int_zero p hp _) h12 hT
      · intro t ht1 htr a ha
        dsimp only [f]
        set Mt := n * p ^ (r - (t + 1))
        have hMt_pos : 1 ≤ Mt := 𝒷           hn (𝒻           hp.pos)
        have hNt : n * p ^ (r - t) = Mt * p := by
          dsimp only [Mt]
          have : r - t = (r - (t + 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        have hdiv_t : p ^ (r - t) ∣ Mt * p := by rw [← hNt]; exact dvd_mul_left _ n
        have ha_lt : a < Mt * p := by rw [← hNt]; exact ha
        have hc1 : DivP p (r - t)
            (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 - ((Mt - 1).choose (a / p) : ℚ) ^ 2) := by
          rw [hNt]; exact choose_sub_one_sq_step hp hdiv_t ha_lt
        have hc2 : DivP p (r - t)
            (((n * p ^ (r - t) + a).choose a : ℚ) ^ 2 - ((Mt + a / p).choose (a / p) : ℚ) ^ 2) := by
          rw [hNt]
          exact DivP.sq_congr hp (DivP.nat_zero p hp _) (DivP.nat_zero p hp _)
            (choose_add_step hp hdiv_t)
        have hT : DivP p (r - t) ((T (n * p ^ (r - t) - 1) a : ℚ) - (T (Mt - 1) (a / p) : ℚ)) := by
            rw [hNt]; exact T_sub_one_step hp hp5 (by omega) hMt_pos hdiv_t ha_lt
        have h12 := DivP.prod_congr_2 hp
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          (by simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _))
          hc1 hc2
        have ha12_0 : DivP p 0
            (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2 * ((n * p ^ (r - t) + a).choose a : ℚ) ^ 2) := by
          have h1 : DivP p 0 (((n * p ^ (r - t) - 1).choose a : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          have h2 : DivP p 0 (((n * p ^ (r - t) + a).choose a : ℚ) ^ 2) := by
            simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
          simpa [add_zero] using h1.mul hp h2
        exact DivP.prod_congr_2 hp ha12_0 (DivP.int_zero p hp _) h12 hT
      · intro a _
        dsimp only [f]
        have h1 : DivP p 0 (((n * p ^ (r - r) - 1).choose a : ℚ) ^ 2) := by
          simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
        have h2 : DivP p 0 (((n * p ^ (r - r) + a).choose a : ℚ) ^ 2) := by
          simpa [sq] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
        simpa [add_zero] using (h1.mul hp h2).mul hp (DivP.int_zero p hp _)
    have htot := hN2.mul hp hms
    rwa [show 2 * r + r = 3 * r by ring] at htot
  have hrew : ((∑ m ∈ 𝒜            M,
        ((N - 1).choose (m * p) : ℚ) ^ 2 * ((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 *
          (T (N - 1) (m * p) : ℚ)) +
      (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        ((N - 1).choose k : ℚ) ^ 2 * ((N - 1 + k).choose k : ℚ) ^ 2 * (T (N - 1) (k) : ℚ))) -
      (∑ m ∈ 𝒜            M,
        ((M - 1).choose m : ℚ) ^ 2 * ((M - 1 + m).choose m : ℚ) ^ 2 *
          (T (M - 1) (m) : ℚ)) =
      ((∑ m ∈ 𝒜            M,
          ((N - 1).choose (m * p) : ℚ) ^ 2 * ((N - 1 + m * p).choose (m * p) : ℚ) ^ 2 *
            (T (N - 1) (m * p) : ℚ)) -
        (∑ m ∈ 𝒜            M,
          ((M - 1).choose m : ℚ) ^ 2 * ((M - 1 + m).choose m : ℚ) ^ 2 *
            (T (M - 1) (m) : ℚ))) +
      (∑ k ∈ (𝒜            N).filter (fun k => ¬ p ∣ k),
        ((N - 1).choose k : ℚ) ^ 2 * ((N - 1 + k).choose k : ℚ) ^ 2 * (T (N - 1) (k) : ℚ)) := by ring
  rw [hrew]; exact hdiv_part.add hp hndiv_part

private theorem main_proved : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] ∧
    a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [ZMOD (p : ℤ) ^ (3 * r)] := by
  intro p n r hp hp5 hn hr
  have hto_zmod : ∀ x y : ℤ, DivP p (3 * r) ((x : ℚ) - (y : ℚ)) →
      x ≡ y [ZMOD (p : ℤ) ^ (3 * r)] := by
    intro x y h
    have hd : ((p : ℤ) ^ (3 * r)) ∣ (x - y) := DivP.to_int_dvd hp (by push_cast; exact h)
    rw [𝔶                ]
    have : y - x = -(x - y) := by ring
    rw [this]; exact dvd_neg.mpr hd
  exact ⟨hto_zmod _ _ (half1_supercong hp hp5 hn hr), hto_zmod _ _ (half2_supercong hp hp5 hn hr)⟩

end Proof

end OMA.S_oeis_a376463

theorem OMA.solution : type_of% @OMA.S_oeis_a376463.main :=
  OMA.S_oeis_a376463.Proof.main_proved
