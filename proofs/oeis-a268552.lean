import OMAStatements.S_oeis_a268552
open Finset renaming range → 𝒞,mem_range → 𝒢,mem_Icc → 𝒩,Icc → 𝒪,sum_congr → 𝒰,sum_eq_single → 𝒴,mem_coe → 𝒸,mul_sum → 𝒿,mem_insert_of_mem → 𝓂,sum_eq_zero → 𝓇,prod_insert → 𝓈,sum_mul → 𝓍,mem_filter → 𝓏,Ico → 𝓐,mem_product → 𝓑,mem_insert_self → 𝓒,induction_on → 𝓘,sum_sub_distrib → 𝓛,sum_range_succ → 𝓠,sum_nbij → 𝓥,mem_insert → 𝓫,prod_mul_distrib → 𝓮,sum_range_succ' → 𝓰,sum_comm → 𝓱,mem_Ico → 𝓸,sum_filter_add_sum_filter_not → 𝓺,sum_insert → 𝓿,mem_sigma → 𝔅,disjoint_left → 𝔟,prod_product → 𝔥,sum_product → 𝔦,fold_max_le → 𝔧,prod_union → 𝔪,sum_empty → 𝔫,prod_nbij → 𝔬,mem_union → 𝔭,sum_union → 𝕜,sum_subset → 𝕝,sum_sigma' → 𝕞,sum_mul_sum → 𝕟,sum_add_distrib → 𝕠,range_zero → 𝕡,range_mono → 𝕢,prod_range_succ → 𝕣,prod_empty → 𝕤,prod_congr → 𝕥,mem_univ → 𝕦
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝓣
open Function renaming Injective → 𝔞
open Int renaming negSucc → 𝔩,modEq_iff_dvd → 𝔱,negSucc_eq → 𝔳,ofNat_dvd → 𝔴
open MvPolynomial renaming X → 𝒜,coeff → 𝒥,coeff_X_mul' → 𝒦,coeff_X_mul → 𝒬,C → 𝒲,monomial → 𝒹,coeff_add → 𝒻,coeff_sum → 𝒽,rename → 𝓃,coeff_monomial → 𝓋,X_pow_eq_monomial → 𝓚,coeff_rename_mapDomain → 𝓲,coeff_rename_eq_zero → 𝓶,C_mul_monomial → 𝓼,monomial_mul → 𝔄,coeff_one → 𝔉,coeff_mul → 𝔸,coeff_C_mul → 𝔹
open Nat renaming factorial_ne_zero → 𝒱,not_dvd_of_pos_of_lt → 𝒵,sub_add_cancel → 𝒶,choose_mul_factorial_mul_factorial → 𝓀,mul_pos → 𝓌,factorial_succ → 𝓓,zero_le → 𝓖,cast_one → 𝓜,cast_mul → 𝓩,pos_of_ne_zero → 𝓪,one_pos → 𝓬,add_sub_of_le → 𝓭,choose_eq_zero_of_lt → 𝓯,choose_symm → 𝓷,le_of_dvd → 𝓽,cast_zero → 𝓾,eq_zero_or_pos → 𝔀,cast_sub → 𝔇,pow_pos → 𝔊,choose_pos → 𝔐,prime_dvd_prime_iff_eq → 𝔔,eq_of_mul_eq_mul_right → 𝔖,add_one_mul_choose_eq → 𝔘,strong_induction_on → 𝔜,succ_pos → 𝔡,cast_add → 𝔢,add_comm → 𝔣,mul_mod → 𝔨,factorial_zero → 𝔮,cast_injective → 𝔯,factorial_pos → 𝔰,mod_eq_of_lt → 𝔲,zero_add → 𝔵,sub_self → 𝔶,sub_mul → 𝔷,mod_lt → 𝔾
open Polynomial renaming X → 𝒯,eval_finsetSum → 𝒳,eval_monomial → 𝒷,C → 𝒾,derivative → 𝓁,finsetSum_coeff → 𝓅,monomial → 𝓆,coeff_one → 𝓉,coeff_add → 𝓊,eval_comp → 𝓎,coeff_sub → 𝓔,coeff_X → 𝓗,coeff_C_mul → 𝓙,eval_add → 𝓢,coeff_monomial → 𝓦,eval_X → 𝓧,monomial_comp → 𝓨,sum_comp → 𝓳,eval_sub → 𝓴,eval_mul → 𝓵,coeff_zero_eq_eval_zero → 𝓹,derivative_monomial → 𝓻,natDegree_sum_le → 𝔁,coeff_derivative → 𝔂,coeff_X_pow_mul' → 𝔃,coeff_X_pow → 𝔍,coeff_X_mul → 𝔎,mem_roots → 𝔏,eval_pow → 𝔑,eval_one → 𝔒,eval_neg → 𝔓,IsRoot → 𝔙,coeff → 𝔛,eval → 𝔤,sub_comp → 𝕀,pow_comp → 𝕁,natDegree_monomial_le → 𝕂,natDegree_C_mul_le → 𝕃,mul_comp → 𝕄,monomial_zero_left → 𝕆,eval_eq_sum_range' → 𝕊,eval_eq_sum_range → 𝕌,eval_C → 𝕍,derivative_comp → 𝕎,derivative_C → 𝕏,comp_assoc → 𝕐,coeff_neg → 𝕒,coeff_mul → 𝕓,coeff_eq_zero_of_natDegree_lt → 𝕔,coeff_X_mul_zero → 𝕕,X_dvd_iff → 𝕖,X_comp → 𝕗,C_mul_X_pow_eq_monomial → 𝕘,C_comp → 𝕙
open Set renaming infinite_range_of_injective → 𝔈,range → 𝔚
open ZMod renaming natCast_eq_zero_iff → 𝔗,val_lt → 𝕧,pow_card_sub_one_eq_one → 𝕨,natCast_zmod_val → 𝕩,natCast_eq_natCast_iff' → 𝕪,intCast_zmod_eq_zero_iff_dvd → 𝕫,card_units → 𝕬


namespace OMA.S_oeis_a268552

namespace Proof

open Finset BigOperators

/-! ### Part 1: Elementary p-adic divisibility in ℚ -/

private def DivP (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ 0 < b ∧ q * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ)

private lemma DivP.zero (p k : ℕ) (hp : p.Prime) : DivP p k 0 :=
  ⟨0, 1, by simpa using hp.not_dvd_one, 𝓬          , by simp⟩

private lemma DivP.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : k₁ ≤ k₂) (hq : DivP p k₂ q) :
    DivP p k₁ q := by
  rcases hq with ⟨a, b, hpb, hb, heq⟩
  refine ⟨(p : ℤ) ^ (k₂ - k₁) * a, b, hpb, hb, ?_⟩
  rw [heq]; push_cast
  rw [← mul_assoc, ← pow_add, 𝓭                 h]

private lemma DivP.add {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x + y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    𝓌           hb₁ hb₂, ?_⟩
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
    𝓌           hb₁ hb₂, ?_⟩
  push_cast
  calc x * y * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (y * (b₂ : ℚ)) := by ring
    _ = ((p : ℚ) ^ k₁ * (a₁ : ℚ)) * ((p : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [heq₁, heq₂]
    _ = (p : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma DivP.pow {p k : ℕ} {x : ℚ} (hp : p.Prime) (hx : DivP p k x) :
    ∀ n : ℕ, DivP p (n * k) (x ^ n)
  | 0 => ⟨1, 1, by simpa using hp.not_dvd_one, 𝓬          , by simp⟩
  | n + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (hx.pow hp n).mul hp hx

private lemma DivP.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, DivP p k (f i)) : DivP p k (∑ i ∈ s, f i) := by
  classical
  induction s using 𝓘                   with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [𝓿                 ha]
      exact (hf a (𝓒                      a s)).add hp
        (ih fun i hi => hf i (𝓂                        hi))

private lemma DivP.int_zero (p : ℕ) (hp : p.Prime) (a : ℤ) : DivP p 0 (a : ℚ) :=
  ⟨a, 1, by simpa using hp.not_dvd_one, 𝓬          , by simp⟩

private lemma DivP.nat_zero (p : ℕ) (hp : p.Prime) (n : ℕ) : DivP p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, by simpa using hp.not_dvd_one, 𝓬          , by simp⟩

private lemma DivP.of_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : ((p : ℤ) ^ k) ∣ a) : DivP p k (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, 1, by simpa using hp.not_dvd_one, 𝓬          , by push_cast; ring⟩

private lemma DivP.of_nat_dvd {p k : ℕ} (hp : p.Prime) {n : ℕ}
    (h : p ^ k ∣ n) : DivP p k (n : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨(c : ℤ), 1, by simpa using hp.not_dvd_one, 𝓬          , by push_cast; ring⟩

private lemma DivP.to_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : DivP p k (a : ℚ)) : ((p : ℤ) ^ k) ∣ a := by
  rcases h with ⟨c, b, hpb, _, heq⟩
  have hz : a * (b : ℤ) = (p : ℤ) ^ k * c := by exact_mod_cast heq
  have hdvd : ((p : ℤ) ^ k) ∣ a * (b : ℤ) := ⟨c, hz⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have h1 : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    exact_mod_cast (h1.pow_left k).isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma DivP.to_nat_modEq {p k : ℕ} (hp : p.Prime) {a b : ℕ}
    (h : DivP p k ((a : ℚ) - (b : ℚ))) : Nat.ModEq (p ^ k) a b := by
  have hz : ((p : ℤ) ^ k) ∣ ((a : ℤ) - (b : ℤ)) :=
    DivP.to_int_dvd hp (by push_cast; exact h)
  rw [← Int.natCast_modEq_iff, 𝔱                ]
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
    rcases 𝔀                  u with rfl | h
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
  refine ⟨a, b * u, fun h => (hp.dvd_mul.mp h).elim hpb hpu, 𝓌           hb hu0, ?_⟩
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
    exact hpb (𝔴.mp             h1)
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
  induction s using 𝓘                   with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [𝓈                  ha]
      have h1 := hf a (𝓒                      a s)
      have h2 := ih fun i hi => hf i (𝓂                        hi)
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
  have h1 : p ^ k ≤ n := 𝓽             (𝓪                  hn) pow_padicValNat_dvd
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
  have h1 : p ^ k ≤ n := 𝓽             (by omega) pow_padicValNat_dvd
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
    (∑ c ∈ 𝒞            p, (c : ZMod p) ^ d) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hd with rfl | hndvd
  · simp
  · have hd0 : d ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
    have hsum_eq : (∑ c ∈ 𝒞            p, (c : ZMod p) ^ d) =
        ∑ x : ZMod p, x ^ d := by
      refine 𝓥               (fun c => (c : ZMod p)) ?_ ?_ ?_ ?_
      · intro c _; exact 𝕦               _
      · intro a ha b hb hab
        simp only [𝒸             , 𝒢               ] at ha hb
        have := (𝕪                            a b p).mp hab
        rwa [𝔲                ha, 𝔲                hb] at this
      · intro x _
        refine ⟨x.val, 𝒢.mpr                (𝕧           x), 𝕩                     x⟩
      · intro c _; rfl
    rw [hsum_eq]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, 𝕬              ]
    have hgd_ne : (g : ZMod p) ^ d ≠ 1 := by
      intro h1
      have hg1 : g ^ d = 1 := Units.ext (by simpa using h1)
      exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hg1)
    have hmul : (g : ZMod p) ^ d * (∑ x : ZMod p, x ^ d) = ∑ x : ZMod p, x ^ d := by
      rw [𝒿             ]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.isUnit.ne_zero) _ _ fun x => ?_
      change (g : ZMod p) ^ d * x ^ d = ((g : ZMod p) * x) ^ d
      rw [mul_pow]
    have hfac : ((g : ZMod p) ^ d - 1) * (∑ x : ZMod p, x ^ d) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgd_ne)

private lemma sum_range_pow_dvd {p d : ℕ} (hp : p.Prime)
    (hd : d = 0 ∨ ¬ (p - 1) ∣ d) :
    p ∣ ∑ c ∈ 𝒞            p, c ^ d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← 𝔗                       ]
  push_cast
  exact zmod_sum_pow_eq_zero hp hd

private lemma sum_inv_sq_divP {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    DivP p 1 (∑ j ∈ 𝓐          1 p, ((j : ℚ) ^ 2)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  -- For each j in [1, p), (j : Q)^(-2) - (j : Q)^(p - 3) is divisible by p
  have hterm : ∀ j ∈ 𝓐          1 p,
      DivP p 1 (((j : ℚ) ^ 2)⁻¹ - (j : ℚ) ^ (p - 3)) := by
    intro j hj
    rw [𝓸             ] at hj
    have hjp : ¬ p ∣ j := 𝒵                        hj.1 hj.2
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
          intro h0; exact hjp ((𝔗                        j p).mp h0)
        rw [𝕨                            hj0, sub_self]
      exact (𝕫                                 _ p).mp hz
    have h1 : DivP p 1 (1 - (j : ℚ) ^ (p - 1)) := by
      have := DivP.of_int_dvd (k := 1) hp (by simpa using hflt)
      simpa using this
    have h2 : DivP p 0 (((j : ℚ) ^ 2)⁻¹) := by
      have hsq : ¬ p ∣ j ^ 2 := fun h => hjp (hp.dvd_of_dvd_pow h)
      have := DivP.inv_nat hsq (𝔊           (by omega))
      simpa using this
    simpa using h1.mul hp h2
  have hsum_diff : DivP p 1 ((∑ j ∈ 𝓐          1 p, ((j : ℚ) ^ 2)⁻¹) -
      (∑ j ∈ 𝓐          1 p, (j : ℚ) ^ (p - 3))) := by
    rw [← 𝓛                     ]
    exact DivP.sum hp _ _ hterm
  have hndvd : ¬ (p - 1) ∣ (p - 3) := by
    intro h
    have hle := 𝓽             (by omega) h
    omega
  have hpow_dvd : p ∣ ∑ j ∈ 𝒞            p, j ^ (p - 3) :=
    sum_range_pow_dvd hp (Or.inr hndvd)
  have hrange_eq : ∑ j ∈ 𝒞            p, j ^ (p - 3) =
      ∑ j ∈ 𝓐          1 p, j ^ (p - 3) := by
    have h1 : 𝒞            p = insert 0 (𝓐          1 p) := by
      ext x; simp only [𝒢               , 𝓫                , 𝓸             ]; omega
    rw [h1, 𝓿                 (by simp), zero_pow (by omega), zero_add]
  have hpow_divP : DivP p 1 (∑ j ∈ 𝓐          1 p, (j : ℚ) ^ (p - 3)) := by
    have := DivP.of_nat_dvd (k := 1) hp (by simpa [hrange_eq] using hpow_dvd)
    simpa using this
  have hfinal := hsum_diff.add hp hpow_divP
  simpa using hfinal

private lemma wolstenholme_half {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    DivP p 1 (∑ j ∈ 𝒪          1 ((p - 1) / 2), ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have h2 : 2 * h = p - 1 := by omega
  -- Sum over Ico 1 p of 1/(j*(p-j)) equals 2 * sum over Icc 1 h
  have hsym : (∑ j ∈ 𝓐          1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) =
      2 * (∑ j ∈ 𝒪          1 h, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
    have hsplit : 𝓐          1 p = 𝒪          1 h ∪ 𝒪          (h + 1) (p - 1) := by
      ext x; simp only [𝓸             , 𝔭               , 𝒩             ]; omega
    have hdisj : Disjoint (𝒪          1 h) (𝒪          (h + 1) (p - 1)) := by
      rw [𝔟                   ]
      intro x hx1 hx2; simp only [𝒩             ] at hx1 hx2; omega
    rw [hsplit, 𝕜                hdisj, two_mul]
    congr 1
    refine 𝓥               (fun j => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [𝒩             ] at hj ⊢; omega
    · intro a ha b hb hab; simp only [𝒸             , 𝒩             ] at ha hb; dsimp only at hab; omega
    · intro y hy; simp only [𝒸             , 𝒩             ] at hy
      exact ⟨p - y, by simp only [𝒸             , 𝒩             ]; omega, by dsimp only; omega⟩
    · intro j hj; simp only [𝒩             ] at hj
      have hsub : p - (p - j) = j := by omega
      rw [hsub, mul_comm]
  -- Compare 1/(j*(p-j)) with -1/j^2 mod p
  have hdiff : DivP p 1 ((∑ j ∈ 𝓐          1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) +
      (∑ j ∈ 𝓐          1 p, ((j : ℚ) ^ 2)⁻¹)) := by
    rw [← 𝕠                     ]
    refine DivP.sum hp _ _ fun j hj => ?_
    rw [𝓸             ] at hj
    have hjp : ¬ p ∣ j := 𝒵                        hj.1 hj.2
    have hpjp : ¬ p ∣ (p - j) := 𝒵                        (by omega) (by omega)
    have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hpjne : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < p - j by omega).ne'
    have hid : ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹ + ((j : ℚ) ^ 2)⁻¹ =
        (p : ℚ) * (((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ))⁻¹) := by
      have hpj : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
        rw [𝔇            hj.2.le]
      field_simp
      rw [hpj]; ring
    rw [hid]
    have hden : ¬ p ∣ (j ^ 2 * (p - j)) :=
      fun h => (hp.dvd_mul.mp h).elim (fun h1 => hjp (hp.dvd_of_dvd_pow h1)) hpjp
    have hinv : DivP p 0 (((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ))⁻¹) := by
      have := DivP.inv_nat hden (𝓌           (𝔊           (by omega)) (by omega))
      simpa using this
    have hp1 : DivP p 1 (p : ℚ) := DivP.of_nat_dvd (k := 1) hp (by simp)
    simpa using hp1.mul hp hinv
  have hfull : DivP p 1 (∑ j ∈ 𝓐          1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
    have := hdiff.sub hp (sum_inv_sq_divP hp hp5)
    simpa using this
  rw [hsym] at hfull
  have h2ndvd : ¬ p ∣ 2 := 𝒵                        (by omega) (by omega)
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat h2ndvd (by omega)
  have := hinv2.mul hp hfull
  simpa [zero_add, ← mul_assoc] using this

/-! ### Part 3: Elementary Proof of Kazandzidis's Theorem -/

private lemma bernoulli_mul_p_divP {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, DivP p 0 ((p : ℚ) * bernoulli r) := by
  intro r
  induction r using 𝔜                       with
  | h r ih =>
      have hfaul := sum_range_pow p r
      -- Split off the i = r term from sum_range_pow
      rw [𝓠                    ] at hfaul
      have hlast : bernoulli r * ((r + 1).choose r : ℚ) * (p : ℚ) ^ (r + 1 - r) / (r + 1 : ℚ) =
          (p : ℚ) * bernoulli r := by
        have hch : (r + 1).choose r = r + 1 := by
          rw [Nat.choose_symm_add, Nat.choose_one_right]
        have hrne : (r + 1 : ℚ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel_left, pow_one, hch]
        field_simp; push_cast; ring
      rw [hlast] at hfaul
      have heq : (p : ℚ) * bernoulli r =
          (∑ k ∈ 𝒞            p, (k : ℚ) ^ r) -
          ∑ i ∈ 𝒞            r,
            bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ (r + 1 - i) / (r + 1 : ℚ) := by
        linarith
      rw [heq]
      refine (DivP.sum hp _ _ fun k _ => ?_).sub hp (DivP.sum hp _ _ fun i hi => ?_)
      · exact (DivP.nat_zero p hp k).pow hp r |>.mono (𝓖           _)
      · rw [𝒢               ] at hi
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
              rw [← 𝓷               (by omega : i ≤ r + 1)]
            rw [hsym]
            have h1 : t = (t - 1) + 1 := by omega
            have := 𝔘                         r (t - 1)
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
  ∑ i ∈ 𝒞            (r + 1),
    𝓆                   (r + 1 - i) (bernoulli i * ((r + 1).choose i : ℚ) / (r + 1 : ℚ))

private lemma faulhaberPoly_eval (r n : ℕ) :
    (faulhaberPoly r).eval (n : ℚ) = ∑ k ∈ 𝒞            n, (k : ℚ) ^ r := by
  rw [faulhaberPoly, 𝒳                        , sum_range_pow]
  refine 𝒰                rfl fun i _ => ?_
  rw [𝒷                       ]; ring

private lemma faulhaberPoly_coeff (r m : ℕ) :
    (faulhaberPoly r).coeff m =
      if 1 ≤ m ∧ m ≤ r + 1 then
        bernoulli (r + 1 - m) * ((r + 1).choose (r + 1 - m) : ℚ) / (r + 1 : ℚ)
      else 0 := by
  rw [faulhaberPoly, 𝓅                         ]
  simp only [𝓦                        ]
  split_ifs with h
  · rw [𝒴                    (r + 1 - m)]
    · rw [if_pos (by omega)]
    · intro i hi hne; rw [𝒢               ] at hi; rw [if_neg (by omega)]
    · intro hnot; rw [𝒢               ] at hnot; omega
  · refine 𝓇                  fun i hi => ?_
    rw [𝒢               ] at hi
    rw [if_neg (by omega)]

private noncomputable def sdPoly (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ 𝒞            (d + 1), 𝒾            ((d.choose j : ℚ)) * faulhaberPoly (d + j)

private lemma sdPoly_eval (d n : ℕ) :
    (sdPoly d).eval (n : ℚ) = ∑ k ∈ 𝒞            n, ((k : ℚ) * ((k : ℚ) + 1)) ^ d := by
  rw [sdPoly, 𝒳                        ]
  simp_rw [𝓵                  , 𝕍                , faulhaberPoly_eval, 𝒿             ]
  rw [𝓱              ]
  refine 𝒰                rfl fun k _ => ?_
  have h1 : ((k : ℚ) * ((k : ℚ) + 1)) ^ d = (k : ℚ) ^ d * ((k : ℚ) + 1) ^ d := mul_pow _ _ _
  rw [h1, add_pow]
  simp only [one_pow, mul_one, 𝒿             ]
  refine 𝒰                rfl fun j _ => ?_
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
        rw [𝔙.def                ]
        simp only [H, 𝓴                  , 𝓎                   , 𝓢                  ,
          𝓧                , 𝔒                  , 𝔑                  , 𝓵                  ]
        have hm1 : ((m : ℚ) + 1) = (((m + 1 : ℕ) : ℚ)) := by push_cast; ring
        rw [hm1, sdPoly_eval, sdPoly_eval, 𝓠                    ]
        push_cast; ring
      have hinf : (𝔚         (fun m : ℕ => (m : ℚ))).Infinite :=
        𝔈                               𝔯                 
      have hsub : 𝔚         (fun m : ℕ => (m : ℚ)) ⊆ (H.roots.toFinset : Set ℚ) := by
        rintro _ ⟨m, rfl⟩
        simpa [𝔏                    hne] using hroots m
      exact hinf ((H.roots.toFinset.finite_toSet).subset hsub)
    have h1 := congrArg (𝔤               (n : ℚ)) hdiff_poly
    have h2 := congrArg (𝔤               (-(n : ℚ) - 1)) hdiff_poly
    simp only [𝓴                  , 𝓎                   , 𝓢                  , 𝓧                ,
      𝔒                  , 𝔑                  , 𝓵                  ] at h1 h2
    have h3 : (-(n : ℚ) - 1) + 1 = -(n : ℚ) := by ring
    have h4 : (-(n : ℚ) - 1) * -(n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by ring
    rw [h3, h4] at h2
    simp only [G, 𝓢                  , 𝓎                   , 𝔓                  , 𝓧                ]
    have h5 : -((n : ℚ) + 1) = -(n : ℚ) - 1 := by ring
    rw [h5]
    linarith
  have hzero_nat : ∀ n : ℕ, G.eval (n : ℚ) = 0 := by
    intro n
    induction n with
    | zero =>
        simp only [G, 𝓢                  , 𝓎                   , 𝔓                  ,
          𝓧                , 𝓾            , neg_zero]
        have h0 := sdPoly_eval d 0
        simp only [𝓾            , 𝕡                , 𝔫               ] at h0
        linarith
    | succ n ih =>
        push_cast
        rw [hstep n, ih]
  by_contra hne
  have hinf : (𝔚         (fun m : ℕ => (m : ℚ))).Infinite :=
    𝔈                               𝔯                 
  have hsub : 𝔚         (fun m : ℕ => (m : ℚ)) ⊆ (G.roots.toFinset : Set ℚ) := by
    rintro _ ⟨m, rfl⟩
    simp [𝔏                    hne, 𝔙.def                , hzero_nat m]
  exact hinf ((G.roots.toFinset.finite_toSet).subset hsub)

private lemma coeff_comp_C_mul_X (P : Polynomial ℚ) (c : ℚ) (n : ℕ) :
    (P.comp (𝒾            c * 𝒯           )).coeff n = P.coeff n * c ^ n := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [𝓳                  , 𝓅                         ]
  simp only [𝕄                  , 𝕙                , 𝕁                  , 𝕗                ,
    mul_pow, ← map_pow, ← mul_assoc, ← map_mul, 𝓙                     , 𝔍                     ]
  by_cases hn : n < P.natDegree + 1
  · rw [𝒴                    n]
    · simp
    · intro k _ hkn; rw [if_neg (Ne.symm hkn), mul_zero]
    · intro h; exact absurd (𝒢.mpr                hn) h
  · rw [𝓇                 ]
    · rw [𝕔                                        (by omega), zero_mul]
    · intro k hk; rw [𝒢               ] at hk; rw [if_neg (by omega), mul_zero]

private lemma sdPoly_coeff_even (d m : ℕ) : (sdPoly d).coeff (2 * m) = 0 := by
  have h := congrArg (fun P => 𝔛                P (2 * m)) (sdPoly_odd d)
  have hneg : (-𝒯            : Polynomial ℚ) = 𝒾            (-1) * 𝒯            := by simp
  rw [hneg, coeff_comp_C_mul_X, 𝕒                   ] at h
  simp only [Even.neg_pow (even_two_mul m), one_pow, mul_one] at h
  linarith

private lemma sdPoly_natDegree_le (d : ℕ) : (sdPoly d).natDegree ≤ 2 * d + 1 := by
  rw [sdPoly]
  refine (𝔁                           _ _).trans ?_
  rw [𝔧                 ]
  refine ⟨𝓖           _, fun j hj => ?_⟩
  rw [𝒢               ] at hj
  refine (𝕃                             _ _).trans ?_
  rw [faulhaberPoly]
  refine (𝔁                           _ _).trans ?_
  rw [𝔧                 ]
  refine ⟨𝓖           _, fun i hi => ?_⟩
  exact (𝕂                                _).trans (by omega)

private lemma sdPoly_diff_divP {p d a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 2 ≤ d) (hba : b ≤ a) (hb0 : 0 < b) (hba' : b < a) :
    DivP p (3 + padicValNat p (a * b * (a - b)))
      ((p : ℚ) ^ (2 * d) / (d : ℚ) *
        ((sdPoly d).eval (a : ℚ) - (sdPoly d).eval (b : ℚ) - (sdPoly d).eval ((a - b : ℕ) : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  set P := sdPoly d
  have hdeg : P.natDegree ≤ 2 * d + 1 := sdPoly_natDegree_le d
  have heval_sum : ∀ x : ℚ, P.eval x =
      ∑ m ∈ 𝒞            (2 * d + 2), P.coeff m * x ^ m := by
    intro x
    rw [𝕊                             (Nat.lt_succ_of_le hdeg)]
  rw [heval_sum (a : ℚ), heval_sum (b : ℚ), heval_sum ((a - b : ℕ) : ℚ)]
  have hcomb : (∑ m ∈ 𝒞            (2 * d + 2), P.coeff m * (a : ℚ) ^ m) -
      (∑ m ∈ 𝒞            (2 * d + 2), P.coeff m * (b : ℚ) ^ m) -
      (∑ m ∈ 𝒞            (2 * d + 2), P.coeff m * ((a - b : ℕ) : ℚ) ^ m) =
      ∑ m ∈ 𝒞            (2 * d + 2),
        P.coeff m * ((a : ℚ) ^ m - (b : ℚ) ^ m - ((a - b : ℕ) : ℚ) ^ m) := by
    simp_rw [← 𝓛                     , ← mul_sub]
  rw [hcomb, 𝒿             ]
  refine DivP.sum hp _ _ fun m hm => ?_
  rw [𝒢               ] at hm
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h0 : P.coeff (k + k) = 0 := by rw [← two_mul]; exact sdPoly_coeff_even d k
    rw [h0, zero_mul, mul_zero]; exact DivP.zero p _ hp
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hlin : (a : ℚ) ^ (2 * 0 + 1) - (b : ℚ) ^ (2 * 0 + 1) - ((a - b : ℕ) : ℚ) ^ (2 * 0 + 1) = 0 := by
        simp only [mul_zero, zero_add, pow_one, 𝔇            hba]; ring
      rw [hlin, mul_zero, mul_zero]; exact DivP.zero p _ hp
    · -- k >= 1, so m = 2*k + 1 >= 3 and 2*k + 1 <= 2*d + 1
      have hpow_dvd : (((a * b * (a - b) : ℕ) : ℤ)) ∣
          ((a : ℤ) ^ (2 * k + 1) - (b : ℤ) ^ (2 * k + 1) - ((a - b : ℕ) : ℤ) ^ (2 * k + 1)) := by
        have h1 := odd_pow_sub_dvd (b : ℤ) ((a - b : ℕ) : ℤ) k (by omega)
        have hba_z : (b : ℤ) + ((a - b : ℕ) : ℤ) = (a : ℤ) := by
          exact_mod_cast 𝓭                 hba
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
          ∑ j ∈ 𝒞            (d + 1),
            (d.choose j : ℚ) * (faulhaberPoly (d + j)).coeff (2 * k + 1) := by
        simp only [P, sdPoly, 𝓅                         , 𝓙                     ]
      rw [hpcoeff, 𝒿             ]
      refine DivP.sum hp _ _ fun j hj => ?_
      rw [𝒢               ] at hj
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
            rw [𝓷               hrange.2]
            have h1 : m' = (m' - 1) + 1 := by omega
            have := 𝔘                         r' (m' - 1)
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
        · have hb0' : bernoulli (r' + 1 - m') = 1 := by rw [htop, 𝔶           , bernoulli_zero]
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
              have hnd2 : ¬ p ∣ 2 := 𝒵                        (by omega) (by omega)
              have hnd3 : ¬ p ∣ 3 := 𝒵                        (by omega) (by omega)
              rw [padicValNat.eq_zero_of_not_dvd hnd2, padicValNat.eq_zero_of_not_dvd hnd3]
            · have hvd := five_mul_padicValNat_le hp hp5 (show d ≠ 0 by omega)
              have hvm := five_mul_padicValNat_le hp hp5 (show m' ≠ 0 by omega)
              omega
          exact DivP.div_nat_of_padic (k := 3) (e := 2 * d - 4) hp (by positivity)
            (by rw [show 3 + (2 * d - 4) = 2 * d - 1 by omega]; exact hnum) hvp
      · rw [mul_zero, mul_zero]; exact DivP.zero p 3 hp

private noncomputable def expPoly (M : ℕ) : Polynomial ℚ :=
  ∑ m ∈ 𝒞            (M + 1), 𝓆                   m (((m.factorial : ℚ))⁻¹)

private noncomputable def logPoly (M : ℕ) : Polynomial ℚ :=
  ∑ d ∈ 𝒪          1 M, 𝓆                   d (((-1 : ℚ) ^ (d - 1)) / (d : ℚ))

private lemma expPoly_eval_add_sub_mul {p M : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : DivP p 2 x) (hy : DivP p 2 y) :
    DivP p M ((expPoly M).eval x * (expPoly M).eval y - (expPoly M).eval (x + y)) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [expPoly, 𝒳                        , 𝒷                       ]
  have hadd : ∑ n ∈ 𝒞            (M + 1), ((n.factorial : ℚ))⁻¹ * (x + y) ^ n =
      ∑ n ∈ 𝒞            (M + 1), ∑ i ∈ 𝒞            (n + 1),
        (((i.factorial : ℚ))⁻¹ * x ^ i) * ((((n - i).factorial : ℚ))⁻¹ * y ^ (n - i)) := by
    refine 𝒰                rfl fun n _ => ?_
    rw [add_pow, 𝒿             ]
    refine 𝒰                rfl fun i hi => ?_
    rw [𝒢               ] at hi
    have hch : (n.choose i : ℚ) = (n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ)) := by
      have h1 := 𝓀                                      (Nat.lt_succ_iff.mp hi)
      have hne1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     i
      have hne2 : ((n - i).factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     (n - i)
      rw [eq_div_iff (mul_ne_zero hne1 hne2)]
      have h1' : n.choose i * (i.factorial * (n - i).factorial) = n.factorial := by
        rw [← mul_assoc]; exact h1
      exact_mod_cast h1'
    have hne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝒱                     n
    rw [hch]; field_simp
  -- Rewrite as difference over product Finset.range (M+1) x^ Finset.range (M+1)
  have hmul_eq : (∑ i ∈ 𝒞            (M + 1), ((i.factorial : ℚ))⁻¹ * x ^ i) *
      (∑ j ∈ 𝒞            (M + 1), ((j.factorial : ℚ))⁻¹ * y ^ j) =
      ∑ ij ∈ 𝒞            (M + 1) ×ˢ 𝒞            (M + 1),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    rw [𝕟                 , 𝔦                 ]
  have hadd_eq : (∑ n ∈ 𝒞            (M + 1), ∑ i ∈ 𝒞            (n + 1),
      (((i.factorial : ℚ))⁻¹ * x ^ i) * ((((n - i).factorial : ℚ))⁻¹ * y ^ (n - i))) =
      ∑ ij ∈ (𝒞            (M + 1) ×ˢ 𝒞            (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    rw [𝕞                ]
    refine 𝓥               (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, i⟩ h
      simp only [𝔅               , 𝒢               , 𝓏                , 𝓑                 ] at h ⊢
      omega
    · intro ⟨n₁, i₁⟩ h₁ ⟨n₂, i₂⟩ h₂ heq
      simp only [𝒸             , 𝔅               , 𝒢               ] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq heq.1)
    · intro ⟨i, j⟩ h
      simp only [𝒸             , 𝓏                , 𝓑                 , 𝒢               ] at h
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [𝒸             , 𝔅               , 𝒢               ]; omega
      · simp
    · intro ⟨n, i⟩ _; rfl
  rw [hadd, hmul_eq, hadd_eq]
  have hsub : (∑ ij ∈ 𝒞            (M + 1) ×ˢ 𝒞            (M + 1),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2)) -
      (∑ ij ∈ (𝒞            (M + 1) ×ˢ 𝒞            (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2)) =
      ∑ ij ∈ (𝒞            (M + 1) ×ˢ 𝒞            (M + 1)).filter (fun ij => ¬ ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    have := 𝓺                                   
      (𝒞            (M + 1) ×ˢ 𝒞            (M + 1)) (fun ij => ij.1 + ij.2 ≤ M)
      (fun ij => (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2))
    linarith
  rw [hsub]
  refine DivP.sum hp _ _ fun ⟨i, j⟩ hij => ?_
  simp only [𝓏                , 𝓑                 , 𝒢               ] at hij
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
  induction s using 𝓘                   with
  | empty =>
      simp only [𝕤                , 𝔫               ]
      have h0 : (expPoly M).eval 0 = 1 := by
        simp only [expPoly, 𝒳                        , 𝒷                       ]
        rw [𝒴                    0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; simp at h
      rw [h0, sub_self]; exact DivP.zero p M hp
  | @insert a s ha ih =>
      rw [𝓈                  ha, 𝓿                 ha]
      have hfa := hf a (𝓒                      a s)
      have hfs : DivP p 2 (∑ i ∈ s, f i) := DivP.sum hp s f fun i hi =>
        hf i (𝓂                        hi)
      have hih := ih fun i hi => hf i (𝓂                        hi)
      have hEa : DivP p 0 ((expPoly M).eval (f a)) := by
        simp only [expPoly, 𝒳                        , 𝒷                       ]
        refine DivP.sum hp _ _ fun m _ => ?_
        have hrew : ((m.factorial : ℚ))⁻¹ * (f a) ^ m = (f a) ^ m / (m.factorial : ℚ) := by ring
        rw [hrew]
        exact (DivP.div_nat_of_padic (k := m) (e := m) hp (𝒱                     m)
          (by simpa [two_mul, mul_two] using hfa.pow hp m) (padicValNat_factorial_le p m)).mono
          (𝓖           m)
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
    simp only [logPoly, 𝒳                        , 𝒷                       ]
    refine 𝓇                  fun d hd => ?_
    rw [𝒩             ] at hd
    rw [zero_pow (by omega), mul_zero]
  have hP0 : P.coeff 0 = 1 := by
    rw [𝓹                                 , 𝓎                   , hL0]
    simp only [expPoly, 𝒳                        , 𝒷                       ]
    rw [𝒴                    0]
    · simp
    · intro m _ hm0; simp [zero_pow hm0]
    · intro h; simp at h
  -- Derivatives: (1 + X) * (logPoly M)' = 1 - (-X)^M
  have hLderiv : (1 + 𝒯           ) * 𝓁                     (logPoly M) =
      1 - (-𝒯            : Polynomial ℚ) ^ M := by
    have hdL : 𝓁                     (logPoly M) =
        ∑ d ∈ 𝒞            M, 𝓆                   d ((-1 : ℚ) ^ d) := by
      rw [logPoly, map_sum]
      refine 𝓥               (fun d => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [𝒩             , 𝒢               ] at hd ⊢; omega
      · intro a ha b hb hab; simp only [𝒸             , 𝒩             ] at ha hb; dsimp only at hab; omega
      · intro k hk; simp only [𝒸             , 𝒢               ] at hk
        exact ⟨k + 1, by simp only [𝒸             , 𝒩             ]; omega, by dsimp only; omega⟩
      · intro d hd; simp only [𝒩             ] at hd
        rw [𝓻                             ]
        have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast (show 0 < d by omega).ne'
        congr 1; field_simp
    rw [hdL]
    have hcoeff_sum : ∀ k : ℕ,
        (∑ d ∈ 𝒞            M, 𝓆                   d ((-1 : ℚ) ^ d)).coeff k =
        if k < M then (-1 : ℚ) ^ k else 0 := by
      intro k
      rw [𝓅                         ]
      simp only [𝓦                        ]
      split_ifs with hk
      · rw [𝒴                    k]
        · simp
        · intro d _ hdk; simp [hdk]
        · intro h; exact absurd (𝒢.mpr                hk) h
      · exact 𝓇                  fun d hd => if_neg (by rw [𝒢               ] at hd; omega)
    have hcoeff_negX : ∀ k : ℕ,
        ((-𝒯            : Polynomial ℚ) ^ M).coeff k = if k = M then (-1 : ℚ) ^ M else 0 := by
      intro k
      rw [show (-𝒯            : Polynomial ℚ) = 𝒾            (-1) * 𝒯            by simp,
        mul_pow, ← map_pow, 𝓙                     , 𝔍                     ]
      split_ifs with h1 <;> try omega
      · simp
      · simp
    ext k
    rw [add_mul, one_mul, 𝓊                   , 𝓔                   , 𝓉                   ,
      hcoeff_sum, hcoeff_negX]
    cases k with
    | zero =>
        rw [𝕕                          , add_zero, if_pos (by omega), if_pos rfl,
          if_neg (by omega), pow_zero, sub_zero]
    | succ k =>
        rw [𝔎                     , hcoeff_sum, if_neg (Nat.succ_ne_zero k), zero_sub]
        split_ifs with h1 h2 h3 <;> try omega
        · rw [pow_succ]; ring
        · have : k + 1 = M := by omega
          subst this; rw [pow_succ]; ring
        · ring
  -- Also (expPoly M)' = expPoly M - monomial M (1/M!)
  have hEderiv : 𝓁                     (expPoly M) =
      expPoly M - 𝓆                   M (((M.factorial : ℚ))⁻¹) := by
    rw [expPoly, map_sum, 𝓰                     ]
    simp only [𝔮                 , 𝓜           , inv_one, 𝕆                            ,
      𝕏                      , add_zero]
    rw [𝓠                     (fun m => 𝓆                   m (((m.factorial : ℚ))⁻¹)) M,
      add_sub_cancel_right]
    refine 𝒰                rfl fun m _ => ?_
    rw [𝓻                             ]
    simp only [Nat.add_sub_cancel, 𝓓                 , 𝓩           , 𝔢           , 𝓜           ]
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    congr 1; field_simp
  -- (1 + X) * P' = (P - (logPoly M)^M / M!) * (1 - (-X)^M)
  have hode : (1 + 𝒯           ) * 𝓁                     P =
      (P - 𝒾            (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M) *
        (1 - (-𝒯            : Polynomial ℚ) ^ M) := by
    have hchain : 𝓁                     P =
        ((𝓁                     (expPoly M)).comp (logPoly M)) * 𝓁                     (logPoly M) := by
      rw [mul_comm]; exact 𝕎                          (expPoly M) (logPoly M)
    rw [hchain, ← mul_assoc, mul_comm (1 + 𝒯           ) _, mul_assoc, hLderiv, hEderiv]
    simp only [𝕀                  , 𝓨                       ]
    rfl
  -- Coefficient recursion for k < M: (k + 1) * P.coeff (k + 1) = (1 - k) * P.coeff k
  have hX_dvd_L : 𝒯            ∣ logPoly M := by
    rw [𝕖                   , 𝓹                                 , hL0]
  have hXM_dvd : 𝒯            ^ M ∣ (logPoly M) ^ M := pow_dvd_pow_of_dvd hX_dvd_L M
  have hrec : ∀ k < M, ((k + 1 : ℕ) : ℚ) * P.coeff (k + 1) = (1 - (k : ℚ)) * P.coeff k := by
    intro k hk
    have hcoeff := congrArg (fun Q => 𝔛                Q k) hode
    have hLHS : ((1 + 𝒯           ) * 𝓁                     P).coeff k =
        ((k + 1 : ℕ) : ℚ) * P.coeff (k + 1) + (k : ℚ) * P.coeff k := by
      rw [add_mul, one_mul, 𝓊                   , 𝔂                          ]
      cases k with
      | zero => simp
      | succ k =>
          rw [𝔎                     , 𝔂                          ]
          push_cast; ring
    have hRHS : ((P - 𝒾            (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M) *
        (1 - (-𝒯            : Polynomial ℚ) ^ M)).coeff k = P.coeff k := by
      have hterm1 : (𝒾            (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M).coeff k = 0 := by
        rcases hXM_dvd with ⟨Q, hQ⟩
        rw [hQ, ← mul_assoc, mul_comm (𝒾            _) (𝒯            ^ M), mul_assoc,
          𝔃                          ]
        exact if_neg (by omega)
      have hterm2 : ∀ A : Polynomial ℚ, (A * (-𝒯            : Polynomial ℚ) ^ M).coeff k = 0 := by
        intro A
        rw [show (-𝒯            : Polynomial ℚ) = 𝒾            (-1) * 𝒯            by simp,
          mul_pow, ← map_pow, mul_comm (𝒾            _) (𝒯            ^ M), ← mul_assoc,
          mul_comm A (𝒯            ^ M), mul_assoc, 𝔃                          ]
        exact if_neg (by omega)
      rw [mul_sub, mul_one, 𝓔                   , hterm2, sub_zero, 𝓔                   , hterm1, sub_zero]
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
          simp only [𝓾            , sub_zero, one_mul, hP0] at hrec_n
          have hP1 : P.coeff 1 = 1 := by
            have : (1 : ℚ) * P.coeff 1 = 1 := by simpa using hrec_n
            linarith
          rw [hP1, 𝓊                   , 𝓉                   , 𝓗                 ]
          norm_num
      | succ n =>
          have ih' := ih (by omega)
          cases n with
          | zero =>
              simp only [𝔵           , 𝓜           , sub_self, zero_mul] at hrec_n
              have h0 : P.coeff 2 = 0 := (mul_eq_zero.mp hrec_n).resolve_left hne
              rw [h0, 𝓊                   , 𝓉                   , 𝓗                 ]
              norm_num
          | succ n =>
              have hprev : P.coeff (n + 2) = 0 := by
                rw [ih', 𝓊                   , 𝓉                   , 𝓗                 ]
                simp
              rw [hprev, mul_zero] at hrec_n
              have h0 : P.coeff (n + 3) = 0 := (mul_eq_zero.mp hrec_n).resolve_left hne
              rw [h0, 𝓊                   , 𝓉                   , 𝓗                 ]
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
      ∑ d ∈ 𝒪          1 M,
        𝓆                   d (((-1 : ℚ) ^ (d - 1)) * (p : ℚ) ^ (2 * d - 1) / (d : ℚ))
    have hF_coeff : ∀ n : ℕ, DivP p n (F.coeff n) := by
      intro n
      dsimp only [F]
      rw [𝓅                         ]
      simp only [𝓦                        ]
      by_cases hn : n ∈ 𝒪          1 M
      · rw [𝒴                    n]
        · rw [if_pos rfl]
          rw [𝒩             ] at hn
          have hnum : DivP p (2 * n - 1) (((-1 : ℚ) ^ (n - 1)) * (p : ℚ) ^ (2 * n - 1)) := by
            have h1 := DivP.int_zero p hp ((-1 : ℤ) ^ (n - 1))
            have h2 : DivP p (2 * n - 1) ((p : ℚ) ^ (2 * n - 1)) := by
              simpa using DivP.of_nat_dvd (k := 2 * n - 1) hp (dvd_refl (p ^ (2 * n - 1)))
            simpa using h1.mul hp h2
          exact DivP.div_nat_of_padic (k := n) (e := n - 1) hp (by omega)
            (by rwa [show n + (n - 1) = 2 * n - 1 by omega]) (padicValNat_le_pred hp hn.1)
        · intro d _ hdn; exact if_neg hdn
        · intro h; exact absurd hn h
      · rw [𝓇                 ]
        · exact DivP.zero p n hp
        · intro d hd; exact if_neg (fun h => by subst h; exact hn hd)
    have hF_pow : ∀ m n : ℕ, DivP p n ((F ^ m).coeff n) := by
      intro m
      induction m with
      | zero =>
          intro n; simp only [pow_zero, 𝓉                   ]
          split_ifs with h
          · subst h; exact DivP.nat_zero p hp 1
          · exact DivP.zero p n hp
      | succ m ih =>
          intro n
          rw [pow_succ, 𝕓                   ,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (F ^ m).coeff a * F.coeff b)]
          refine DivP.sum hp _ _ fun i hi => ?_
          rw [𝒢               ] at hi
          have hadd : i + (n - i) = n := by omega
          have hmul := (ih i).mul hp (hF_coeff (n - i))
          rwa [hadd] at hmul
    -- Relate P.comp (C (p^2) * X) to sum_{m=0}^M (p^m / m!) * F^m
    have hL_comp : (logPoly M).comp (𝒾            ((p : ℚ) ^ 2) * 𝒯           ) =
        𝒾            (p : ℚ) * F := by
      simp only [logPoly, F, 𝓳                  , 𝓨                       ,
        𝒿             ]
      refine 𝒰                rfl fun d hd => ?_
      rw [𝒩             ] at hd
      rw [mul_pow, ← map_pow, ← 𝕘                                 ,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      have hd1 : 2 * d = (2 * d - 1) + 1 := by omega
      have hpow : ((p : ℚ) ^ 2) ^ d = (p : ℚ) * (p : ℚ) ^ (2 * d - 1) := by
        conv_lhs => rw [← pow_mul, hd1, pow_succ']
      rw [hpow]; ring
    have hP_comp : P.comp (𝒾            ((p : ℚ) ^ 2) * 𝒯           ) =
        ∑ m ∈ 𝒞            (M + 1),
          𝒾            ((p : ℚ) ^ m / (m.factorial : ℚ)) * F ^ m := by
      dsimp only [P]
      rw [𝕐                    , hL_comp]
      simp only [expPoly, 𝓳                  , 𝓨                       ]
      refine 𝒰                rfl fun m _ => ?_
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, div_eq_inv_mul]
    intro n
    have hcoeff_eq : P.coeff n * (p : ℚ) ^ (2 * n) =
        (P.comp (𝒾            ((p : ℚ) ^ 2) * 𝒯           )).coeff n := by
      rw [coeff_comp_C_mul_X, pow_mul]
    rw [hcoeff_eq, hP_comp, 𝓅                         ]
    refine DivP.sum hp _ _ fun m _ => ?_
    rw [𝓙                     ]
    have hfac : DivP p 0 ((p : ℚ) ^ m / (m.factorial : ℚ)) := by
      have hnum : DivP p m ((p : ℚ) ^ m) := by
        simpa using DivP.of_nat_dvd (k := m) hp (dvd_refl (p ^ m))
      exact DivP.div_nat_of_padic (k := 0) (e := m) hp (𝒱                     m)
        (by simpa using hnum) (padicValNat_factorial_le p m)
    simpa [zero_add] using hfac.mul hp (hF_pow m n)
  -- Evaluate P at x = p^2 * u and subtract (1 + x)
  have heval : (expPoly M).eval ((logPoly M).eval x) - (1 + x) =
      (P - (1 + 𝒯           )).eval x := by
    simp [P, 𝓴                  , 𝓎                   ]
  rw [heval, 𝕌                           ]
  refine DivP.sum hp _ _ fun n _ => ?_
  by_cases hn : n ≤ M
  · rw [𝓔                   , expPoly_comp_logPoly_coeff hM n hn, sub_self, zero_mul]
    exact DivP.zero p M hp
  · have hnM : M < n := Nat.lt_of_not_le hn
    have h1x : (1 + 𝒯            : Polynomial ℚ).coeff n = 0 := by
      rw [𝓊                   , 𝓉                   , 𝓗                 ]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [𝓔                   , h1x, sub_zero, hxu, mul_pow, ← pow_mul, ← mul_assoc]
    have hterm := (hscaled n).mul hp (hu.pow hp n)
    simpa [mul_zero, add_zero] using hterm.mono hnM.le

private lemma kazandzidis_aux_phi {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb0 : 0 < b) (hba : b < a) :
    let h := (p - 1) / 2
    let Phi (n : ℕ) : ℚ :=
      ∏ k ∈ 𝒞            n, ∏ j ∈ 𝒪          1 h,
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))
    DivP p (3 + padicValNat p (a * b * (a - b))) (Phi a - Phi b * Phi (a - b)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h Phi
  set K := 3 + padicValNat p (a * b * (a - b))
  set M := K
  have hM : 1 ≤ M := by omega
  let term (k j : ℕ) : ℚ :=
    (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ))
  have hterm_divP : ∀ k j, j ∈ 𝒪          1 h → DivP p 2 (term k j) := by
    intro k j hj
    rw [𝒩             ] at hj
    have hjp : ¬ p ∣ j := 𝒵                        hj.1 (by omega)
    have hpjp : ¬ p ∣ (p - j) := 𝒵                        (by omega) (by omega)
    have hden : ¬ p ∣ (j * (p - j)) := fun hd => (hp.dvd_mul.mp hd).elim hjp hpjp
    have hinv : DivP p 0 (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
      simpa using DivP.inv_nat hden (𝓌           hj.1 (by omega))
    have hnum : DivP p 2 ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) := by
      have h1 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have h2 := DivP.nat_zero p hp (k * (k + 1))
      simpa [𝓩           , 𝔢           ] using h1.mul hp h2
    have hrew : term k j = ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) *
        (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by simp [term, div_eq_mul_inv]
    rw [hrew]; simpa using hnum.mul hp hinv
  -- Show for any n, Phi n ≡ expPoly M (sum_{k<n} sum_{j=1..h} logPoly M (term k j)) (mod p^M)
  have hPhi_approx : ∀ n : ℕ,
      DivP p M (Phi n - (expPoly M).eval
        (∑ k ∈ 𝒞            n, ∑ j ∈ 𝒪          1 h, (logPoly M).eval (term k j))) := by
    intro n
    have hprod_eq : Phi n =
        ∏ kj ∈ 𝒞            n ×ˢ 𝒪          1 h, (1 + term kj.1 kj.2) := by
      simp only [Phi, term, 𝔥                  ]
    have hsum_eq : (∑ k ∈ 𝒞            n, ∑ j ∈ 𝒪          1 h, (logPoly M).eval (term k j)) =
        ∑ kj ∈ 𝒞            n ×ˢ 𝒪          1 h, (logPoly M).eval (term kj.1 kj.2) := by
      rw [𝔦                 ]
    rw [hprod_eq, hsum_eq]
    -- Step 1: replace each (1 + term) by expPoly M (logPoly M (term))
    have hlog_divP : ∀ kj ∈ 𝒞            n ×ˢ 𝒪          1 h,
        DivP p 2 ((logPoly M).eval (term kj.1 kj.2)) := by
      intro ⟨k, j⟩ hkj
      rw [𝓑                 ] at hkj
      have ht := hterm_divP k j hkj.2
      simp only [logPoly, 𝒳                        , 𝒷                       ]
      refine DivP.sum hp _ _ fun d hd => ?_
      rw [𝒩             ] at hd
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
    have hstep1 : DivP p M ((∏ kj ∈ 𝒞            n ×ˢ 𝒪          1 h, (1 + term kj.1 kj.2)) -
        ∏ kj ∈ 𝒞            n ×ˢ 𝒪          1 h,
          (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
      -- Induction on any finset S ⊆ range n ×ˢ Icc 1 h
      have hgen : ∀ (S : Finset (ℕ × ℕ)),
          (∀ kj ∈ S, DivP p 2 (term kj.1 kj.2)) →
          DivP p M ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
            ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
        classical
        intro S
        induction S using 𝓘                   with
        | empty => intro _; simp [DivP.zero p M hp]
        | @insert x S hx ih =>
            intro hS
            rw [𝓈                  hx, 𝓈                  hx]
            have htx := hS x (𝓒                      x S)
            have hdx := (expPoly_logPoly_divP hp hM htx).neg
            have h1x : DivP p 0 (1 + term x.1 x.2) :=
              (DivP.nat_zero p hp 1).add hp (htx.mono (𝓖           2))
            have hprod_0 : DivP p 0 (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
              have hprod_gen : ∀ (T : Finset (ℕ × ℕ)),
                  (∀ kj ∈ T, DivP p 2 (term kj.1 kj.2)) →
                  DivP p 0 (∏ kj ∈ T, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
                intro T
                induction T using 𝓘                   with
                | empty => intro _; simpa using DivP.nat_zero p hp 1
                | @insert y U hy ihU =>
                    intro hU
                    rw [𝓈                  hy]
                    have hy2 := hU y (𝓒                      y U)
                    have hdiff := expPoly_logPoly_divP hp hM hy2
                    have hbase : DivP p 0 (1 + term y.1 y.2) :=
                      (DivP.nat_zero p hp 1).add hp (hy2.mono (𝓖           2))
                    have hy0 : DivP p 0 ((expPoly M).eval ((logPoly M).eval (term y.1 y.2))) := by
                      simpa using (hdiff.mono (𝓖           M)).add hp hbase
                    simpa using hy0.mul hp (ihU fun z hz => hU z (𝓂                        hz))
              exact hprod_gen S fun kj hkj => hS kj (𝓂                        hkj)
            have hih := ih fun kj hkj => hS kj (𝓂                        hkj)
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
      exact hgen _ fun ⟨k, j⟩ hkj => hterm_divP k j (𝓑.mp                  hkj).2
    have hstep2 := expPoly_eval_sum (M := M) hp _ _ hlog_divP
    have := hstep1.add hp hstep2
    simpa using this
  -- Define L(n) = sum_{k<n} sum_{j=1..h} logPoly M (term k j)
  let L (n : ℕ) : ℚ :=
    ∑ k ∈ 𝒞            n, ∑ j ∈ 𝒪          1 h, (logPoly M).eval (term k j)
  have hL_divP2 : ∀ n, DivP p 2 (L n) := by
    intro n
    refine DivP.sum hp _ _ fun k _ => DivP.sum hp _ _ fun j hj => ?_
    have ht := hterm_divP k j hj
    simp only [logPoly, 𝒳                        , 𝒷                       ]
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [𝒩             ] at hd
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
        ∑ d ∈ 𝒪          1 M,
          ((-1 : ℚ) ^ (d - 1) *
            (∑ j ∈ 𝒪          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
            ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (n : ℚ))) := by
      intro n
      simp only [L, logPoly, 𝒳                        , 𝒷                       ]
      rw [𝓱              ]
      have h1 : ∀ j ∈ 𝒪          1 h,
          (∑ k ∈ 𝒞            n, ∑ d ∈ 𝒪          1 M, (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d) =
          ∑ d ∈ 𝒪          1 M, ∑ k ∈ 𝒞            n, (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d :=
        fun _ _ => 𝓱              
      rw [𝒰                rfl h1, 𝓱              ]
      refine 𝒰                rfl fun d _ => ?_
      rw [sdPoly_eval, 𝒿             , 𝓍             ]
      refine 𝒰                rfl fun j _ => ?_
      rw [𝒿             , 𝒿             ]
      refine 𝒰                rfl fun k _ => ?_
      simp only [term, div_pow, mul_pow]
      ring
    rw [hL_expand a, hL_expand b, hL_expand (a - b)]
    simp_rw [← 𝓛                     ]
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [𝒩             ] at hd
    have hfac : ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒪          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (a : ℚ))) -
        ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒪          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (b : ℚ))) -
        ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒪          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval ((a - b : ℕ) : ℚ))) =
        (-1 : ℚ) ^ (d - 1) * (∑ j ∈ 𝒪          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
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
        have hba' : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := 𝔇            hba.le
        push_cast; rw [hba']; ring
      rw [hdiff1]
      simp only [𝔶           , pow_zero, one_mul, pow_one, mul_one, 𝓜           , div_one]
      have hw := wolstenholme_half hp hp5
      have hp2 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have hab : DivP p (padicValNat p (a * b * (a - b))) ((a * b * (a - b) : ℕ) : ℚ) :=
        DivP.of_nat_dvd hp pow_padicValNat_dvd
      have hprod := (hw.mul hp hp2).mul hp hab
      simpa [K, mul_assoc, add_comm, add_left_comm] using hprod
    · -- d >= 2: use sdPoly_diff_divP!
      have hd2 : 2 ≤ d := by omega
      have hsum_j : DivP p 0 (∑ j ∈ 𝒪          1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) := by
        refine DivP.sum hp _ _ fun j hj => ?_
        rw [𝒩             ] at hj
        have hjp : ¬ p ∣ j := 𝒵                        hj.1 (by omega)
        have hpjp : ¬ p ∣ (p - j) := 𝒵                        (by omega) (by omega)
        have hden : ¬ p ∣ ((j * (p - j)) ^ d) := fun hdiv =>
          (hp.dvd_mul.mp (hp.dvd_of_dvd_pow hdiv)).elim hjp hpjp
        have := DivP.inv_nat hden (𝔊           (𝓌           hj.1 (by omega)))
        simpa using this
      have hsd := sdPoly_diff_divP hp hp5 hd2 hba.le hb0 hba
      simpa [K, zero_add] using (hsign.mul hp hsum_j).mul hp hsd
  -- Combine: Phi a ≡ expPoly(L a), Phi b * Phi (a-b) ≡ expPoly(L b + L (a-b)),
  -- and expPoly(L a) ≡ expPoly(L b + L (a-b)) * expPoly(Delta) ≡ expPoly(L b + L (a-b))!
  set Delta := L a - (L b + L (a - b))
  have hDelta' : DivP p K Delta := by simpa [Delta, sub_sub] using hDelta
  have hLa_eq : L a = (L b + L (a - b)) + Delta := by ring
  have hEDelta : DivP p K ((expPoly M).eval Delta - 1) := by
    simp only [expPoly, 𝒳                        , 𝒷                       ]
    rw [𝓰                     ]
    simp only [𝔮                 , 𝓜           , inv_one, pow_zero, mul_one, add_sub_cancel_right]
    refine DivP.sum hp _ _ fun m _ => ?_
    cases m with
    | zero =>
        simp only [𝔵           , Nat.factorial_one, 𝓜           , inv_one, pow_one, one_mul]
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
    simp only [expPoly, 𝒳                        , 𝒷                       ]
    refine DivP.sum hp _ _ fun m _ => ?_
    have hrew : ((m.factorial : ℚ))⁻¹ * y ^ m = y ^ m / (m.factorial : ℚ) := by ring
    rw [hrew]
    exact (DivP.div_nat_of_padic (k := m) (e := m) hp (𝒱                     m)
      (by simpa [two_mul, mul_two] using hy.pow hp m) (padicValNat_factorial_le p m)).mono
      (𝓖           m)
  have hPhi_divP0 : ∀ n, DivP p 0 (Phi n) := by
    intro n
    have h1 : DivP p 0 (Phi n - (expPoly M).eval (L n)) := (hPhi_approx n).mono (𝓖           M)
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
      (∏ k ∈ 𝒞            n, ∏ j ∈ 𝒪          1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))) := by
  have hp_pos : 0 < p := hp.pos
  set h := (p - 1) / 2
  have h2 : 2 * h = p - 1 := by omega
  have hpair : ∀ k : ℕ,
      (∏ j ∈ 𝒪          1 (p - 1), ((k * p + j : ℕ) : ℚ)) =
      ((p - 1).factorial : ℚ) *
      ∏ j ∈ 𝒪          1 h,
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ))) := by
    intro k
    have hsplit : 𝒪          1 (p - 1) = 𝒪          1 h ∪ 𝒪          (h + 1) (p - 1) := by
      ext x; simp only [𝒩             , 𝔭               ]; omega
    have hdisj : Disjoint (𝒪          1 h) (𝒪          (h + 1) (p - 1)) := by
      rw [𝔟                   ]; intro x hx1 hx2; simp only [𝒩             ] at hx1 hx2; omega
    have hfac_split : ((p - 1).factorial : ℚ) =
        ∏ j ∈ 𝒪          1 h, ((j : ℚ) * ((p - j : ℕ) : ℚ)) := by
      have hprod_Icc : ((p - 1).factorial : ℚ) = ∏ j ∈ 𝒪          1 (p - 1), (j : ℚ) := by
        have : ∀ m : ℕ, (m.factorial : ℚ) = ∏ j ∈ 𝒪          1 m, (j : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [𝓓                 , 𝓩           , ih]
              have hIcc : 𝒪          1 (m + 1) = insert (m + 1) (𝒪          1 m) := by
                ext x; simp only [𝒩             , 𝓫                ]; omega
              rw [hIcc, 𝓈                  (by simp)]
        exact this (p - 1)
      rw [hprod_Icc, hsplit, 𝔪                 hdisj, 𝓮                      ]
      congr 1
      refine 𝔬                (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [𝒩             ] at hj ⊢; omega
      · intro a ha b hb hab; simp only [𝒸             , 𝒩             ] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [𝒸             , 𝒩             ] at hy
        exact ⟨p - y, by simp only [𝒸             , 𝒩             ]; omega, by dsimp only; omega⟩
      · intro j hj; simp only [𝒩             ] at hj; congr 1; omega
    rw [hsplit, 𝔪                 hdisj, hfac_split, ← 𝓮                      ]
    have hsecond : (∏ j ∈ 𝒪          (h + 1) (p - 1), ((k * p + j : ℕ) : ℚ)) =
        ∏ j ∈ 𝒪          1 h, ((k * p + (p - j) : ℕ) : ℚ) := by
      refine 𝔬                (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [𝒩             ] at hj ⊢; omega
      · intro a ha b hb hab; simp only [𝒸             , 𝒩             ] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [𝒸             , 𝒩             ] at hy
        exact ⟨p - y, by simp only [𝒸             , 𝒩             ]; omega, by dsimp only; omega⟩
      · intro j hj; simp only [𝒩             ] at hj; congr 2; omega
    rw [hsecond, ← 𝓮                      ]
    refine 𝕥                 rfl fun j hj => ?_
    rw [𝒩             ] at hj
    have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hpjne : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < p - j by omega).ne'
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := 𝔇            (by omega)
    push_cast
    field_simp
    rw [hsub]; ring
  induction n with
  | zero => simp
  | succ n ih =>
      -- ((n+1)*p)! = (n*p)! * (prod_{j=1}^{p-1} (n*p + j)) * ((n+1)*p)
      have hstep : (((n + 1) * p).factorial : ℚ) =
          ((n * p).factorial : ℚ) * (∏ j ∈ 𝒪          1 (p - 1), ((n * p + j : ℕ) : ℚ)) *
          (((n + 1) * p : ℕ) : ℚ) := by
        have hblock : ∀ m : ℕ, ((n * p + m).factorial : ℚ) =
            ((n * p).factorial : ℚ) * ∏ j ∈ 𝒪          1 m, ((n * p + j : ℕ) : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [← add_assoc, 𝓓                 , 𝓩           , ihm]
              have hIcc : 𝒪          1 (m + 1) = insert (m + 1) (𝒪          1 m) := by
                ext x; simp only [𝒩             , 𝓫                ]; omega
              rw [hIcc, 𝓈                  (by simp)]; push_cast; ring
        have h1 := hblock p
        have hIp : 𝒪          1 p = insert p (𝒪          1 (p - 1)) := by
          ext x; simp only [𝒩             , 𝓫                ]; omega
        rw [hIp, 𝓈                  (by simp; omega)] at h1
        have hmul : (n + 1) * p = n * p + p := by ring
        rw [hmul, h1]; ring
      rw [hstep, ih, hpair n, 𝕣                     , 𝓓                 , 𝓩           ,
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
    ∏ k ∈ 𝒞            n, ∏ j ∈ 𝒪          1 h,
      (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))
  -- Exact identity: C(ap, bp) * Phi b * Phi (a-b) = C(a, b) * Phi a
  have hident : ((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b)) =
      (a.choose b : ℚ) * Phi a := by
    have h1 : ((a * p).choose (b * p) : ℚ) * (((b * p).factorial : ℚ) * (((a - b) * p).factorial : ℚ)) =
        ((a * p).factorial : ℚ) := by
      have hnat := 𝓀                                      (Nat.mul_le_mul_right p hba.le)
      rw [← 𝔷          , mul_assoc] at hnat
      exact_mod_cast hnat
    have h2 : (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) =
        (a.factorial : ℚ) := by
      have hnat := 𝓀                                      hba.le
      rw [mul_assoc] at hnat
      exact_mod_cast hnat
    rw [factorial_mul_p_eq p hp hp_odd a, factorial_mul_p_eq p hp hp_odd b,
      factorial_mul_p_eq p hp hp_odd (a - b)] at h1
    have hpow_p : (p : ℚ) ^ a = (p : ℚ) ^ b * (p : ℚ) ^ (a - b) := by
      rw [← pow_add, 𝓭                 hba.le]
    have hpow_f : (((p - 1).factorial : ℚ) ^ a) =
        (((p - 1).factorial : ℚ) ^ b) * (((p - 1).factorial : ℚ) ^ (a - b)) := by
      rw [← pow_add, 𝓭                 hba.le]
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
    have hprod_eq : Phi n = ∏ kj ∈ 𝒞            n ×ˢ 𝒪          1 h,
        (1 + (p : ℚ) ^ 2 * ((kj.1 : ℚ) * ((kj.1 : ℚ) + 1)) /
          ((kj.2 : ℚ) * ((p - kj.2 : ℕ) : ℚ))) := by
      simp only [Phi, 𝔥                  ]
    rw [hprod_eq]
    refine (DivP.prod_one_add (k := 2) hp _ _ fun ⟨k, j⟩ hkj => ?_).mono (by omega)
    rw [𝓑                 , 𝒩             ] at hkj
    have hjp : ¬ p ∣ j := 𝒵                        hkj.2.1 (by omega)
    have hpjp : ¬ p ∣ (p - j) := 𝒵                        (by omega) (by omega)
    have hden : ¬ p ∣ (j * (p - j)) := fun hd => (hp.dvd_mul.mp hd).elim hjp hpjp
    have hinv : DivP p 0 (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
      simpa using DivP.inv_nat hden (𝓌           hkj.2.1 (by omega))
    have hnum : DivP p 2 ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) := by
      have h1 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have h2 := DivP.nat_zero p hp (k * (k + 1))
      simpa [𝓩           , 𝔢           ] using h1.mul hp h2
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
      exact 𝔴.mp             this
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

/-! ### Part 4: Eisenstein Ring ℤ[λ] (λ² - λ + 1 = 0) and Trace -/

private structure Eisen where
  re : ℤ
  im : ℤ

private lemma Eisen.mk_eq {x y : Eisen} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private def Eisen.eZero : Eisen := ⟨0, 0⟩
private def Eisen.eOne : Eisen := ⟨1, 0⟩
private def Eisen.eAdd (x y : Eisen) : Eisen := ⟨x.re + y.re, x.im + y.im⟩
private def Eisen.eNeg (x : Eisen) : Eisen := ⟨-x.re, -x.im⟩
private def Eisen.eSub (x y : Eisen) : Eisen := ⟨x.re - y.re, x.im - y.im⟩
private def Eisen.eMul (x y : Eisen) : Eisen :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

private instance : CommRing Eisen where
  zero := Eisen.eZero
  one := Eisen.eOne
  add := Eisen.eAdd
  neg := Eisen.eNeg
  sub := Eisen.eSub
  mul := Eisen.eMul
  add_assoc a b c := by
    apply Eisen.mk_eq
    · change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring
    · change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring
  zero_add a := by
    apply Eisen.mk_eq
    · change 0 + a.re = a.re; ring
    · change 0 + a.im = a.im; ring
  add_zero a := by
    apply Eisen.mk_eq
    · change a.re + 0 = a.re; ring
    · change a.im + 0 = a.im; ring
  nsmul n x := ⟨(n : ℤ) * x.re, (n : ℤ) * x.im⟩
  nsmul_zero x := by
    apply Eisen.mk_eq
    · change (0 : ℤ) * x.re = 0; ring
    · change (0 : ℤ) * x.im = 0; ring
  nsmul_succ n x := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring
  add_comm a b := by
    apply Eisen.mk_eq
    · change a.re + b.re = b.re + a.re; ring
    · change a.im + b.im = b.im + a.im; ring
  zsmul n x := ⟨n * x.re, n * x.im⟩
  zsmul_zero' x := by
    apply Eisen.mk_eq
    · change (0 : ℤ) * x.re = 0; ring
    · change (0 : ℤ) * x.im = 0; ring
  zsmul_succ' n x := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring
  zsmul_neg' n x := by
    apply Eisen.mk_eq
    · change 𝔩           n * x.re = -(((n + 1 : ℕ) : ℤ) * x.re)
      rw [𝔳             ]; push_cast; ring
    · change 𝔩           n * x.im = -(((n + 1 : ℕ) : ℤ) * x.im)
      rw [𝔳             ]; push_cast; ring
  neg_add_cancel a := by
    apply Eisen.mk_eq
    · change -a.re + a.re = 0; ring
    · change -a.im + a.im = 0; ring
  sub_eq_add_neg a b := by
    apply Eisen.mk_eq
    · change a.re - b.re = a.re + -b.re; ring
    · change a.im - b.im = a.im + -b.im; ring
  mul_assoc a b c := by
    apply Eisen.mk_eq
    · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
    · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re + a.im * b.im) * c.re +
        (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + b.im * c.im) + a.im * (b.re * c.re - b.im * c.im) +
        a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  one_mul a := by
    apply Eisen.mk_eq
    · change 1 * a.re - 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re + 0 * a.im = a.im; ring
  mul_one a := by
    apply Eisen.mk_eq
    · change a.re * 1 - a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 + a.im * 0 = a.im; ring
  left_distrib a b c := by
    apply Eisen.mk_eq
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im) =
        (a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im)
      ring
  right_distrib a b c := by
    apply Eisen.mk_eq
    · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re + (a.im + b.im) * c.im =
        (a.re * c.im + a.im * c.re + a.im * c.im) + (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  zero_mul a := by
    apply Eisen.mk_eq
    · change 0 * a.re - 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re + 0 * a.im = 0; ring
  mul_zero a := by
    apply Eisen.mk_eq
    · change a.re * 0 - a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 + a.im * 0 = 0; ring
  mul_comm a b := by
    apply Eisen.mk_eq
    · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
    · change a.re * b.im + a.im * b.re + a.im * b.im = b.re * a.im + b.im * a.re + b.im * a.im; ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by apply Eisen.mk_eq <;> rfl
  natCast_succ n := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · change (0 : ℤ) = 0 + 0; ring
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by apply Eisen.mk_eq <;> rfl
  intCast_negSucc n := by
    apply Eisen.mk_eq
    · change 𝔩           n = -((n + 1 : ℕ) : ℤ); omega
    · rfl

private lemma Eisen.zero_re : (0 : Eisen).re = 0 := rfl
private lemma Eisen.zero_im : (0 : Eisen).im = 0 := rfl
private lemma Eisen.one_re : (1 : Eisen).re = 1 := rfl
private lemma Eisen.one_im : (1 : Eisen).im = 0 := rfl
private lemma Eisen.add_re (x y : Eisen) : (x + y).re = x.re + y.re := rfl
private lemma Eisen.add_im (x y : Eisen) : (x + y).im = x.im + y.im := rfl
private lemma Eisen.mul_re (x y : Eisen) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma Eisen.mul_im (x y : Eisen) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
private lemma Eisen.natCast_re (n : ℕ) : (n : Eisen).re = (n : ℤ) := rfl
private lemma Eisen.natCast_im (n : ℕ) : (n : Eisen).im = 0 := rfl
private lemma Eisen.intCast_re (z : ℤ) : (z : Eisen).re = z := rfl
private lemma Eisen.intCast_im (z : ℤ) : (z : Eisen).im = 0 := rfl

private def eLam : Eisen := ⟨0, 1⟩
private def eLamInv : Eisen := ⟨1, -1⟩

private lemma eLam_mul_inv : eLam * eLamInv = 1 := by
  apply Eisen.mk_eq <;> simp [eLam, eLamInv, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eLam_add_inv : eLam + eLamInv = 1 := by
  apply Eisen.mk_eq <;> simp [eLam, eLamInv, Eisen.add_re, Eisen.add_im, Eisen.one_re, Eisen.one_im]

private lemma eLam_pow_six : eLam ^ 6 = 1 := by
  apply Eisen.mk_eq <;>
    simp [pow_succ, pow_zero, eLam, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eLamInv_eq_pow_five : eLamInv = eLam ^ 5 := by
  apply Eisen.mk_eq <;>
    simp [pow_succ, pow_zero, eLam, eLamInv, Eisen.mul_re, Eisen.mul_im]

private def eTr : Eisen →+ ℤ where
  toFun z := 2 * z.re + z.im
  map_zero' := rfl
  map_add' x y := by
    simp only [Eisen.add_re, Eisen.add_im]
    ring

private lemma eTr_apply (z : Eisen) : eTr z = 2 * z.re + z.im := rfl

private lemma eTr_intCast (z : ℤ) : eTr (z : Eisen) = 2 * z := by
  rw [eTr_apply, Eisen.intCast_re, Eisen.intCast_im]; ring

private lemma eTr_natCast_mul (n : ℕ) (z : Eisen) : eTr ((n : Eisen) * z) = (n : ℤ) * eTr z := by
  rw [eTr_apply, eTr_apply, Eisen.mul_re, Eisen.mul_im, Eisen.natCast_re, Eisen.natCast_im]
  ring

private lemma eLam_pow_mod_six (t : ℕ) : eLam ^ t = eLam ^ (t % 6) := by
  conv_lhs => rw [← Nat.div_add_mod t 6, pow_add, pow_mul, eLam_pow_six, one_pow, one_mul]

private lemma eTr_eLam_pow_neg (t : ℕ) : eTr (eLam ^ (6 - t % 6)) = eTr (eLam ^ (t % 6)) := by
  have hlt : t % 6 < 6 := 𝔾          t (by omega)
  interval_cases (t % 6) <;>
    simp [eTr_apply, pow_succ, pow_zero, eLam, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eTr_weight_mul_p {p M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : j ≤ 2 * M) :
    eTr (eLam ^ (j * p) * eLamInv ^ (2 * (M * p) - j * p)) =
      eTr (eLam ^ j * eLamInv ^ (2 * M - j)) := by
  rw [eLamInv_eq_pow_five, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  have hsub : 2 * (M * p) - j * p = (2 * M - j) * p := by
    have h1 : 2 * (M * p) = (2 * M) * p := by ring
    rw [h1, ← 𝔷          ]
  rw [hsub, show j * p + 5 * ((2 * M - j) * p) = (j + 5 * (2 * M - j)) * p by ring]
  set t := j + 5 * (2 * M - j)
  have hp_not2 : ¬ 2 ∣ p := fun h => by
    have := (𝔔                          Nat.prime_two hp).mp h; omega
  have hp_not3 : ¬ 3 ∣ p := fun h => by
    have := (𝔔                          Nat.prime_three hp).mp h; omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · rw [eLam_pow_mod_six (t * p), eLam_pow_mod_six t]
    have hm : (t * p) % 6 = t % 6 := by
      rw [𝔨          , h1, mul_one, Nat.mod_mod]
    rw [hm]
  · rw [eLam_pow_mod_six (t * p), eLam_pow_mod_six t]
    by_cases ht0 : t % 6 = 0
    · have hm : (t * p) % 6 = 0 := by rw [𝔨          , ht0, zero_mul, Nat.zero_mod]
      rw [hm, ht0]
    · have hm : (t * p) % 6 = 6 - t % 6 := by
        rw [𝔨          , h5]
        have hlt : t % 6 < 6 := 𝔾          t (by omega)
        omega
      rw [hm]
      exact eTr_eLam_pow_neg t

/-! ### Part 5: 3-Variable MacMahon Identity via 4-Term Polynomial Recurrence -/

private noncomputable def mv3 (m₁ m₂ m₃ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m₁, m₂, m₃]

private lemma mv3_apply_0 (a b c : ℕ) : mv3 a b c 0 = a := rfl
private lemma mv3_apply_1 (a b c : ℕ) : mv3 a b c 1 = b := rfl
private lemma mv3_apply_2 (a b c : ℕ) : mv3 a b c 2 = c := rfl

private lemma mv3_zero : mv3 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

private lemma single0_add_mv3 (a b c : ℕ) : Finsupp.single (0 : Fin 3) 1 + mv3 a b c = mv3 (a + 1) b c := by
  ext i; fin_cases i <;> simp [mv3, 𝔣           ]

private lemma single1_add_mv3 (a b c : ℕ) : Finsupp.single (1 : Fin 3) 1 + mv3 a b c = mv3 a (b + 1) c := by
  ext i; fin_cases i <;> simp [mv3, 𝔣           ]

private lemma single2_add_mv3 (a b c : ℕ) : Finsupp.single (2 : Fin 3) 1 + mv3 a b c = mv3 a b (c + 1) := by
  ext i; fin_cases i <;> simp [mv3, 𝔣           ]

private lemma X_pow_mul_three {R : Type*} [CommRing R] (a b c : ℕ) :
    (𝒜              (0 : Fin 3) ^ a * 𝒜              (1 : Fin 3) ^ b * 𝒜              (2 : Fin 3) ^ c :
      MvPolynomial (Fin 3) R) =
      𝒹                     (mv3 a b c) 1 := by
  rw [𝓚                             , 𝓚                             , 𝓚                             ,
    𝔄                        , 𝔄                        , mul_one, mul_one]
  have hd : Finsupp.single (0 : Fin 3) a + Finsupp.single (1 : Fin 3) b + Finsupp.single (2 : Fin 3) c =
      mv3 a b c := by
    ext i; fin_cases i <;> simp [mv3]
  rw [hd]

private noncomputable def P3 : MvPolynomial (Fin 3) ℤ :=
  𝒜              0 * 𝒜              1 + 𝒜              0 * 𝒜              2 +
    𝒜              1 * 𝒜              2 + 𝒜              0 * 𝒜              1 * 𝒜              2

private noncomputable def Q3 : MvPolynomial (Fin 3) ℤ :=
  𝒜              0 * 𝒜              1 + 𝒜              0 * 𝒜              2 +
    𝒜              1 * 𝒜              2

private lemma coeff_P3_pow_eq_zero_of_lt :
    ∀ k : ℕ, ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 < 2 * k → 𝒥                  d (P3 ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
      intro d hd
      rw [pow_succ']
      have hX01 : 𝒥                  d (𝒜              0 * 𝒜              1 * P3 ^ k) = 0 := by
        rw [mul_assoc, 𝒦                        ]
        split_ifs with h0
        · rw [𝒦                        ]
          split_ifs with h1
          · refine ih _ ?_
            simp only [Finsupp.mem_support_iff, ne_eq] at h0 h1
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h1 ⊢
            omega
          · rfl
        · rfl
      have hX02 : 𝒥                  d (𝒜              0 * 𝒜              2 * P3 ^ k) = 0 := by
        rw [mul_assoc, 𝒦                        ]
        split_ifs with h0
        · rw [𝒦                        ]
          split_ifs with h2
          · refine ih _ ?_
            simp only [Finsupp.mem_support_iff, ne_eq] at h0 h2
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h2 ⊢
            omega
          · rfl
        · rfl
      have hX12 : 𝒥                  d (𝒜              1 * 𝒜              2 * P3 ^ k) = 0 := by
        rw [mul_assoc, 𝒦                        ]
        split_ifs with h1
        · rw [𝒦                        ]
          split_ifs with h2
          · refine ih _ ?_
            simp only [Finsupp.mem_support_iff, ne_eq] at h1 h2
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h2 ⊢
            omega
          · rfl
        · rfl
      have hX012 : 𝒥                  d (𝒜              0 * 𝒜              1 * 𝒜              2 * P3 ^ k) = 0 := by
        rw [mul_assoc, mul_assoc, 𝒦                        ]
        split_ifs with h0
        · rw [𝒦                        ]
          split_ifs with h1
          · rw [𝒦                        ]
            split_ifs with h2
            · refine ih _ ?_
              simp only [Finsupp.mem_support_iff, ne_eq] at h0 h1 h2
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h1 h2 ⊢
              omega
            · rfl
          · rfl
        · rfl
      have hexp : P3 * P3 ^ k =
          𝒜              0 * 𝒜              1 * P3 ^ k + 𝒜              0 * 𝒜              2 * P3 ^ k +
          𝒜              1 * 𝒜              2 * P3 ^ k + 𝒜              0 * 𝒜              1 * 𝒜              2 * P3 ^ k := by
        conv_lhs => arg 1; unfold P3
        ring
      rw [hexp, 𝒻                     , 𝒻                     , 𝒻                     ,
        hX01, hX02, hX12, hX012]
      ring

private noncomputable def dA (m₁ m₂ m₃ : ℕ) : ℤ :=
  𝒥                  (mv3 m₁ m₂ m₃) (∑ k ∈ 𝒞            (m₁ + m₂ + m₃ + 1), P3 ^ k)

private lemma dA_eq_sum_of_le {m₁ m₂ m₃ K : ℕ} (hK : m₁ + m₂ + m₃ ≤ K) :
    𝒥                  (mv3 m₁ m₂ m₃) (∑ k ∈ 𝒞            (K + 1), P3 ^ k) = dA m₁ m₂ m₃ := by
  unfold dA
  rw [𝒽                     , 𝒽                     ]
  symm
  refine 𝕝                 (𝕢                 (by omega)) fun k hk hnot => ?_
  rw [𝒢               ] at hk hnot
  exact coeff_P3_pow_eq_zero_of_lt k (mv3 m₁ m₂ m₃) (by simp [mv3]; omega)

private lemma coeff_P3_mul_mv3 {F : MvPolynomial (Fin 3) ℤ} {a b c : ℕ} :
    𝒥                  (mv3 a b c) (P3 * F) =
      (if 1 ≤ a ∧ 1 ≤ b then 𝒥                  (mv3 (a - 1) (b - 1) c) F else 0) +
      (if 1 ≤ a ∧ 1 ≤ c then 𝒥                  (mv3 (a - 1) b (c - 1)) F else 0) +
      (if 1 ≤ b ∧ 1 ≤ c then 𝒥                  (mv3 a (b - 1) (c - 1)) F else 0) +
      (if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then 𝒥                  (mv3 (a - 1) (b - 1) (c - 1)) F else 0) := by
  have hexp : P3 * F =
      𝒜              0 * (𝒜              1 * F) +
      𝒜              0 * (𝒜              2 * F) +
      𝒜              1 * (𝒜              2 * F) +
      𝒜              0 * (𝒜              1 * (𝒜              2 * F)) := by
    unfold P3; ring
  rw [hexp, 𝒻                     , 𝒻                     , 𝒻                     ]
  have h01 : 𝒥                  (mv3 a b c) (𝒜              0 * (𝒜              1 * F)) =
      if 1 ≤ a ∧ 1 ≤ b then 𝒥                  (mv3 (a - 1) (b - 1) c) F else 0 := by
    by_cases h : 1 ≤ a ∧ 1 ≤ b
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 0 1 + (Finsupp.single 1 1 + mv3 (a - 1) (b - 1) c) := by
        rw [single1_add_mv3, single0_add_mv3, 𝒶                  h.1, 𝒶                  h.2]
      rw [heq, 𝒬                       , 𝒬                       ]
    · rw [if_neg h, 𝒦                        ]
      split_ifs with h0
      · rw [𝒦                        ]
        split_ifs with h1
        · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_0, mv3_apply_1] at h0 h1
          omega
        · rfl
      · rfl
  have h02 : 𝒥                  (mv3 a b c) (𝒜              0 * (𝒜              2 * F)) =
      if 1 ≤ a ∧ 1 ≤ c then 𝒥                  (mv3 (a - 1) b (c - 1)) F else 0 := by
    by_cases h : 1 ≤ a ∧ 1 ≤ c
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 0 1 + (Finsupp.single 2 1 + mv3 (a - 1) b (c - 1)) := by
        rw [single2_add_mv3, single0_add_mv3, 𝒶                  h.1, 𝒶                  h.2]
      rw [heq, 𝒬                       , 𝒬                       ]
    · rw [if_neg h, 𝒦                        ]
      split_ifs with h0
      · rw [𝒦                        ]
        split_ifs with h2
        · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_0, mv3_apply_2] at h0 h2
          omega
        · rfl
      · rfl
  have h12 : 𝒥                  (mv3 a b c) (𝒜              1 * (𝒜              2 * F)) =
      if 1 ≤ b ∧ 1 ≤ c then 𝒥                  (mv3 a (b - 1) (c - 1)) F else 0 := by
    by_cases h : 1 ≤ b ∧ 1 ≤ c
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 a (b - 1) (c - 1)) := by
        rw [single2_add_mv3, single1_add_mv3, 𝒶                  h.1, 𝒶                  h.2]
      rw [heq, 𝒬                       , 𝒬                       ]
    · rw [if_neg h, 𝒦                        ]
      split_ifs with h1
      · rw [𝒦                        ]
        split_ifs with h2
        · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_1, mv3_apply_2] at h1 h2
          omega
        · rfl
      · rfl
  have h012 : 𝒥                  (mv3 a b c) (𝒜              0 * (𝒜              1 * (𝒜              2 * F))) =
      if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then 𝒥                  (mv3 (a - 1) (b - 1) (c - 1)) F else 0 := by
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 0 1 + (Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 (a - 1) (b - 1) (c - 1))) := by
        rw [single2_add_mv3, single1_add_mv3, single0_add_mv3,
          𝒶                  h.1, 𝒶                  h.2.1, 𝒶                  h.2.2]
      rw [heq, 𝒬                       , 𝒬                       , 𝒬                       ]
    · rw [if_neg h, 𝒦                        ]
      split_ifs with h0
      · rw [𝒦                        ]
        split_ifs with h1
        · rw [𝒦                        ]
          split_ifs with h2
          · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_0, mv3_apply_1, mv3_apply_2] at h0 h1 h2
            omega
          · rfl
        · rfl
      · rfl
  rw [h01, h02, h12, h012]

private lemma dA_rec (a b c : ℕ) (hpos : 0 < a + b + c) :
    dA a b c =
      (if 1 ≤ a ∧ 1 ≤ b then dA (a - 1) (b - 1) c else 0) +
      (if 1 ≤ a ∧ 1 ≤ c then dA (a - 1) b (c - 1) else 0) +
      (if 1 ≤ b ∧ 1 ≤ c then dA a (b - 1) (c - 1) else 0) +
      (if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then dA (a - 1) (b - 1) (c - 1) else 0) := by
  set S := a + b + c
  have hsum_id : (∑ k ∈ 𝒞            (S + 1), P3 ^ k) = 1 + P3 * (∑ k ∈ 𝒞            S, P3 ^ k) := by
    rw [𝓰                     , pow_zero, 𝒿             , add_comm]
    congr 1; refine 𝒰                rfl fun k _ => by rw [pow_succ']
  conv_lhs => unfold dA
  rw [hsum_id, 𝒻                     , 𝔉                     ]
  have hne : (0 : Fin 3 →₀ ℕ) ≠ mv3 a b c := by
    intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    have h2 := congrArg (fun f => f 2) h
    simp only [Finsupp.coe_zero, Pi.zero_apply, mv3_apply_0, mv3_apply_1, mv3_apply_2] at h0 h1 h2
    omega
  rw [if_neg hne, zero_add, coeff_P3_mul_mv3]
  have hS : S = (S - 1) + 1 := by omega
  have h1 : (if 1 ≤ a ∧ 1 ≤ b then 𝒥                  (mv3 (a - 1) (b - 1) c) (∑ k ∈ 𝒞            S, P3 ^ k) else 0) =
      if 1 ≤ a ∧ 1 ≤ b then dA (a - 1) (b - 1) c else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  have h2 : (if 1 ≤ a ∧ 1 ≤ c then 𝒥                  (mv3 (a - 1) b (c - 1)) (∑ k ∈ 𝒞            S, P3 ^ k) else 0) =
      if 1 ≤ a ∧ 1 ≤ c then dA (a - 1) b (c - 1) else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  have h3 : (if 1 ≤ b ∧ 1 ≤ c then 𝒥                  (mv3 a (b - 1) (c - 1)) (∑ k ∈ 𝒞            S, P3 ^ k) else 0) =
      if 1 ≤ b ∧ 1 ≤ c then dA a (b - 1) (c - 1) else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  have h4 : (if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then 𝒥                  (mv3 (a - 1) (b - 1) (c - 1)) (∑ k ∈ 𝒞            S, P3 ^ k) else 0) =
      if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then dA (a - 1) (b - 1) (c - 1) else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  rw [h1, h2, h3, h4]

private noncomputable def L1 : MvPolynomial (Fin 3) Eisen := 𝒜              1 + 𝒜              2
private noncomputable def L2 : MvPolynomial (Fin 3) Eisen := 𝒜              0 + 𝒲              eLam * 𝒜              2
private noncomputable def L3 : MvPolynomial (Fin 3) Eisen := 𝒜              0 + 𝒲              eLamInv * 𝒜              1

private lemma L123_identity :
    L1 * L2 * L3 =
      𝒜              0 * 𝒜              1 * L3 +
      𝒜              0 * 𝒜              2 * L2 +
      𝒜              1 * 𝒜              2 * L1 +
      𝒜              0 * 𝒜              1 * 𝒜              2 := by
  unfold L1 L2 L3
  have hmul : 𝒲              eLam * 𝒲              eLamInv = (1 : MvPolynomial (Fin 3) Eisen) := by
    rw [← map_mul, eLam_mul_inv, map_one]
  have hadd : 𝒲              eLam + 𝒲              eLamInv = (1 : MvPolynomial (Fin 3) Eisen) := by
    rw [← map_add, eLam_add_inv, map_one]
  linear_combination
    𝒜              1 * 𝒜              2 * (𝒜              1 + 𝒜              2) * hmul +
    𝒜              0 * 𝒜              1 * 𝒜              2 * hadd

private noncomputable def cA (m₁ m₂ m₃ : ℕ) : Eisen :=
  𝒥                  (mv3 m₁ m₂ m₃) (L1 ^ m₁ * L2 ^ m₂ * L3 ^ m₃)

private lemma coeff_X_pow_mul_zero_eq {R : Type*} [CommRing R] (s : Fin 3) (d : Fin 3 →₀ ℕ) (hd : d s = 0)
    (a : R) (t : Fin 3) (m : ℕ) (F : MvPolynomial (Fin 3) R) :
    𝒥                  d ((𝒜              s + 𝒲              a * 𝒜              t) ^ m * F) =
      a ^ m * 𝒥                  d (𝒜              t ^ m * F) := by
  rw [add_pow, 𝓍             , 𝒽                     , 𝒴                    0]
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, 𝓜           , mul_one,
      mul_pow, ← map_pow, mul_assoc, 𝔹                       ]
  · intro i _ hi0
    have hipos : 1 ≤ i := 𝓪                  hi0
    have hpow : (𝒜              s : MvPolynomial (Fin 3) R) ^ i =
        𝒜              s * 𝒜              s ^ (i - 1) := by
      conv_lhs => rw [← 𝒶                  hipos, pow_succ']
    rw [hpow, mul_assoc, mul_assoc, mul_assoc, 𝒦                        ]
    rw [if_neg (by simp [hd])]
  · intro h; exact absurd (𝒢.mpr                (𝔡            m)) h

private lemma cA_zero_1 (b c : ℕ) : cA 0 b c = if b = c then 1 else 0 := by
  unfold cA
  rw [pow_zero, one_mul, L2, coeff_X_pow_mul_zero_eq 0 (mv3 0 b c) rfl eLam 2 b (L3 ^ c),
    mul_comm (𝒜              2 ^ b), L3,
    coeff_X_pow_mul_zero_eq 0 (mv3 0 b c) rfl eLamInv 1 c (𝒜              2 ^ b)]
  have hmon : (𝒜              (1 : Fin 3) ^ c * 𝒜              (2 : Fin 3) ^ b : MvPolynomial (Fin 3) Eisen) =
      𝒹                     (mv3 0 c b) 1 := by
    simpa [pow_zero, one_mul] using X_pow_mul_three (R := Eisen) 0 c b
  rw [hmon, 𝓋                          ]
  have hiff : mv3 0 c b = mv3 0 b c ↔ b = c := by
    constructor
    · intro h; have := congrArg (fun f => f 1) h; simpa [mv3] using this.symm
    · intro h; subst h; rfl
  by_cases hbc : b = c
  · rw [if_pos (hiff.mpr hbc), if_pos hbc, hbc, mul_one, ← mul_pow, eLam_mul_inv, one_pow]
  · rw [if_neg (fun h => hbc (hiff.mp h)), if_neg hbc, mul_zero, mul_zero]

private lemma cA_zero_2 (a c : ℕ) : cA a 0 c = if a = c then 1 else 0 := by
  unfold cA
  rw [pow_zero, mul_one]
  have hL1 : L1 = 𝒜              1 + 𝒲              (1 : Eisen) * 𝒜              2 := by
    unfold L1; simp
  rw [hL1, coeff_X_pow_mul_zero_eq 1 (mv3 a 0 c) rfl 1 2 a (L3 ^ c), one_pow, one_mul,
    mul_comm (𝒜              2 ^ a)]
  have hL3_0 : 𝒥                  (mv3 a 0 c) (L3 ^ c * 𝒜              2 ^ a) =
      𝒥                  (mv3 a 0 c) (𝒜              0 ^ c * 𝒜              2 ^ a) := by
    rw [show L3 = 𝒜              1 * 𝒲              eLamInv + 𝒜              0 by unfold L3; ring,
      add_pow, 𝓍             , 𝒽                     , 𝒴                    0]
    · simp
    · intro i _ hi0
      have hipos : 1 ≤ i := 𝓪                  hi0
      have hpow : ((𝒜              (1 : Fin 3) * 𝒲              eLamInv : MvPolynomial (Fin 3) Eisen)) ^ i =
          𝒜              1 * (𝒲              eLamInv * (𝒜              1 * 𝒲              eLamInv) ^ (i - 1)) := by
        conv_lhs => rw [← 𝒶                  hipos, pow_succ']
        ring
      rw [hpow, mul_assoc, mul_assoc, mul_assoc, 𝒦                        ]
      rw [if_neg (by simp [mv3])]
    · intro h; exact absurd (𝒢.mpr                (𝔡            c)) h
  rw [hL3_0]
  have hmon : (𝒜              (0 : Fin 3) ^ c * 𝒜              (2 : Fin 3) ^ a : MvPolynomial (Fin 3) Eisen) =
      𝒹                     (mv3 c 0 a) 1 := by
    simpa [pow_zero, mul_one] using X_pow_mul_three (R := Eisen) c 0 a
  rw [hmon, 𝓋                          ]
  have hiff : mv3 c 0 a = mv3 a 0 c ↔ a = c := by
    constructor
    · intro h; have := congrArg (fun f => f 0) h; simpa [mv3] using this.symm
    · intro h; subst h; rfl
  by_cases hac : a = c
  · rw [if_pos (hiff.mpr hac), if_pos hac]
  · rw [if_neg (fun h => hac (hiff.mp h)), if_neg hac]

private lemma cA_zero_3 (a b : ℕ) : cA a b 0 = if a = b then 1 else 0 := by
  unfold cA
  rw [pow_zero, mul_one]
  have hL1 : L1 = 𝒜              2 + 𝒲              (1 : Eisen) * 𝒜              1 := by
    unfold L1; simp [add_comm]
  rw [hL1, coeff_X_pow_mul_zero_eq 2 (mv3 a b 0) rfl 1 1 a (L2 ^ b), one_pow, one_mul,
    mul_comm (𝒜              1 ^ a)]
  have hL2_0 : 𝒥                  (mv3 a b 0) (L2 ^ b * 𝒜              1 ^ a) =
      𝒥                  (mv3 a b 0) (𝒜              0 ^ b * 𝒜              1 ^ a) := by
    rw [show L2 = 𝒜              2 * 𝒲              eLam + 𝒜              0 by unfold L2; ring,
      add_pow, 𝓍             , 𝒽                     , 𝒴                    0]
    · simp
    · intro i _ hi0
      have hipos : 1 ≤ i := 𝓪                  hi0
      have hpow : ((𝒜              (2 : Fin 3) * 𝒲              eLam : MvPolynomial (Fin 3) Eisen)) ^ i =
          𝒜              2 * (𝒲              eLam * (𝒜              2 * 𝒲              eLam) ^ (i - 1)) := by
        conv_lhs => rw [← 𝒶                  hipos, pow_succ']
        ring
      rw [hpow, mul_assoc, mul_assoc, mul_assoc, 𝒦                        ]
      rw [if_neg (by simp [mv3])]
    · intro h; exact absurd (𝒢.mpr                (𝔡            b)) h
  rw [hL2_0]
  have hmon : (𝒜              (0 : Fin 3) ^ b * 𝒜              (1 : Fin 3) ^ a : MvPolynomial (Fin 3) Eisen) =
      𝒹                     (mv3 b a 0) 1 := by
    simpa [pow_zero, mul_one] using X_pow_mul_three (R := Eisen) b a 0
  rw [hmon, 𝓋                          ]
  have hiff : mv3 b a 0 = mv3 a b 0 ↔ a = b := by
    constructor
    · intro h; have := congrArg (fun f => f 0) h; simpa [mv3] using this.symm
    · intro h; subst h; rfl
  by_cases hab : a = b
  · rw [if_pos (hiff.mpr hab), if_pos hab]
  · rw [if_neg (fun h => hab (hiff.mp h)), if_neg hab]

private lemma cA_succ_rec (a b c : ℕ) :
    cA (a + 1) (b + 1) (c + 1) =
      cA a b (c + 1) + cA a (b + 1) c + cA (a + 1) b c + cA a b c := by
  unfold cA
  have hpow : L1 ^ (a + 1) * L2 ^ (b + 1) * L3 ^ (c + 1) =
      (L1 * L2 * L3) * (L1 ^ a * L2 ^ b * L3 ^ c) := by ring
  rw [hpow, L123_identity]
  have hexp : (𝒜              0 * 𝒜              1 * L3 + 𝒜              0 * 𝒜              2 * L2 +
      𝒜              1 * 𝒜              2 * L1 + 𝒜              0 * 𝒜              1 * 𝒜              2) *
      (L1 ^ a * L2 ^ b * L3 ^ c) =
      𝒜              0 * (𝒜              1 * (L1 ^ a * L2 ^ b * L3 ^ (c + 1))) +
      𝒜              0 * (𝒜              2 * (L1 ^ a * L2 ^ (b + 1) * L3 ^ c)) +
      𝒜              1 * (𝒜              2 * (L1 ^ (a + 1) * L2 ^ b * L3 ^ c)) +
      𝒜              0 * (𝒜              1 * (𝒜              2 * (L1 ^ a * L2 ^ b * L3 ^ c))) := by
    ring
  rw [hexp, 𝒻                     , 𝒻                     , 𝒻                     ]
  have e1 : mv3 (a + 1) (b + 1) (c + 1) = Finsupp.single 0 1 + (Finsupp.single 1 1 + mv3 a b (c + 1)) := by
    rw [single1_add_mv3, single0_add_mv3]
  have e2 : mv3 (a + 1) (b + 1) (c + 1) = Finsupp.single 0 1 + (Finsupp.single 2 1 + mv3 a (b + 1) c) := by
    rw [single2_add_mv3, single0_add_mv3]
  have e3 : mv3 (a + 1) (b + 1) (c + 1) = Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 (a + 1) b c) := by
    rw [single2_add_mv3, single1_add_mv3]
  have e4 : mv3 (a + 1) (b + 1) (c + 1) =
      Finsupp.single 0 1 + (Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 a b c)) := by
    rw [single2_add_mv3, single1_add_mv3, single0_add_mv3]
  congr 1
  · congr 1
    · congr 1
      · rw [e1, 𝒬                       , 𝒬                       ]
      · rw [e2, 𝒬                       , 𝒬                       ]
    · rw [e3, 𝒬                       , 𝒬                       ]
  · rw [e4, 𝒬                       , 𝒬                       , 𝒬                       ]

private lemma dA_eq_cA : ∀ s a b c : ℕ, a + b + c = s → (dA a b c : Eisen) = cA a b c := by
  intro s
  induction s using 𝔜                       with
  | h s ih =>
      intro a b c habc
      cases a with
      | zero =>
          cases b with
          | zero =>
              cases c with
              | zero =>
                  have hd0 : dA 0 0 0 = 1 := by
                    unfold dA; simp [mv3_zero, 𝔉                     ]
                  rw [hd0, cA_zero_1, if_pos rfl, Int.cast_one]
              | succ c =>
                  rw [dA_rec 0 0 (c + 1) (by omega), cA_zero_1]; simp
          | succ b =>
              cases c with
              | zero =>
                  rw [dA_rec 0 (b + 1) 0 (by omega), cA_zero_1]; simp
              | succ c =>
                  have hstep : dA 0 (b + 1) (c + 1) = dA 0 b c := by
                    rw [dA_rec 0 (b + 1) (c + 1) (by omega)]; simp
                  rw [hstep, ih (b + c) (by omega) 0 b c (by omega), cA_zero_1, cA_zero_1]
                  simp
      | succ a =>
          cases b with
          | zero =>
              cases c with
              | zero =>
                  rw [dA_rec (a + 1) 0 0 (by omega), cA_zero_2]; simp
              | succ c =>
                  have hstep : dA (a + 1) 0 (c + 1) = dA a 0 c := by
                    rw [dA_rec (a + 1) 0 (c + 1) (by omega)]; simp
                  rw [hstep, ih (a + c) (by omega) a 0 c (by omega), cA_zero_2, cA_zero_2]
                  simp
          | succ b =>
              cases c with
              | zero =>
                  have hstep : dA (a + 1) (b + 1) 0 = dA a b 0 := by
                    rw [dA_rec (a + 1) (b + 1) 0 (by omega)]; simp
                  rw [hstep, ih (a + b) (by omega) a b 0 (by omega), cA_zero_3, cA_zero_3]
                  simp
              | succ c =>
                  have hstep : dA (a + 1) (b + 1) (c + 1) =
                      dA a b (c + 1) + dA a (b + 1) c + dA (a + 1) b c + dA a b c := by
                    rw [dA_rec (a + 1) (b + 1) (c + 1) (by omega)]; simp
                  rw [hstep]
                  push_cast
                  rw [ih (a + b + (c + 1)) (by omega) a b (c + 1) (by omega),
                    ih (a + (b + 1) + c) (by omega) a (b + 1) c (by omega),
                    ih ((a + 1) + b + c) (by omega) (a + 1) b c (by omega),
                    ih (a + b + c) (by omega) a b c (by omega),
                    cA_succ_rec]

private lemma eisen_monomial_rearr (m k i j : ℕ) :
    𝒜              (1 : Fin 3) ^ k * 𝒜              2 ^ (m - k) * (m.choose k : MvPolynomial (Fin 3) Eisen) *
      (𝒜              0 ^ i * (𝒲              eLam * 𝒜              2) ^ (m - i) *
        (m.choose i : MvPolynomial (Fin 3) Eisen)) *
      (𝒜              0 ^ j * (𝒲              eLamInv * 𝒜              1) ^ (m - j) *
        (m.choose j : MvPolynomial (Fin 3) Eisen)) =
    𝒹                     (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i)))
      (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) * (eLam ^ (m - i) * eLamInv ^ (m - j))) := by
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
  have hC : 𝒲              (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) *
      (eLam ^ (m - i) * eLamInv ^ (m - j))) *
      𝒹                     (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i))) (1 : Eisen) =
      𝒹                     (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i)))
        (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) * (eLam ^ (m - i) * eLamInv ^ (m - j))) := by
    rw [𝓼                          , mul_one]
  rw [← hC, ← X_pow_mul_three (R := Eisen), map_mul, map_mul, map_natCast]
  push_cast
  rw [pow_add, pow_add, pow_add]
  ring

private lemma L123_pow_expand (m : ℕ) :
    L1 ^ m * L2 ^ m * L3 ^ m =
      ∑ k ∈ 𝒞            (m + 1), ∑ i ∈ 𝒞            (m + 1), ∑ j ∈ 𝒞            (m + 1),
        𝒹                     (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i)))
          (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) * (eLam ^ (m - i) * eLamInv ^ (m - j))) := by
  have h12 : L1 ^ m * L2 ^ m =
      ∑ k ∈ 𝒞            (m + 1), ∑ i ∈ 𝒞            (m + 1),
        (𝒜              1 ^ k * 𝒜              2 ^ (m - k) * (m.choose k : MvPolynomial (Fin 3) Eisen)) *
        (𝒜              0 ^ i * (𝒲              eLam * 𝒜              2) ^ (m - i) *
          (m.choose i : MvPolynomial (Fin 3) Eisen)) := by
    unfold L1 L2
    rw [add_pow, add_pow, 𝓍             ]
    refine 𝒰                rfl fun k _ => ?_
    rw [𝒿             ]
  rw [h12, L3, add_pow, 𝓍             ]
  refine 𝒰                rfl fun k _ => ?_
  rw [𝓍             ]
  refine 𝒰                rfl fun i _ => ?_
  rw [𝒿             ]
  refine 𝒰                rfl fun j _ => ?_
  exact eisen_monomial_rearr m k i j

private lemma two_mul_dA_diag (m : ℕ) :
    2 * dA m m m =
      ∑ k ∈ 𝒞            (m + 1), ((m.choose k : ℤ) ^ 3) * eTr (eLam ^ k * eLamInv ^ (m - k)) := by
  have heq := congrArg eTr (dA_eq_cA (3 * m) m m m (by omega))
  rw [eTr_intCast] at heq
  rw [heq]
  unfold cA
  rw [L123_pow_expand]
  simp only [𝒽                     , 𝓋                          , map_sum]
  refine 𝒰                rfl fun k hk => ?_
  rw [𝒢               ] at hk
  rw [𝒴                    (m - k)]
  · rw [𝒴                    k]
    · have hcond : mv3 ((m - k) + k) (k + (m - k)) ((m - k) + (m - (m - k))) = mv3 m m m := by
        ext t; fin_cases t <;> simp [mv3] <;> omega
      rw [if_pos hcond, show m - (m - k) = k by omega, eTr_natCast_mul,
        𝓷               (by omega : k ≤ m)]
      push_cast; ring
    · intro j hj hjk
      rw [𝒢               ] at hj
      rw [if_neg, map_zero]
      intro h
      have h0 := congrArg (fun f => f 0) h
      simp only [mv3_apply_0] at h0; omega
    · intro h; exact absurd (𝒢.mpr                hk) h
  · intro i hi hik
    rw [𝒢               ] at hi
    refine 𝓇                  fun j hj => ?_
    rw [𝒢               ] at hj
    rw [if_neg, map_zero]
    intro h
    have h2 := congrArg (fun f => f 2) h
    simp only [mv3_apply_2] at h2; omega
  · intro h; exact absurd (𝒢.mpr                (by omega)) h

/-! ### Part 6: Evaluation of Second Factor B(n) and 6-Variable Splitting -/

private lemma coeff_Q3_sum_diag (n : ℕ) :
    𝒥                  (mv3 (2 * n) (2 * n) (2 * n)) (∑ k ∈ 𝒞            (6 * n + 1), Q3 ^ k) =
      ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) := by
  rw [𝒽                     ]
  have hterm : ∀ k : ℕ, 𝒥                  (mv3 (2 * n) (2 * n) (2 * n)) (Q3 ^ k) =
      if k = 3 * n then ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) else 0 := by
    intro k
    unfold Q3
    rw [add_pow, 𝒽                     ]
    have hinner : ∀ r ∈ 𝒞            (k + 1),
        𝒥                  (mv3 (2 * n) (2 * n) (2 * n))
          ((𝒜              0 * 𝒜              1 + 𝒜              0 * 𝒜              2) ^ r *
            (𝒜              1 * 𝒜              2) ^ (k - r) * (k.choose r : MvPolynomial (Fin 3) ℤ)) =
        if k = 3 * n ∧ r = 2 * n then ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) else 0 := by
      intro r hr
      rw [𝒢               ] at hr
      rw [add_pow, 𝓍             , 𝓍             , 𝒽                     ]
      have hmon : ∀ i ∈ 𝒞            (r + 1),
          𝒥                  (mv3 (2 * n) (2 * n) (2 * n))
            ((𝒜              0 * 𝒜              1) ^ i * (𝒜              0 * 𝒜              2) ^ (r - i) *
              (r.choose i : MvPolynomial (Fin 3) ℤ) * (𝒜              1 * 𝒜              2) ^ (k - r) *
              (k.choose r : MvPolynomial (Fin 3) ℤ)) =
          if mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r)) = mv3 (2 * n) (2 * n) (2 * n) then
            ((k.choose r * r.choose i : ℕ) : ℤ)
          else 0 := by
        intro i _
        have hrearr : (𝒜              0 * 𝒜              1) ^ i * (𝒜              0 * 𝒜              2) ^ (r - i) *
            (r.choose i : MvPolynomial (Fin 3) ℤ) * (𝒜              1 * 𝒜              2) ^ (k - r) *
            (k.choose r : MvPolynomial (Fin 3) ℤ) =
            𝒹                     (mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r)))
              ((k.choose r * r.choose i : ℕ) : ℤ) := by
          have hC : 𝒲              ((k.choose r * r.choose i : ℕ) : ℤ) *
              𝒹                     (mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r))) (1 : ℤ) =
              𝒹                     (mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r)))
                ((k.choose r * r.choose i : ℕ) : ℤ) := by
            rw [𝓼                          , mul_one]
          rw [← hC, ← X_pow_mul_three (R := ℤ), map_natCast]
          push_cast; rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
        rw [hrearr, 𝓋                          ]
      by_cases hkr : k = 3 * n ∧ r = 2 * n
      · rw [if_pos hkr]
        rcases hkr with ⟨rfl, rfl⟩
        rw [𝒴                    n]
        · rw [hmon n (𝒢.mpr                (by omega))]
          have hcond : mv3 (n + (2 * n - n)) (n + (3 * n - 2 * n)) ((2 * n - n) + (3 * n - 2 * n)) =
              mv3 (2 * n) (2 * n) (2 * n) := by
            ext t; fin_cases t <;> simp [mv3] <;> omega
          rw [if_pos hcond, ← 𝓷               (by omega : n ≤ 3 * n), show 3 * n - n = 2 * n by omega]
          push_cast; ring
        · intro i hi hin
          rw [𝒢               ] at hi
          rw [hmon i (𝒢.mpr                hi), if_neg]
          intro h
          have h1 := congrArg (fun f => f 1) h
          simp only [mv3_apply_1] at h1; omega
        · intro h; exact absurd (𝒢.mpr                (by omega)) h
      · rw [if_neg hkr]
        refine 𝓇                  fun i hi => ?_
        rw [𝒢               ] at hi
        rw [hmon i (𝒢.mpr                hi), if_neg]
        intro h
        have h0 := congrArg (fun f => f 0) h
        have h1 := congrArg (fun f => f 1) h
        have h2 := congrArg (fun f => f 2) h
        simp only [mv3_apply_0, mv3_apply_1, mv3_apply_2] at h0 h1 h2
        omega
    by_cases hk : k = 3 * n
    · rw [if_pos hk, 𝒴                    (2 * n)]
      · rw [hinner (2 * n) (𝒢.mpr                (by omega)), if_pos ⟨hk, rfl⟩]
      · intro r hr hrne
        rw [hinner r hr, if_neg (by tauto)]
      · intro h; exact absurd (𝒢.mpr                (by omega)) h
    · rw [if_neg hk]
      refine 𝓇                  fun r hr => ?_
      rw [hinner r hr, if_neg (by tauto)]
  rw [𝒴                    (3 * n)]
  · rw [hterm (3 * n), if_pos rfl]
  · intro k _ hk; rw [hterm k, if_neg hk]
  · intro h; exact absurd (𝒢.mpr                (by omega)) h

private def embL : Fin 3 → Fin 6 := fun i => ⟨i.1, by omega⟩
private def embR : Fin 3 → Fin 6 := fun i => ⟨i.1 + 3, by omega⟩

private lemma embL_inj : 𝔞                  embL := fun i j h => Fin.ext (by
  have := congrArg Fin.val h; exact this)

private lemma embR_inj : 𝔞                  embR := fun i j h => Fin.ext (by
  have := congrArg Fin.val h; dsimp [embR] at this; omega)

private lemma coeff_rename_disjoint_mul (F G : MvPolynomial (Fin 3) ℤ) (dL dR : Fin 3 →₀ ℕ) :
    𝒥                  (dL.mapDomain embL + dR.mapDomain embR)
      (𝓃                   embL F * 𝓃                   embR G) =
      𝒥                  dL F * 𝒥                  dR G := by
  rw [𝔸                     , 𝒴                    (dL.mapDomain embL, dR.mapDomain embR)]
  · rw [𝓲                                   embL embL_inj, 𝓲                                   embR embR_inj]
  · intro x hx hne
    rw [𝓣                                      ] at hx
    by_cases hL : ∀ i : Fin 3, x.1 (embR i) = 0
    · by_cases hR : ∀ i : Fin 3, x.2 (embL i) = 0
      · exfalso
        apply hne
        have h1 : x.1 = dL.mapDomain embL := by
          ext j
          have hsum := congrArg (fun f => f j) hx
          simp only [Finsupp.add_apply] at hsum
          by_cases hj : j.1 < 3
          · have hjL : j = embL ⟨j.1, hj⟩ := Fin.ext rfl
            have hx2 : x.2 j = 0 := by rw [hjL]; exact hR ⟨j.1, hj⟩
            have hdR0 : dR.mapDomain embR j = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by
                rintro ⟨i, hi⟩
                have := congrArg Fin.val hi
                dsimp [embR] at this; omega)
            omega
          · have hjR : j = embR ⟨j.1 - 3, by omega⟩ := Fin.ext (by dsimp [embR]; omega)
            have hx1 : x.1 j = 0 := by rw [hjR]; exact hL ⟨j.1 - 3, by omega⟩
            have hdL0 : dL.mapDomain embL j = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by
                rintro ⟨i, hi⟩
                have := congrArg Fin.val hi
                dsimp [embL] at this; omega)
            rw [hx1, hdL0]
        have h2 : x.2 = dR.mapDomain embR := by
          rw [h1] at hx; exact add_left_cancel hx
        exact Prod.ext h1 h2
      · push Not at hR
        rcases hR with ⟨i, hi⟩
        have hzero : 𝒥                  x.2 (𝓃                   embR G) = 0 := by
          refine 𝓶                                 embR G x.2 fun u hu => ?_
          exfalso
          have hval := congrArg (fun f => f (embL i)) hu
          have hnr : u.mapDomain embR (embL i) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
            rintro ⟨j, hj⟩
            have := congrArg Fin.val hj
            dsimp [embL, embR] at this; omega)
          rw [hnr] at hval; exact hi hval.symm
        rw [hzero, mul_zero]
    · push Not at hL
      rcases hL with ⟨i, hi⟩
      have hzero : 𝒥                  x.1 (𝓃                   embL F) = 0 := by
        refine 𝓶                                 embL F x.1 fun u hu => ?_
        exfalso
        have hval := congrArg (fun f => f (embR i)) hu
        have hnr : u.mapDomain embL (embR i) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨j, hj⟩
          have := congrArg Fin.val hj
          dsimp [embL, embR] at this; omega)
        rw [hnr] at hval; exact hi hval.symm
      rw [hzero, zero_mul]
  · intro h; exact absurd (𝓣                                       (a := (dL.mapDomain embL, dR.mapDomain embR)).mpr rfl) h

private lemma a_eq_factor_prod (n : ℕ) :
    a n = dA (2 * n) (2 * n) (2 * n) * (((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ)) := by
  unfold a
  have hP : P = 𝓃                   embL P3 := by
    unfold P P3; simp [embL]
  have hQ : Q = 𝓃                   embR Q3 := by
    unfold Q Q3; simp [embR]
  have hsumP : (∑ k ∈ 𝒞            (6 * n + 1), P ^ k) =
      𝓃                   embL (∑ k ∈ 𝒞            (6 * n + 1), P3 ^ k) := by
    rw [map_sum]; refine 𝒰                rfl fun k _ => by rw [hP, map_pow]
  have hsumQ : (∑ k ∈ 𝒞            (6 * n + 1), Q ^ k) =
      𝓃                   embR (∑ k ∈ 𝒞            (6 * n + 1), Q3 ^ k) := by
    rw [map_sum]; refine 𝒰                rfl fun k _ => by rw [hQ, map_pow]
  have hmv3_const : ∀ i : Fin 3, mv3 (2 * n) (2 * n) (2 * n) i = 2 * n := fun i => by
    fin_cases i <;> rfl
  have hdeg : (Finsupp.equivFunOnFinite.symm fun _ : Fin 6 => 2 * n) =
      (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embL + (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embR := by
    ext j
    simp only [Finsupp.add_apply]
    change 2 * n = _
    by_cases hj : j.1 < 3
    · have hjL : j = embL ⟨j.1, hj⟩ := Fin.ext rfl
      have hR0 : (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embR j = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          have := congrArg Fin.val hi
          dsimp [embR] at this; omega)
      rw [hR0, add_zero, hjL, Finsupp.mapDomain_apply embL_inj, hmv3_const]
    · have hjR : j = embR ⟨j.1 - 3, by omega⟩ := Fin.ext (by dsimp [embR]; omega)
      have hL0 : (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embL j = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          have := congrArg Fin.val hi
          dsimp [embL] at this; omega)
      rw [hL0, zero_add, hjR, Finsupp.mapDomain_apply embR_inj, hmv3_const]
  rw [hsumP, hsumQ, hdeg, coeff_rename_disjoint_mul, dA_eq_sum_of_le (by omega), coeff_Q3_sum_diag]

/-! ### Part 7: Kazandzidis Supercongruences for A(n) and B(n) -/

private lemma choose_mul_succ_left (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := 𝓀                                      hkn
    have h2 := 𝓀                                      (by omega : k + 1 ≤ n + 1)
    rw [show n + 1 - (k + 1) = n - k by omega] at h2
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := 𝓓                  n
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := 𝓓                  k
    have heq : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := hfac1.symm
        _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by rw [hfac2]
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact 𝔖                          (𝓌           (𝔰                 k) (𝔰                 (n - k))) heq
  · rw [𝓯                        (by omega), 𝓯                        (by omega)]; simp

private lemma choose_not_dvd_divP {p e N j : ℕ} (hp : p.Prime) (hdiv : p ^ e ∣ N)
    (hj : ¬ p ∣ j) : DivP p e (N.choose j : ℚ) := by
  rcases 𝔀                  j with rfl | hjpos
  · exact absurd (dvd_zero p) hj
  · rcases lt_or_ge N j with hlt | hge
    · rw [𝓯                        hlt, 𝓾            ]; exact DivP.zero p e hp
    · have hNpos : 0 < N := by omega
      have hmul : j * N.choose j = N * (N - 1).choose (j - 1) := by
        have h1 := choose_mul_succ_left (N - 1) (j - 1)
        rw [𝒶                  hNpos, 𝒶                  hjpos] at h1
        linarith
      have hq : (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) * ((j : ℚ)⁻¹) := by
        have h1 : (j : ℚ) * (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) := by
          exact_mod_cast hmul
        have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
        field_simp; linarith
      rw [hq]
      simpa [add_zero] using ((DivP.of_nat_dvd hp hdiv).mul hp (DivP.nat_zero p hp _)).mul hp
        (DivP.inv_nat hj hjpos)

private lemma padicValNat_choose_ge {p M j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    padicValNat p M - padicValNat p j ≤ padicValNat p (M.choose j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMpos : 0 < M := by omega
  have hmul : j * M.choose j = M * (M - 1).choose (j - 1) := by
    have h1 := choose_mul_succ_left (M - 1) (j - 1)
    rw [𝒶                  hMpos, 𝒶                  hj1] at h1
    linarith
  have hc1 : M.choose j ≠ 0 := (𝔐              hjM).ne'
  have hc2 : (M - 1).choose (j - 1) ≠ 0 := (𝔐              (by omega)).ne'
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (by omega) hc1, padicValNat.mul hMpos.ne' hc2] at hv
  omega

private lemma choose_cube_mul_p_diff {p r M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M) (hjM : j ≤ M) :
    DivP p (3 * r) (((M * p).choose (j * p) : ℚ) ^ 3 - (M.choose j : ℚ) ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases 𝔀                  j with rfl | hj0
  · simp; exact DivP.zero p _ hp
  · rcases eq_or_lt_of_le hjM with rfl | hjlt
    · simp; exact DivP.zero p _ hp
    · have hk := kazandzidis hp hp5 hj0 hjlt
      have hmul : padicValNat p (M * j * (M - j)) =
          padicValNat p M + padicValNat p j + padicValNat p (M - j) := by
        rw [padicValNat.mul (𝓌           (by omega) hj0).ne' (by omega),
          padicValNat.mul (by omega) (by omega)]
      rw [hmul] at hk
      have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hM
      have hvc := padicValNat_choose_ge hp hj0 hjM
      set e := r - 1 - min (r - 1) (padicValNat p j)
      have hmin_sub : min (r - 1) (padicValNat p j) ≤ padicValNat p (M - j) := by
        have hd1 : p ^ min (r - 1) (padicValNat p j) ∣ M :=
          (Nat.pow_dvd_pow p (min_le_left _ _)).trans hM
        have hd2 : p ^ min (r - 1) (padicValNat p j) ∣ j :=
          (padicValNat_dvd_iff_le hj0.ne').mpr (min_le_right _ _)
        exact (padicValNat_dvd_iff_le (by omega : M - j ≠ 0)).mp (Nat.dvd_sub hd1 hd2)
      have hdiff : DivP p (3 * r - e) (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) :=
        hk.mono (by omega)
      have hcM : DivP p e (M.choose j : ℚ) :=
        DivP.of_nat_dvd hp ((padicValNat_dvd_iff_le (𝔐              hjM).ne').mpr (by omega))
      have hcN : DivP p e ((M * p).choose (j * p) : ℚ) := by
        have : ((M * p).choose (j * p) : ℚ) =
            (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) + (M.choose j : ℚ) := by ring
        rw [this]; exact (hdiff.mono (by omega : e ≤ 3 * r - e)).add hp hcM
      have hquad : DivP p (2 * e)
          (((M * p).choose (j * p) : ℚ) ^ 2 +
            ((M * p).choose (j * p) : ℚ) * (M.choose j : ℚ) + (M.choose j : ℚ) ^ 2) := by
        have t1 : DivP p (2 * e) (((M * p).choose (j * p) : ℚ) ^ 2) := by
          simpa [sq, two_mul] using hcN.mul hp hcN
        have t2 : DivP p (2 * e) (((M * p).choose (j * p) : ℚ) * (M.choose j : ℚ)) := by
          simpa [two_mul] using hcN.mul hp hcM
        have t3 : DivP p (2 * e) ((M.choose j : ℚ) ^ 2) := by
          simpa [sq, two_mul] using hcM.mul hp hcM
        exact (t1.add hp t2).add hp t3
      have hcube : ((M * p).choose (j * p) : ℚ) ^ 3 - (M.choose j : ℚ) ^ 3 =
          (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) *
            (((M * p).choose (j * p) : ℚ) ^ 2 +
              ((M * p).choose (j * p) : ℚ) * (M.choose j : ℚ) + (M.choose j : ℚ) ^ 2) := by
        ring
      rw [hcube]
      exact (hdiff.mul hp hquad).mono (by omega : 3 * r ≤ (3 * r - e) + 2 * e)

private lemma sum_range_p_split (p K : ℕ) (hp : p.Prime) (F : ℕ → ℚ) :
    (∑ i ∈ 𝒞            (K * p + 1), F i) =
      (∑ a ∈ 𝒞            (K + 1), F (a * p)) +
        (∑ i ∈ (𝒞            (K * p)).filter (fun i => ¬ p ∣ i), F i) := by
  rw [← 𝓺                                    (𝒞            (K * p + 1)) (fun i => p ∣ i)]
  congr 1
  · symm
    refine 𝓥               (fun a => a * p) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [𝒢               , 𝓏                ] at ha ⊢
      exact ⟨by nlinarith [hp.pos], dvd_mul_left p a⟩
    · intro a _ b _ hab; exact 𝔖                          hp.pos hab
    · intro i hi
      simp only [𝒸             , 𝓏                , 𝒢               ] at hi
      rcases hi.2 with ⟨a, rfl⟩
      refine ⟨a, ?_, by ring⟩
      simp only [𝒸             , 𝒢               ]
      have : p * a < K * p + 1 := hi.1
      nlinarith [hp.pos]
    · intro _ _; rfl
  · refine 𝒰                ?_ fun _ _ => rfl
    ext i
    simp only [𝓏                , 𝒢               ]
    constructor
    · rintro ⟨hi, hnd⟩
      refine ⟨?_, hnd⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact absurd (dvd_mul_left p K) hnd
      · exact hlt
    · rintro ⟨hi, hnd⟩; exact ⟨by omega, hnd⟩

private lemma dA_supercong {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hn : 0 < n) (hr : 0 < r) :
    DivP p (3 * r) ((dA (2 * (n * p ^ r)) (2 * (n * p ^ r)) (2 * (n * p ^ r)) : ℚ) -
      (dA (2 * (n * p ^ (r - 1))) (2 * (n * p ^ (r - 1))) (2 * (n * p ^ (r - 1))) : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hM_dvd : p ^ (r - 1) ∣ 2 * M := dvd_mul_of_dvd_right (dvd_mul_left _ n) 2
  have hN_dvd : p ^ r ∣ 2 * N := dvd_mul_of_dvd_right (dvd_mul_left _ n) 2
  have h2N : (2 * dA (2 * N) (2 * N) (2 * N) : ℚ) =
      ∑ k ∈ 𝒞            (2 * N + 1),
        ((2 * N).choose k : ℚ) ^ 3 * (eTr (eLam ^ k * eLamInv ^ (2 * N - k)) : ℚ) := by
    have h := two_mul_dA_diag (2 * N)
    have hq : ((2 * dA (2 * N) (2 * N) (2 * N) : ℤ) : ℚ) =
        ((∑ k ∈ 𝒞            (2 * N + 1),
          ((2 * N).choose k : ℤ) ^ 3 * eTr (eLam ^ k * eLamInv ^ (2 * N - k)) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq; exact hq
  have h2M : (2 * dA (2 * M) (2 * M) (2 * M) : ℚ) =
      ∑ k ∈ 𝒞            (2 * M + 1),
        ((2 * M).choose k : ℚ) ^ 3 * (eTr (eLam ^ k * eLamInv ^ (2 * M - k)) : ℚ) := by
    have h := two_mul_dA_diag (2 * M)
    have hq : ((2 * dA (2 * M) (2 * M) (2 * M) : ℤ) : ℚ) =
        ((∑ k ∈ 𝒞            (2 * M + 1),
          ((2 * M).choose k : ℤ) ^ 3 * eTr (eLam ^ k * eLamInv ^ (2 * M - k)) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq; exact hq
  have h2diff : DivP p (3 * r)
      (2 * ((dA (2 * N) (2 * N) (2 * N) : ℚ) - (dA (2 * M) (2 * M) (2 * M) : ℚ))) := by
    rw [mul_sub, h2N, h2M, show 2 * N = (2 * M) * p by rw [hN_eq]; ring,
      sum_range_p_split p (2 * M) hp]
    have hdiv_part : DivP p (3 * r)
        ((∑ j ∈ 𝒞            (2 * M + 1),
            (((2 * M) * p).choose (j * p) : ℚ) ^ 3 *
              (eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) : ℚ)) -
          ∑ j ∈ 𝒞            (2 * M + 1),
            ((2 * M).choose j : ℚ) ^ 3 * (eTr (eLam ^ j * eLamInv ^ (2 * M - j)) : ℚ)) := by
      rw [← 𝓛                     ]
      refine DivP.sum hp _ _ fun j hj => ?_
      rw [𝒢               ] at hj
      have hjM : j ≤ 2 * M := by omega
      have hwt : eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) =
          eTr (eLam ^ j * eLamInv ^ (2 * M - j)) := by
        rw [show (2 * M) * p = 2 * (M * p) by ring]
        exact eTr_weight_mul_p hp hp5 hjM
      rw [hwt, ← sub_mul]
      have hcube := choose_cube_mul_p_diff hp hp5 hr hM_dvd hjM
      simpa [add_zero] using hcube.mul hp (DivP.int_zero p hp _)
    have hndiv_part : DivP p (3 * r)
        (∑ k ∈ (𝒞            ((2 * M) * p)).filter (fun k => ¬ p ∣ k),
          (((2 * M) * p).choose k : ℚ) ^ 3 *
            (eTr (eLam ^ k * eLamInv ^ ((2 * M) * p - k)) : ℚ)) := by
      refine DivP.sum hp _ _ fun k hk => ?_
      simp only [𝓏                , 𝒢               ] at hk
      have hN_dvd' : p ^ r ∣ (2 * M) * p := by
        rw [show (2 * M) * p = 2 * N by rw [hN_eq]; ring]; exact hN_dvd
      have hc := choose_not_dvd_divP hp hN_dvd' hk.2
      have hcube : DivP p (3 * r) ((((2 * M) * p).choose k : ℚ) ^ 3) := hc.pow hp 3
      simpa [add_zero] using hcube.mul hp (DivP.int_zero p hp _)
    have hrew : ((∑ j ∈ 𝒞            (2 * M + 1),
          (((2 * M) * p).choose (j * p) : ℚ) ^ 3 *
            (eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) : ℚ)) +
        (∑ k ∈ (𝒞            ((2 * M) * p)).filter (fun k => ¬ p ∣ k),
          (((2 * M) * p).choose k : ℚ) ^ 3 *
            (eTr (eLam ^ k * eLamInv ^ ((2 * M) * p - k)) : ℚ))) -
        (∑ j ∈ 𝒞            (2 * M + 1),
          ((2 * M).choose j : ℚ) ^ 3 * (eTr (eLam ^ j * eLamInv ^ (2 * M - j)) : ℚ)) =
        ((∑ j ∈ 𝒞            (2 * M + 1),
            (((2 * M) * p).choose (j * p) : ℚ) ^ 3 *
              (eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) : ℚ)) -
          (∑ j ∈ 𝒞            (2 * M + 1),
            ((2 * M).choose j : ℚ) ^ 3 * (eTr (eLam ^ j * eLamInv ^ (2 * M - j)) : ℚ))) +
        (∑ k ∈ (𝒞            ((2 * M) * p)).filter (fun k => ¬ p ∣ k),
          (((2 * M) * p).choose k : ℚ) ^ 3 *
            (eTr (eLam ^ k * eLamInv ^ ((2 * M) * p - k)) : ℚ)) := by ring
    rw [hrew]; exact hdiv_part.add hp hndiv_part
  have h2nd : ¬ p ∣ 2 := fun h => by have := 𝓽             (by omega) h; omega
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat h2nd (by omega : 0 < 2)
  have hres := hinv2.mul hp h2diff
  rw [zero_add, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_mul] at hres
  exact hres

private theorem main_proved :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  intro p hp hp5 n hn r hr
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hMpos : 0 < M := 𝓌           hn (𝔊           hp.pos)
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM_dvd
  have hA : DivP p (3 * r) ((dA (2 * N) (2 * N) (2 * N) : ℚ) - (dA (2 * M) (2 * M) (2 * M) : ℚ)) :=
    dA_supercong hp hp5 hn hr
  have hB1 : DivP p (3 * r) (((3 * N).choose N : ℚ) - ((3 * M).choose M : ℚ)) := by
    have hk := kazandzidis hp hp5 hMpos (by omega : M < 3 * M)
    rw [show 3 * M - M = 2 * M by omega, show (3 * M) * p = 3 * N by rw [hN_eq]; ring, ← hN_eq] at hk
    have hmul : padicValNat p ((3 * M) * M * (2 * M)) =
        padicValNat p (3 * M) + padicValNat p M + padicValNat p (2 * M) := by
      rw [padicValNat.mul (𝓌           (by omega) hMpos).ne' (by omega),
        padicValNat.mul (by omega) hMpos.ne']
    have hv3M : r - 1 ≤ padicValNat p (3 * M) :=
      (padicValNat_dvd_iff_le (by omega)).mp (dvd_mul_of_dvd_right hM_dvd 3)
    have hv2M : r - 1 ≤ padicValNat p (2 * M) :=
      (padicValNat_dvd_iff_le (by omega)).mp (dvd_mul_of_dvd_right hM_dvd 2)
    rw [hmul] at hk
    exact hk.mono (by omega)
  have hB2 : DivP p (3 * r) (((2 * N).choose N : ℚ) - ((2 * M).choose M : ℚ)) := by
    have hk := kazandzidis hp hp5 hMpos (by omega : M < 2 * M)
    rw [show 2 * M - M = M by omega, show (2 * M) * p = 2 * N by rw [hN_eq]; ring, ← hN_eq] at hk
    have hmul : padicValNat p ((2 * M) * M * M) =
        padicValNat p (2 * M) + padicValNat p M + padicValNat p M := by
      rw [padicValNat.mul (𝓌           (by omega) hMpos).ne' hMpos.ne',
        padicValNat.mul (by omega) hMpos.ne']
    have hv2M : r - 1 ≤ padicValNat p (2 * M) :=
      (padicValNat_dvd_iff_le (by omega)).mp (dvd_mul_of_dvd_right hM_dvd 2)
    rw [hmul] at hk
    exact hk.mono (by omega)
  have hB : DivP p (3 * r)
      (((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ) -
        ((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) := by
    have hrew : ((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ) -
        ((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ) =
        ((3 * N).choose N : ℚ) * (((2 * N).choose N : ℚ) - ((2 * M).choose M : ℚ)) +
        (((3 * N).choose N : ℚ) - ((3 * M).choose M : ℚ)) * ((2 * M).choose M : ℚ) := by ring
    rw [hrew]
    exact DivP.add hp
      (by simpa [zero_add] using (DivP.nat_zero p hp _).mul hp hB2)
      (by simpa [add_zero] using hB1.mul hp (DivP.nat_zero p hp _))
  have ha_div : DivP p (3 * r) ((a N : ℚ) - (a M : ℚ)) := by
    rw [a_eq_factor_prod N, a_eq_factor_prod M]; push_cast
    have hrew : (dA (2 * N) (2 * N) (2 * N) : ℚ) * (((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ)) -
        (dA (2 * M) (2 * M) (2 * M) : ℚ) * (((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) =
        (dA (2 * N) (2 * N) (2 * N) : ℚ) *
          (((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ) -
            ((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) +
        ((dA (2 * N) (2 * N) (2 * N) : ℚ) - (dA (2 * M) (2 * M) (2 * M) : ℚ)) *
          (((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) := by ring
    rw [hrew]
    have hBM_int : DivP p 0 (((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) := by
      simpa [zero_add] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
    exact DivP.add hp
      (by simpa [zero_add] using (DivP.int_zero p hp _).mul hp hB)
      (by simpa [add_zero] using hA.mul hp hBM_int)
  have hdvd : ((p : ℤ) ^ (3 * r)) ∣ (a N - a M) := DivP.to_int_dvd hp (by push_cast; exact ha_div)
  rw [𝔱                ]
  have : a M - a N = -(a N - a M) := by ring
  rw [this]; exact dvd_neg.mpr hdvd

end Proof

end OMA.S_oeis_a268552

theorem OMA.solution : type_of% @OMA.S_oeis_a268552.main :=
  OMA.S_oeis_a268552.Proof.main_proved
