import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2_H2_R1

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1

open Finset Erdos425 Erdos425.H2Transfer

-- The square dilations have summable weights since 2α = 1 + 1/r.
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ,
    (∑ p ∈ Icc 2 N, ((N : ℝ) / (p : ℝ)^2) ^ (H2Transfer.alpha r)) ≤
      D * (N : ℝ) ^ (H2Transfer.alpha r)

-- A smooth extremal estimate with two fewer prime factors, at the reduced scale.
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 0 ≤ X → ∀ B : Finset ℕ, RProductsDistinct r B →
      (∀ m ∈ B, 0 < m ∧ (m : ℝ) ≤ X ∧ m.primeFactorsList.length = i.val + 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ X ^ (H2Transfer.alpha r)) →
      (B.card : ℝ) ≤ C * X ^ (H2Transfer.alpha r)

-- Exceptional families have a large surviving prime after EVERY prime square removal.
def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Icc 1 N → RProductsDistinct r A →
      (∀ a ∈ A, H2Transfer.H2Res r N a ∧ (∃ p : ℕ, p.Prime ∧ p^2 ∣ a) ∧
        ∀ p m : ℕ, p.Prime → a = p^2 * m →
          m.primeFactorsList.length = i.val + 1 ∧
          ∃ q : ℕ, q.Prime ∧ q ∣ m ∧
            ((N : ℝ) / (p : ℝ)^2) ^ (H2Transfer.alpha r) < (q : ℝ)) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ (H2Transfer.alpha r)

lemma square_sum : H1 := by
  intro r hr
  let a := H2Transfer.alpha r
  have ha : 1 < 2 * a := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    unfold a H2Transfer.alpha
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  let w : ℕ → ℝ := fun p => 1 / (p : ℝ) ^ (2 * a)
  have hs : Summable w := Real.summable_one_div_nat_rpow.mpr ha
  have hw : ∀ p : ℕ, 0 ≤ w p := by intro p; unfold w; positivity
  refine ⟨(∑' p, w p) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hw) one_pos, ?_⟩
  intro N
  have bound := hs.sum_le_tsum (Icc 2 N) (fun p _ => hw p)
  calc
    _ = (∑ p ∈ Icc 2 N, w p) * (N : ℝ) ^ a := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      unfold w
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.rpow_mul (by positivity : (0 : ℝ) ≤ p), Real.rpow_two]
      unfold a
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma scale_down {r d : ℕ} {A B : Finset ℕ} (hd : 0 < d)
    (h : RProductsDistinct r A) (hb : ∀ m ∈ B, d * m ∈ A) :
    RProductsDistinct r B := by
  intro S T hs ht cs ct eq
  let f : ℕ → ℕ := fun m => d * m
  have inj : Function.Injective f := fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  have sub : ∀ U : Finset ℕ, U ⊆ B → U.image f ⊆ A := by
    intro U hu x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact hb m (hu hm)
  apply Finset.image_injective inj
  apply h (sub S hs) (sub T ht)
  · rw [card_image_of_injective _ inj, cs]
  · rw [card_image_of_injective _ inj, ct]
  · rw [prod_image inj.injOn, prod_image inj.injOn]
    change (∏ x ∈ S, d * id x) = ∏ x ∈ T, d * id x
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, cs, ct, eq]

theorem main : H1 → H2 → H3 → OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1.H3 := by
  classical
  intro h1 h2 h3 r hr i
  obtain ⟨D, hd, sumD⟩ := h1 r hr
  obtain ⟨C, hc, smooth⟩ := h2 r hr i
  obtain ⟨E, he, exceptional⟩ := h3 r hr i
  refine ⟨E + C * D, by positivity, ?_⟩
  intro N A sub distinct spec
  let X : ℕ → ℝ := fun p => (N : ℝ) / (p : ℝ)^2
  let B : ℕ → Finset ℕ := fun p => (Icc 1 N).filter fun m =>
    p^2 * m ∈ A ∧ (m : ℝ) ≤ X p ∧ m.primeFactorsList.length = i.val + 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ X p ^ (H2Transfer.alpha r)
  let F : ℕ → Finset ℕ := fun p => (B p).image (fun m => p^2 * m)
  let U := (Icc 2 N).biUnion F
  have small : ((A \ U).card : ℝ) ≤ E * (N : ℝ) ^ (H2Transfer.alpha r) := by
    apply exceptional N _ (sdiff_subset.trans sub)
      (OMA.R_Erdos425_erdos_425_parts_ii_R4.rpd_sub sdiff_subset distinct)
    intro a ha
    obtain ⟨haA, hnot⟩ := mem_sdiff.mp ha
    obtain ⟨res, ns, len⟩ := spec a haA
    have ha1 := one_lt_of_residual_not_squarefree res ns
    have haN := (mem_Icc.mp (sub haA)).2
    obtain ⟨l, hl, hl2⟩ := exists_prime_sq_dvd (by omega : 0 < a) ns
    refine ⟨res, ⟨l, hl, by rwa [sq]⟩, ?_⟩
    intro p m hp ham
    have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by simp [hz] at ham; omega
    have pp := hp.pos
    have hpm : p^2 * m ≤ N := ham ▸ haN
    have mp : m ≤ N := (Nat.le_of_dvd (by positivity : 0 < p^2 * m)
      (dvd_mul_left m (p^2))).trans hpm
    have pn : p ≤ N := (Nat.le_of_dvd (by positivity : 0 < p^2 * m)
      (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) m)).trans hpm
    have ml : m.primeFactorsList.length = i.val + 1 := by
      have tot := total_primeFactors_eq_cofactor_add_one ha1
      rw [len, ham, sq] at tot
      have t := (Nat.perm_primeFactorsList_mul (mul_ne_zero hp.ne_zero hp.ne_zero) hm.ne').length_eq
      have u := (Nat.perm_primeFactorsList_mul hp.ne_zero hp.ne_zero).length_eq
      simp only [List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton] at t u
      omega
    refine ⟨ml, ?_⟩
    by_contra! hq
    apply hnot
    refine mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, pn⟩, mem_image.mpr ⟨m, ?_, ham.symm⟩⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, mp⟩, ham ▸ haA, ?_, ml, hq⟩
    apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^2)).mpr
    rw [mul_comm]
    exact_mod_cast hpm
  have big : (U.card : ℝ) ≤ C * (D * (N : ℝ) ^ (H2Transfer.alpha r)) := by
    calc
      _ ≤ ((∑ p ∈ Icc 2 N, (F p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ Icc 2 N, ((F p).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ p ∈ Icc 2 N, C * X p ^ (H2Transfer.alpha r) := by
        apply sum_le_sum
        intro p hp
        have pp : 0 < p := by have := (mem_Icc.mp hp).1; omega
        apply le_trans (Nat.cast_le.mpr (card_image_le (s := B p) (f := fun m => p^2 * m)))
        apply smooth (X p) (by unfold X; positivity) (B p)
        · exact scale_down (d := p^2) (by positivity) distinct
            (fun m hm => (mem_filter.mp hm).2.1)
        · intro m hm
          exact ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2.2⟩
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sumD N) hc.le
  have cov : A ⊆ (A \ U) ∪ U := by intro a ha; simp [ha]
  have hcard := (card_le_card cov).trans (card_union_le _ _)
  rw [add_mul, mul_assoc]
  exact le_trans (by exact_mod_cast hcard) (add_le_add small big)

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1
