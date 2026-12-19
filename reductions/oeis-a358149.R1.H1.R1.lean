import OMAReductions.R_oeis_a358149_R1
import Mathlib

/-!
The first four forms describe a cluster with three variable gaps. The last two test
primality of the weighted means. We separate a four-form correlation estimate from
a relative lower bound for adjoining the two means. The von Mangoldt function also
counts proper prime powers. Fixing the gaps makes each form injective in the leading
coordinate, so those powers contribute at most X for all sufficiently large m.
-/

-- Credit: @nixhound
namespace OMA.R_oeis_a358149_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- A positive average four-form correlation on arbitrarily large boxes. -/
def H1 : Prop := ∃ C : ℕ, ∀ M : ℕ, ∃ m : ℕ, M < m ∧
  let X : ℕ := 2^(m^4)
  let B := (Ico X (2*X)).product ((range m).product ((range m).product (range m)))
  let F (z : ℕ × ℕ × ℕ × ℕ) : Fin 6 → ℕ :=
    ![30*z.1+11, 30*z.1+(30*z.2.1+13), 30*z.1+(30*z.2.1+30*z.2.2.1+17),
      30*z.1+(30*z.2.1+30*z.2.2.1+30*z.2.2.2+19), 18*z.1+(6*z.2.1+7),
      18*z.1+(18*z.2.1+18*z.2.2.1+12*z.2.2.2+11)]
  let four (z : ℕ × ℕ × ℕ × ℕ) := Λ (F z 0) * Λ (F z 1) * Λ (F z 2) * Λ (F z 3)
  (X : ℝ) * (m : ℝ)^3 ≤ C * ∑ z ∈ B, four z

/-- In the four-form weighted average, the two additional weights retain a positive proportion. -/
def H2 : Prop := ∃ D M : ℕ, ∀ m : ℕ, M ≤ m →
  let X : ℕ := 2^(m^4)
  let B := (Ico X (2*X)).product ((range m).product ((range m).product (range m)))
  let F (z : ℕ × ℕ × ℕ × ℕ) : Fin 6 → ℕ :=
    ![30*z.1+11, 30*z.1+(30*z.2.1+13), 30*z.1+(30*z.2.1+30*z.2.2.1+17),
      30*z.1+(30*z.2.1+30*z.2.2.1+30*z.2.2.2+19), 18*z.1+(6*z.2.1+7),
      18*z.1+(18*z.2.1+18*z.2.2.1+12*z.2.2.2+11)]
  let four (z : ℕ × ℕ × ℕ × ℕ) := Λ (F z 0) * Λ (F z 1) * Λ (F z 2) * Λ (F z 3)
  (∑ z ∈ B, four z) ≤ D * ∑ z ∈ B, ∏ i : Fin 6, Λ (F z i)

lemma mangoldt_box_majorant {m n : ℕ} (hm : 4 ≤ m) (hn : 0 < n)
    (hu : n ≤ 256 * 2 ^ m ^ 4) : vonMangoldt n ≤ (m : ℝ) ^ 4 := by
  have hpow : 24 ≤ m ^ 4 := by
    calc 24 ≤ 4 ^ 4 := by decide
         _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hpow' : (24 : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hpow
  have harg : n ≤ 2 ^ (m ^ 4 + 8) := by simpa [pow_add, Nat.mul_comm] using hu
  have harg' : (n : ℝ) ≤ (2 : ℝ) ^ (m ^ 4 + 8) := by exact_mod_cast harg
  calc vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
       _ ≤ Real.log ((2 : ℝ) ^ (m ^ 4 + 8)) := Real.log_le_log (by exact_mod_cast hn) harg'
       _ = ((m : ℝ) ^ 4 + 8) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
       _ ≤ ((m : ℝ) ^ 4 + 8) * (3 / 4) := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
       _ ≤ (m : ℝ) ^ 4 := by linarith

lemma exponential_absorbs_poly (m n : ℕ) (hn : n ≤ m) : m^n ≤ 2^(m^4) := by
  calc
    m^n ≤ (2^m)^n := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
    _ = 2^(m*n) := (pow_mul _ _ _).symm
    _ ≤ 2^(m^4) := Nat.pow_le_pow_right (by decide) <| calc
      m*n ≤ m*m := Nat.mul_le_mul_left m hn
      _ = m^2 := (sq m).symm
      _ ≤ m^4 := by
        by_cases h : m = 0
        · simp [h]
        · exact Nat.pow_le_pow_right (by omega) (by decide)

lemma weighted_error_small (K C D : ℕ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ Y : ℕ, Y ≤ D * 2^(m^4) →
    C * m^K * (Nat.log 2 Y + 1) * (Nat.sqrt Y + 1) ≤ 2^(m^4) := by
  refine ⟨C + D + 2 * (K + 7) + 10, ?_⟩
  intro m hm Y hY
  have hC : C ≤ m := by omega
  have hD : D ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  have hZ : 0 < 2 ^ (m ^ 4) := by positivity
  have hlog : Nat.log 2 Y + 1 ≤ m^5 := by
    have hD2 : D ≤ 2^m := hD.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    have hb : Y ≤ 2^(m + m^4) := by
      rw [pow_add]
      exact hY.trans (Nat.mul_le_mul_right _ hD2)
    have hl := Nat.log_mono_right (b := 2) hb
    rw [Nat.log_pow (by decide : 1 < 2)] at hl
    have h1 : m ≤ m^4 := Nat.le_self_pow (by decide) m
    have h2 := Nat.mul_le_mul_right (m^4) hm4
    rw [pow_succ]
    nlinarith
  let P := m^(K+6)
  have hP : C*m^K*(Nat.log 2 Y + 1) ≤ P := by
    calc
      C*m^K*(Nat.log 2 Y + 1) ≤ m*m^K*m^5 := by gcongr
      _ = P := by dsimp [P]; rw [pow_add]; ring
  have hfac : P^2 * m^3 ≤ 2^(m^4) := by
    dsimp [P]
    rw [← pow_mul, ← pow_add]
    exact exponential_absorbs_poly _ _ (by omega)
  have hroot : (Nat.sqrt Y + 1)^2 ≤ m^3 * 2^(m^4) := by
    have hs := Nat.sqrt_le' Y
    have hs' := Nat.sqrt_le_self Y
    have h1 : Y ≤ m * 2^(m^4) := hY.trans (Nat.mul_le_mul_right _ hD)
    have h2 : 3*m+1 ≤ m^3 := by nlinarith [Nat.mul_le_mul_right (m^2) hm4]
    have h3 := Nat.mul_le_mul_right (2^(m^4)) h2
    nlinarith
  have hsq : (P*(Nat.sqrt Y+1))^2 ≤ (2^(m^4))^2 := by
    calc
      (P*(Nat.sqrt Y+1))^2 = P^2*(Nat.sqrt Y+1)^2 := mul_pow _ _ _
      _ ≤ P^2*(m^3*2^(m^4)) := Nat.mul_le_mul_left _ hroot
      _ = (P^2*m^3)*2^(m^4) := (mul_assoc _ _ _).symm
      _ ≤ (2^(m^4))^2 := by simpa only [sq] using Nat.mul_le_mul_right (2^(m^4)) hfac
  exact (Nat.mul_le_mul_right _ hP).trans ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq)

lemma card_properPrimePowers (Y : ℕ) :
    ((range (Y+1)).filter fun n => IsPrimePow n ∧ ¬n.Prime).card ≤ (Y.sqrt+1) * (Nat.log 2 Y+1) := by
  let pairs := (range (Y.sqrt+1)).product (range (Nat.log 2 Y+1))
  calc
    ((range (Y+1)).filter fun n => IsPrimePow n ∧ ¬n.Prime).card ≤ (pairs.image (fun z : ℕ × ℕ => z.1 ^ z.2)).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnY, hpp, hnp⟩ := mem_filter.mp hn
      have hnle : n ≤ Y := by simpa using hnY
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hk₂ : 2 ≤ k := by
        by_contra! h
        have : k = 1 := by omega
        subst k
        simp [hp] at hnp
      have hpbd : p ≤ Y.sqrt := Nat.le_sqrt'.mpr <|
        (Nat.pow_le_pow_right hp.pos hk₂).trans hnle
      have hkbd : k ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by decide) <|
        (Nat.pow_le_pow_left hp.two_le _).trans hnle
      exact mem_image.mpr ⟨(p,k), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, rfl⟩
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs]

lemma affine_bad_card {α : Type*} [DecidableEq α] (I : Finset ℕ) (D : Finset α)
    (Y c : ℕ) (hc : 0 < c) (offset : α → ℕ)
    (hY : ∀ t ∈ I, ∀ b ∈ D, c*t + offset b ≤ Y) :
    ((I.product D).filter (fun z => IsPrimePow (c*z.1 + offset z.2) ∧
      ¬ (c*z.1 + offset z.2).Prime)).card ≤ ((Y.sqrt+1) * (Nat.log 2 Y+1)) * D.card := by
  classical
  calc
    _ ≤ (((range (Y+1)).filter fun n => IsPrimePow n ∧ ¬n.Prime).product D).card := by
      apply card_le_card_of_injOn (fun z : ℕ × α => (c*z.1 + offset z.2, z.2))
      · intro z hz
        obtain ⟨hzB, hpp, hnp⟩ := mem_filter.mp hz
        obtain ⟨ht, hb⟩ := mem_product.mp hzB
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hY _ ht _ hb)), hpp, hnp⟩, hb⟩
      · rintro ⟨t,b⟩ _ ⟨t',b'⟩ _ he
        obtain ⟨h₁, rfl⟩ := Prod.mk.inj he
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel h₁)) rfl
    _ ≤ _ := by simpa using Nat.mul_le_mul_right D.card (card_properPrimePowers Y)

lemma card_bad_six (m X : ℕ) (hm : m ≤ X) (hX : 0 < X) :
    let F (z : ℕ × ℕ × ℕ × ℕ) : Fin 6 → ℕ :=
      ![30*z.1+11, 30*z.1+(30*z.2.1+13), 30*z.1+(30*z.2.1+30*z.2.2.1+17),
        30*z.1+(30*z.2.1+30*z.2.2.1+30*z.2.2.2+19), 18*z.1+(6*z.2.1+7),
        18*z.1+(18*z.2.1+18*z.2.2.1+12*z.2.2.2+11)]
    let D := (range m).product ((range m).product (range m))
    (((Ico X (2*X)).product D).filter fun z =>
      ∃ i : Fin 6, IsPrimePow (F z i) ∧ ¬(F z i).Prime).card ≤
      6 * (((256*X).sqrt+1) * (Nat.log 2 (256*X)+1) * m^3) := by
  classical
  intro F D
  let slope : Fin 6 → ℕ := ![30,30,30,30,18,18]
  let bias (g : ℕ × ℕ × ℕ) : Fin 6 → ℕ :=
    ![11, 30*g.1+13, 30*g.1+30*g.2.1+17,
      30*g.1+30*g.2.1+30*g.2.2+19, 6*g.1+7,
      18*g.1+18*g.2.1+12*g.2.2+11]
  let piece (i : Fin 6) := ((Ico X (2*X)).product D).filter fun z =>
    IsPrimePow (slope i*z.1+bias z.2 i) ∧ ¬(slope i*z.1+bias z.2 i).Prime
  have hD : D.card = m^3 := by simp [D]; ring
  have bound (i : Fin 6) : (piece i).card ≤
      ((256*X).sqrt+1) * (Nat.log 2 (256*X)+1) * m^3 := by
    rw [← hD]
    apply affine_bad_card _ _ _ (slope i) _ (fun g => bias g i)
    · intro t ht b hB
      rcases mem_product.mp hB with ⟨hb1, hB'⟩
      rcases mem_product.mp hB' with ⟨hb2,hb3⟩
      have ht' := (mem_Ico.mp ht).2
      simp only [mem_range] at hb1 hb2 hb3
      fin_cases i <;> simp [slope,bias] <;> omega
    · fin_cases i <;> decide
  calc
    _ ≤ (univ.biUnion piece).card := by
      apply card_le_card
      intro z hz
      obtain ⟨hB,i,hi⟩ := mem_filter.mp hz
      have he : F z i = slope i*z.1+bias z.2 i := by fin_cases i <;> rfl
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hB, he ▸ hi⟩⟩
    _ ≤ _ := by simpa using card_biUnion_le_card_mul univ piece _ (fun i _ => bound i)

lemma six_mangoldt_sum_split {α : Type*} (B : Finset α) (f : α → Fin 6 → ℕ) (m X : ℕ)
    (hweight : ∀ z ∈ B, (∏ i, vonMangoldt (f z i)) ≤ (m : ℝ)^24)
    (hexception : (B.filter fun z => ∃ i, IsPrimePow (f z i) ∧ ¬(f z i).Prime).card * m^24 ≤ X) :
    ∑ z ∈ B, (∏ i, vonMangoldt (f z i)) ≤
      ((B.filter fun z => ∀ i, (f z i).Prime).card : ℝ) * (m : ℝ)^24 + X := by
  classical
  let good (z : α) := ∀ i, (f z i).Prime
  let bad (z : α) := ∃ i, IsPrimePow (f z i) ∧ ¬(f z i).Prime
  have hpoint (z : α) (hz : z ∈ B) :
      (∏ i, vonMangoldt (f z i)) ≤ (if good z then (m : ℝ)^24 else 0) +
        (if bad z then (m : ℝ)^24 else 0) := by
    by_cases hg : good z
    · have hnot : ¬bad z := by rintro ⟨i, -, hn⟩; exact hn (hg i)
      simpa [hg, hnot] using hweight z hz
    by_cases hb : bad z
    · simpa [hg, hb] using hweight z hz
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hg
    have hpow : ¬ IsPrimePow (f z i) := fun h => hb ⟨i, h, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (vonMangoldt_eq_zero_iff.mpr hpow)]
    simp [hg, hb]
  calc
    _ ≤ ∑ z ∈ B, ((if good z then (m : ℝ)^24 else 0) + (if bad z then (m : ℝ)^24 else 0)) :=
      Finset.sum_le_sum hpoint
    _ = ((B.filter good).card : ℝ) * (m : ℝ)^24 + ((B.filter bad).card : ℝ) * (m : ℝ)^24 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp
    _ ≤ _ := by
      exact add_le_add (le_refl _) (by exact_mod_cast hexception)

theorem main : H1 → H2 → OMA.R_oeis_a358149_R1.H1 := by
  classical
  rintro ⟨C, hC⟩ ⟨D, M₀, hD⟩ M
  obtain ⟨M₁, hE⟩ := weighted_error_small 27 6 256
  obtain ⟨m, hm, h₁⟩ := hC (M + M₀ + M₁ + 2*C*D + 4)
  have hm4 : 4 ≤ m := by omega
  have h₂ := hD m (by omega)
  refine ⟨m, by omega, ?_⟩
  let X : ℕ := 2^(m^4)
  let B := (Ico X (2*X)).product ((range m).product ((range m).product (range m)))
  let F (z : ℕ × ℕ × ℕ × ℕ) : Fin 6 → ℕ :=
    ![30*z.1+11, 30*z.1+(30*z.2.1+13), 30*z.1+(30*z.2.1+30*z.2.2.1+17),
      30*z.1+(30*z.2.1+30*z.2.2.1+30*z.2.2.2+19), 18*z.1+(6*z.2.1+7),
      18*z.1+(18*z.2.1+18*z.2.2.1+12*z.2.2.2+11)]
  let four (z : ℕ × ℕ × ℕ × ℕ) := Λ (F z 0) * Λ (F z 1) * Λ (F z 2) * Λ (F z 3)
  let w (z : ℕ × ℕ × ℕ × ℕ) := ∏ i : Fin 6, Λ (F z i)
  let T := B.filter fun z => ∀ i, (F z i).Prime
  let E := B.filter fun z => ∃ i, IsPrimePow (F z i) ∧ ¬ (F z i).Prime
  change (X : ℝ) * (m : ℝ)^3 ≤ C * ∑ z ∈ B, four z at h₁
  change (∑ z ∈ B, four z) ≤ D * ∑ z ∈ B, w z at h₂
  have hX : 0 < X := by dsimp [X]; positivity
  have hmX : m ≤ X :=
    ((Nat.le_self_pow (by decide : 4 ≠ 0) m).trans_lt Nat.lt_two_pow_self).le
  have hmajor (z) (hz : z ∈ B) : w z ≤ (m : ℝ)^24 := by
    obtain ⟨ht, hg⟩ := mem_product.mp hz
    obtain ⟨ha, hg⟩ := mem_product.mp hg
    obtain ⟨hb, hc⟩ := mem_product.mp hg
    have ht' := (mem_Ico.mp ht).2
    simp only [mem_range] at ha hb hc
    have hi (i : Fin 6) : Λ (F z i) ≤ (m : ℝ)^4 := by
      apply mangoldt_box_majorant hm4
      · fin_cases i <;> simp [F] <;> omega
      · change F z i ≤ 256 * X
        fin_cases i <;> simp [F] <;> omega
    calc w z ≤ ∏ _i : Fin 6, (m : ℝ)^4 :=
           prod_le_prod (fun _ _ => vonMangoldt_nonneg) (fun i _ => hi i)
         _ = (m : ℝ)^24 := by simp; ring
  have hcard : E.card ≤ 6 * (((256*X).sqrt+1) * (Nat.log 2 (256*X)+1) * m^3) :=
    card_bad_six m X hmX hX
  have hbad : E.card * m^24 ≤ X := by
    calc E.card * m^24 ≤ (6 * (((256*X).sqrt+1) * (Nat.log 2 (256*X)+1) * m^3)) * m^24 :=
           Nat.mul_le_mul_right _ hcard
         _ = 6 * m^27 * (Nat.log 2 (256*X)+1) * ((256*X).sqrt+1) := by ring
         _ ≤ X := hE m (by omega) (256*X) (by rfl)
  have hupper : (∑ z ∈ B, w z) ≤ (T.card : ℝ) * (m : ℝ)^24 + X := by
    exact six_mangoldt_sum_split B F m X hmajor hbad
  have htotal : (X : ℝ) * (m : ℝ)^3 ≤ (C : ℝ) * D * (∑ z ∈ B, w z) := by
    simpa [mul_assoc] using h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg C))
  have hs : (0 : ℝ) ≤ ∑ z ∈ B, w z := sum_nonneg fun z _ => prod_nonneg fun i _ => vonMangoldt_nonneg
  have hscale : 2 * (C : ℝ) * D ≤ (m : ℝ) := by exact_mod_cast (show 2*C*D ≤ m by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlower : 2 * X * (m : ℝ)^2 ≤ ∑ z ∈ B, w z := by
    apply le_of_mul_le_mul_left ?_ hmpos
    calc (m : ℝ) * (2 * X * (m : ℝ)^2) = 2 * (X * (m : ℝ)^3) := by ring
         _ ≤ (2 * C * D) * (∑ z ∈ B, w z) := by linarith only [htotal]
         _ ≤ (m : ℝ) * (∑ z ∈ B, w z) := mul_le_mul_of_nonneg_right hscale hs
  have hXreal : (0 : ℝ) ≤ X := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hraw : (X : ℝ) ≤ (m : ℝ)^22 * T.card := by
    apply le_of_mul_le_mul_left (a := (m : ℝ)^2) ?_ (by positivity)
    have hx : (X : ℝ) ≤ (X : ℝ) * (m : ℝ)^2 := by
      exact le_mul_of_one_le_right hXreal (one_le_pow₀ hm1)
    nlinarith only [hlower.trans hupper, hx]
  have hnat : X ≤ m^22 * T.card := by exact_mod_cast hraw
  convert hnat using 3
  congr 1
  ext z
  simp only [T, B, F, mem_filter, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  constructor <;> intro h <;> convert h using 1 <;> ring_nf

end OMA.R_oeis_a358149_R1_H1_R1
