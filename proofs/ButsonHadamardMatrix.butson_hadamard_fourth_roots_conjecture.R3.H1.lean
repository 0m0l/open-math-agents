import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3
import Mathlib

open scoped BigOperators
open ButsonHadamardMatrix

namespace OMA.Proof_ButsonHadamardMatrix_R3_H1

private noncomputable def phase (a b : ℤ) : ℂ :=
  ((1 + Complex.I) / 2) * (a : ℂ) + ((1 - Complex.I) / 2) * (b : ℂ)

private lemma phase_pow_four {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    phase a b ^ 4 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have h : phase 1 1 = 1 := by dsimp only [phase]; push_cast; ring
    simp [h]
  · have h : phase 1 (-1) = Complex.I := by dsimp only [phase]; push_cast; ring
    simp [h, Complex.I_pow_four]
  · have h : phase (-1) 1 = -Complex.I := by dsimp only [phase]; push_cast; ring
    rw [h, neg_pow, Complex.I_pow_four]
    norm_num
  · have h : phase (-1) (-1) = -1 := by dsimp only [phase]; push_cast; ring
    rw [h]
    norm_num

private lemma phase_mul_star (a b c d : ℤ) :
    phase a b * star (phase c d) =
      (((a * c + b * d : ℤ) : ℂ) / 2) + (Complex.I / 2) * ((a * d - b * c : ℤ) : ℂ) := by
  dsimp only [phase]
  have h1 : star ((1 + Complex.I) / 2 : ℂ) = (1 - Complex.I) / 2 := by
    rw [star_div₀, star_add, star_one, Complex.star_def, Complex.conj_I, map_ofNat]
    ring
  have h2 : star ((1 - Complex.I) / 2 : ℂ) = (1 + Complex.I) / 2 := by
    rw [star_div₀, star_sub, star_one, Complex.star_def, Complex.conj_I, map_ofNat]
    ring
  rw [star_add, star_mul', star_mul', h1, h2, star_intCast, star_intCast]
  push_cast
  have hre : ((1 + Complex.I) / 2 * (a : ℂ) + (1 - Complex.I) / 2 * (b : ℂ)) *
      ((1 - Complex.I) / 2 * (c : ℂ) + (1 + Complex.I) / 2 * (d : ℂ)) =
      ((1 - Complex.I ^ 2) / 4) * ((a : ℂ) * c + b * d) +
      ((1 + 2 * Complex.I + Complex.I ^ 2) / 4) * ((a : ℂ) * d) +
      ((1 - 2 * Complex.I + Complex.I ^ 2) / 4) * ((b : ℂ) * c) := by ring
  rw [hre, Complex.I_sq]
  ring

private lemma of_blocks {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hcard : Fintype.card α = n) (A B : α → α → ℤ)
    (hsigns : ∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1))
    (hre : ∀ i k, (∑ j : α, (A i j * A k j + B i j * B k j)) =
      if i = k then 2 * (n : ℤ) else 0)
    (him : ∀ i k, (∑ j : α, (A i j * B k j - B i j * A k j)) = 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  classical
  let e : Fin n ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let H : Matrix α α ℂ := fun i j => phase (A i j) (B i j)
  refine ⟨H.submatrix e e, by decide,
    fun i j => phase_pow_four (hsigns (e i) (e j)).1 (hsigns (e i) (e j)).2, ?_⟩
  ext i k
  change (∑ t : Fin n, phase (A (e i) (e t)) (B (e i) (e t)) *
    star (phase (A (e k) (e t)) (B (e k) (e t)))) = _
  rw [e.sum_comp (fun t => phase (A (e i) t) (B (e i) t) * star (phase (A (e k) t) (B (e k) t)))]
  simp_rw [phase_mul_star, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Int.cast_sum]
  rw [hre (e i) (e k), him (e i) (e k)]
  simp only [Int.cast_zero, mul_zero, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    e.injective.eq_iff]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_one]
    ring
  · simp [hik]

private lemma quad_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h3 : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h => FiniteField.isSquare_neg_one_iff.mp h h3)

private lemma quad_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x : F} (hx : x ≠ 0) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  have h1 : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] at h1 ⊢ <;> linarith

private lemma paley_compressed_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    {n : ℕ} (hn : Fintype.card F + 1 = 2 * n) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  classical
  let T := {x : F // IsSquare x}
  have hneg : quadraticChar F (-1) = -1 := quad_neg_one h3
  have hneg_c : ∀ x : F, quadraticChar F (-x) = -quadraticChar F x := fun x => by
    rw [← neg_one_mul, map_mul, hneg, neg_one_mul]
  have hc1 : ∀ (x : T), (x : F) ≠ 0 → quadraticChar F (x : F) = 1 := fun x hx =>
    (quadraticChar_one_iff_isSquare hx).mpr x.property
  have hopp : ∀ x : F, x ≠ 0 → (IsSquare (-x⁻¹) ↔ ¬ IsSquare x) := by
    intro x hx
    rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (inv_ne_zero hx)),
      ← quadraticChar_neg_one_iff_not_isSquare, hneg_c, quad_inv hx]
    omega
  let l (x : T) : Option F := some (x : F)
  let r (x : T) : Option F := if (x : F) = 0 then none else some (-(x : F)⁻¹)
  let f : T ⊕ T → Option F := Sum.elim l r
  have hf_inj : Function.Injective f := by
    intro u v he
    rcases u with x | x <;> rcases v with y | y
    · exact congrArg Sum.inl (Subtype.ext (Option.some.inj he))
    · change some (x : F) = r y at he
      by_cases hy : (y : F) = 0
      · simp [r, hy] at he
      · have hxy : (x : F) = -(y : F)⁻¹ := by simpa [r, hy] using he
        exact ((hopp (y : F) hy).mp (hxy ▸ x.property) y.property).elim
    · change r x = some (y : F) at he
      by_cases hx : (x : F) = 0
      · simp [r, hx] at he
      · have hyx : (y : F) = -(x : F)⁻¹ := by simpa [r, hx] using he.symm
        exact ((hopp (x : F) hx).mp (hyx ▸ y.property) x.property).elim
    · change r x = r y at he
      by_cases hx : (x : F) = 0 <;> by_cases hy : (y : F) = 0
      · exact congrArg Sum.inr (Subtype.ext (hx.trans hy.symm))
      · simp [r, hx, hy] at he
      · simp [r, hx, hy] at he
      · have hxy : -(x : F)⁻¹ = -(y : F)⁻¹ := by simpa [r, hx, hy] using he
        exact congrArg Sum.inr (Subtype.ext (inv_injective (neg_injective hxy)))
  have hf_surj : Function.Surjective f := by
    rintro (_ | x)
    · exact ⟨Sum.inr ⟨0, IsSquare.zero⟩, by simp [f, r]⟩
    · by_cases hx : IsSquare x
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · have hne : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
        refine ⟨Sum.inr ⟨-x⁻¹, (hopp x hne).mpr hx⟩, ?_⟩
        have hne' : -x⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hne)
        simp [f, r, hne']
  let e : T ⊕ T ≃ Option F := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_inl : ∀ x : T, e (Sum.inl x) = l x := fun _ => rfl
  have he_inr : ∀ x : T, e (Sum.inr x) = r x := fun _ => rfl
  have hcardT : Fintype.card T = n := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_option] at hc
    omega
  let C : Option F → Option F → ℤ
    | none, none => 0
    | none, some _ => -1
    | some _, none => 1
    | some i, some j => quadraticChar F (i - j)
  have hskew : ∀ a b : Option F, C a b = -C b a := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · change (0 : ℤ) = -0; norm_num
    · change (-1 : ℤ) = -1; norm_num
    · change (1 : ℤ) = -(-1); norm_num
    · change quadraticChar F (i - j) = -quadraticChar F (j - i)
      have h := hneg_c (j - i)
      rw [neg_sub] at h
      exact h
  have hC_gram : ∀ a b : Option F,
      (∑ t : Option F, C a t * C b t) = if a = b then (Fintype.card F : ℤ) else 0 := by
    have hsum0 : ∀ x : F, (∑ t : F, quadraticChar F (x - t)) = 0 := fun x =>
      ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
    intro a b
    rcases a with _ | i <;> rcases b with _ | k
    · simp [Fintype.sum_option, C]
    · simpa [Fintype.sum_option, C, Finset.sum_neg_distrib] using hsum0 k
    · simpa [Fintype.sum_option, C, Finset.sum_neg_distrib] using hsum0 i
    · simp only [Fintype.sum_option, C, mul_one, ButsonTwoPaleyDirect.correlation hF,
        Option.some.injEq]
      split_ifs <;> omega
  let H (a b : Option F) : ℤ := C a b + if a = b then 1 else 0
  have hH_gram : ∀ a b : Option F,
      (∑ t : Option F, H a t * H b t) = if a = b then 2 * (n : ℤ) else 0 := by
    have hnk : (Fintype.card F : ℤ) + 1 = 2 * (n : ℤ) := by exact_mod_cast hn
    intro a b
    simp only [H, add_mul, mul_add, Finset.sum_add_distrib, hC_gram, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsk := hskew a b
    by_cases hab : a = b <;> simp [hab] at hsk ⊢ <;> omega
  let A (i j : T) : ℤ := quadraticChar F ((i : F) - (j : F)) + if i = j then 1 else 0
  let B (i j : T) : ℤ := quadraticChar F (1 + (i : F) * (j : F))
  have hlr_ne : ∀ i j : T, l i ≠ r j := fun i j h =>
    Sum.inl_ne_inr (hf_inj (show f (Sum.inl i) = f (Sum.inr j) from h))
  have hr_inj : Function.Injective r := fun i j h =>
    Sum.inr.inj (hf_inj (show f (Sum.inr i) = f (Sum.inr j) from h))
  have hLL : ∀ i j : T, H (l i) (l j) = A i j := fun i j => by
    simp [H, C, A, l, Subtype.coe_inj]
  have hLR : ∀ i j : T, H (l i) (r j) = B i j := by
    intro i j
    simp only [H, if_neg (hlr_ne i j), add_zero]
    by_cases hj : (j : F) = 0
    · simp [r, l, B, C, hj]
    · simp only [r, l, if_neg hj, C, B, sub_neg_eq_add]
      have hsp : (i : F) + (j : F)⁻¹ = (1 + (i : F) * (j : F)) * (j : F)⁻¹ := by
        field_simp [hj]
        ring
      rw [hsp, map_mul, quad_inv hj, hc1 j hj, mul_one]
  have hRL : ∀ i j : T, H (r i) (l j) = -B i j := by
    intro i j
    have h1 := hLR j i
    simp only [H, if_neg (hlr_ne j i), add_zero] at h1
    simp only [H, if_neg (Ne.symm (hlr_ne j i)), add_zero, hskew (r i) (l j), h1, B,
      mul_comm (i : F)]
  have hRR : ∀ i j : T, H (r i) (r j) = A i j := by
    intro i j
    simp only [H, hr_inj.eq_iff, A]
    congr 1
    by_cases hi : (i : F) = 0 <;> by_cases hj : (j : F) = 0
    · simp [r, hi, hj, C]
    · simp [r, hi, hj, C, hneg_c, hc1 j hj]
    · simp [r, hi, hj, C, hc1 i hi]
    · simp only [r, if_neg hi, if_neg hj, C]
      have hsp : -(i : F)⁻¹ - -(j : F)⁻¹ = ((i : F) - (j : F)) * ((i : F) * (j : F))⁻¹ := by
        field_simp [hi, hj]
        ring
      rw [hsp, map_mul, quad_inv (mul_ne_zero hi hj), map_mul, hc1 i hi, hc1 j hj, mul_one, mul_one]
  refine of_blocks hcardT A B ?_ ?_ ?_
  · intro i j
    constructor
    · by_cases hij : i = j
      · subst hij; simp [A]
      · have hne : (i : F) - (j : F) ≠ 0 := sub_ne_zero.mpr (fun h => hij (Subtype.ext h))
        simpa [A, hij] using quadraticChar_dichotomy hne
    · have h1ij : 1 + (i : F) * (j : F) ≠ 0 := by
        intro h0
        have hm1 : (i : F) * (j : F) = -1 := by linear_combination h0
        have hsq : IsSquare (-1 : F) := hm1 ▸ i.property.mul j.property
        exact FiniteField.isSquare_neg_one_iff.mp hsq h3
      exact quadraticChar_dichotomy h1ij
  · intro i k
    have hg := hH_gram (l i) (l k)
    rw [← e.sum_comp (fun t => H (l i) t * H (l k) t), Fintype.sum_sum_type] at hg
    simp only [he_inl, he_inr, hLL, hLR] at hg
    rw [← Finset.sum_add_distrib] at hg
    have hlinj : (l i = l k) ↔ (i = k) := by
      simp [l, Subtype.coe_inj]
    simpa only [hlinj] using hg
  · intro i k
    have hg := hH_gram (l i) (r k)
    rw [← e.sum_comp (fun t => H (l i) t * H (r k) t), Fintype.sum_sum_type] at hg
    simp only [he_inl, he_inr, hLL, hLR, hRL, hRR, if_neg (hlr_ne i k)] at hg
    rw [← Finset.sum_add_distrib] at hg
    have hsum : (∑ j : T, (A i j * B k j - B i j * A k j)) =
        -(∑ j : T, (A i j * (-B k j) + B i j * A k j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum, hg, neg_zero]

end OMA.Proof_ButsonHadamardMatrix_R3_H1

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H1 := by
  intro m p k hm hp hp2 hk hpk
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
  have hcard : Fintype.card (GaloisField p k) = p ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  have h3 : Fintype.card (GaloisField p k) % 4 = 3 := by omega
  have hn : Fintype.card (GaloisField p k) + 1 = 2 * (2 * m) := by omega
  exact OMA.Proof_ButsonHadamardMatrix_R3_H1.paley_compressed_field hF h3 hn
