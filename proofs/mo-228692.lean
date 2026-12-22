import OMAStatements.S_mo_228692

namespace OMA.P_mo_228692

open Matrix
open scoped Classical

noncomputable section

local instance instPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev F := GaloisField 5 5
private abbrev Idx := Fin 5 → Fin 2
private abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) F
private abbrev GL32 := Matrix.GeneralLinearGroup (Fin 32) F
private abbrev GLIdx := Matrix.GeneralLinearGroup Idx F

private instance instFintypeF : Fintype F := Fintype.ofFinite F

private lemma card_F : Fintype.card F = 5 ^ 5 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 5 5 (by decide)

private lemma charP_F : CharP F 5 := inferInstance

private lemma pow_3125_eq (x : F) : x ^ (5 ^ 5) = x := by
  have h := FiniteField.pow_card x
  rwa [card_F] at h

private lemma add_pow_five_pow (r : ℕ) (x y : F) :
    (x + y) ^ (5 ^ r) = x ^ (5 ^ r) + y ^ (5 ^ r) := by
  have : CharP F 5 := charP_F
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char]
    rw [← pow_mul, ← pow_mul, ← pow_succ]

private lemma sum_pow_five_pow {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → F) :
    (∑ i ∈ s, f i) ^ (5 ^ r) = ∑ i ∈ s, (f i) ^ (5 ^ r) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero r (by decide : (5 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_five_pow, ih]

private lemma frob_add (x y : F) : (x + y) ^ 5 = x ^ 5 + y ^ 5 := by
  simpa using add_pow_five_pow 1 x y

/-! ### Part 1: Tensor-product representation `M : SL(2, F) →* GL(Idx, F)` -/

private def matOf (A : Matrix (Fin 2) (Fin 2) F) : Matrix Idx Idx F :=
  fun i j => ∏ r : Fin 5, (A (i r) (j r)) ^ (5 ^ r.1)

private lemma matOf_one : matOf (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i j
  simp only [matOf, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    have hex : ∃ r : Fin 5, i r ≠ j r := by
      by_contra h; push Not at h; exact hij (funext h)
    obtain ⟨r, hr⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simp [hr, zero_pow (pow_ne_zero r.1 (by decide : (5 : ℕ) ≠ 0))]

private lemma matOf_mul (A B : Matrix (Fin 2) (Fin 2) F) :
    matOf (A * B) = matOf A * matOf B := by
  ext i k
  simp only [matOf, Matrix.mul_apply]
  have hterm : ∀ r : Fin 5,
      (∑ b : Fin 2, A (i r) b * B b (k r)) ^ (5 ^ r.1) =
        ∑ b : Fin 2, (A (i r) b) ^ (5 ^ r.1) * (B b (k r)) ^ (5 ^ r.1) := fun r => by
    rw [sum_pow_five_pow]
    refine Finset.sum_congr rfl fun b _ => mul_pow _ _ _
  simp_rw [hterm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]

private def matOfHom : Matrix (Fin 2) (Fin 2) F →* Matrix Idx Idx F where
  toFun := matOf
  map_one' := matOf_one
  map_mul' := matOf_mul

private def rhoIdx : SL2 →* GLIdx :=
  (Units.map matOfHom).comp (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := F))

private lemma rhoIdx_val (A : SL2) : (rhoIdx A).val = matOf A.1 := rfl

private lemma rhoIdx_injective : Function.Injective rhoIdx := by
  intro A B hAB
  suffices h1 : A * B⁻¹ = 1 by
    calc A = (A * B⁻¹) * B := by group
      _ = B := by rw [h1, one_mul]
  let C : SL2 := A * B⁻¹
  change C = 1
  have hC : matOf C.1 = 1 := by
    have h := congrArg Units.val (show rhoIdx C = 1 by simp [C, map_mul, map_inv, hAB])
    simpa [rhoIdx_val] using h
  have hsum781 : ∑ r : Fin 5, (5 : ℕ) ^ r.1 = 781 := by decide
  have h01 : C.1 0 1 = 0 := by
    have he := congrFun (congrFun hC (fun _ => 0)) (fun _ => 1)
    have hne : (fun _ : Fin 5 => (0 : Fin 2)) ≠ (fun _ : Fin 5 => (1 : Fin 2)) := by
      intro h; exact absurd (congrFun h 0) (by decide)
    simp only [matOf, Matrix.one_apply, if_neg hne] at he
    rw [Finset.prod_pow_eq_pow_sum, hsum781] at he
    exact eq_zero_of_pow_eq_zero he
  have h10 : C.1 1 0 = 0 := by
    have he := congrFun (congrFun hC (fun _ => 1)) (fun _ => 0)
    have hne : (fun _ : Fin 5 => (1 : Fin 2)) ≠ (fun _ : Fin 5 => (0 : Fin 2)) := by
      intro h; exact absurd (congrFun h 0) (by decide)
    simp only [matOf, Matrix.one_apply, if_neg hne] at he
    rw [Finset.prod_pow_eq_pow_sum, hsum781] at he
    exact eq_zero_of_pow_eq_zero he
  have hdet : C.1 0 0 * C.1 1 1 = 1 := by
    have hd := C.2
    rw [Matrix.det_fin_two, h01, h10] at hd
    simpa using hd
  have h00_ne : C.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11_eq : C.1 1 1 = (C.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hpow781 : (C.1 0 0) ^ 781 = 1 := by
    have he := congrFun (congrFun hC (fun _ => 0)) (fun _ => 0)
    simp only [matOf, Matrix.one_apply, ↓reduceIte] at he
    rwa [Finset.prod_pow_eq_pow_sum, hsum781] at he
  have hpow779 : (C.1 0 0) ^ 779 = 1 := by
    let v : Idx := fun r => if r = 0 then 1 else 0
    have he := congrFun (congrFun hC v) v
    simp only [matOf, Matrix.one_apply, ↓reduceIte] at he
    rw [Fin.prod_univ_five] at he
    simp only [v, ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, h11_eq] at he
    have he' : (C.1 0 0)⁻¹ ^ 1 * (C.1 0 0) ^ 5 * (C.1 0 0) ^ 25 *
        (C.1 0 0) ^ 125 * (C.1 0 0) ^ 625 = 1 := he
    have hpow : (C.1 0 0)⁻¹ ^ 1 * (C.1 0 0) ^ 5 * (C.1 0 0) ^ 25 *
        (C.1 0 0) ^ 125 * (C.1 0 0) ^ 625 = (C.1 0 0) ^ 779 := by
      have h780 : (C.1 0 0) ^ 5 * (C.1 0 0) ^ 25 *
          (C.1 0 0) ^ 125 * (C.1 0 0) ^ 625 = (C.1 0 0) ^ 780 := by
        rw [← pow_add, ← pow_add, ← pow_add]
      calc (C.1 0 0)⁻¹ ^ 1 * (C.1 0 0) ^ 5 * (C.1 0 0) ^ 25 *
            (C.1 0 0) ^ 125 * (C.1 0 0) ^ 625
          = (C.1 0 0)⁻¹ * ((C.1 0 0) ^ 5 * (C.1 0 0) ^ 25 *
            (C.1 0 0) ^ 125 * (C.1 0 0) ^ 625) := by simp [mul_assoc]
        _ = (C.1 0 0)⁻¹ * ((C.1 0 0) * (C.1 0 0) ^ 779) := by rw [h780, ← pow_succ']
        _ = (C.1 0 0) ^ 779 := by rw [← mul_assoc, inv_mul_cancel₀ h00_ne, one_mul]
    exact hpow.symm.trans he'
  have hsq : (C.1 0 0) ^ 2 = 1 := by
    have : (C.1 0 0) ^ 779 * (C.1 0 0) ^ 2 = 1 := by
      rw [← pow_add]; exact hpow781
    rwa [hpow779, one_mul] at this
  have h00 : C.1 0 0 = 1 := by
    have : (C.1 0 0) ^ 781 = ((C.1 0 0) ^ 2) ^ 390 * C.1 0 0 := by
      rw [← pow_mul, ← pow_succ]
    rw [hsq, one_pow, one_mul] at this
    exact this.symm.trans hpow781
  have h11 : C.1 1 1 = 1 := by rw [h11_eq, h00, inv_one]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-! ### Part 2: Span of `M(SL(2, F))` is all of `Matrix Idx Idx F` -/

private def dVal (S : Finset (Fin 5)) : ℕ := ∑ r ∈ S, 5 ^ r.1

private lemma dVal_le (S : Finset (Fin 5)) : dVal S ≤ 781 := by
  calc dVal S ≤ ∑ r : Fin 5, 5 ^ r.1 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = 781 := by decide

private lemma dVal_lt_pow (r₀ : Fin 5) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin 5 => r < r₀), 5 ^ r.1 < 5 ^ r₀.1 := by
  fin_cases r₀ <;> decide

private lemma dVal_injective : Function.Injective dVal := by
  intro S₁ S₂ h
  by_contra hne
  have hsymm : (symmDiff S₁ S₂).Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.bot_eq_empty, symmDiff_eq_bot]
  let r₀ := (symmDiff S₁ S₂).max' hsymm
  have hr₀_mem : r₀ ∈ symmDiff S₁ S₂ := Finset.max'_mem _ hsymm
  have hlt_bound : ∀ S : Finset (Fin 5),
      ∑ r ∈ S.filter (fun r => r < r₀), 5 ^ r.1 < 5 ^ r₀.1 := fun S => by
    have hsub : S.filter (fun r => r < r₀) ⊆ Finset.univ.filter (fun r : Fin 5 => r < r₀) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    calc ∑ r ∈ S.filter (fun r => r < r₀), 5 ^ r.1
        ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin 5 => r < r₀), 5 ^ r.1 :=
          Finset.sum_le_sum_of_subset hsub
      _ < 5 ^ r₀.1 := dVal_lt_pow r₀
  have hsplit : ∀ S : Finset (Fin 5),
      dVal S = (∑ r ∈ S.filter (fun r => r < r₀), 5 ^ r.1) +
        (if r₀ ∈ S then 5 ^ r₀.1 else 0) +
        (∑ r ∈ S.filter (fun r => r₀ < r), 5 ^ r.1) := fun S => by
    unfold dVal
    rw [← Finset.sum_filter_add_sum_filter_not S (fun r => r < r₀)]
    have hnot : S.filter (fun r => ¬ r < r₀) =
        (S.filter (fun r => r = r₀)) ∪ (S.filter (fun r => r₀ < r)) := by
      ext r
      have htri : ¬ r < r₀ ↔ r = r₀ ∨ r₀ < r := by
        constructor
        · intro h; rcases lt_trichotomy r r₀ with hlt | heq | hgt
          · exact (h hlt).elim
          · exact Or.inl heq
          · exact Or.inr hgt
        · rintro (rfl | hgt)
          · exact lt_irrefl _
          · exact not_lt_of_gt hgt
      simp only [Finset.mem_filter, Finset.mem_union, htri, and_or_left]
    have hdisj : Disjoint (S.filter (fun r => r = r₀)) (S.filter (fun r => r₀ < r)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter, Fin.lt_def, Fin.ext_iff] at h1 h2; omega
    rw [hnot, Finset.sum_union hdisj, ← add_assoc]
    congr 2
    by_cases hr : r₀ ∈ S
    · have : S.filter (fun r => r = r₀) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
      simp [this, hr]
    · have : S.filter (fun r => r = r₀) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro h1 h2; exact hr (h2 ▸ h1)
      simp [this, hr]
  have hgt_eq : S₁.filter (fun r => r₀ < r) = S₂.filter (fun r => r₀ < r) := by
    ext r; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hrS, hgt⟩
    · refine ⟨?_, hgt⟩
      by_contra hr2
      have hmem : r ∈ symmDiff S₁ S₂ := Finset.mem_symmDiff.mpr (Or.inl ⟨hrS, hr2⟩)
      exact not_lt_of_ge (Finset.le_max' _ r hmem) hgt
    · refine ⟨?_, hgt⟩
      by_contra hr1
      have hmem : r ∈ symmDiff S₁ S₂ := Finset.mem_symmDiff.mpr (Or.inr ⟨hrS, hr1⟩)
      exact not_lt_of_ge (Finset.le_max' _ r hmem) hgt
  rw [hsplit S₁, hsplit S₂, hgt_eq] at h
  have h1 := hlt_bound S₁
  have h2 := hlt_bound S₂
  rcases Finset.mem_symmDiff.mp hr₀_mem with ⟨h1m, h2m⟩ | ⟨h2m, h1m⟩
  · simp only [h1m, h2m, ↓reduceIte] at h; omega
  · simp only [h1m, h2m, ↓reduceIte] at h; omega

private lemma sum_units_zpow (k : ℤ) (hk : |k| < 3124) :
    -(∑ t : Fˣ, (t.val : F) ^ k) = if k = 0 then 1 else 0 := by
  have hcardU : Fintype.card Fˣ = 3124 := by
    rw [Fintype.card_units, card_F]; norm_num
  by_cases hk0 : k = 0
  · subst hk0
    simp only [zpow_zero, Finset.sum_const, Finset.card_univ, hcardU, nsmul_eq_mul, mul_one,
      ↓reduceIte]
    have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
    have h3125 : (3125 : F) = 0 := by
      have : (3125 : F) = 5 * 625 := by norm_num
      rw [this, h5, zero_mul]
    have hsum0 : (1 : F) + ((3124 : ℕ) : F) = 0 := by
      calc (1 : F) + ((3124 : ℕ) : F) = 3125 := by norm_num
        _ = 0 := h3125
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum0)
  · simp only [hk0, ↓reduceIte, neg_eq_zero]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = 3124 := by
      rw [← hcardU, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    have hg_ne : (g.val : F) ^ k ≠ 1 := by
      intro heq
      have hgu : g ^ k = 1 := by
        apply Units.ext
        simpa [Units.val_zpow_eq_zpow_val] using heq
      have hdvd : (orderOf g : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr hgu
      rw [hord] at hdvd
      have hdvd_nat : 3124 ∣ k.natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hle : 3124 ≤ k.natAbs := Nat.le_of_dvd hpos hdvd_nat
      have hlt : k.natAbs < 3124 := by
        have := abs_lt.mp hk; omega
      omega
    have hshift : (g.val : F) ^ k * ∑ t : Fˣ, (t.val : F) ^ k = ∑ t : Fˣ, (t.val : F) ^ k := by
      rw [Finset.mul_sum]
      calc ∑ t : Fˣ, (g.val : F) ^ k * (t.val : F) ^ k
          = ∑ t : Fˣ, ((g * t).val : F) ^ k := by
            refine Finset.sum_congr rfl fun t _ => by simp [mul_zpow]
        _ = ∑ t : Fˣ, (t.val : F) ^ k :=
            Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    have hmul : ((g.val : F) ^ k - 1) * ∑ t : Fˣ, (t.val : F) ^ k = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg_ne)

private def uMat (t : F) : SL2 :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lMat (t : F) : SL2 :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma matOf_uMat (t : F) (i j : Idx) :
    matOf (uMat t).1 i j =
      if ∀ r : Fin 5, i r ≤ j r then
        t ^ dVal (Finset.univ.filter fun r : Fin 5 => i r = 0 ∧ j r = 1)
      else 0 := by
  by_cases hle : ∀ r : Fin 5, i r ≤ j r
  · rw [if_pos hle]
    unfold matOf dVal
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin 5 => i r = 0 ∧ j r = 1)]
    have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin 5 => i r = 0 ∧ j r = 1),
        ((uMat t).1 (i r) (j r)) ^ (5 ^ r.1) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin 5 => i r = 0 ∧ j r = 1), t ^ (5 ^ r.1) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hr).2
      simp [uMat, hi, hj]
    have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin 5 => ¬(i r = 0 ∧ j r = 1)),
        ((uMat t).1 (i r) (j r)) ^ (5 ^ r.1) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hnot := (Finset.mem_filter.mp hr).2
      have hlr := hle r
      rcases fin2_cases (i r) with hi | hi <;> rcases fin2_cases (j r) with hj | hj <;>
        simp_all [uMat]
    rw [h1, h2, mul_one]
  · rw [if_neg hle]
    unfold matOf
    push Not at hle
    obtain ⟨r, hr⟩ := hle
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    have hi : i r = 1 := by omega
    have hj : j r = 0 := by omega
    simp [uMat, hi, hj, zero_pow (pow_ne_zero r.1 (by decide : (5 : ℕ) ≠ 0))]

private lemma matOf_lMat (t : F) (i j : Idx) :
    matOf (lMat t).1 i j =
      if ∀ r : Fin 5, j r ≤ i r then
        t ^ dVal (Finset.univ.filter fun r : Fin 5 => i r = 1 ∧ j r = 0)
      else 0 := by
  by_cases hle : ∀ r : Fin 5, j r ≤ i r
  · rw [if_pos hle]
    unfold matOf dVal
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin 5 => i r = 1 ∧ j r = 0)]
    have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin 5 => i r = 1 ∧ j r = 0),
        ((lMat t).1 (i r) (j r)) ^ (5 ^ r.1) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin 5 => i r = 1 ∧ j r = 0), t ^ (5 ^ r.1) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hr).2
      simp [lMat, hi, hj]
    have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin 5 => ¬(i r = 1 ∧ j r = 0)),
        ((lMat t).1 (i r) (j r)) ^ (5 ^ r.1) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hnot := (Finset.mem_filter.mp hr).2
      have hlr := hle r
      rcases fin2_cases (i r) with hi | hi <;> rcases fin2_cases (j r) with hj | hj <;>
        simp_all [lMat]
    rw [h1, h2, mul_one]
  · rw [if_neg hle]
    unfold matOf
    push Not at hle
    obtain ⟨r, hr⟩ := hle
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    have hi : i r = 0 := by omega
    have hj : j r = 1 := by omega
    simp [lMat, hi, hj, zero_pow (pow_ne_zero r.1 (by decide : (5 : ℕ) ≠ 0))]

private lemma span_matOf_eq_top :
    Submodule.span F (Set.range (fun A : SL2 => matOf A.1)) = ⊤ := by
  let Ssub : Submodule F (Matrix Idx Idx F) :=
    Submodule.span F (Set.range (fun A : SL2 => matOf A.1))
  have hmul : ∀ {X Y}, X ∈ Ssub → Y ∈ Ssub → X * Y ∈ Ssub := by
    intro X Y hX hY
    refine Submodule.span_induction (p := fun X _ => X * Y ∈ Ssub) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨A, rfl⟩
      refine Submodule.span_induction (p := fun Y _ => matOf A.1 * Y ∈ Ssub) ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨B, rfl⟩
        rw [← matOf_mul]
        exact Submodule.subset_span ⟨A * B, rfl⟩
      · simp
      · intro U V _ _ hU hV; rw [mul_add]; exact Ssub.add_mem hU hV
      · intro c U _ hU; rw [mul_smul_comm]; exact Ssub.smul_mem c hU
    · simp
    · intro U V _ _ hU hV; rw [add_mul]; exact Ssub.add_mem hU hV
    · intro c U _ hU; rw [smul_mul_assoc]; exact Ssub.smul_mem c hU
  let U781 : Matrix Idx Idx F := -(∑ t : Fˣ, ((t.val : F) ^ (-(781 : ℤ))) • matOf (uMat t.val).1)
  have hU781_mem : U781 ∈ Ssub :=
    Ssub.neg_mem (Ssub.sum_mem fun t _ => Ssub.smul_mem _ (Submodule.subset_span ⟨uMat t.val, rfl⟩))
  have hU781_eq : U781 = Matrix.single (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) (1 : F) := by
    ext i j
    simp only [U781, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    have hterms : ∀ t : Fˣ,
        (t.val : F) ^ (-(781 : ℤ)) * matOf (uMat t.val).1 i j =
          if ∀ r : Fin 5, i r ≤ j r then
            (t.val : F) ^ ((dVal (Finset.univ.filter fun r : Fin 5 => i r = 0 ∧ j r = 1) : ℤ) - 781)
          else 0 := fun t => by
      rw [matOf_uMat t.val i j]
      split_ifs with hle
      · rw [← zpow_natCast, ← zpow_add₀ t.ne_zero, sub_eq_neg_add]
      · simp
    simp_rw [hterms]
    by_cases hle : ∀ r : Fin 5, i r ≤ j r
    · simp only [if_pos hle]
      let S := Finset.univ.filter fun r : Fin 5 => i r = 0 ∧ j r = 1
      have habs : |(dVal S : ℤ) - 781| < 3124 := by
        have := dVal_le S; exact abs_lt.mpr ⟨by omega, by omega⟩
      rw [sum_units_zpow _ habs]
      by_cases hEq : i = (fun _ => 0) ∧ j = (fun _ => 1)
      · have hS : S = Finset.univ := by ext r; simp [S, hEq.1, hEq.2]
        have hd : dVal S = 781 := by rw [hS]; decide
        simp [hEq.1, hEq.2, hd]
      · have hne : (dVal S : ℤ) - 781 ≠ 0 := by
          intro h0
          have hd : dVal S = dVal Finset.univ := by
            have : dVal Finset.univ = 781 := by decide
            omega
          have hS := dVal_injective hd
          apply hEq
          constructor
          · funext r; have := (Finset.mem_filter.mp (hS.symm ▸ Finset.mem_univ r)).2; exact this.1
          · funext r; have := (Finset.mem_filter.mp (hS.symm ▸ Finset.mem_univ r)).2; exact this.2
        have hnot : ¬ ((fun _ : Fin 5 => (0 : Fin 2)) = i ∧ (fun _ : Fin 5 => (1 : Fin 2)) = j) := by
          rintro ⟨h1, h2⟩; exact hEq ⟨h1.symm, h2.symm⟩
        simp [hne, hnot]
    · simp only [if_neg hle, Finset.sum_const_zero, neg_zero]
      have hnot : ¬ ((fun _ : Fin 5 => (0 : Fin 2)) = i ∧ (fun _ : Fin 5 => (1 : Fin 2)) = j) := by
        rintro ⟨rfl, rfl⟩; exact hle (fun _ => Fin.zero_le _)
      rw [if_neg hnot]
  let LMat : Finset (Fin 5) → Matrix Idx Idx F := fun S =>
    -(∑ t : Fˣ, ((t.val : F) ^ (-(dVal S : ℤ))) • matOf (lMat t.val).1)
  have hL_mem : ∀ S, LMat S ∈ Ssub := fun S =>
    Ssub.neg_mem (Ssub.sum_mem fun t _ => Ssub.smul_mem _ (Submodule.subset_span ⟨lMat t.val, rfl⟩))
  have hL_apply : ∀ S (i j : Idx),
      LMat S i j = if (∀ r : Fin 5, j r ≤ i r) ∧
        (Finset.univ.filter fun r : Fin 5 => i r = 1 ∧ j r = 0) = S then 1 else 0 := fun S i j => by
    simp only [LMat, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterms : ∀ t : Fˣ,
        (t.val : F) ^ (-(dVal S : ℤ)) * matOf (lMat t.val).1 i j =
          if ∀ r : Fin 5, j r ≤ i r then
            (t.val : F) ^ ((dVal (Finset.univ.filter fun r : Fin 5 => i r = 1 ∧ j r = 0) : ℤ) - (dVal S : ℤ))
          else 0 := fun t => by
      rw [matOf_lMat t.val i j]
      split_ifs with hle
      · rw [← zpow_natCast, ← zpow_add₀ t.ne_zero, sub_eq_neg_add]
      · simp
    simp_rw [hterms]
    by_cases hle : ∀ r : Fin 5, j r ≤ i r
    · simp only [if_pos hle]
      let T := Finset.univ.filter fun r : Fin 5 => i r = 1 ∧ j r = 0
      have habs : |(dVal T : ℤ) - (dVal S : ℤ)| < 3124 := by
        have h1 := dVal_le T; have h2 := dVal_le S; exact abs_lt.mpr ⟨by omega, by omega⟩
      rw [sum_units_zpow _ habs]
      by_cases hTS : T = S
      · simp [hle, show (Finset.univ.filter fun r : Fin 5 => i r = 1 ∧ j r = 0) = S from hTS, hTS]
      · have hne : (dVal T : ℤ) - (dVal S : ℤ) ≠ 0 := by
          intro h0; exact hTS (dVal_injective (by omega))
        simp [hne, hle, show (Finset.univ.filter fun r : Fin 5 => i r = 1 ∧ j r = 0) ≠ S from hTS]
    · simp [hle]
  have hsingle : ∀ (i₀ j₀ : Idx), Matrix.single i₀ j₀ (1 : F) ∈ Ssub := fun i₀ j₀ => by
    let S₁ := Finset.univ.filter fun r : Fin 5 => i₀ r = 1
    let S₂ := Finset.univ.filter fun r : Fin 5 => j₀ r = 0
    have heq : LMat S₁ * U781 * LMat S₂ = Matrix.single i₀ j₀ (1 : F) := by
      ext i j
      rw [hU781_eq, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.single_apply]
      have hinner : ∀ b : Idx,
          (∑ a : Idx, LMat S₁ i a * (if (fun _ => (0 : Fin 2)) = a ∧ (fun _ => (1 : Fin 2)) = b then (1 : F) else 0)) =
            if (fun _ => (1 : Fin 2)) = b then LMat S₁ i (fun _ => 0) else 0 := fun b => by
        rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
        · by_cases hb : (fun _ => (1 : Fin 2)) = b <;> simp [hb]
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      rw [Finset.sum_eq_single (fun _ => (1 : Fin 2))]
      · have h1 : (Finset.univ.filter fun r : Fin 5 => i r = 1) = S₁ ↔ i = i₀ := by
          constructor
          · intro h; ext r
            have hmem := Finset.ext_iff.mp h r
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases fin2_cases (i r) with hi | hi <;> rcases fin2_cases (i₀ r) with hi0 | hi0 <;>
              simp_all
          · rintro rfl; rfl
        have h2 : (Finset.univ.filter fun r : Fin 5 => j r = 0) = S₂ ↔ j = j₀ := by
          constructor
          · intro h; ext r
            have hmem := Finset.ext_iff.mp h r
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases fin2_cases (j r) with hj | hj <;> rcases fin2_cases (j₀ r) with hj0 | hj0 <;>
              simp_all
          · rintro rfl; rfl
        simp only [↓reduceIte, hL_apply, Fin.zero_le, forall_const, true_and, and_true,
          show ∀ x : Fin 2, x ≤ 1 by decide, h1, h2]
        by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;>
          simp [hi, hj, Ne.symm]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← heq]
    exact hmul (hmul (hL_mem S₁) hU781_mem) (hL_mem S₂)
  rw [eq_top_iff]
  intro M _
  have hdecomp : M = ∑ i : Idx, ∑ j : Idx, M i j • Matrix.single i j (1 : F) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i' _ hi'; simp [hi']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdecomp]
  exact Ssub.sum_mem fun i _ => Ssub.sum_mem fun j _ => Ssub.smul_mem _ (hsingle i j)

/-! ### Part 3: Transfer to `GL(32, F)` and cyclic permutation normalizer -/

private def eIdx : Idx ≃ Fin 32 :=
  Fintype.equivFinOfCardEq (by decide)

private def reindexGL : GLIdx ≃* GL32 :=
  Units.mapEquiv (Matrix.reindexRingEquiv F eIdx).toMulEquiv

private def rho : SL2 →* GL32 :=
  reindexGL.toMonoidHom.comp rhoIdx

private lemma rho_injective : Function.Injective rho :=
  reindexGL.injective.comp rhoIdx_injective

private def H : Subgroup GL32 := rho.range

private lemma H_iso_SL2 : Nonempty (H ≃* SL2) :=
  ⟨(MulEquiv.ofBijective rho.rangeRestrict ⟨fun _ _ h => rho_injective (congrArg Subtype.val h),
    rho.rangeRestrict_surjective⟩).symm⟩

private lemma H_abs_irred : OMA.S_mo_228692.IsAbsolutelyIrreducible H := by
  intro L _ _ W hW
  by_cases hbot : W = ⊥
  · left; exact hbot
  · right
    have hne : ∃ v ∈ W, v ≠ 0 := by
      by_contra h; push Not at h
      apply hbot; rw [eq_bot_iff]; intro v hv; exact h v hv
    obtain ⟨v, hvW, hv0⟩ := hne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 32, v i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have hspan32 : Submodule.span F (Set.range (fun g : H => g.val.val)) = ⊤ := by
      rw [eq_top_iff]
      intro M _
      let M0 : Matrix Idx Idx F := (Matrix.reindexRingEquiv F eIdx).symm M
      have hM0 : M0 ∈ Submodule.span F (Set.range (fun A : SL2 => matOf A.1)) := by
        rw [span_matOf_eq_top]; trivial
      have hmap : ∀ X ∈ Submodule.span F (Set.range (fun A : SL2 => matOf A.1)),
          Matrix.reindexRingEquiv F eIdx X ∈
            Submodule.span F (Set.range (fun g : H => g.val.val)) := by
        intro X hX
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
        · rintro _ ⟨A, rfl⟩
          exact Submodule.subset_span ⟨⟨rho A, ⟨A, rfl⟩⟩, rfl⟩
        · simp
        · intro U V _ _ hU hV; rw [map_add]; exact Submodule.add_mem _ hU hV
        · intro c U _ hU
          have : Matrix.reindexRingEquiv F eIdx (c • U) =
              c • Matrix.reindexRingEquiv F eIdx U := by
            ext i j; simp [Matrix.reindexRingEquiv]
          rw [this]; exact Submodule.smul_mem _ c hU
      have := hmap M0 hM0
      simpa [M0] using this
    have hmulW : ∀ M : Matrix (Fin 32) (Fin 32) F,
        (M.map (algebraMap F L)).mulVec v ∈ W := fun M => by
      have hM : M ∈ Submodule.span F (Set.range (fun g : H => g.val.val)) := by
        rw [hspan32]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
      · rintro _ ⟨g, rfl⟩
        exact hW g.1 g.2 v hvW
      · simp
      · intro U V _ _ hU hV
        have : ((U + V).map (algebraMap F L)).mulVec v =
            (U.map (algebraMap F L)).mulVec v + (V.map (algebraMap F L)).mulVec v := by
          rw [Matrix.map_add _ (map_add (algebraMap F L)), Matrix.add_mulVec]
        rw [this]; exact W.add_mem hU hV
      · intro c U _ hU
        have : ((c • U).map (algebraMap F L)).mulVec v =
            (algebraMap F L c) • (U.map (algebraMap F L)).mulVec v := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [this]; exact W.smul_mem _ hU
    rw [eq_top_iff]
    intro w _
    have hbasis : ∀ j : Fin 32, Pi.single j (1 : L) ∈ W := fun j => by
      have hsingle := hmulW (Matrix.single j i₀ (1 : F))
      have heval : ((Matrix.single j i₀ (1 : F)).map (algebraMap F L)).mulVec v =
          v i₀ • Pi.single j (1 : L) := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.single_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single i₀]
        · by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, Ne.symm hkj]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [heval] at hsingle
      have := W.smul_mem (v i₀)⁻¹ hsingle
      rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at this
    have hw : w = ∑ j : Fin 32, w j • Pi.single j (1 : L) := by
      ext k; simp [Pi.single_apply]
    rw [hw]
    exact W.sum_mem fun j _ => W.smul_mem _ (hbasis j)

private def shiftIdx : Idx ≃ Idx where
  toFun i r := i (r - 1)
  invFun i r := i (r + 1)
  left_inv i := by ext r; simp
  right_inv i := by ext r; simp

private lemma shiftIdx_iter (k : ℕ) (i : Idx) (r : Fin 5) :
    (shiftIdx^[k] i) r = i (r - Fin.ofNat 5 k) := by
  induction k generalizing i r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (shiftIdx^[k] i) (r - 1) = i (r - Fin.ofNat 5 (k + 1))
    rw [ih]
    congr 1
    have h1 : Fin.ofNat 5 (k + 1) = Fin.ofNat 5 k + 1 := by
      apply Fin.ext
      change (k + 1) % 5 = (k % 5 + 1 % 5) % 5
      omega
    rw [h1, sub_add_eq_sub_sub, sub_right_comm]

private def Pmat : Matrix Idx Idx F := fun i j => if shiftIdx i = j then 1 else 0
private def PinvMat : Matrix Idx Idx F := fun i j => if i = shiftIdx j then 1 else 0

private lemma Pmat_mul_Pinv : Pmat * PinvMat = 1 := by
  ext i k
  simp only [Pmat, PinvMat, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (shiftIdx i)]
  · by_cases hik : i = k
    · subst hik; simp
    · simp [hik, shiftIdx.injective.ne hik]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma Pinv_mul_Pmat : PinvMat * Pmat = 1 := by
  ext i k
  simp only [Pmat, PinvMat, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (shiftIdx.symm i)]
  · by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  · intro j _ hj
    have : i ≠ shiftIdx j := fun heq => hj (shiftIdx.symm_apply_eq.mpr heq).symm
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def PIdx : GLIdx := ⟨Pmat, PinvMat, Pmat_mul_Pinv, Pinv_mul_Pmat⟩

private def P : GL32 := reindexGL PIdx

private def frobSL (A : SL2) : SL2 :=
  ⟨A.1.map (fun x : F => x ^ 5), by
    have hdet := A.2
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.map_apply]
    have hsub : ∀ x y : F, (x - y) ^ 5 = x ^ 5 - y ^ 5 := fun x y => by
      have : CharP F 5 := charP_F
      rw [sub_eq_add_neg, frob_add]
      have : (-y) ^ 5 = -(y ^ 5) := Odd.neg_pow (by decide) y
      rw [this, ← sub_eq_add_neg]
    rw [← mul_pow, ← mul_pow, ← hsub, hdet, one_pow]⟩

private lemma frobSL_iter_apply (k : ℕ) (A : SL2) (i j : Fin 2) :
    (frobSL^[k] A).1 i j = (A.1 i j) ^ (5 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((frobSL^[k] A).1 i j) ^ 5 = (A.1 i j) ^ (5 ^ (k + 1))
    rw [ih, ← pow_mul, pow_succ]

private lemma frobSL_iter5 (A : SL2) : frobSL^[5] A = A := by
  apply Subtype.ext
  ext i j
  rw [frobSL_iter_apply]
  exact pow_3125_eq (A.1 i j)

private lemma PIdx_conj (A : SL2) : PIdx * rhoIdx A * PIdx⁻¹ = rhoIdx (frobSL A) := by
  apply Units.ext
  have hlhs : (PIdx * rhoIdx A * PIdx⁻¹).val = Pmat * matOf A.1 * PinvMat := rfl
  rw [hlhs, rhoIdx_val]
  ext i j
  simp only [Matrix.mul_apply, Pmat, PinvMat]
  have h1 : ∀ a : Idx,
      (∑ b : Idx, (if shiftIdx i = b then (1 : F) else 0) * matOf A.1 b a) =
        matOf A.1 (shiftIdx i) a := fun a => by
    rw [Finset.sum_eq_single (shiftIdx i)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  rw [Finset.sum_eq_single (shiftIdx j)]
  · simp only [↓reduceIte, mul_one, matOf, frobSL, Matrix.map_apply]
    rw [← Fintype.prod_equiv (Equiv.addRight (1 : Fin 5))
      (fun r : Fin 5 => (A.1 (i r) (j r)) ^ (5 ^ (r + 1 : Fin 5).1))
      (fun r : Fin 5 => (A.1 (shiftIdx i r) (shiftIdx j r)) ^ (5 ^ r.1))
      (fun r => by simp [shiftIdx])]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← pow_mul]
    fin_cases r
    · rfl
    · rfl
    · rfl
    · rfl
    · simpa using (pow_3125_eq (A.1 (i 4) (j 4))).symm
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma P_conj (A : SL2) : P * rho A * P⁻¹ = rho (frobSL A) := by
  simp only [P, rho, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    ← map_inv, ← map_mul]
  exact congrArg reindexGL (PIdx_conj A)

private lemma P_pow_five : P ^ 5 = 1 := by
  suffices h : PIdx ^ 5 = 1 by
    simp only [P, ← map_pow, h, map_one]
  apply Units.ext
  have hpow : ∀ k : ℕ, (PIdx ^ k).val =
      Matrix.of (fun i j : Idx => if (shiftIdx^[k] i) = j then (1 : F) else 0) := by
    intro k
    induction k with
    | zero =>
      ext i j
      change (1 : Matrix Idx Idx F) i j = if i = j then 1 else 0
      simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ih]
      ext i j
      change (Matrix.of (fun i j : Idx => if (shiftIdx^[k] i) = j then (1 : F) else 0) * Pmat) i j = _
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply, Pmat]
      rw [Finset.sum_eq_single (shiftIdx^[k] i)]
      · simp [Function.iterate_succ_apply']
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hpow 5]
  ext i j
  have h5 : shiftIdx^[5] i = i := by
    ext r
    rw [shiftIdx_iter]
    have : r - Fin.ofNat 5 5 = r := by fin_cases r <;> decide
    rw [this]
  change (if shiftIdx^[5] i = j then (1 : F) else 0) = (1 : Matrix Idx Idx F) i j
  rw [h5, Matrix.one_apply]

private lemma P_mem_normalizer : P ∈ Subgroup.normalizer (H : Set GL32) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · rintro ⟨A, rfl⟩
    rw [P_conj A]
    exact ⟨frobSL A, rfl⟩
  · intro hg
    obtain ⟨B, hB⟩ := hg
    refine ⟨frobSL^[4] B, ?_⟩
    have hconj : P * rho (frobSL^[4] B) * P⁻¹ = rho B := by
      rw [P_conj, ← Function.iterate_succ_apply' frobSL 4 B, frobSL_iter5]
    have heq : P * rho (frobSL^[4] B) * P⁻¹ = P * g * P⁻¹ := hconj.trans hB
    calc rho (frobSL^[4] B) = P⁻¹ * (P * rho (frobSL^[4] B) * P⁻¹) * P := by group
      _ = P⁻¹ * (P * g * P⁻¹) * P := by rw [heq]
      _ = g := by group

private lemma exists_non_fp : ∃ a : F, a ^ 5 ≠ a := by
  by_contra h
  push Not at h
  let poly : Polynomial F := Polynomial.X ^ 5 - Polynomial.X
  have hne : poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial F => p.coeff 5) h0
    simp [poly, Polynomial.coeff_X] at hc
  have hcard_le : Fintype.card F ≤ poly.natDegree := by
    have hsub : (Finset.univ : Finset F) ⊆ poly.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp [poly, h x]
    calc Fintype.card F = (Finset.univ : Finset F).card := rfl
      _ ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
  have hdeg : poly.natDegree ≤ 5 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [Polynomial.natDegree_X]
  rw [card_F] at hcard_le
  omega

private lemma P_not_mem_H_sup_Z :
    P ∉ H ⊔ Subgroup.center GL32 := by
  intro hmem
  let Z := Subgroup.center GL32
  let HZ : Subgroup GL32 :=
    { carrier := {x | ∃ h ∈ H, ∃ z ∈ Z, x = h * z}
      one_mem' := ⟨1, H.one_mem, 1, Z.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, z₁, hz₁, rfl⟩ ⟨h₂, hh₂, z₂, hz₂, rfl⟩
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, z₁ * z₂, Z.mul_mem hz₁ hz₂, ?_⟩
        have hc : z₁ * h₂ = h₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ h₂).symm
        calc (h₁ * z₁) * (h₂ * z₂) = h₁ * (z₁ * h₂) * z₂ := by group
          _ = h₁ * (h₂ * z₁) * z₂ := by rw [hc]
          _ = (h₁ * h₂) * (z₁ * z₂) := by group
      inv_mem' := by
        rintro _ ⟨h, hh, z, hz, rfl⟩
        refine ⟨h⁻¹, H.inv_mem hh, z⁻¹, Z.inv_mem hz, ?_⟩
        have hc : z⁻¹ * h⁻¹ = h⁻¹ * z⁻¹ := (Subgroup.mem_center_iff.mp (Z.inv_mem hz) h⁻¹).symm
        rw [_root_.mul_inv_rev, hc] }
  have hle : H ⊔ Z ≤ HZ := sup_le (fun h hh => ⟨h, hh, 1, Z.one_mem, by simp⟩)
    (fun z hz => ⟨1, H.one_mem, z, hz, by simp⟩)
  obtain ⟨h, ⟨B, rfl⟩, z, hz, hPeq⟩ := hle hmem
  obtain ⟨a, ha⟩ := exists_non_fp
  let A : SL2 := ⟨!![a, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hconj : rho (frobSL A) = rho (B * A * B⁻¹) := by
    rw [← P_conj A, hPeq]
    have hcz : z * rho A = rho A * z := (Subgroup.mem_center_iff.mp hz (rho A)).symm
    calc (rho B * z) * rho A * (rho B * z)⁻¹
        = rho B * (z * rho A) * z⁻¹ * (rho B)⁻¹ := by group
      _ = rho B * (rho A * z) * z⁻¹ * (rho B)⁻¹ := by rw [hcz]
      _ = rho B * rho A * (rho B)⁻¹ := by group
      _ = rho (B * A * B⁻¹) := by simp [map_mul, map_inv]
  have hBA : frobSL A = B * A * B⁻¹ := rho_injective hconj
  have htr := congrArg (fun X : SL2 => Matrix.trace X.1) hBA
  have htr_lhs : Matrix.trace (frobSL A).1 = a ^ 5 := by
    simp [frobSL, A, Matrix.trace, Fin.sum_univ_two]
  have htr_rhs : Matrix.trace (B * A * B⁻¹).1 = a := by
    have hmul_val : (B * A * B⁻¹).1 = B.1 * A.1 * (B⁻¹).1 := rfl
    have hBB : (B⁻¹).1 * B.1 = 1 := congrArg Subtype.val (inv_mul_cancel B)
    rw [hmul_val, Matrix.trace_mul_cycle, hBB, Matrix.one_mul]
    simp [A, Matrix.trace, Fin.sum_univ_two]
  rw [htr_lhs, htr_rhs] at htr
  exact ha htr

end

end OMA.P_mo_228692

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228692.main) := by
  intro hmain
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype OMA.P_mo_228692.F := Fintype.ofFinite OMA.P_mo_228692.F
  have hdiv := hmain 5 5 32 (by omega) (by omega) (by omega)
    OMA.P_mo_228692.F OMA.P_mo_228692.card_F OMA.P_mo_228692.H
    OMA.P_mo_228692.H_abs_irred OMA.P_mo_228692.H_iso_SL2
  let Z := Subgroup.center OMA.P_mo_228692.GL32
  let N := Subgroup.normalizer (OMA.P_mo_228692.H : Set OMA.P_mo_228692.GL32)
  let K : Subgroup N := (OMA.P_mo_228692.H ⊔ Z).subgroupOf N
  have hK_norm : K.Normal := by
    constructor
    intro k hk n
    change (n.1 * k.1 * n.1⁻¹) ∈ OMA.P_mo_228692.H ⊔ Z
    have hk' : k.1 ∈ OMA.P_mo_228692.H ⊔ Z := hk
    have hconj_sub : Subgroup.map (MulAut.conj n.1).toMonoidHom (OMA.P_mo_228692.H ⊔ Z) ≤
        OMA.P_mo_228692.H ⊔ Z := by
      rw [Subgroup.map_le_iff_le_comap]
      refine sup_le ?_ ?_
      · intro h hh
        exact Subgroup.mem_sup_left ((Subgroup.mem_normalizer_iff.mp n.2 h).mp hh)
      · intro z hz
        have hcz : n.1 * z * n.1⁻¹ = z := by
          have := (Subgroup.mem_center_iff.mp hz n.1).symm
          calc n.1 * z * n.1⁻¹ = z * n.1 * n.1⁻¹ := by rw [this]
            _ = z := by group
        exact Subgroup.mem_sup_right (by simpa [MulAut.conj_apply, hcz] using hz)
    exact hconj_sub ⟨k.1, hk', rfl⟩
  let qP : N ⧸ K := QuotientGroup.mk ⟨OMA.P_mo_228692.P, OMA.P_mo_228692.P_mem_normalizer⟩
  have hq5 : qP ^ 5 = 1 := by
    change QuotientGroup.mk (⟨OMA.P_mo_228692.P, OMA.P_mo_228692.P_mem_normalizer⟩ ^ 5 : N) = 1
    have h1 : (⟨OMA.P_mo_228692.P, OMA.P_mo_228692.P_mem_normalizer⟩ ^ 5 : N) = 1 := by
      apply Subtype.ext
      simpa using OMA.P_mo_228692.P_pow_five
    rw [h1, QuotientGroup.mk_one]
  have hqne1 : qP ≠ 1 := by
    intro h1
    have hmem : (⟨OMA.P_mo_228692.P, OMA.P_mo_228692.P_mem_normalizer⟩ : N) ∈ K :=
      (QuotientGroup.eq_one_iff _).mp h1
    exact OMA.P_mo_228692.P_not_mem_H_sup_Z hmem
  have hord : orderOf qP = 5 := by
    have hdvd : orderOf qP ∣ 5 := orderOf_dvd_of_pow_eq_one hq5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
    · exact (hqne1 (orderOf_eq_one_iff.mp h1)).elim
    · exact h5
  have h5_dvd_idx : 5 ∣ K.index := by
    rw [Subgroup.index_eq_card]
    have := orderOf_dvd_natCard qP
    rwa [hord] at this
  have hidx_ne : K.index ≠ 0 := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos.ne'
  have h1_le : 1 ≤ K.index.factorization 5 :=
    (Nat.Prime.dvd_iff_one_le_factorization (by decide) hidx_ne).mp h5_dvd_idx
  have h32 : (32 : ℕ).factorization 5 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    decide
  have hle : K.index.factorization 5 ≤ (32 : ℕ).factorization 5 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 5)).mp hdiv
  omega
