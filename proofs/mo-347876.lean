import OMAStatements.S_mo_347876

namespace OMA.S_mo_347876.Sol

open OMA.S_mo_347876

private lemma sumRange_eq_zero {n : ℕ} {g : ℕ → ℤ} (hg : ∀ k ≤ n, g k = 0) :
    sumRange n g = 0 := by
  induction n with
  | zero => exact hg 0 (le_refl 0)
  | succ n ih =>
    simp only [sumRange, ih (fun k hk => hg k (Nat.le_succ_of_le hk)), hg (n + 1) (le_refl _),
      add_zero]

private lemma sumRange_eq_single {n a : ℕ} {g : ℕ → ℤ} (ha : a ≤ n)
    (hg : ∀ k ≤ n, k ≠ a → g k = 0) :
    sumRange n g = g a := by
  induction n with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rfl
  | succ n ih =>
    simp only [sumRange]
    by_cases h : a = n + 1
    · subst h
      rw [sumRange_eq_zero (fun k hk => hg k (Nat.le_succ_of_le hk) (by omega)), zero_add]
    · have ha' : a ≤ n := by omega
      rw [ih ha' (fun k hk hka => hg k (Nat.le_succ_of_le hk) hka),
        hg (n + 1) (le_refl _) (Ne.symm h), add_zero]

private lemma flagVal_unique {d : ℕ} {f : HomogPoly d} {v w : ℕ × ℕ}
    (hv : IsFlagVal f v) (hw : IsFlagVal f w) : w = v := by
  rcases hv with ⟨hv1, hv2, hv3⟩
  rcases hw with ⟨hw1, hw2, hw3⟩
  have h1 : w.1 = v.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hw3 (hv1 w.1 w.2 hlt)
    · exact hv3 (hw1 v.1 v.2 hlt)
  have h2 : w.2 = v.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hw3 (h1 ▸ hv2 w.2 hlt)
    · exact hv3 (h1 ▸ hw2 v.2 hlt)
  exact Prod.ext h1 h2

private lemma exists_min_nat (P : ℕ → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩

private lemma flagVal_degree {d : ℕ} {f : HomogPoly d} {v : ℕ × ℕ}
    (hv : IsFlagVal f v) : v.1 + v.2 ≤ d :=
  le_of_not_gt fun h => hv.2.2 (f.support v.1 v.2 h)

private lemma flagVal_exists {d : ℕ} (f : HomogPoly d) (hf : IsNonzero f) :
    ∃ v : ℕ × ℕ, IsFlagVal f v ∧ v.1 + v.2 ≤ d ∧ ∀ w : ℕ × ℕ, IsFlagVal f w → w = v := by
  obtain ⟨a, ha_ex, ha_min⟩ := exists_min_nat (fun i => ∃ j, f.coeff i j ≠ 0) hf
  obtain ⟨b, hb_nz, hb_min⟩ := exists_min_nat (fun j => f.coeff a j ≠ 0) ha_ex
  have hval : IsFlagVal f (a, b) := by
    refine ⟨?_, ?_, hb_nz⟩
    · intro i j hi
      by_contra hne
      exact ha_min i hi ⟨j, hne⟩
    · intro j hj
      by_contra hne
      exact hb_min j hj hne
  exact ⟨(a, b), hval, flagVal_degree hval, fun _ hw => flagVal_unique hval hw⟩

private lemma flagVal_iff_lexMin {d : ℕ} (f : HomogPoly d) (v : ℕ × ℕ) :
    IsFlagVal f v ↔ f.coeff v.1 v.2 ≠ 0 ∧ ∀ i j : ℕ, f.coeff i j ≠ 0 → lexLe v (i, j) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, fun i j hij => ?_⟩
    by_cases hi : i < v.1
    · exact absurd (h1 i j hi) hij
    · by_cases heq : v.1 = i
      · right
        refine ⟨heq, ?_⟩
        by_contra hj
        exact hij (heq ▸ h2 j (by omega))
      · left
        omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, h1⟩
    · intro i j hi
      by_contra hne
      rcases h2 i j hne with hlt | ⟨heq, _⟩ <;> omega
    · intro j hj
      by_contra hne
      rcases h2 v.1 j hne with hlt | ⟨_, hle⟩ <;> omega

private lemma flagVal_mul {d₁ d₂ : ℕ} (f : HomogPoly d₁) (g : HomogPoly d₂) (v₁ v₂ : ℕ × ℕ)
    (hf : IsFlagVal f v₁) (hg : IsFlagVal g v₂) :
    IsFlagVal (polyMul f g) (v₁.1 + v₂.1, v₁.2 + v₂.2) := by
  rcases hf with ⟨hf1, hf2, hf3⟩
  rcases hg with ⟨hg1, hg2, hg3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi
    apply sumRange_eq_zero
    intro p hp
    apply sumRange_eq_zero
    intro q hq
    by_cases hp1 : p < v₁.1
    · rw [hf1 p q hp1, zero_mul]
    · rw [hg1 (i - p) (j - q) (by omega), mul_zero]
  · intro j hj
    apply sumRange_eq_zero
    intro p hp
    apply sumRange_eq_zero
    intro q hq
    rcases lt_trichotomy p v₁.1 with hp1 | rfl | hp1
    · rw [hf1 p q hp1, zero_mul]
    · have hi : v₁.1 + v₂.1 - v₁.1 = v₂.1 := by omega
      rw [hi]
      by_cases hq1 : q < v₁.2
      · rw [hf2 q hq1, zero_mul]
      · rw [hg2 (j - q) (by omega), mul_zero]
    · rw [hg1 (v₁.1 + v₂.1 - p) (j - q) (by omega), mul_zero]
  · simp only [polyMul]
    rw [sumRange_eq_single (a := v₁.1) (by omega)]
    · rw [sumRange_eq_single (a := v₁.2) (by omega)]
      · have h1 : v₁.1 + v₂.1 - v₁.1 = v₂.1 := by omega
        have h2 : v₁.2 + v₂.2 - v₁.2 = v₂.2 := by omega
        rw [h1, h2]
        exact mul_ne_zero hf3 hg3
      · intro q hq hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [hf2 q hlt, zero_mul]
        · have h1 : v₁.1 + v₂.1 - v₁.1 = v₂.1 := by omega
          rw [h1, hg2 (v₁.2 + v₂.2 - q) (by omega), mul_zero]
    · intro p hp hne
      apply sumRange_eq_zero
      intro q hq
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [hf1 p q hlt, zero_mul]
      · rw [hg1 (v₁.1 + v₂.1 - p) (v₁.2 + v₂.2 - q) (by omega), mul_zero]

private lemma flagVal_add {d : ℕ} (f g : HomogPoly d) (v₁ v₂ v₃ : ℕ × ℕ)
    (hf : IsFlagVal f v₁) (hg : IsFlagVal g v₂) (hfg : IsFlagVal (polyAdd f g) v₃) :
    (lexLe v₁ v₃ ∨ lexLe v₂ v₃) ∧ (lexLt v₁ v₂ → v₃ = v₁) := by
  have h1 := (flagVal_iff_lexMin f v₁).mp hf
  have h2 := (flagVal_iff_lexMin g v₂).mp hg
  have h3 := (flagVal_iff_lexMin (polyAdd f g) v₃).mp hfg
  constructor
  · have hnz : f.coeff v₃.1 v₃.2 + g.coeff v₃.1 v₃.2 ≠ 0 := h3.1
    by_cases hf0 : f.coeff v₃.1 v₃.2 = 0
    · right
      apply h2.2
      intro hg0
      exact hnz (by rw [hf0, hg0, add_zero])
    · left
      exact h1.2 v₃.1 v₃.2 hf0
  · intro hlt
    have hv1 : IsFlagVal (polyAdd f g) v₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi
        simp only [polyAdd]
        have hi2 : i < v₂.1 := by
          rcases hlt with h | ⟨heq, _⟩ <;> omega
        rw [hf.1 i j hi, hg.1 i j hi2, add_zero]
      · intro j hj
        simp only [polyAdd]
        have hj' : g.coeff v₁.1 j = 0 := by
          rcases hlt with h | ⟨heq, hlt2⟩
          · exact hg.1 v₁.1 j h
          · exact heq ▸ hg.2.1 j (by omega)
        rw [hf.2.1 j hj, hj', add_zero]
      · simp only [polyAdd]
        have hg0 : g.coeff v₁.1 v₁.2 = 0 := by
          rcases hlt with h | ⟨heq, hlt2⟩
          · exact hg.1 v₁.1 v₁.2 h
          · exact heq ▸ hg.2.1 v₁.2 hlt2
        rw [hg0, add_zero]
        exact hf.2.2
    exact flagVal_unique hv1 hfg

private lemma part1_proof : Part1 :=
  ⟨fun _ f hf => flagVal_exists f hf, fun _ => flagVal_iff_lexMin,
    fun _ _ => flagVal_mul, fun _ => flagVal_add⟩

private lemma flagVal_monom {d a b : ℕ} (hab : a + b ≤ d) :
    IsFlagVal (polyMonom d a b) (a, b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi
    have hne : i ≠ a := Nat.ne_of_lt hi
    simp [polyMonom, hne]
  · intro j hj
    have hne : j ≠ b := Nat.ne_of_lt hj
    simp [polyMonom, hne]
  · simp [polyMonom, hab]

private lemma part2_proof : Part2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    exact ⟨fun ⟨_, hf⟩ => flagVal_degree hf, fun hab => ⟨_, flagVal_monom hab⟩⟩
  · intro d a b hab
    exact ⟨d - (a + b), a, b, by omega, rfl, rfl⟩
  · intro k p q _
    constructor
    · rintro ⟨m, hm, f, hf⟩
      have hdeg : m * p + m * q ≤ m * k := flagVal_degree hf
      rw [← Nat.mul_add] at hdeg
      exact le_of_mul_le_mul_left hdeg hm
    · intro hpq
      refine ⟨1, Nat.one_pos, _, flagVal_monom ?_⟩
      simpa only [Nat.one_mul] using hpq
  · intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      change 2 * (simplexCount d + (d + 2)) = (d + 1 + 1) * (d + 1 + 2)
      rw [Nat.mul_add, ih]
      ring
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hi
      change i < 2 at hi
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      simp [moExamplePoly, polyAdd, polySmul, polyMonom, h2, h3]
    · intro j hj
      change j < 1 at hj
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      simp [moExamplePoly, polyAdd, polySmul, polyMonom, h1, h2]
    · decide

private lemma part3_proof : Part3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨f.coeff 0 0 - f.coeff 1 0 - f.coeff 0 1, f.coeff 1 0, f.coeff 0 1, ?_, ?_⟩
    · intro i j
      simp only [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom]
      by_cases hij : 1 < i + j
      · rw [f.support i j hij]
        repeat (split <;> try omega)
        all_goals ring
      · have hcases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;> ring
    · intro β₀ β₁ β₂ hβ
      have h00 := hβ 0 0
      have h10 := hβ 1 0
      have h01 := hβ 0 1
      simp only [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom] at h00 h10 h01
      norm_num at h00 h10 h01
      omega
  · exact ⟨fun i j hi => by omega, fun j hj => by omega, by decide⟩
  · exact ⟨fun i j hi => by omega, fun j hj => by omega, by decide⟩
  · exact ⟨fun i j hi => by omega, fun j hj => by omega, by decide⟩

private lemma part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ v₁ v₂ ⟨hv1, hk1⟩ ⟨hv2, hk2⟩
    refine ⟨by omega, fun hk => ?_⟩
    by_cases h1 : 1 ≤ k₁ <;> by_cases h2 : 1 ≤ k₂
    · have := hk1 h1
      have := hk2 h2
      omega
    · have := hk1 h1
      omega
    · have := hk2 h2
      omega
    · omega
  · intro v
    simp only [ellipticValSet]
    omega
  · intro q p _
    constructor
    · rintro ⟨m, hm, hle, _⟩
      exact le_of_mul_le_mul_left hle hm
    · intro hpq
      exact ⟨2, by omega, by omega, fun _ => by omega⟩

end OMA.S_mo_347876.Sol

theorem OMA.solution : type_of% @OMA.S_mo_347876.main :=
  ⟨OMA.S_mo_347876.Sol.part1_proof,
    OMA.S_mo_347876.Sol.part2_proof,
    OMA.S_mo_347876.Sol.part3_proof,
    OMA.S_mo_347876.Sol.part4_proof⟩
