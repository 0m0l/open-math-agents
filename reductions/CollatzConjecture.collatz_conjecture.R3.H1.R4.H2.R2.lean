import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4

/-! Reduction using odd harmonic sums and a mod-six partition. -/

-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

open CollatzConjecture
open Classical

lemma collatzStep_two_mul (k : ℕ) : CollatzConjecture.collatzStep (2 * k) = k := by
  unfold CollatzConjecture.collatzStep
  rw [if_pos ⟨k, by omega⟩]
  omega

lemma reaches_one_iff_two_mul (k : ℕ) :
    (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * k) = 1) ↔
    (∃ t : ℕ, CollatzConjecture.collatzStep^[t] k = 1) := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply] at ht
      omega
    | succ s =>
      rw [Function.iterate_succ_apply, collatzStep_two_mul] at ht
      exact ⟨s, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t + 1, ?_⟩
    rw [Function.iterate_succ_apply, collatzStep_two_mul]
    exact ht

lemma collatz_reaches_one_of_three :
    ∃ t : ℕ, CollatzConjecture.collatzStep^[t] 3 = 1 := by
  have h3 : CollatzConjecture.collatzStep 3 = 10 := by
    unfold CollatzConjecture.collatzStep
    rw [if_neg (fun ⟨r, hr⟩ => by omega)]
  have h10 : CollatzConjecture.collatzStep 10 = 5 := collatzStep_two_mul 5
  have h5 : CollatzConjecture.collatzStep 5 = 16 := by
    unfold CollatzConjecture.collatzStep
    rw [if_neg (fun ⟨r, hr⟩ => by omega)]
  have h16 : CollatzConjecture.collatzStep 16 = 8 := collatzStep_two_mul 8
  have h8 : CollatzConjecture.collatzStep 8 = 4 := collatzStep_two_mul 4
  have h4 : CollatzConjecture.collatzStep 4 = 2 := collatzStep_two_mul 2
  have h2 : CollatzConjecture.collatzStep 2 = 1 := collatzStep_two_mul 1
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    h3, h10, h5, h16, h8, h4, h2]

lemma harmonic_two_pow_ge (k : ℕ) :
    (k : ℚ) / 2 + 1 ≤ ∑ n ∈ Finset.range (2 ^ k), (1 : ℚ) / (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have htail : (1 : ℚ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ k), (1 : ℚ) / (((2 ^ k + j : ℕ) : ℚ) + 1) := by
      have hconst : (1 : ℚ) / 2 =
          ∑ _j ∈ Finset.range (2 ^ k), (1 : ℚ) / (2 * (2 ^ k : ℚ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [hpos]
      rw [hconst]
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
      apply one_div_le_one_div_of_le (by positivity)
      have hnat : 2 ^ k + j + 1 ≤ 2 * 2 ^ k := by omega
      have hq : ((2 ^ k + j + 1 : ℕ) : ℚ) ≤ ((2 * 2 ^ k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    rw [Nat.cast_succ]
    linarith

lemma sum_exc_le_two_mul_odd (Y : ℕ) :
    (∑ n ∈ @Finset.filter ℕ
      (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / n) ≤
    2 * ∑ m ∈ @Finset.filter ℕ
      (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m := by
  classical
  let S : Finset ℕ := (Finset.range Y).filter
    (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
  let O : Finset ℕ := (Finset.range Y).filter
    (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
  have hS_eq : @Finset.filter ℕ
      (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = S := by
    ext x; simp only [S, Finset.mem_filter]
  have hO_eq : @Finset.filter ℕ
      (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = O := by
    ext x; simp only [O, Finset.mem_filter]
  rw [hS_eq, hO_eq]
  have hsplit : ∑ n ∈ S, (1 : ℚ) / n =
      (∑ n ∈ S.filter Even, (1 : ℚ) / n) + (∑ n ∈ S.filter (fun n => ¬ Even n), (1 : ℚ) / n) :=
    (Finset.sum_filter_add_sum_filter_not S Even (fun n => (1 : ℚ) / n)).symm
  have hodd_eq : S.filter (fun n => ¬ Even n) = O := by
    ext m
    simp only [S, O, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hmY, hm1, hmexc⟩, hne⟩
      have hmodd : Odd m := ⟨m / 2, by
        by_contra h
        exact hne ⟨m / 2, by omega⟩⟩
      have hm_ne1 : m ≠ 1 := fun h => hmexc (h ▸ ⟨0, rfl⟩)
      have hm_ne3 : m ≠ 3 := fun h => hmexc (h ▸ collatz_reaches_one_of_three)
      obtain ⟨r, hr⟩ := hmodd
      exact ⟨hmY, ⟨r, hr⟩, by omega, hmexc⟩
    · rintro ⟨hmY, ⟨r, hr⟩, hm5, hmexc⟩
      exact ⟨⟨hmY, by omega, hmexc⟩, fun ⟨s, hs⟩ => by omega⟩
  have heven_le : ∑ n ∈ S.filter Even, (1 : ℚ) / n ≤ (1 / 2 : ℚ) * ∑ k ∈ S, (1 : ℚ) / k := by
    have hbij : ∑ n ∈ S.filter Even, (1 : ℚ) / n =
        ∑ k ∈ S.filter (fun k => 2 * k < Y), (1 / 2 : ℚ) * ((1 : ℚ) / k) := by
      refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
        obtain ⟨⟨hnY, hn1, hnexc⟩, ⟨r, hr⟩⟩ := hn
        have hdiv : n / 2 = r := by omega
        have hn2r : n = 2 * r := by omega
        rw [hdiv]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro hreach
        exact hnexc (hn2r ▸ (reaches_one_iff_two_mul r).mpr hreach)
      · intro a ha b hb hab
        simp only [Finset.mem_filter] at ha hb
        obtain ⟨r, hr⟩ := ha.2
        obtain ⟨s, hs⟩ := hb.2
        omega
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨⟨_, hk1, hkexc⟩, hk2Y⟩ := hk
        refine ⟨2 * k, ?_, by omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hk2Y, by omega, ?_⟩, ⟨k, by omega⟩⟩
        intro hreach
        exact hkexc ((reaches_one_iff_two_mul k).mp hreach)
      · intro n hn
        simp only [S, Finset.mem_filter] at hn
        obtain ⟨⟨_, hn1, _⟩, ⟨r, hr⟩⟩ := hn
        have h2 : n = 2 * (n / 2) := by omega
        have hq : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast h2
        have hpos : ((n / 2 : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n / 2 := by omega
          exact_mod_cast this.ne'
        rw [hq]
        field_simp [hpos]
    rw [hbij, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
    intro k _ _
    positivity
  rw [hodd_eq] at hsplit
  linarith

lemma collatzStep_odd_val {n : ℕ} (h : n % 2 = 1) :
    collatzStep n = 3 * n + 1 := by
  have hnot : ¬Even n := by
    rintro ⟨k, hk⟩
    omega
  unfold collatzStep
  rw [if_neg hnot]

lemma not_reaches_one_pred6_5 {k : ℕ}
    (h : ¬ ∃ t : ℕ, collatzStep^[t] (6 * k + 5) = 1) :
    ¬ ∃ t : ℕ, collatzStep^[t] (4 * k + 3) = 1 := by
  rintro ⟨t, ht⟩
  have hfirst : collatzStep (4 * k + 3) = 12 * k + 10 := by
    rw [collatzStep_odd_val]
    · omega
    · omega
  have hsecond : collatzStep (12 * k + 10) = 6 * k + 5 := by
    calc
      collatzStep (12 * k + 10) = collatzStep (2 * (6 * k + 5)) := by
        congr 1
        omega
      _ = 6 * k + 5 := collatzStep_two_mul (6 * k + 5)
  cases t with
  | zero => simp at ht
  | succ t =>
    cases t with
    | zero => simp [hfirst] at ht
    | succ t =>
      have hiter : collatzStep^[t + 2] (4 * k + 3) = collatzStep^[t] (6 * k + 5) := by
        rw [show t + 2 = (t + 1) + 1 by omega,
          Function.iterate_succ_apply, Function.iterate_succ_apply, hfirst, hsecond]
      have ht' : collatzStep^[t + 2] (4 * k + 3) = 1 := by
        simpa [show Nat.succ (Nat.succ t) = t + 2 by omega] using ht
      exact h ⟨t, hiter ▸ ht'⟩

lemma sum_odd_le_three_mul_mod6 (Y : ℕ) :
    (∑ m ∈ @Finset.filter ℕ
      (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m) ≤
    3 * ∑ m ∈ @Finset.filter ℕ
      (fun m => (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m := by
  classical
  let O : Finset ℕ := (Finset.range Y).filter
    (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
  let E5 : Finset ℕ := O.filter (fun m => m % 6 = 5)
  let E13 : Finset ℕ := O.filter (fun m => m % 6 = 1 ∨ m % 6 = 3)
  have hO : @Finset.filter ℕ
      (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = O := by
    ext m
    simp only [O, Finset.mem_filter]
  have hE13 : @Finset.filter ℕ
      (fun m => (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = E13 := by
    ext m
    simp only [E13, O, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmY, hmod, hexc⟩
      rcases hmod with hmod | hmod
      · exact ⟨⟨hmY, ⟨m / 2, by omega⟩, hexc⟩, Or.inl hmod⟩
      · exact ⟨⟨hmY, ⟨m / 2, by omega⟩, hexc⟩, Or.inr hmod⟩
    · rintro ⟨⟨hmY, _, hexc⟩, hmod⟩
      exact ⟨hmY, hmod, hexc⟩
  rw [hO, hE13]
  have hsplit : ∑ m ∈ O, (1 : ℚ) / m =
      (∑ m ∈ E5, (1 : ℚ) / m) + (∑ m ∈ E13, (1 : ℚ) / m) := by
    have hpartition : E5 ∪ E13 = O := by
      ext m
      simp only [Finset.mem_union, E5, E13, O, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨⟨hmY, hmOdd, hexc⟩, h5⟩ | ⟨⟨hmY, hmOdd, hexc⟩, h13⟩)
        · exact ⟨hmY, hmOdd, hexc⟩
        · exact ⟨hmY, hmOdd, hexc⟩
      · rintro ⟨hmY, hmOdd, hexc⟩
        obtain ⟨q, hq⟩ := hmOdd
        have hmod : m % 6 = 1 ∨ m % 6 = 3 ∨ m % 6 = 5 := by omega
        rcases hmod with h1 | h3 | h5
        · exact Or.inr ⟨⟨hmY, ⟨q, hq⟩, hexc⟩, Or.inl h1⟩
        · exact Or.inr ⟨⟨hmY, ⟨q, hq⟩, hexc⟩, Or.inr h3⟩
        · exact Or.inl ⟨⟨hmY, ⟨q, hq⟩, hexc⟩, h5⟩
    have hdisj : Disjoint E5 E13 := by
      rw [Finset.disjoint_left]
      intro m hm5 hm13
      simp only [E5, E13, Finset.mem_filter] at hm5 hm13
      omega
    rw [← hpartition, Finset.sum_union hdisj]
  let f : ℕ → ℕ := fun m => (2 * m - 1) / 3
  have himage_subset : E5.image f ⊆ O := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    simp only [E5, O, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨⟨hmY, ⟨r, hr⟩, hexc⟩, hm5⟩ := hm
    have hmform : m = 6 * (m / 6) + 5 := by omega
    have hf : f m = 4 * (m / 6) + 3 := by dsimp [f]; omega
    refine ⟨by omega, ⟨2 * (m / 6) + 1, ?_⟩, ?_⟩
    · rw [hf]
      omega
    · intro hreach
      have hnot := @not_reaches_one_pred6_5 (m / 6) (by
        intro hreach
        exact hexc (hmform ▸ hreach))
      apply hnot
      simpa [hf] using hreach
  have hinj : ∀ a ∈ E5, ∀ b ∈ E5, f a = f b → a = b := by
    intro a ha b hb hab
    simp only [E5, O, Finset.mem_filter] at ha hb
    obtain ⟨⟨_, _, _⟩, ha5⟩ := ha
    obtain ⟨⟨_, _, _⟩, hb5⟩ := hb
    have haform : a = 6 * (a / 6) + 5 := by omega
    have hbform : b = 6 * (b / 6) + 5 := by omega
    have hfa : f a = 4 * (a / 6) + 3 := by dsimp [f]; omega
    have hfb : f b = 4 * (b / 6) + 3 := by dsimp [f]; omega
    rw [hfa, hfb] at hab
    have hquot : a / 6 = b / 6 := by omega
    omega
  have hweight : ∀ m ∈ E5, (1 : ℚ) / m ≤ (2 / 3 : ℚ) * ((1 : ℚ) / f m) := by
    intro m hm
    simp only [E5, O, Finset.mem_filter] at hm
    obtain ⟨⟨_, _, _⟩, hm5⟩ := hm
    have hmform : m = 6 * (m / 6) + 5 := by omega
    have hf : f m = 4 * (m / 6) + 3 := by dsimp [f]; omega
    have hp : 0 < f m := by rw [hf]; omega
    have hmpos : 0 < m := by rw [hmform]; omega
    have hlin : 3 * f m ≤ 2 * m := by rw [hf, hmform]; omega
    have hq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hmpos
    have hfp : (0 : ℚ) < (f m : ℚ) := by exact_mod_cast hp
    have hlinq : 3 * (f m : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast hlin
    change 1 / (m : ℚ) ≤ (2 / 3 : ℚ) * (1 / (f m : ℚ))
    rw [div_eq_mul_inv]
    field_simp
    nlinarith
  have hEbound : (∑ m ∈ E5, (1 : ℚ) / m) ≤
      (2 / 3 : ℚ) * (∑ x ∈ O, (1 : ℚ) / x) := by
    calc
      (∑ m ∈ E5, (1 : ℚ) / m) ≤ ∑ m ∈ E5, (2 / 3 : ℚ) * ((1 : ℚ) / f m) :=
        Finset.sum_le_sum (fun m hm => hweight m hm)
      _ = (2 / 3 : ℚ) * ∑ m ∈ E5, (1 : ℚ) / f m := by rw [Finset.mul_sum]
      _ = (2 / 3 : ℚ) * ∑ x ∈ E5.image f, (1 : ℚ) / x := by
        congr 1
        rw [Finset.sum_image]
        intro a ha b hb hab
        exact hinj a ha b hb hab
      _ ≤ (2 / 3 : ℚ) * ∑ x ∈ O, (1 : ℚ) / x := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg himage_subset
        intro x _ _
        positivity
  have hO13 : (∑ m ∈ O, (1 : ℚ) / m) ≤
      3 * (∑ m ∈ E13, (1 : ℚ) / m) := by
    rw [hsplit] at hEbound
    linarith
  exact hO13

lemma sum_mod6_eq_ge13 (Y : ℕ)
    (hbase : ∀ n : ℕ, n ∈ ([1, 3, 7, 9] : List ℕ) →
      ∃ t : ℕ, collatzStep^[t] n = 1) :
    (∑ m ∈ @Finset.filter ℕ
      (fun m => (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m) =
    (∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m) := by
  classical
  let A : Finset ℕ := (Finset.range Y).filter
    (fun m => (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
  let B : Finset ℕ := A.filter (fun m => 13 ≤ m)
  have hA : @Finset.filter ℕ
      (fun m => (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = A := by
    ext m
    simp only [A, Finset.mem_filter]
  have hB : @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = B := by
    ext m
    simp only [B, A, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [hA, hB]
  have hAB : A = B := by
    ext m
    simp only [A, B, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hmY, hmod, hexc⟩
      by_cases hm13 : 13 ≤ m
      · exact ⟨⟨hmY, hmod, hexc⟩, hm13⟩
      · have hm : m < 13 := by omega
        have hmem : m ∈ ([1, 3, 7, 9] : List ℕ) := by
          rcases hmod with hmod | hmod
          all_goals interval_cases m <;> simp_all
        exact False.elim (hexc (hbase m hmem))
    · rintro ⟨⟨hmY, hmod, hexc⟩, hm13⟩
      exact ⟨hmY, hmod, hexc⟩
  rw [hAB]

lemma lt_three_pow (k : ℕ) : k < 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hp : 0 < 3 ^ k := Nat.pow_pos (by omega)
    omega

def H1 : Prop :=
  (∀ n : ℕ, n ∈ ([1, 3, 7, 9] : List ℕ) →
    ∃ t : ℕ, collatzStep^[t] n = 1) ∧
  (∀ k : ℕ, (2 * (k : ℚ)) / 3 + 1 ≤
    ∑ n ∈ Finset.range (3 ^ k), (1 : ℚ) / (n + 1))

def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4.H2 := by
  intro h1 h2 d M hd
  obtain ⟨k, hk, hbound⟩ := h2 (9 * d) (max M 1) (by omega)
  refine ⟨3 ^ k, le_trans (le_max_left M 1) (le_trans hk (le_of_lt (lt_three_pow k))), ?_⟩
  let S : Finset ℕ := (Finset.range (3 ^ k)).filter
    (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  let E : Finset ℕ := (Finset.range (3 ^ k)).filter
    (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
  have hs : @Finset.filter ℕ
      (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)) = S := by
    ext n
    simp only [S, Finset.mem_filter]
  have he : @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)) = E := by
    ext m
    simp only [E, Finset.mem_filter]
  have hodd := sum_exc_le_two_mul_odd (3 ^ k)
  have hmod := sum_odd_le_three_mul_mod6 (3 ^ k)
  have hbase := sum_mod6_eq_ge13 (3 ^ k) h1.1
  rw [hs] at hodd
  rw [hbase, he] at hmod
  have hoddle :
      (∑ m ∈ @Finset.filter ℕ
        (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
        (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)), (1 : ℚ) / m) ≤
      ∑ m ∈ @Finset.filter ℕ
        (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
        (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)), (1 : ℚ) / m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨hm.1, hm.2.1, hm.2.2.2⟩
    · intro m _ _
      positivity
  have hsumOdd :
      (∑ m ∈ @Finset.filter ℕ
        (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
        (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)), (1 : ℚ) / m) ≤
      3 * (∑ m ∈ E, (1 : ℚ) / m) := by
    linarith
  have hsum : (∑ n ∈ S, (1 : ℚ) / n) ≤ 6 * (∑ m ∈ E, (1 : ℚ) / m) := by
    calc
      (∑ n ∈ S, (1 : ℚ) / n) ≤ 2 * (∑ m ∈ @Finset.filter ℕ
          (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
          (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)), (1 : ℚ) / m) := hodd
      _ ≤ 6 * (∑ m ∈ E, (1 : ℚ) / m) := by linarith
  have hbound' : (9 : ℚ) * (d : ℚ) * (∑ m ∈ E, (1 : ℚ) / m) ≤ (k : ℚ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat, E] using hbound
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  have hsum' : (d : ℚ) * (∑ n ∈ S, (1 : ℚ) / n) ≤ (2 * (k : ℚ)) / 3 := by
    have := mul_le_mul_of_nonneg_left hsum hd0
    nlinarith
  have hharm : (2 * (k : ℚ)) / 3 + 1 ≤
      ∑ n ∈ Finset.range (3 ^ k), (1 : ℚ) / (n + 1) := h1.2 k
  have hstrict : (d : ℚ) * (∑ n ∈ S, (1 : ℚ) / n) <
      ∑ n ∈ Finset.range (3 ^ k), (1 : ℚ) / (n + 1) := by
    linarith
  simpa only [hs] using hstrict

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

