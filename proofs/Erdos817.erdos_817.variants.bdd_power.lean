import FormalConjectures.ErdosProblems.«817»

open Filter Finset

theorem OMA.solution : type_of% @Erdos817.erdos_817.variants.bdd_power := by
  classical
  refine ⟨1, one_pos, ?_⟩
  have hap3 {x y z : ℕ} (h : x + z = 2 * y) (hxy : x < y) : ({x, y, z} : Set ℕ).IsAPOfLength 3 := by
    refine ⟨x, y - x, ?_, ?_⟩
    · change ({x, y, z} : Set ℕ).encard = 3
      rw [Set.encard_insert_of_notMem (by simp; omega), Set.encard_pair (by omega)]; rfl
    · ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, smul_eq_mul]
      refine ⟨fun h => ?_, fun ⟨k, hk, h⟩ => ?_⟩
      · rcases h with rfl | rfl | rfl
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by omega⟩
        · exact ⟨2, by norm_num, by omega⟩
      · have : k < 3 := by exact_mod_cast hk
        subst h; interval_cases k <;> omega
  have hpow4 : ∀ n (x y z : ℕ → ℕ), (∀ i < n, x i ≤ 1 ∧ y i ≤ 1 ∧ z i ≤ 1) →
      (∑ i ∈ range n, x i * 4 ^ i) + (∑ i ∈ range n, z i * 4 ^ i) = 2 * ∑ i ∈ range n, y i * 4 ^ i →
      ∀ i < n, x i = y i := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ i hi; omega
    | succ n ih =>
      intro x y z hb he
      simp only [sum_range_succ', pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul] at he
      have h0 : x 0 = y 0 ∧ z 0 = y 0 := by have := hb 0 (Nat.succ_pos n); omega
      rintro (_ | i) hi
      · exact h0.1
      · exact ih (fun j => x (j + 1)) (fun j => y (j + 1)) (fun j => z (j + 1))
          (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) (by omega) i (Nat.lt_of_succ_lt_succ hi)
  have hmain (n : ℕ) : 3 ^ n ≤ 2 * n * Erdos817.g 3 n + 1 := by
    let g := Erdos817.g 3 n; let W := (range n).image (4 ^ ·)
    have hWi : Function.Injective (4 ^ · : ℕ → ℕ) := Nat.pow_right_injective (by norm_num)
    have hne : {N | ∃ A ⊆ Icc 1 N, #A = n ∧ ∀ s, s ⊆ {∑ a ∈ B, a | B ∈ A.powerset} → s.IsAPOfLengthFree 3}.Nonempty := by
      refine ⟨4 ^ n, W, fun b hb => ?_, by rw [card_image_of_injective _ hWi, card_range], fun s hs t ht ⟨a, d, hcard, heq⟩ => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        exact mem_Icc.2 ⟨Nat.one_le_pow _ _ (by norm_num), Nat.pow_le_pow_right (by norm_num) (mem_range.1 hi).le⟩
      · have hd : d ≠ 0 := by
          rintro rfl; have hsub : t ⊆ {a} := fun w hw => by obtain ⟨k, _, rfl⟩ := heq ▸ hw; simp
          have hcard' : t.encard = 3 := hcard; have := Set.encard_le_encard hsub; rw [Set.encard_singleton, hcard'] at this; exact absurd this (by decide)
        have hmem k (hk : k < 3) : ∃ B ⊆ W, ∑ b ∈ B, b = a + k * d := by
          have hm : a + k * d ∈ t := by rw [heq]; exact ⟨k, by exact_mod_cast hk, by simp [smul_eq_mul]⟩
          obtain ⟨B, hBW, hBs⟩ := hs (ht hm); exact ⟨B, mem_powerset.1 hBW, hBs⟩
        obtain ⟨X, hX, hXs⟩ := hmem 0 (by decide); obtain ⟨Y, hY, hYs⟩ := hmem 1 (by decide); obtain ⟨Z, hZ, hZs⟩ := hmem 2 (by decide)
        have hrep {B} (hB : B ⊆ W) : ∑ b ∈ B, b = ∑ i ∈ range n, (if 4 ^ i ∈ B then 1 else 0) * 4 ^ i := by
          have hBeq : B = ((range n).filter (4 ^ · ∈ B)).image (4 ^ ·) := by
            ext b; simp only [mem_image, mem_filter]
            exact ⟨fun hb => by obtain ⟨i, hi, rfl⟩ := mem_image.1 (hB hb); exact ⟨i, ⟨hi, hb⟩, rfl⟩, fun ⟨_, ⟨_, hb⟩, h⟩ => h ▸ hb⟩
          conv_lhs => rw [hBeq]
          rw [sum_image fun _ _ _ _ h => hWi h, sum_filter]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
        have heq' : (∑ i ∈ range n, (if 4 ^ i ∈ X then 1 else 0) * 4 ^ i) + (∑ i ∈ range n, (if 4 ^ i ∈ Z then 1 else 0) * 4 ^ i) =
            2 * ∑ i ∈ range n, (if 4 ^ i ∈ Y then 1 else 0) * 4 ^ i := by rw [← hrep hX, ← hrep hY, ← hrep hZ, hXs, hYs, hZs]; ring
        have hall := hpow4 n _ _ _ (fun i _ => ⟨by split_ifs <;> decide, by split_ifs <;> decide, by split_ifs <;> decide⟩) heq'
        have hXY : ∑ b ∈ X, b = ∑ b ∈ Y, b := by rw [hrep hX, hrep hY]; exact sum_congr rfl fun i hi => by rw [hall i (mem_range.1 hi)]
        omega
    obtain ⟨A, hA, hcard, hAp⟩ := Nat.sInf_mem hne
    have hfree {X Y Z : Finset ℕ} (hX : X ⊆ A) (hY : Y ⊆ A) (hZ : Z ⊆ A)
        (h : (∑ a ∈ X, a) + ∑ a ∈ Z, a = 2 * ∑ a ∈ Y, a) : ∑ a ∈ X, a = ∑ a ∈ Y, a := by
      by_contra hne'
      have hsub {U V W : Finset ℕ} (hU : U ⊆ A) (hV : V ⊆ A) (hW : W ⊆ A) :
          ({∑ a ∈ U, a, ∑ a ∈ V, a, ∑ a ∈ W, a} : Set ℕ) ⊆ {∑ a ∈ B, a | B ∈ A.powerset} := by
        rintro _ (rfl | rfl | rfl)
        exacts [⟨U, mem_powerset.2 hU, rfl⟩, ⟨V, mem_powerset.2 hV, rfl⟩, ⟨W, mem_powerset.2 hW, rfl⟩]
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact absurd (hAp _ (hsub hX hY hZ) _ subset_rfl (hap3 h hlt)) (by decide)
      · exact absurd (hAp _ (hsub hZ hY hX) _ subset_rfl (hap3 (by omega) (by omega))) (by decide)
    let Φ (ε : A → Fin 3) := ∑ a : A, (ε a : ℕ) * a.1
    have hΦle (ε : A → Fin 3) : Φ ε < 2 * n * g + 1 := by
      have : Φ ε ≤ ∑ _ : A, 2 * g := sum_le_sum fun a _ => Nat.mul_le_mul (by omega) (mem_Icc.1 (hA a.2)).2
      simp only [sum_const, card_univ, Fintype.card_coe, hcard, smul_eq_mul] at this; nlinarith
    have hinj : Function.Injective Φ := fun ε ε' hΦ => by
      let d a : ℤ := if h : a ∈ A then (ε ⟨a, h⟩ : ℤ) - (ε' ⟨a, h⟩ : ℤ) else 0
      let F (c : ℤ) := A.filter (d · = c); let s c := ∑ a ∈ F c, a
      have hFs c : F c ⊆ A := filter_subset _ _
      have hd {c₁ c₂} (h : c₁ ≠ c₂) : Disjoint (F c₁) (F c₂) := disjoint_filter.2 fun _ _ h1 h2 => h (h1.symm.trans h2)
      have hu {c₁ c₂} (h : c₁ ≠ c₂) : ∑ a ∈ F c₁ ∪ F c₂, a = s c₁ + s c₂ := sum_union (hd h)
      have hbal : 2 * s 2 + s 1 = s (-1) + 2 * s (-2) := by
        have h0 : ∑ a ∈ A, d a * (a : ℤ) = 0 := by
          have h1 : ∑ a ∈ A, d a * (a : ℤ) = (Φ ε : ℤ) - (Φ ε' : ℤ) := by
            simp only [Φ, Nat.cast_sum, Nat.cast_mul, ← sum_sub_distrib, ← sum_coe_sort A]
            exact sum_congr rfl fun a _ => by simp only [d, dif_pos a.2]; ring
          rw [h1, hΦ, sub_self]
        have h2 : ∑ a ∈ A, d a * (a : ℤ) = 2 * s 2 + s 1 - s (-1) - 2 * s (-2) := by
          simp only [s, F, Nat.cast_sum, sum_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun a ha => ?_
          have : d a = -2 ∨ d a = -1 ∨ d a = 0 ∨ d a = 1 ∨ d a = 2 := by simp only [d, dif_pos ha]; omega
          rcases this with h | h | h | h | h <;> simp [h]
        omega
      have ha : s 2 + s 1 = s (-1) + s (-2) := by
        have h := hfree (union_subset (hFs 2) (hFs 1)) (union_subset (hFs (-1)) (hFs (-2))) (union_subset (hFs 2) (hFs (-1)))
          (by rw [hu (by decide), hu (by decide), hu (by decide)]; change s 2 + s 1 + (s 2 + s (-1)) = 2 * (s (-1) + s (-2)); omega)
        rwa [hu (by decide), hu (by decide)] at h
      have hb : s 2 = s (-1) + s (-2) := by
        have h := hfree (hFs 2) (union_subset (hFs (-1)) (hFs (-2))) (union_subset (union_subset (hFs 2) (hFs 1)) (hFs (-1)))
          (by rw [hu (by decide), sum_union (disjoint_union_left.2 ⟨hd (by decide), hd (by decide)⟩), hu (by decide)]; change s 2 + (s 2 + s 1 + s (-1)) = 2 * (s (-1) + s (-2)); omega)
        rwa [hu (by decide)] at h
      have he : 0 = s 2 := by
        simpa only [s, sum_empty] using hfree (empty_subset A) (hFs 2) (union_subset (hFs 2) (hFs (-2)))
          (by rw [sum_empty, hu (by decide)]; change 0 + (s 2 + s (-2)) = 2 * s 2; omega)
      funext a
      have hz c (hc : s c = 0) : d a.1 ≠ c := fun hdc => by
        have : a.1 ≤ s c := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨a.2, hdc⟩)
        have := (mem_Icc.1 (hA a.2)).1; omega
      have h2 := hz 2 (by omega); have h1 := hz 1 (by omega); have hm1 := hz (-1) (by omega); have hm2 := hz (-2) (by omega)
      simp only [d, dif_pos a.2, Subtype.coe_eta] at h2 h1 hm1 hm2; exact Fin.ext (by omega)
    simpa [Fintype.card_fun, Fintype.card_coe, hcard] using
      Fintype.card_le_of_injective (fun ε => (⟨Φ ε, hΦle ε⟩ : Fin (2 * n * g + 1))) fun _ _ h => hinj (by simpa using h)
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := hmain n
  have h3 : 2 ≤ 3 ^ n := le_trans (by decide : 2 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hR : (3 : ℝ) ^ n ≤ 4 * n * Erdos817.g 3 n := by exact_mod_cast (show 3 ^ n ≤ 4 * n * Erdos817.g 3 n by nlinarith)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_le_iff₀ hnpos]; linarith
