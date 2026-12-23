import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R99.H2.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R99.H2.R1.H1.R2.H1.R1
-- Credit: @longvvy
-- H1 :=

private lemma isAPOfLengthFree_shift {A B : Set ℕ} {k : ℕ} (hBA : B ⊆ A)
    (hA : A.IsAPOfLengthFree k) (t : ℕ) :
    ({n : ℕ | n + t ∈ B} : Set ℕ).IsAPOfLengthFree k := by
  intro u hu ⟨a, d, hcard, heq⟩
  apply hA ((fun n => n + t) '' u)
  · rintro _ ⟨n, hn, rfl⟩
    exact hBA (hu hn)
  · refine ⟨a + t, d, ?_, ?_⟩
    · have hcard_eq : ENat.card ↑((fun n => n + t) '' u) = ENat.card ↑u := by
        refine (ENat.card_congr
          { toFun := fun x => ⟨x.1 + t, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨y.1 - t, by rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; simpa using hx⟩
            left_inv := fun ⟨x, hx⟩ => by simp
            right_inv := fun ⟨y, hy⟩ => by rcases hy with ⟨x, hx, hxy⟩; ext; simp [← hxy] }).symm
      rw [hcard_eq]
      exact hcard
    · ext x
      simp only [Set.mem_image, heq, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp [add_right_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp [add_right_comm]⟩

private lemma isAPOfLengthFree_subsingleton {S : Set ℕ} {k : ℕ} (_hk : 3 ≤ k)
    (hS : S.Subsingleton) : S.IsAPOfLengthFree k := by
  intro u hu ⟨_, _, hcard, _⟩
  have hle : ENat.card u ≤ 1 := by
    have hsub : u.Subsingleton := hS.anti hu
    rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · simp
    · simp
  rw [hcard] at hle
  exact hle

private lemma greedy_step {j : ℕ} {B U : Finset ℕ}
    (hB_sub : ∀ x ∈ B, 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))
    (hU_sub : U ⊆ Finset.range (2 ^ j))
    (_hB_ne : B.Nonempty) (_hU_ne : U.Nonempty) :
    ∃ t : ℕ, 2 ^ (j + 1) * (U.filter (fun u => u + t ∉ B)).card ≤
      (2 ^ (j + 1) - B.card) * U.card := by
  classical
  let T := Finset.Ico 1 (2 ^ (j + 1))
  have hT_ne : T.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    rw [pow_succ]; linarith⟩⟩
  have hT_card : T.card ≤ 2 ^ (j + 1) := by
    rw [Nat.card_Ico]; exact Nat.sub_le _ _
  have hmaps : ∀ p ∈ U ×ˢ B, p.2 - p.1 ∈ T := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hu, hb⟩
    have hu' : p.1 < 2 ^ j := Finset.mem_range.mp (hU_sub hu)
    have hb' := hB_sub p.2 hb
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum_eq : (U ×ˢ B).card =
      ∑ t ∈ T, ((U ×ˢ B).filter (fun p => p.2 - p.1 = t)).card := by
    simp only [Finset.card_eq_sum_ones]
    exact (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1)).symm
  have hfiber_le : ∀ t ∈ T,
      ((U ×ˢ B).filter (fun p => p.2 - p.1 = t)).card ≤
        (U.filter (fun u => u + t ∈ B)).card := by
    intro t ht
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpUB, hsub⟩
      rcases Finset.mem_product.mp hpUB with ⟨hu, hb⟩
      have hu' : p.1 < 2 ^ j := Finset.mem_range.mp (hU_sub hu)
      have hb' := hB_sub p.2 hb
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      have hadd : p.1 + t = p.2 := by omega
      rwa [hadd]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁UB, hsub₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂UB, hsub₂⟩
      rcases Finset.mem_product.mp hp₁UB with ⟨hu₁, hb₁⟩
      rcases Finset.mem_product.mp hp₂UB with ⟨hu₂, hb₂⟩
      have hu₁' : p₁.1 < 2 ^ j := Finset.mem_range.mp (hU_sub hu₁)
      have hu₂' : p₂.1 < 2 ^ j := Finset.mem_range.mp (hU_sub hu₂)
      have hb₁' := hB_sub p₁.2 hb₁
      have hb₂' := hB_sub p₂.2 hb₂
      ext
      · exact heq
      · omega
  have hsum_le : U.card * B.card ≤ ∑ t ∈ T, (U.filter (fun u => u + t ∈ B)).card := by
    calc U.card * B.card = (U ×ˢ B).card := (Finset.card_product U B).symm
      _ = ∑ t ∈ T, ((U ×ˢ B).filter (fun p => p.2 - p.1 = t)).card := hsum_eq
      _ ≤ ∑ t ∈ T, (U.filter (fun u => u + t ∈ B)).card := Finset.sum_le_sum hfiber_le
  -- Pick t in T maximizing (U.filter (fun u => u + t ∈ B)).card
  obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T (fun t => (U.filter (fun u => u + t ∈ B)).card) hT_ne
  have hcov : U.card * B.card ≤ 2 ^ (j + 1) * (U.filter (fun u => u + t ∈ B)).card := by
    have h1 : U.card * B.card ≤ T.card * (U.filter (fun u => u + t ∈ B)).card := by
      calc U.card * B.card ≤ ∑ s ∈ T, (U.filter (fun u => u + s ∈ B)).card := hsum_le
        _ ≤ ∑ _s ∈ T, (U.filter (fun u => u + t ∈ B)).card := Finset.sum_le_sum (fun s hs => htmax s hs)
        _ = T.card * (U.filter (fun u => u + t ∈ B)).card := by
            rw [Finset.sum_const, smul_eq_mul]
    exact h1.trans (Nat.mul_le_mul_right _ hT_card)
  have hsplit : (U.filter (fun u => u + t ∈ B)).card +
      (U.filter (fun u => u + t ∉ B)).card = U.card :=
    Finset.card_filter_add_card_filter_not (fun u => u + t ∈ B)
  have hB_le : B.card ≤ 2 ^ (j + 1) := by
    have hBI : B ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := fun x hx => Finset.mem_Ico.mpr (hB_sub x hx)
    exact (Finset.card_le_card hBI).trans (by rw [Nat.card_Ico]; omega)
  refine ⟨t, ?_⟩
  zify [hB_le] at hcov ⊢
  have hsplit_z : ((U.filter (fun u => u + t ∈ B)).card : ℤ) +
      ((U.filter (fun u => u + t ∉ B)).card : ℤ) = (U.card : ℤ) := by exact_mod_cast hsplit
  nlinarith

private lemma nat_pow_ge_two_mul {N s q : ℕ} (hs : s < N) (hq : N ≤ q * s) :
    2 * (N - s) ^ q ≤ N ^ q := by
  have hbin : ∀ (a b m : ℕ), a ^ m + m * a ^ (m - 1) * b ≤ (a + b) ^ m := by
    intro a b m
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        have h1 : a ^ (m + 1) + (m + 1) * a ^ m * b ≤ (a + b) ^ (m + 1) := ih
        calc a ^ (m + 2) + (m + 2) * a ^ (m + 1) * b
            ≤ a * (a ^ (m + 1) + (m + 1) * a ^ m * b) + b * a ^ (m + 1) := by
              ring_nf; nlinarith
          _ ≤ a * (a + b) ^ (m + 1) + b * (a + b) ^ (m + 1) := by
              gcongr
              exact Nat.le_add_right a b
          _ = (a + b) ^ (m + 2) := by ring
  have hN_eq : N - s + s = N := by omega
  have h1 := hbin (N - s) s q
  rw [hN_eq] at h1
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    simp at hq
    omega
  have ha : (N - s) ^ q ≤ q * (N - s) ^ (q - 1) * s := by
    calc (N - s) ^ q = (N - s) ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
      _ = (N - s) ^ (q - 1) * (N - s) := by rw [pow_succ]
      _ ≤ (N - s) ^ (q - 1) * (q * s) := Nat.mul_le_mul_left _ (by omega)
      _ = q * (N - s) ^ (q - 1) * s := by ring
  omega

private lemma greedy_cover {j : ℕ} {B U : Finset ℕ}
    (hB_sub : ∀ x ∈ B, 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))
    (hU_sub : U ⊆ Finset.range (2 ^ j))
    (hB_ne : B.Nonempty) (r : ℕ) :
    ∃ shifts : List ℕ, shifts.length = r ∧
      2 ^ ((j + 1) * r) *
        (U.filter (fun u => ∀ t ∈ shifts, u + t ∉ B)).card ≤
      (2 ^ (j + 1) - B.card) ^ r * U.card := by
  induction r generalizing U with
  | zero =>
    exact ⟨[], rfl, by simp⟩
  | succ r ih =>
    by_cases hU_ne : U.Nonempty
    · obtain ⟨t, ht⟩ := greedy_step hB_sub hU_sub hB_ne hU_ne
      let U' := U.filter (fun u => u + t ∉ B)
      have hU'_sub : U' ⊆ Finset.range (2 ^ j) := (Finset.filter_subset _ _).trans hU_sub
      obtain ⟨shifts, hlen, hrec⟩ := ih hU'_sub
      refine ⟨t :: shifts, by simp [hlen], ?_⟩
      have hfilt : U.filter (fun u => ∀ s ∈ t :: shifts, u + s ∉ B) =
          U'.filter (fun u => ∀ s ∈ shifts, u + s ∉ B) := by
        ext u
        simp only [Finset.mem_filter, U', List.mem_cons, forall_eq_or_imp, and_assoc]
      rw [hfilt]
      calc 2 ^ ((j + 1) * (r + 1)) * (U'.filter (fun u => ∀ s ∈ shifts, u + s ∉ B)).card
          = 2 ^ (j + 1) * (2 ^ ((j + 1) * r) *
              (U'.filter (fun u => ∀ s ∈ shifts, u + s ∉ B)).card) := by
            have hpow : 2 ^ ((j + 1) * (r + 1)) = 2 ^ (j + 1) * 2 ^ ((j + 1) * r) := by
              rw [mul_add, mul_one, pow_add, mul_comm]
            rw [hpow, mul_assoc]
        _ ≤ 2 ^ (j + 1) * ((2 ^ (j + 1) - B.card) ^ r * U'.card) :=
            Nat.mul_le_mul_left _ hrec
        _ = (2 ^ (j + 1) - B.card) ^ r * (2 ^ (j + 1) * U'.card) := by ring
        _ ≤ (2 ^ (j + 1) - B.card) ^ r * ((2 ^ (j + 1) - B.card) * U.card) :=
            Nat.mul_le_mul_left _ ht
        _ = (2 ^ (j + 1) - B.card) ^ (r + 1) * U.card := by
            rw [pow_succ]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hU_ne
      subst hU_ne
      refine ⟨List.replicate (r + 1) 0, by simp, by simp⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro k hk A hA j
  let B := A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))
  change ∃ (r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) ∧
      (r : ℝ) * (B.card : ℝ) ≤ 3 * (2 : ℝ) ^ j * ((j : ℝ) + 1)
  have hB_sub : ∀ x ∈ B, 2 ^ j ≤ x ∧ x < 2 ^ (j + 1) := fun x hx => (Finset.mem_filter.mp hx).2
  have hB_le_pow : B.card ≤ 2 ^ j := by
    have hBI : B ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := fun x hx => Finset.mem_Ico.mpr (hB_sub x hx)
    exact (Finset.card_le_card hBI).trans (by rw [Nat.card_Ico, pow_succ]; omega)
  by_cases hB_ne : B.Nonempty
  · have hs_pos : 0 < B.card := hB_ne.card_pos
    have hs_lt : B.card < 2 ^ (j + 1) := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      rw [pow_succ]; omega
    let q := 2 ^ (j + 1) / B.card + 1
    have hq_pos : 1 ≤ q := Nat.le_add_left 1 _
    have hqs_ge : 2 ^ (j + 1) ≤ q * B.card := by
      have := Nat.lt_div_mul_add hs_pos (a := 2 ^ (j + 1))
      dsimp [q]
      nlinarith
    have hqs_le : q * B.card ≤ 2 ^ (j + 1) + B.card := by
      dsimp [q]
      have hdiv : 2 ^ (j + 1) / B.card * B.card ≤ 2 ^ (j + 1) := Nat.div_mul_le_self _ _
      nlinarith
    have hhalf : 2 * (2 ^ (j + 1) - B.card) ^ q ≤ 2 ^ ((j + 1) * q) := by
      rw [pow_mul]
      exact nat_pow_ge_two_mul hs_lt hqs_ge
    let r := (j + 1) * q
    have hr_pos : 0 < r := by positivity
    obtain ⟨shifts, hlen, hcov⟩ := greedy_cover hB_sub (Finset.Subset.refl _) hB_ne r
    have hpow_le : 2 ^ (j + 1) * (2 ^ (j + 1) - B.card) ^ r ≤
        2 ^ ((j + 1) * r) := by
      have hr_eq : (2 ^ (j + 1) - B.card) ^ r = ((2 ^ (j + 1) - B.card) ^ q) ^ (j + 1) := by
        dsimp [r]; rw [mul_comm, pow_mul]
      have hpow2 : 2 ^ ((j + 1) * r) = (2 ^ ((j + 1) * q)) ^ (j + 1) := by
        dsimp [r]; rw [mul_comm (j + 1) ((j + 1) * q), pow_mul]
      rw [hr_eq, hpow2]
      calc 2 ^ (j + 1) * ((2 ^ (j + 1) - B.card) ^ q) ^ (j + 1)
          = (2 * (2 ^ (j + 1) - B.card) ^ q) ^ (j + 1) := by rw [mul_pow]
        _ ≤ (2 ^ ((j + 1) * q)) ^ (j + 1) := Nat.pow_le_pow_left hhalf (j + 1)
    let R := (Finset.range (2 ^ j)).filter (fun u => ∀ t ∈ shifts, u + t ∉ B)
    have hR_zero : 2 ^ (j + 1) * R.card ≤ 2 ^ j := by
      have h1 : 2 ^ (j + 1) * (2 ^ ((j + 1) * r) * R.card) ≤
          2 ^ (j + 1) * ((2 ^ (j + 1) - B.card) ^ r * (Finset.range (2 ^ j)).card) :=
        Nat.mul_le_mul_left _ hcov
      rw [Finset.card_range] at h1
      have h2 : 2 ^ ((j + 1) * r) * (2 ^ (j + 1) * R.card) ≤ 2 ^ ((j + 1) * r) * 2 ^ j := by
        calc 2 ^ ((j + 1) * r) * (2 ^ (j + 1) * R.card)
            = 2 ^ (j + 1) * (2 ^ ((j + 1) * r) * R.card) := by ring
          _ ≤ 2 ^ (j + 1) * ((2 ^ (j + 1) - B.card) ^ r * 2 ^ j) := h1
          _ = (2 ^ (j + 1) * (2 ^ (j + 1) - B.card) ^ r) * 2 ^ j := by ring
          _ ≤ 2 ^ ((j + 1) * r) * 2 ^ j := Nat.mul_le_mul_right _ hpow_le
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)
    have hR_card_zero : R.card = 0 := by
      have hlt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
      by_contra hne
      have : 1 ≤ R.card := Nat.pos_of_ne_zero hne
      have : 2 ^ (j + 1) ≤ 2 ^ (j + 1) * R.card := Nat.le_mul_of_pos_right _ this
      omega
    have hR_empty : R = ∅ := Finset.card_eq_zero.mp hR_card_zero
    have hcover_all : ∀ n : ℕ, n < 2 ^ j → ∃ i : Fin r, n + shifts[i.1] ∈ B := by
      intro n hn
      have hn_not : n ∉ R := by rw [hR_empty]; simp
      have hn_mem : n ∈ Finset.range (2 ^ j) := Finset.mem_range.mpr hn
      simp only [R, Finset.mem_filter, hn_mem, true_and, not_forall, not_not] at hn_not
      obtain ⟨t, ht_mem, ht_in⟩ := hn_not
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ht_mem
      refine ⟨⟨idx, by omega⟩, ?_⟩
      simpa [hidx_eq] using ht_in
    let f : ℕ → Fin r := fun n =>
      if hn : n < 2 ^ j then Classical.choose (hcover_all n hn) else ⟨0, hr_pos⟩
    refine ⟨r, f, ?_, ?_⟩
    · intro i
      have hsub : {n : ℕ | n < 2 ^ j ∧ f n = i} ⊆ {n : ℕ | n + shifts[i.1] ∈ (B : Set ℕ)} := by
        intro n hn
        rcases hn with ⟨hn_lt, hn_eq⟩
        have hspec := Classical.choose_spec (hcover_all n hn_lt)
        have hf_eq : f n = Classical.choose (hcover_all n hn_lt) := dif_pos hn_lt
        rw [← hf_eq, hn_eq] at hspec
        exact hspec
      have hfree_shift : ({n : ℕ | n + shifts[i.1] ∈ (B : Set ℕ)} : Set ℕ).IsAPOfLengthFree k :=
        isAPOfLengthFree_shift (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1) hA (shifts[i.1])
      intro u hu hap
      exact hfree_shift u (hu.trans hsub) hap
    · have hrs_nat : r * B.card ≤ 3 * 2 ^ j * (j + 1) := by
        calc r * B.card = (j + 1) * (q * B.card) := by dsimp [r]; ring
          _ ≤ (j + 1) * (2 ^ (j + 1) + B.card) := Nat.mul_le_mul_left _ hqs_le
          _ ≤ (j + 1) * (2 * 2 ^ j + 2 ^ j) := by
              apply Nat.mul_le_mul_left
              rw [pow_succ]; omega
          _ = 3 * 2 ^ j * (j + 1) := by ring
      exact_mod_cast hrs_nat
  · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
    have hr_pos : 0 < 2 ^ j := by positivity
    let f : ℕ → Fin (2 ^ j) := fun n => ⟨n % 2 ^ j, Nat.mod_lt n hr_pos⟩
    refine ⟨2 ^ j, f, ?_, ?_⟩
    · intro i
      have hsub : {n : ℕ | n < 2 ^ j ∧ f n = i}.Subsingleton := by
        intro x hx y hy
        have hx' : x % 2 ^ j = i.1 := congrArg Fin.val hx.2
        have hy' : y % 2 ^ j = i.1 := congrArg Fin.val hy.2
        rw [Nat.mod_eq_of_lt hx.1] at hx'
        rw [Nat.mod_eq_of_lt hy.1] at hy'
        exact hx'.trans hy'.symm
      exact isAPOfLengthFree_subsingleton hk hsub
    · simp [hB_ne]
      positivity
