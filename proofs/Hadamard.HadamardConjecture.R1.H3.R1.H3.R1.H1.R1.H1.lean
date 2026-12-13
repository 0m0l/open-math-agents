import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1.R1.H1`

Proves Đoković's 2016 generalization of Scarpis's 1898 theorem (arXiv:1601.00635): for every prime
power `q` and Hadamard matrix `A` of order `q + 1`, there exists a Hadamard matrix `M` of order
`q * (q + 1)`.

Given a finite field `F` of cardinality `q` (realized via `GaloisField p k`), we normalize `Aᵀ`
indexed by `Option F` so row `none` and column `none` are all `+1`, extract its `F × F` core `C`,
and form the `(Option F × F)`-indexed block matrix `B` with:
- `B (none, k) (none, j) = 1`, `B (none, k) (some x, j) = C k x`,
- `B (some a, k) (none, j) = C a j`, `B (some a, k) (some x, j) = C (x * a + k) j`.
Field invertibility of `a - b` for `a ≠ b` ensures every distinct pair of rows of `B` is
orthogonal; transposing and reindexing onto `Fin (q * (q + 1))` yields `Mᵀ * M = q * (q + 1)`.
-/

private lemma pm_one_sq {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) : x * x = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num

private lemma pm_one_mul {x y : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ))
    (hy : y ∈ ({1, -1} : Finset ℝ)) : x * y ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma scarpis_of_field (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (hcard : Fintype.card F = q)
    (hA : ∃ A, Hadamard.IsHadamard' (n := q + 1) A) :
    ∃ M, Hadamard.IsHadamard' (n := q * (q + 1)) M := by
  obtain ⟨A, hA_ent, hA_orth⟩ := hA
  let e : Option F ≃ Fin (q + 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_option, hcard])
  let A₀ : Option F → Option F → ℝ := fun u v => A (e v) (e u)
  have hA₀_ent : ∀ u v, A₀ u v ∈ ({1, -1} : Finset ℝ) := fun u v => hA_ent (e v) (e u)
  have hA₀_sq : ∀ u v, A₀ u v * A₀ u v = 1 := fun u v => pm_one_sq (hA₀_ent u v)
  have hA₀_row : ∀ u₁ u₂ : Option F,
      ∑ v : Option F, A₀ u₁ v * A₀ u₂ v = if u₁ = u₂ then (q : ℝ) + 1 else 0 := by
    intro u₁ u₂
    have h := congr_fun (congr_fun hA_orth (e u₁)) (e u₂)
    rw [Matrix.mul_apply, Matrix.natCast_apply] at h
    simp only [Matrix.transpose_apply] at h
    have hsum : ∑ v : Option F, A₀ u₁ v * A₀ u₂ v =
        ∑ k : Fin (q + 1), A k (e u₁) * A k (e u₂) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum, h]
    simp only [e.injective.eq_iff]
    split_ifs <;> simp
  let H : Option F → Option F → ℝ :=
    fun u v => A₀ none none * A₀ u none * A₀ none v * A₀ u v
  have hH_ent : ∀ u v, H u v ∈ ({1, -1} : Finset ℝ) := fun u v =>
    pm_one_mul (pm_one_mul (pm_one_mul (hA₀_ent _ _) (hA₀_ent _ _)) (hA₀_ent _ _)) (hA₀_ent _ _)
  have hH_none_row : ∀ v : Option F, H none v = 1 := fun v => by
    dsimp [H]
    calc A₀ none none * A₀ none none * A₀ none v * A₀ none v
        = (A₀ none none * A₀ none none) * (A₀ none v * A₀ none v) := by ring
    _ = 1 * 1 := by rw [hA₀_sq, hA₀_sq]
    _ = 1 := one_mul 1
  have hH_none_col : ∀ u : Option F, H u none = 1 := fun u => by
    dsimp [H]
    calc A₀ none none * A₀ u none * A₀ none none * A₀ u none
        = (A₀ none none * A₀ none none) * (A₀ u none * A₀ u none) := by ring
    _ = 1 * 1 := by rw [hA₀_sq, hA₀_sq]
    _ = 1 := one_mul 1
  have hH_row : ∀ u₁ u₂ : Option F,
      ∑ v : Option F, H u₁ v * H u₂ v = if u₁ = u₂ then (q : ℝ) + 1 else 0 := by
    intro u₁ u₂
    have hterm : ∀ v : Option F,
        H u₁ v * H u₂ v = (A₀ u₁ none * A₀ u₂ none) * (A₀ u₁ v * A₀ u₂ v) := fun v => by
      dsimp [H]
      calc A₀ none none * A₀ u₁ none * A₀ none v * A₀ u₁ v *
             (A₀ none none * A₀ u₂ none * A₀ none v * A₀ u₂ v)
          = (A₀ none none * A₀ none none) * (A₀ none v * A₀ none v) *
              ((A₀ u₁ none * A₀ u₂ none) * (A₀ u₁ v * A₀ u₂ v)) := by ring
      _ = 1 * 1 * ((A₀ u₁ none * A₀ u₂ none) * (A₀ u₁ v * A₀ u₂ v)) := by
            rw [hA₀_sq, hA₀_sq]
      _ = (A₀ u₁ none * A₀ u₂ none) * (A₀ u₁ v * A₀ u₂ v) := by ring
    simp_rw [hterm, ← Finset.mul_sum, hA₀_row]
    split_ifs with hu
    · subst hu
      rw [hA₀_sq, one_mul]
    · ring
  let C : F → F → ℝ := fun x y => H (some x) (some y)
  have hC_ent : ∀ x y, C x y ∈ ({1, -1} : Finset ℝ) := fun x y => hH_ent (some x) (some y)
  have hC_row_sum : ∀ x : F, ∑ y : F, C x y = -1 := by
    intro x
    have h := hH_row (some x) none
    rw [Fintype.sum_option] at h
    simp only [hH_none_col, hH_none_row, mul_one, Option.some_ne_none, ↓reduceIte] at h
    change 1 + ∑ y : F, C x y = 0 at h
    linarith
  have hC_row_ip : ∀ x₁ x₂ : F,
      ∑ y : F, C x₁ y * C x₂ y = if x₁ = x₂ then (q : ℝ) else -1 := by
    intro x₁ x₂
    have h := hH_row (some x₁) (some x₂)
    rw [Fintype.sum_option] at h
    simp only [hH_none_col, mul_one, Option.some.injEq] at h
    change 1 + ∑ y : F, C x₁ y * C x₂ y = if x₁ = x₂ then (q : ℝ) + 1 else 0 at h
    split_ifs at h ⊢ <;> linarith
  have hsum_const_F : ∀ c : ℝ, ∑ _ : F, c = (q : ℝ) * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  let B : (Option F × F) → (Option F × F) → ℝ := fun p r =>
    match p.1, r.1 with
    | none, none => 1
    | none, some x => C p.2 x
    | some a, none => C a r.2
    | some a, some x => C (x * a + p.2) r.2
  have hB_ent : ∀ p r, B p r ∈ ({1, -1} : Finset ℝ) := by
    rintro ⟨r₁, k₁⟩ ⟨i, j⟩
    cases r₁ <;> cases i <;> simp [B, hC_ent]
  have hB_row : ∀ u₁ u₂ : Option F × F,
      ∑ w : Option F × F, B u₁ w * B u₂ w =
        if u₁ = u₂ then (q : ℝ) * ((q : ℝ) + 1) else 0 := by
    rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    cases r₁ with
    | none =>
      cases r₂ with
      | none =>
        have h1 : ∑ j : F, B (none, k₁) (none, j) * B (none, k₂) (none, j) = (q : ℝ) := by
          simp only [B, mul_one, hsum_const_F]
        have h2 : ∑ x : F, ∑ j : F,
            B (none, k₁) (some x, j) * B (none, k₂) (some x, j) =
            (q : ℝ) * (if k₁ = k₂ then (q : ℝ) else -1) := by
          simp only [B, hsum_const_F, ← Finset.mul_sum, hC_row_ip]
        rw [h1, h2]
        by_cases hk : k₁ = k₂
        · subst hk; simp; ring
        · simp [hk]
      | some a =>
        have h1 : ∑ j : F, B (none, k₁) (none, j) * B (some a, k₂) (none, j) = -1 := by
          simp only [B, one_mul, hC_row_sum]
        have h2 : ∑ x : F, ∑ j : F,
            B (none, k₁) (some x, j) * B (some a, k₂) (some x, j) = 1 := by
          simp only [B, ← Finset.mul_sum, hC_row_sum, mul_neg, mul_one, Finset.sum_neg_distrib,
            neg_neg]
        rw [h1, h2]
        simp
    | some a =>
      cases r₂ with
      | none =>
        have h1 : ∑ j : F, B (some a, k₁) (none, j) * B (none, k₂) (none, j) = -1 := by
          simp only [B, mul_one, hC_row_sum]
        have h2 : ∑ x : F, ∑ j : F,
            B (some a, k₁) (some x, j) * B (none, k₂) (some x, j) = 1 := by
          simp only [B, ← Finset.sum_mul, hC_row_sum, neg_mul, one_mul, Finset.sum_neg_distrib,
            neg_neg]
        rw [h1, h2]
        simp
      | some b =>
        have h1 : ∑ j : F, B (some a, k₁) (none, j) * B (some b, k₂) (none, j) =
            if a = b then (q : ℝ) else -1 := by
          simp only [B, hC_row_ip]
        have h2 : ∑ x : F, ∑ j : F,
            B (some a, k₁) (some x, j) * B (some b, k₂) (some x, j) =
            ∑ x : F, if x * a + k₁ = x * b + k₂ then (q : ℝ) else -1 := by
          simp only [B, hC_row_ip]
        rw [h1, h2]
        by_cases hab : a = b
        · subst hab
          have hsimp : ∀ x : F,
              (if x * a + k₁ = x * a + k₂ then (q : ℝ) else -1) =
                if k₁ = k₂ then (q : ℝ) else -1 := fun x => by
            simp only [add_right_inj]
          simp_rw [hsimp, hsum_const_F]
          by_cases hk : k₁ = k₂
          · subst hk; simp; ring
          · simp [hk]
        · let x₀ : F := (k₂ - k₁) * (a - b)⁻¹
          have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
          have heq : ∀ x : F, (x * a + k₁ = x * b + k₂) ↔ x = x₀ := fun x => by
            constructor
            · intro hx
              have hlin : x * (a - b) = k₂ - k₁ := by linear_combination hx
              calc x = x * (a - b) * (a - b)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hsub, mul_one]
              _ = x₀ := by rw [hlin]
            · rintro rfl
              have hx₀ : x₀ * (a - b) = k₂ - k₁ := by
                dsimp [x₀]
                rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
              calc x₀ * a + k₁ = x₀ * (a - b) + x₀ * b + k₁ := by ring
              _ = (k₂ - k₁) + x₀ * b + k₁ := by rw [hx₀]
              _ = x₀ * b + k₂ := by ring
          have hsum_eq : (∑ x : F, if x * a + k₁ = x * b + k₂ then (q : ℝ) else -1) = 1 := by
            have hrew : ∀ x : F,
                (if x * a + k₁ = x * b + k₂ then (q : ℝ) else -1) =
                  (if x = x₀ then (q : ℝ) + 1 else 0) - 1 := fun x => by
              by_cases hx : x = x₀
              · rw [if_pos ((heq x).mpr hx), if_pos hx]; ring
              · rw [if_neg (mt (heq x).mp hx), if_neg hx]; ring
            simp only [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hsum_const_F, mul_one]
            ring
          rw [hsum_eq, if_neg hab, neg_add_cancel]
          simp [hab]
  let eB : Option F × F ≃ Fin (q * (q + 1)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_option, hcard, mul_comm])
  let M : Matrix (Fin (q * (q + 1))) (Fin (q * (q + 1))) ℝ :=
    fun i j => B (eB.symm j) (eB.symm i)
  refine ⟨M, fun i j => hB_ent (eB.symm j) (eB.symm i), ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.natCast_apply]
  simp only [Matrix.transpose_apply]
  dsimp only [M]
  have hsum : ∑ k : Fin (q * (q + 1)), B (eB.symm i) (eB.symm k) * B (eB.symm j) (eB.symm k) =
      ∑ w : Option F × F, B (eB.symm i) w * B (eB.symm j) w :=
    Fintype.sum_equiv eB.symm _ _ (fun _ => rfl)
  rw [hsum, hB_row]
  simp only [eB.symm.injective.eq_iff]
  split_ifs <;> simp

theorem OMA.solution :
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1.H1 := by
  classical
  intro q hq hA
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  exact scarpis_of_field (GaloisField p k) hcard hA
