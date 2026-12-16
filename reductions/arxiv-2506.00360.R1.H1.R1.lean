import OMAReductions.R_arxiv_2506_00360_R1

-- Reduction arxiv-2506.00360.R1.H1.R1 of step arxiv-2506.00360.R1.H1.
-- Credit: @dynamicwebpaige
--
-- Using 1-point double counting on any tiling `(insert 1 (transpositions n), Y)` of `S_n`
-- (`n ≥ 5`), we prove `n * |{y ∈ Y | y i = j}| = |Y|` and hence
-- `(n * (n - 1) / 2 + 1) ∣ (n - 1)!`. This eliminates `n = 6` (`16 ∣ 6!` but `16 ∤ 5!`)
-- together with `n = 5, 7, 8, 9, 10` (where `n * (n - 1) / 2 + 1 ∤ n!`), leaving `n ≥ 11`.
-- We then bridge through 2-point equidistribution:
-- * `H1`: every tiling complement `Y` of `insert 1 (transpositions n)` for `n ≥ 5` is
--   2-point equidistributed: `(n * (n - 1) / 2 + 1) * |{y ∈ Y | y i₁ = j₁ ∧ y i₂ = j₂}| = (n - 2)!`.
-- * `H2`: no such 2-point equidistributed tiling exists for `n ≥ 11` with
--   `(n * (n - 1) / 2 + 1) ∣ (n - 2)!`.

namespace OMA.R_arxiv_2506_00360_R1_H1_R1

open OMA.S_arxiv_2506_00360

lemma one_not_mem_transpositions (n : ℕ) : (1 : SymmetricGroup n) ∉ transpositions n := by
  rintro ⟨i, j, hij, h⟩
  have h1 : (Equiv.swap i j) i = (1 : SymmetricGroup n) i := congrArg (fun p => p i) h
  simp at h1
  exact hij h1.symm

lemma swap_eq_swap_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b = Equiv.swap c d ↔ ({a, b} : Finset (Fin n)) = {c, d} := by
  constructor
  · intro h
    have ha : (Equiv.swap a b) a = (Equiv.swap c d) a := congrArg (fun p => p a) h
    have hb : (Equiv.swap a b) b = (Equiv.swap c d) b := congrArg (fun p => p b) h
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ha hb
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd; rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbd] at hb
        exact absurd hb hab
    · by_cases had : a = d
      · subst had
        rw [Equiv.swap_apply_right] at ha
        by_cases hbc : b = c
        · subst hbc; exact Finset.pair_comm _ _
        · rw [Equiv.swap_apply_of_ne_of_ne hbc hab.symm] at hb
          exact absurd hb hab
      · rw [Equiv.swap_apply_of_ne_of_ne hac had] at ha
        exact absurd ha.symm hab
  · intro h
    have ha : a ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
    have hb : b ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Equiv.swap_comm _ _
    · exact absurd rfl hab

open Classical in
lemma card_transpositions_fixing (n : ℕ) (A : Finset (Fin n)) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter
        (fun t => t ∈ transpositions n ∧ ∀ x ∈ A, t x = x)).card =
      (n - A.card) * (n - A.card - 1) / 2 := by
  have hbij : (((Finset.univ : Finset (Fin n)) \ A).powersetCard 2).card =
      ((Finset.univ : Finset (SymmetricGroup n)).filter
        (fun t => t ∈ transpositions n ∧ ∀ x ∈ A, t x = x)).card := by
    refine Finset.card_bij (fun s hs =>
        let x := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        Equiv.swap x.choose x.choose_spec.choose) ?_ ?_ ?_
    · intro s hs
      dsimp only
      have hsub := (Finset.mem_powersetCard.mp hs).1
      have spec := (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2).choose_spec.choose_spec
      rw [spec.2] at hsub
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, _, spec.1, rfl⟩, ?_⟩
      intro y hy
      have ha_mem : (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2).choose ∈
          (Finset.univ : Finset (Fin n)) \ A :=
        hsub (by simp)
      have hb_mem : (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2).choose_spec.choose ∈
          (Finset.univ : Finset (Fin n)) \ A :=
        hsub (by simp)
      have hya : y ≠ (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2).choose := by
        intro h; exact (Finset.mem_sdiff.mp ha_mem).2 (h ▸ hy)
      have hyb : y ≠ (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2).choose_spec.choose := by
        intro h; exact (Finset.mem_sdiff.mp hb_mem).2 (h ▸ hy)
      exact Equiv.swap_apply_of_ne_of_ne hya hyb
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have spec1 := (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs₁).2).choose_spec.choose_spec
      have spec2 := (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs₂).2).choose_spec.choose_spec
      rw [swap_eq_swap_iff spec1.1 spec2.1] at heq
      exact spec1.2.trans (heq.trans spec2.2.symm)
    · intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht.2.1 with ⟨i, j, hij, rfl⟩
      have hfix := ht.2.2
      have hiA : i ∉ A := by
        intro hi
        have := hfix i hi
        rw [Equiv.swap_apply_left] at this
        exact hij this.symm
      have hjA : j ∉ A := by
        intro hj
        have := hfix j hj
        rw [Equiv.swap_apply_right] at this
        exact hij this
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ \ A := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjA⟩
      refine ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hij⟩, ?_⟩
      dsimp only
      have spec := (Finset.card_eq_two.mp (Finset.card_pair hij)).choose_spec.choose_spec
      rw [swap_eq_swap_iff spec.1 hij]
      exact spec.2.symm
  rw [← hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

open Classical in
lemma card_insert_one_transpositions_fixing (n : ℕ) (A : Finset (Fin n)) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter
        (fun t => t ∈ insert (1 : SymmetricGroup n) (transpositions n) ∧ ∀ x ∈ A, t x = x)).card =
      (n - A.card) * (n - A.card - 1) / 2 + 1 := by
  have heq : (Finset.univ : Finset (SymmetricGroup n)).filter
      (fun t => t ∈ insert (1 : SymmetricGroup n) (transpositions n) ∧ ∀ x ∈ A, t x = x) =
      insert (1 : SymmetricGroup n) ((Finset.univ : Finset (SymmetricGroup n)).filter
        (fun t => t ∈ transpositions n ∧ ∀ x ∈ A, t x = x)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ht, hfix⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨ht, hfix⟩
    · rintro (rfl | ⟨ht, hfix⟩)
      · exact ⟨Or.inl rfl, fun x _ => rfl⟩
      · exact ⟨Or.inr ht, hfix⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [one_not_mem_transpositions]),
    card_transpositions_fixing]

open Classical in
lemma filter_insert_one_transpositions_apply_eq_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ : Finset (SymmetricGroup n)).filter
        (fun t => t ∈ insert (1 : SymmetricGroup n) (transpositions n) ∧ t a = b) =
      {Equiv.swap a b} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨i, j, hij, rfl⟩, hta⟩
    · exact absurd hta hab
    · by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left] at hta
        subst hta
        rfl
      · by_cases haj : a = j
        · subst haj
          rw [Equiv.swap_apply_right] at hta
          subst hta
          exact Equiv.swap_comm _ _
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj] at hta
          exact absurd hta hab
  · rintro rfl
    exact ⟨Or.inr ⟨a, b, hab, rfl⟩, Equiv.swap_apply_left a b⟩

open Classical in
lemma card_perm_apply_eq {n : ℕ} (i j : Fin n) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter (fun σ => σ i = j)).card =
      Nat.factorial (n - 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hconst : ∀ j' : Fin (m + 1),
        ((Finset.univ : Finset (SymmetricGroup (m + 1))).filter (fun σ => σ i = j')).card =
        ((Finset.univ : Finset (SymmetricGroup (m + 1))).filter (fun σ => σ i = j)).card := by
      intro j'
      refine Finset.card_bij (fun σ _ => Equiv.swap j' j * σ) ?_ ?_ ?_
      · intro σ hσ
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_left]
      · intro a _ b _ hab
        exact mul_left_cancel hab
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        refine ⟨Equiv.swap j' j * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.Perm.mul_apply, hτ.2, Equiv.swap_apply_right]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : SymmetricGroup (m + 1) => σ i)
      (s := (Finset.univ : Finset (SymmetricGroup (m + 1))))
      (t := (Finset.univ : Finset (Fin (m + 1))))
      (fun _ _ => Finset.mem_univ _)
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_perm, smul_eq_mul, Nat.factorial_succ] at hfib
    exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hfib).symm

open Classical in
lemma card_tiles_mul_eq_factorial {n : ℕ} {T Y : Set (SymmetricGroup n)}
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ T ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ T)).card *
      ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)).card = Nat.factorial n := by
  rw [← Finset.card_product]
  have hbij : (((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ T)) ×ˢ
      ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y))).card =
      (Finset.univ : Finset (SymmetricGroup n)).card := by
    refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at ha hb
      rcases huniq (a.1 * a.2) with ⟨_, _, huniq'⟩
      exact (huniq' a ⟨ha.1.2, ha.2.2, rfl⟩).trans (huniq' b ⟨hb.1.2, hb.2.2, hab.symm⟩).symm
    · intro g _
      rcases huniq g with ⟨ty, hty, _⟩
      exact ⟨ty, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.2.1⟩⟩, hty.2.2⟩
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

open Classical in
lemma card_T1_mul_Y_eq_factorial {n : ℕ} {Y : Set (SymmetricGroup n)}
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) :
    (n * (n - 1) / 2 + 1) * ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)).card =
      Nat.factorial n := by
  have hprod := card_tiles_mul_eq_factorial huniq
  have hT : ((Finset.univ : Finset (SymmetricGroup n)).filter
      (· ∈ insert (1 : SymmetricGroup n) (transpositions n))).card = n * (n - 1) / 2 + 1 := by
    have h0 := card_insert_one_transpositions_fixing n ∅
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.card_empty, Nat.sub_zero] at h0
    exact h0
  calc (n * (n - 1) / 2 + 1) * ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)).card
      = ((Finset.univ : Finset (SymmetricGroup n)).filter
          (· ∈ insert (1 : SymmetricGroup n) (transpositions n))).card *
          ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)).card := by rw [hT]
    _ = Nat.factorial n := by convert hprod

open Classical in
lemma card_filter_apply_eq_of_tiles_insert_one {n : ℕ} (hn : 5 ≤ n)
    {Y : Set (SymmetricGroup n)}
    (huniq : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g)
    (i j : Fin n) :
    n * ((Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i = j)).card =
      ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)).card := by
  let T1f := (Finset.univ : Finset (SymmetricGroup n)).filter
    (· ∈ insert (1 : SymmetricGroup n) (transpositions n))
  let Yf := (Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)
  let S := (T1f ×ˢ Yf).filter (fun ty => (ty.1 * ty.2) i = j)
  have hS_lhs : S.card = Nat.factorial (n - 1) := by
    rw [← card_perm_apply_eq i j]
    refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
    · intro ty hty
      rw [Finset.mem_filter] at hty ⊢
      exact ⟨Finset.mem_univ _, hty.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at ha hb
      rcases huniq (a.1 * a.2) with ⟨_, _, huniq'⟩
      exact (huniq' a ⟨ha.1.1.2, ha.1.2.2, rfl⟩).trans
        (huniq' b ⟨hb.1.1.2, hb.1.2.2, hab.symm⟩).symm
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      rcases huniq σ with ⟨ty, hty, _⟩
      refine ⟨ty, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.2.1⟩⟩, ?_⟩, hty.2.2⟩
      rw [hty.2.2, hσ.2]
  have hS_rhs : S.card = ∑ y ∈ Yf, (T1f.filter (fun t => t (y i) = j)).card := by
    dsimp only [S]
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun t _ => if_congr (by simp only [Equiv.Perm.mul_apply]) rfl rfl
  have hfib_eq : ∀ y ∈ Yf, y i = j →
      (T1f.filter (fun t => t (y i) = j)).card = (n - 1) * (n - 2) / 2 + 1 := by
    intro y _ hy
    rw [hy]
    have hfilt : T1f.filter (fun t => t j = j) =
        (Finset.univ : Finset (SymmetricGroup n)).filter
          (fun t => t ∈ insert (1 : SymmetricGroup n) (transpositions n) ∧
            ∀ x ∈ ({j} : Finset (Fin n)), t x = x) := by
      ext t; simp [T1f]
    rw [hfilt, card_insert_one_transpositions_fixing n {j}, Finset.card_singleton]
    rfl
  have hfib_ne : ∀ y ∈ Yf, y i ≠ j →
      (T1f.filter (fun t => t (y i) = j)).card = 1 := by
    intro y _ hy
    have hfilt : T1f.filter (fun t => t (y i) = j) =
        (Finset.univ : Finset (SymmetricGroup n)).filter
          (fun t => t ∈ insert (1 : SymmetricGroup n) (transpositions n) ∧ t (y i) = j) := by
      ext t; simp [T1f]
    rw [hfilt, filter_insert_one_transpositions_apply_eq_of_ne hy, Finset.card_singleton]
  have hsplit : ∑ y ∈ Yf, (T1f.filter (fun t => t (y i) = j)).card =
      (Yf.filter (fun y => y i = j)).card * ((n - 1) * (n - 2) / 2 + 1) +
      (Yf.filter (fun y => ¬ y i = j)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Yf (fun y => y i = j)]
    congr 1
    · rw [Finset.sum_congr rfl (fun y hy => hfib_eq y (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hy).2)]
      simp
    · rw [Finset.sum_congr rfl (fun y hy => hfib_ne y (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hy).2)]
      simp
  let N := (Yf.filter (fun y => y i = j)).card
  let M := (Yf.filter (fun y => ¬ y i = j)).card
  have hNM : N + M = Yf.card := Finset.card_filter_add_card_filter_not _
  have hcount : Nat.factorial (n - 1) = N * ((n - 1) * (n - 2) / 2 + 1) + M := by
    rw [← hS_lhs, hS_rhs, hsplit]
  have h2even1 : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := by
    have h := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (n - 1))
    simpa [Nat.sub_sub] using h
  have h2even0 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have hcount2 : 2 * Nat.factorial (n - 1) = N * ((n - 1) * (n - 2)) + 2 * Yf.card := by
    calc 2 * Nat.factorial (n - 1)
        = 2 * (N * ((n - 1) * (n - 2) / 2 + 1) + M) := by rw [hcount]
      _ = N * (2 * ((n - 1) * (n - 2) / 2)) + 2 * (N + M) := by ring
      _ = N * ((n - 1) * (n - 2)) + 2 * Yf.card := by rw [h2even1, hNM]
  have hfac : Nat.factorial n = n * Nat.factorial (n - 1) :=
    (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
  have hprod2 : (n * (n - 1) + 2) * Yf.card = 2 * n * Nat.factorial (n - 1) := by
    have hprod := card_T1_mul_Y_eq_factorial huniq
    calc (n * (n - 1) + 2) * Yf.card
        = (2 * (n * (n - 1) / 2) + 2) * Yf.card := by rw [h2even0]
      _ = 2 * ((n * (n - 1) / 2 + 1) * Yf.card) := by ring
      _ = 2 * Nat.factorial n := by rw [hprod]
      _ = 2 * n * Nat.factorial (n - 1) := by rw [hfac]; ring
  have hcount2_z : (2 : ℤ) * (Nat.factorial (n - 1) : ℤ) =
      (N : ℤ) * (((n : ℤ) - 1) * ((n : ℤ) - 2)) + 2 * (Yf.card : ℤ) := by
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have h := congrArg (fun k : ℕ => (k : ℤ)) hcount2
    push_cast at h
    rw [hn1, hn2] at h
    exact h
  have hprod2_z : ((n : ℤ) * ((n : ℤ) - 1) + 2) * (Yf.card : ℤ) =
      2 * (n : ℤ) * (Nat.factorial (n - 1) : ℤ) := by
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h := congrArg (fun k : ℕ => (k : ℤ)) hprod2
    push_cast at h
    rw [hn1] at h
    exact h
  have hcancel_z : (((n : ℤ) - 1) * ((n : ℤ) - 2)) * ((n : ℤ) * (N : ℤ) - (Yf.card : ℤ)) = 0 := by
    have hmul := congrArg (fun x : ℤ => (n : ℤ) * x) hcount2_z
    have hrew : (((n : ℤ) - 1) * ((n : ℤ) - 2)) * ((n : ℤ) * (N : ℤ) - (Yf.card : ℤ)) =
        ((n : ℤ) * ((N : ℤ) * (((n : ℤ) - 1) * ((n : ℤ) - 2)) + 2 * (Yf.card : ℤ))) -
        (((n : ℤ) * ((n : ℤ) - 1) + 2) * (Yf.card : ℤ)) := by ring
    linarith [hmul, hprod2_z, hrew]
  have hne1 : (n : ℤ) - 1 ≠ 0 := by omega
  have hne2 : (n : ℤ) - 2 ≠ 0 := by omega
  have hN_z : (n : ℤ) * (N : ℤ) = (Yf.card : ℤ) := by
    have h0 := (mul_eq_zero.mp hcancel_z).resolve_left (mul_ne_zero hne1 hne2)
    linarith
  have hN : n * N = Yf.card := by exact_mod_cast hN_z
  have hfiltN : Yf.filter (fun y => y i = j) =
      (Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i = j) := by
    ext y; simp [Yf]
  simpa only [N, hfiltN] using hN

open Classical in
private lemma dvd_factorial_pred_of_tiles_insert_one {n : ℕ} (hn : 5 ≤ n)
    (hT : Tiles (insert 1 (transpositions n))) :
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 1) := by
  rcases hT with ⟨_, Y, _, huniq⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have h1 := card_filter_apply_eq_of_tiles_insert_one hn huniq i0 i0
  have hprod := card_T1_mul_Y_eq_factorial huniq
  have hfac : Nat.factorial n = n * Nat.factorial (n - 1) :=
    (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
  have hmul : n * ((n * (n - 1) / 2 + 1) *
      ((Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i0 = i0)).card) =
      n * Nat.factorial (n - 1) := by
    calc n * ((n * (n - 1) / 2 + 1) *
          ((Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i0 = i0)).card)
        = (n * (n - 1) / 2 + 1) * (n *
          ((Finset.univ : Finset (SymmetricGroup n)).filter (fun y => y ∈ Y ∧ y i0 = i0)).card) := by ring
      _ = (n * (n - 1) / 2 + 1) *
          ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)).card := by rw [h1]
      _ = Nat.factorial n := hprod
      _ = n * Nat.factorial (n - 1) := hfac
  exact ⟨_, (Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) hmul).symm⟩

/-- 2-point equidistribution: every tiling complement `Y` of `{1} ∪ transpositions n` in `S_n`
(`n ≥ 5`) satisfies `(n * (n - 1) / 2 + 1) * |{y ∈ Y | y i₁ = j₁ ∧ y i₂ = j₂}| = (n - 2)!`
for all distinct `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ Y : Set (SymmetricGroup n),
    (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) →
    ∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
      (n * (n - 1) / 2 + 1) *
        {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
          Nat.factorial (n - 2)

/-- No 2-point equidistributed tiling of `S_n` by `{1} ∪ transpositions n` exists for `n ≥ 11`
with `(n * (n - 1) / 2 + 1) ∣ (n - 2)!`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1.H1 := by
  intro h1 h2 n hn hdvd hT
  have hdvd1 := dvd_factorial_pred_of_tiles_insert_one hn hT
  by_cases hn11 : 11 ≤ n
  · rcases hT with ⟨_, Y, _, huniq⟩
    have heq2 := h1 n hn Y huniq
    let i₁ : Fin n := ⟨0, by omega⟩
    let i₂ : Fin n := ⟨1, by omega⟩
    have hi : i₁ ≠ i₂ := by simp [i₁, i₂]
    have hdvd2 : (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) :=
      ⟨_, (heq2 i₁ i₂ i₁ i₂ hi hi).symm⟩
    exact h2 n hn11 hdvd2 ⟨Y, huniq, heq2⟩
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.factorial] at hdvd
    · norm_num [Nat.factorial] at hdvd1
    · norm_num [Nat.factorial] at hdvd
    · norm_num [Nat.factorial] at hdvd
    · norm_num [Nat.factorial] at hdvd
    · norm_num [Nat.factorial] at hdvd

end OMA.R_arxiv_2506_00360_R1_H1_R1
