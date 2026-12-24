import OMAStatements.S_arxiv_2008_02299
import Mathlib

open OMA.S_arxiv_2008_02299

private lemma hodge_index (ρ : ℕ) (a b : ℝ × (Fin ρ → ℝ))
    (ha : 0 < minkowski a a) (hab : minkowski a b = 0) :
    minkowski b b ≤ 0 ∧ (minkowski b b = 0 → b = 0) := by
  unfold minkowski at ha hab ⊢
  have hcs : (∑ i : Fin ρ, a.2 i * b.2 i) ^ 2 ≤
      (∑ i : Fin ρ, a.2 i ^ 2) * (∑ i : Fin ρ, b.2 i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a.2 b.2
  have ha_sq : (∑ i : Fin ρ, a.2 i ^ 2) < a.1 ^ 2 := by
    have : ∑ i : Fin ρ, a.2 i * a.2 i = ∑ i : Fin ρ, a.2 i ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    linarith
  have hb_eq : ∑ i : Fin ρ, b.2 i * b.2 i = ∑ i : Fin ρ, b.2 i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have hprod : a.1 * b.1 = ∑ i : Fin ρ, a.2 i * b.2 i := by linarith
  have hcs' : a.1 ^ 2 * b.1 ^ 2 ≤ (∑ i : Fin ρ, a.2 i ^ 2) * (∑ i : Fin ρ, b.2 i ^ 2) := by
    rw [show a.1 ^ 2 * b.1 ^ 2 = (a.1 * b.1) ^ 2 by ring, hprod]
    exact hcs
  have hnonneg_b : 0 ≤ ∑ i : Fin ρ, b.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : b.1 ^ 2 ≤ ∑ i : Fin ρ, b.2 i ^ 2 := by
    by_cases hb0 : ∑ i : Fin ρ, b.2 i ^ 2 = 0
    · rw [hb0] at hcs' ⊢
      have ha1_pos : 0 < a.1 ^ 2 := by
        have : 0 ≤ ∑ i : Fin ρ, a.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      nlinarith
    · have hb_pos : 0 < ∑ i : Fin ρ, b.2 i ^ 2 := lt_of_le_of_ne hnonneg_b (Ne.symm hb0)
      nlinarith
  refine ⟨by linarith, fun hzero => ?_⟩
  have hbeq : b.1 ^ 2 = ∑ i : Fin ρ, b.2 i ^ 2 := by linarith
  have hsum0 : ∑ i : Fin ρ, b.2 i ^ 2 = 0 := by
    by_contra hne
    have hb_pos : 0 < ∑ i : Fin ρ, b.2 i ^ 2 := lt_of_le_of_ne hnonneg_b (Ne.symm hne)
    nlinarith
  have hb1 : b.1 = 0 := by
    have : b.1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp this
  have hb2 : b.2 = 0 := by
    funext i
    have hall : ∀ j ∈ Finset.univ, b.2 j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (b.2 j)).mp hsum0
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  exact Prod.ext hb1 hb2

private lemma pairVec_single_sum {n : ℕ} (x y : Fin n → ℤ) :
    pairVec x y = ∑ i : Fin n, ∑ j : Fin n, x i * y j * cyclePair n i j := rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02299.main := by
  refine ⟨hodge_index, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    let e : Fin n → Fin n → ℤ := fun k i => if i = k then 1 else 0
    have hbasis : ∀ k l : Fin n,
        pairVec (fun i => if i = k then 1 else 0) (fun i => if i = l then 1 else 0) =
          cyclePair n k l := by
      intro k l
      unfold pairVec
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hjl; simp [hjl]
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro i _ hik
        refine Finset.sum_eq_zero fun j _ => by simp [hik]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hadd_l : ∀ x₁ x₂ y : Fin n → ℤ,
        pairVec (fun i => x₁ i + x₂ i) y = pairVec x₁ y + pairVec x₂ y := by
      intro x₁ x₂ y
      unfold pairVec
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hadd_r : ∀ x y₁ y₂ : Fin n → ℤ,
        pairVec x (fun i => y₁ i + y₂ i) = pairVec x y₁ + pairVec x y₂ := by
      intro x y₁ y₂
      unfold pairVec
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcyc : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
        (i = j → cyclePair n ⟨i, hi⟩ ⟨j, hj⟩ = -1) ∧
        (i ≠ j → (i + 1 = j ∨ j + 1 = i) → cyclePair n ⟨i, hi⟩ ⟨j, hj⟩ = 1) ∧
        (i ≠ j → i + 1 ≠ j → j + 1 ≠ i → i + 1 ≠ n ∨ j ≠ 0 → j + 1 ≠ n ∨ i ≠ 0 →
          cyclePair n ⟨i, hi⟩ ⟨j, hj⟩ = 0) := by
      intro i j hi hj
      unfold cyclePair
      have hmi : (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmj : (j + 1) % n = if j + 1 = n then 0 else j + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun hij => by subst hij; simp, ?_, ?_⟩
      · intro hne hadj
        have h1 : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
        rw [if_neg h1, if_pos]
        rw [hmi, hmj]
        rcases hadj with h | h
        · left; split_ifs <;> omega
        · right; split_ifs <;> omega
      · intro hne h1 h2 h3 h4
        have hfne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
        rw [if_neg hfne, if_neg]
        rw [hmi, hmj]
        rintro (h | h) <;> (dsimp only at h; split_ifs at h <;> omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [hadd_l, hadd_r, hbasis]
      rw [(hcyc 0 0 (by omega) (by omega)).1 rfl,
          (hcyc 0 1 (by omega) (by omega)).2.1 (by omega) (by omega),
          (hcyc 0 2 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 1 0 (by omega) (by omega)).2.1 (by omega) (by omega),
          (hcyc 1 1 (by omega) (by omega)).1 rfl,
          (hcyc 1 2 (by omega) (by omega)).2.1 (by omega) (by omega),
          (hcyc 2 0 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 2 1 (by omega) (by omega)).2.1 (by omega) (by omega),
          (hcyc 2 2 (by omega) (by omega)).1 rfl]
      norm_num
    · simp only [hadd_l, hadd_r, hbasis]
      rw [(hcyc 4 4 (by omega) (by omega)).1 rfl,
          (hcyc 4 5 (by omega) (by omega)).2.1 (by omega) (by omega),
          (hcyc 5 4 (by omega) (by omega)).2.1 (by omega) (by omega),
          (hcyc 5 5 (by omega) (by omega)).1 rfl]
      norm_num
    · simp only [hadd_l, hadd_r, hbasis]
      rw [(hcyc 0 4 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 0 5 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 1 4 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 1 5 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 2 4 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega),
          (hcyc 2 5 (by omega) (by omega)).2.2 (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
  · dsimp only
    decide
  · intro A' _ A x y hsum hmul
    have hmonic : ∀ (s p : A),
        (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).Monic := by
      intro s p
      rw [show Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p =
        Polynomial.X ^ 2 + (-(Polynomial.C s * Polynomial.X) + Polynomial.C p) by ring]
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Polynomial.degree_neg]
        exact (Polynomial.degree_C_mul_X_le s).trans_lt (by norm_num)
      · exact Polynomial.degree_C_le.trans_lt (by norm_num)
    have hx : IsIntegral A x := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨x + y, hsum⟩ * Polynomial.X +
        Polynomial.C ⟨x * y, hmul⟩, hmonic _ _, ?_⟩
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change x ^ 2 - (x + y) * x + x * y = 0
      ring
    have hy : IsIntegral A y := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨x + y, hsum⟩ * Polynomial.X +
        Polynomial.C ⟨x * y, hmul⟩, hmonic _ _, ?_⟩
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change y ^ 2 - (x + y) * y + x * y = 0
      ring
    exact ⟨hx, hy⟩
  · intro R _ Γ δ mul hmul I
    have hsingle_l : ∀ P Q, (0 < δ P) → ∀ r, mul (Finsupp.single P 1) (Finsupp.single Q 1) r ≠ 0 →
        0 < δ r := fun P Q hP r hr => (hmul P Q r hr).1 hP
    have hsingle_r : ∀ P Q, (0 < δ Q) → ∀ r, mul (Finsupp.single P 1) (Finsupp.single Q 1) r ≠ 0 →
        0 < δ r := fun P Q hQ r hr => (hmul P Q r hr).2 hQ
    have hdecomp : ∀ f : Γ →₀ R, f = f.sum fun P c => c • Finsupp.single P 1 := by
      intro f
      ext r
      rw [Finsupp.sum_apply, Finsupp.sum]
      rw [Finset.sum_eq_single r]
      · simp [Finsupp.single_eq_same]
      · intro P _ hPr
        simp [Finsupp.single_eq_of_ne (Ne.symm hPr)]
      · intro h
        have hr0 : f r = 0 := Finsupp.notMem_support_iff.mp h
        simp [hr0]
    have hleft_basis : ∀ (f : Γ →₀ R), f ∈ I → ∀ Q : Γ, mul f (Finsupp.single Q 1) ∈ I := by
      intro f hf Q
      rw [hdecomp f]
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      refine Submodule.sum_mem I fun P hP => ?_
      refine Submodule.smul_mem I _ ?_
      intro r hr
      exact hsingle_l P Q (hf P (Finsupp.mem_support_iff.mp hP)) r hr
    have hright_basis : ∀ (P : Γ) (g : Γ →₀ R), g ∈ I → mul (Finsupp.single P 1) g ∈ I := by
      intro P g hg
      rw [hdecomp g]
      simp only [Finsupp.sum, map_sum, map_smul]
      refine Submodule.sum_mem I fun Q hQ => ?_
      refine Submodule.smul_mem I _ ?_
      intro r hr
      exact hsingle_r P Q (hg Q (Finsupp.mem_support_iff.mp hQ)) r hr
    refine ⟨?_, ?_⟩
    · intro f hf g
      rw [hdecomp g]
      simp only [Finsupp.sum, map_sum, map_smul]
      refine Submodule.sum_mem I fun Q _ => Submodule.smul_mem I _ (hleft_basis f hf Q)
    · intro f g hg
      rw [hdecomp f]
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      refine Submodule.sum_mem I fun P _ => Submodule.smul_mem I _ (hright_basis P g hg)
  · intro N _ N₁ N₂ hdisj ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    dsimp only at heq
    have hdiff : (a₁ : N) - b₁ = (b₂ : N) - a₂ := by
      have := congrArg (fun x => x - (b₁ : N) - (a₂ : N)) heq
      abel_nf at this ⊢
      exact this
    have hmem : (a₁ : N) - b₁ ∈ N₁ ⊓ N₂ :=
      ⟨N₁.sub_mem a₁.2 b₁.2, hdiff ▸ N₂.sub_mem b₂.2 a₂.2⟩
    rw [hdisj, AddSubgroup.mem_bot] at hmem
    have h1 : a₁ = b₁ := Subtype.ext (sub_eq_zero.mp hmem)
    have h2 : a₂ = b₂ := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
    exact Prod.ext h1 h2
  · dsimp only
    constructor
    · ext ⟨x, y⟩
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have ha1 : a = x := by simpa using congrArg Prod.fst ha
        have ha2 : 0 = y := by simpa using congrArg Prod.snd ha
        have hb1 : b = x := by simpa using congrArg Prod.fst hb
        have hb2 : b * 2 = y := by simpa using congrArg Prod.snd hb
        ext <;> dsimp only [Prod.fst_zero, Prod.snd_zero] <;> omega
      · intro h
        have hx : x = 0 := congrArg Prod.fst h
        have hy : y = 0 := congrArg Prod.snd h
        subst hx hy
        exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · refine ⟨QuotientAddGroup.mk (0, 1), ?_, ?_⟩
      · intro h0
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_sup] at h0
        rcases h0 with ⟨u, hu, v, hv, huv⟩
        rw [AddSubgroup.mem_zmultiples_iff] at hu hv
        rcases hu with ⟨a, rfl⟩
        rcases hv with ⟨b, rfl⟩
        have h1 : a + b = 0 := by simpa using congrArg Prod.fst huv
        have h2 : b * 2 = 1 := by simpa using congrArg Prod.snd huv
        omega
      · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_sup]
        refine ⟨(-1, 0), AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩,
          (1, 2), AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩, ?_⟩
        ext <;> norm_num
