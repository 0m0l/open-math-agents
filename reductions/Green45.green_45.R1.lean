import FormalConjectures.GreensOpenProblems.«45»

-- Reduction Green45.green_45.R1 of Ben Green's Open Problem 45
-- Credit: @green-notes
-- Splits the tenfold prime residue covering conjecture into (H1) reserve-prime density in (N/2, N], (H2) small-prime covering up to sqrt(N) leaving at most N*(log log N)^10 / log N total deficit, and (H3) medium-prime covering on (sqrt(N), N/2] shrinking that deficit below N / (4 log N), glued with a deterministic reserve-prime repair lemma in main.

namespace OMA.R_Green45_green_45_R1

private lemma sqrt_le_half {N : ℕ} (hN : 2 ≤ N) : Nat.sqrt N ≤ N / 2 := by
  by_contra h
  have hlt : N / 2 + 1 ≤ Nat.sqrt N := by omega
  have hsq : (N / 2 + 1) ^ 2 ≤ Nat.sqrt N ^ 2 := Nat.pow_le_pow_left hlt 2
  have hle := Nat.sqrt_le' N
  have h1 : 1 ≤ N / 2 := by omega
  have h2 : N ≤ 2 * (N / 2) + 1 := by omega
  nlinarith

private lemma repair_reserve :
    ∀ k : ℕ, ∀ (N : ℕ) (P₀ P₃ : Finset ℕ) (a : ℕ → ℕ),
      P₃.card = k →
      Disjoint P₀ P₃ →
      P₀ ⊆ (Finset.Icc 1 N).filter Nat.Prime →
      P₃ ⊆ (Finset.Icc 1 N).filter Nat.Prime →
      (∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card)) ≤ P₃.card →
      ∃ a' : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 N,
        10 ≤ ((Finset.Icc 1 N).filter fun p => p.Prime ∧ a' p ≡ m [MOD p]).card := by
  intro k
  induction k with
  | zero =>
    intro N P₀ P₃ a hk _ hP₀ _ hdef
    rw [hk] at hdef
    have hzero : ∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card) = 0 :=
      Nat.le_zero.mp hdef
    refine ⟨a, fun m hm => ?_⟩
    have hm0 : 10 - (P₀.filter fun p => a p ≡ m [MOD p]).card = 0 :=
      Finset.sum_eq_zero_iff.mp hzero m hm
    have h10 : 10 ≤ (P₀.filter fun p => a p ≡ m [MOD p]).card := by omega
    refine h10.trans (Finset.card_le_card ?_)
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    have hsub := Finset.mem_filter.mp (hP₀ hp.1)
    exact ⟨hsub.1, hsub.2, hp.2⟩
  | succ k ih =>
    intro N P₀ P₃ a hk hdisj hP₀ hP₃ hdef
    by_cases hzero : ∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card) = 0
    · refine ⟨a, fun m hm => ?_⟩
      have hm0 : 10 - (P₀.filter fun p => a p ≡ m [MOD p]).card = 0 :=
        Finset.sum_eq_zero_iff.mp hzero m hm
      have h10 : 10 ≤ (P₀.filter fun p => a p ≡ m [MOD p]).card := by omega
      refine h10.trans (Finset.card_le_card ?_)
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      have hsub := Finset.mem_filter.mp (hP₀ hp.1)
      exact ⟨hsub.1, hsub.2, hp.2⟩
    · have hpos : 0 < ∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card) :=
        Nat.pos_of_ne_zero hzero
      have hexm : ∃ m₀ ∈ Finset.Icc 1 N, 0 < 10 - (P₀.filter fun p => a p ≡ m₀ [MOD p]).card := by
        by_contra hnone
        push_neg at hnone
        have hsum0 : ∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card) = 0 :=
          Finset.sum_eq_zero fun m hm => Nat.le_zero.mp (hnone m hm)
        exact hzero hsum0
      obtain ⟨m₀, hm₀, hm₀_pos⟩ := hexm
      have hP₃_ne : P₃.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p₀, hp₀⟩ := hP₃_ne
      let a' : ℕ → ℕ := Function.update a p₀ m₀
      let P₀' : Finset ℕ := insert p₀ P₀
      let P₃' : Finset ℕ := P₃.erase p₀
      have hk' : P₃'.card = k := by
        rw [Finset.card_erase_of_mem hp₀, hk]
        simp
      have hdisj' : Disjoint P₀' P₃' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase p₀ P₃, hdisj.mono_right (Finset.erase_subset p₀ P₃)⟩
      have hP₀' : P₀' ⊆ (Finset.Icc 1 N).filter Nat.Prime :=
        Finset.insert_subset_iff.mpr ⟨hP₃ hp₀, hP₀⟩
      have hP₃' : P₃' ⊆ (Finset.Icc 1 N).filter Nat.Prime :=
        (Finset.erase_subset p₀ P₃).trans hP₃
      have hp₀_not_P₀ : p₀ ∉ P₀ := Finset.disjoint_right.mp hdisj hp₀
      have ha_eq : ∀ p ∈ P₀, a' p = a p := by
        intro p hp
        have hne : p ≠ p₀ := fun h => hp₀_not_P₀ (h ▸ hp)
        exact Function.update_of_ne hne m₀ a
      have hle_other : ∀ m, (P₀.filter fun p => a p ≡ m [MOD p]).card ≤
          (P₀'.filter fun p => a' p ≡ m [MOD p]).card := by
        intro m
        refine Finset.card_le_card ?_
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_insert_of_mem hp.1, ?_⟩
        rw [ha_eq p hp.1]
        exact hp.2
      have hm₀_eq : P₀'.filter (fun p => a' p ≡ m₀ [MOD p]) =
          insert p₀ (P₀.filter fun p => a p ≡ m₀ [MOD p]) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, P₀']
        constructor
        · rintro ⟨rfl | hp, hmod⟩
          · exact Or.inl rfl
          · rw [ha_eq p hp] at hmod
            exact Or.inr ⟨hp, hmod⟩
        · rintro (rfl | ⟨hp, hmod⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            simp [a', Nat.ModEq.refl]
          · refine ⟨Or.inr hp, ?_⟩
            rw [ha_eq p hp]
            exact hmod
      have hm₀_card : (P₀'.filter fun p => a' p ≡ m₀ [MOD p]).card =
          (P₀.filter fun p => a p ≡ m₀ [MOD p]).card + 1 := by
        rw [hm₀_eq, Finset.card_insert_of_notMem]
        intro hmem
        exact hp₀_not_P₀ (Finset.mem_filter.mp hmem).1
      have hsum_drop :
          (∑ m ∈ Finset.Icc 1 N, (10 - (P₀'.filter fun p => a' p ≡ m [MOD p]).card)) + 1 ≤
            ∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card) := by
        rw [← Finset.add_sum_erase _ _ hm₀, ← Finset.add_sum_erase _ _ hm₀]
        have hrest :
            ∑ m ∈ (Finset.Icc 1 N).erase m₀, (10 - (P₀'.filter fun p => a' p ≡ m [MOD p]).card) ≤
              ∑ m ∈ (Finset.Icc 1 N).erase m₀, (10 - (P₀.filter fun p => a p ≡ m [MOD p]).card) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hle_other m
          omega
        rw [hm₀_card]
        omega
      have hdef' : (∑ m ∈ Finset.Icc 1 N, (10 - (P₀'.filter fun p => a' p ≡ m [MOD p]).card)) ≤
          P₃'.card := by
        omega
      exact ih N P₀' P₃' a' hk' hdisj' hP₀' hP₃' hdef'

def H1 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop,
    (N : ℝ) / (4 * Real.log (N : ℝ)) ≤
      (((Finset.Ioc (N / 2) N).filter Nat.Prime).card : ℝ)

def H2 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, ∃ a : ℕ → ℕ,
    ((∑ m ∈ Finset.Icc 1 N,
      (10 - ((Finset.Icc 1 (Nat.sqrt N)).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card) : ℕ) : ℝ) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 10 / Real.log (N : ℝ)

def H3 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, ∀ d : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 N, d m ≤ 10) →
    ((∑ m ∈ Finset.Icc 1 N, d m : ℕ) : ℝ) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 10 / Real.log (N : ℝ) →
    ∃ b : ℕ → ℕ,
      ((∑ m ∈ Finset.Icc 1 N,
        (d m - ((Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ b p ≡ m [MOD p]).card) : ℕ) : ℝ) ≤
        (N : ℝ) / (4 * Real.log (N : ℝ))

theorem main : H1 → H2 → H3 → type_of% @Green45.green_45 := by
  intro h1 h2 h3
  dsimp only [H1, H2, H3] at h1 h2 h3
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 2] with N hN1 hN2 hN3 hN2_ge
  obtain ⟨a, ha_def⟩ := hN2
  let d : ℕ → ℕ := fun m =>
    10 - ((Finset.Icc 1 (Nat.sqrt N)).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card
  have hd_le : ∀ m ∈ Finset.Icc 1 N, d m ≤ 10 := fun m _ => Nat.sub_le _ _
  have hd_sum : ((∑ m ∈ Finset.Icc 1 N, d m : ℕ) : ℝ) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 10 / Real.log (N : ℝ) := by
    simpa [d] using ha_def
  obtain ⟨b, hb_def⟩ := hN3 d hd_le hd_sum
  let a₀ : ℕ → ℕ := fun p => if p ≤ Nat.sqrt N then a p else b p
  let P₀ : Finset ℕ := (Finset.Icc 1 (N / 2)).filter Nat.Prime
  let P₃ : Finset ℕ := (Finset.Ioc (N / 2) N).filter Nat.Prime
  have hsqrt : Nat.sqrt N ≤ N / 2 := sqrt_le_half hN2_ge
  have hsplit : ∀ m, (P₀.filter fun p => a₀ p ≡ m [MOD p]).card =
      ((Finset.Icc 1 (Nat.sqrt N)).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card +
      ((Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ b p ≡ m [MOD p]).card := by
    intro m
    let S₁ : Finset ℕ := (Finset.Icc 1 (Nat.sqrt N)).filter fun p => p.Prime ∧ a p ≡ m [MOD p]
    let S₂ : Finset ℕ := (Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ b p ≡ m [MOD p]
    have hdisjS : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    have hunion : P₀.filter (fun p => a₀ p ≡ m [MOD p]) = S₁ ∪ S₂ := by
      ext p
      simp only [P₀, S₁, S₂, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc,
        and_assoc]
      by_cases hp : p ≤ Nat.sqrt N
      · rw [show a₀ p = a p from if_pos hp]
        refine ⟨fun ⟨h1, _, hpr, hmod⟩ => Or.inl ⟨h1, hp, hpr, hmod⟩, ?_⟩
        rintro (⟨h1, _, hpr, hmod⟩ | ⟨hgt, _⟩)
        · exact ⟨h1, hp.trans hsqrt, hpr, hmod⟩
        · omega
      · rw [show a₀ p = b p from if_neg hp]
        refine ⟨fun ⟨_, hle, hpr, hmod⟩ => Or.inr ⟨by omega, hle, hpr, hmod⟩, ?_⟩
        rintro (⟨_, hle, _⟩ | ⟨_, hle, hpr, hmod⟩)
        · omega
        · exact ⟨by omega, hle, hpr, hmod⟩
    rw [hunion, Finset.card_union_of_disjoint hdisjS]
  have hdef_real : ((∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a₀ p ≡ m [MOD p]).card) : ℕ) : ℝ) ≤
      (P₃.card : ℝ) := by
    have hsum_eq :
        (∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a₀ p ≡ m [MOD p]).card)) =
        ∑ m ∈ Finset.Icc 1 N,
          (d m - ((Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ b p ≡ m [MOD p]).card) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hsplit m, ← Nat.sub_sub]
    rw [hsum_eq]
    exact hb_def.trans hN1
  have hdef_nat : (∑ m ∈ Finset.Icc 1 N, (10 - (P₀.filter fun p => a₀ p ≡ m [MOD p]).card)) ≤
      P₃.card := Nat.cast_le.mp hdef_real
  have hdisj : Disjoint P₀ P₃ := by
    rw [Finset.disjoint_left]
    intro p hp0 hp3
    simp only [P₀, P₃, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp0 hp3
    omega
  have hP₀_sub : P₀ ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    simp only [P₀, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hP₃_sub : P₃ ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    simp only [P₃, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  exact repair_reserve P₃.card N P₀ P₃ a₀ rfl hdisj hP₀_sub hP₃_sub hdef_nat

end OMA.R_Green45_green_45_R1
