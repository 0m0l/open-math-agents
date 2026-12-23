import OMAStatements.S_oeis_a321221

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def IsLesserTwin (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime

private def IsRep (m : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ (a + 2).Prime ∧ b.Prime ∧ (b + 2).Prime ∧ m = a + b

private def ExcSet : Set ℕ :=
  {m : ℕ | (∃ n : ℕ, 1 ≤ n ∧ m = 6 * n - 2) ∧ ¬ IsRep m}

private lemma lesser_twin_mod_six {p : ℕ} (hp : IsLesserTwin p) :
    p = 3 ∨ p % 6 = 5 := by
  rcases hp with ⟨hp1, hp2⟩
  have h2 : p = 2 ∨ ¬ 2 ∣ p := by
    by_cases hd : 2 ∣ p
    · rcases hp1.eq_one_or_self_of_dvd 2 hd with h | h
      · omega
      · exact Or.inl h.symm
    · exact Or.inr hd
  rcases h2 with rfl | hn2
  · exfalso
    exact (by norm_num : ¬ Nat.Prime 4) hp2
  · have h3 : p = 3 ∨ ¬ 3 ∣ p := by
      by_cases hd : 3 ∣ p
      · rcases hp1.eq_one_or_self_of_dvd 3 hd with h | h
        · omega
        · exact Or.inl h.symm
      · exact Or.inr hd
    rcases h3 with rfl | hn3
    · exact Or.inl rfl
    · right
      have hp_ge2 : 2 ≤ p := hp1.two_le
      have hn3_add2 : ¬ 3 ∣ (p + 2) := by
        intro hd
        rcases hp2.eq_one_or_self_of_dvd 3 hd with h1 | hself <;> omega
      rcases (show p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 by omega) with
          h0 | h1 | h2' | h3' | h4 | h5
      · exact False.elim (hn2 ⟨3 * (p / 6), by omega⟩)
      · exact False.elim (hn3_add2 ⟨2 * (p / 6) + 1, by omega⟩)
      · exact False.elim (hn2 ⟨3 * (p / 6) + 1, by omega⟩)
      · exact False.elim (hn3 ⟨2 * (p / 6) + 1, by omega⟩)
      · exact False.elim (hn2 ⟨3 * (p / 6) + 2, by omega⟩)
      · exact h5

private lemma lesser_twin_mod_twelve_of_ne_three {p : ℕ}
    (hp : IsLesserTwin p) (hne3 : p ≠ 3) :
    p % 12 = 5 ∨ p % 12 = 11 := by
  have hm6 : p % 6 = 5 := by
    rcases lesser_twin_mod_six hp with rfl | h5
    · exact False.elim (hne3 rfl)
    · exact h5
  omega

private lemma no_three_in_six_n_sub_two {n a b : ℕ} (hn : 1 ≤ n)
    (ha : IsLesserTwin a) (hb : IsLesserTwin b) (hm : 6 * n - 2 = a + b) :
    a ≠ 3 ∧ b ≠ 3 := by
  have ha6 := lesser_twin_mod_six ha
  have hb6 := lesser_twin_mod_six hb
  refine ⟨?_, ?_⟩
  · rintro rfl
    rcases hb6 with rfl | hb5 <;> omega
  · rintro rfl
    rcases ha6 with rfl | ha5 <;> omega

private lemma rep_12k_add_4_iff (k : ℕ) :
    IsRep (12 * k + 4) ↔
      ∃ a b : ℕ, a.Prime ∧ (a + 2).Prime ∧ a % 12 = 5 ∧
        b.Prime ∧ (b + 2).Prime ∧ b % 12 = 11 ∧ 12 * k + 4 = a + b := by
  constructor
  · rintro ⟨a, b, ha1, ha2, hb1, hb2, heq⟩
    have hn_eq : 6 * (2 * k + 1) - 2 = 12 * k + 4 := by omega
    have hne3 := no_three_in_six_n_sub_two (n := 2 * k + 1) (by omega)
      ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ (hn_eq.trans heq)
    have ha12 := lesser_twin_mod_twelve_of_ne_three ⟨ha1, ha2⟩ hne3.1
    have hb12 := lesser_twin_mod_twelve_of_ne_three ⟨hb1, hb2⟩ hne3.2
    rcases ha12 with ha5 | ha11 <;> rcases hb12 with hb5 | hb11
    · omega
    · exact ⟨a, b, ha1, ha2, ha5, hb1, hb2, hb11, heq⟩
    · exact ⟨b, a, hb1, hb2, hb5, ha1, ha2, ha11, by omega⟩
    · omega
  · rintro ⟨a, b, ha1, ha2, _, hb1, hb2, _, heq⟩
    exact ⟨a, b, ha1, ha2, hb1, hb2, heq⟩

private lemma rep_12k_add_10_iff (k : ℕ) :
    IsRep (12 * k + 10) ↔
      ∃ a b : ℕ, a.Prime ∧ (a + 2).Prime ∧ b.Prime ∧ (b + 2).Prime ∧
        a % 12 = b % 12 ∧ 12 * k + 10 = a + b := by
  constructor
  · rintro ⟨a, b, ha1, ha2, hb1, hb2, heq⟩
    have hn_eq : 6 * (2 * k + 2) - 2 = 12 * k + 10 := by omega
    have hne3 := no_three_in_six_n_sub_two (n := 2 * k + 2) (by omega)
      ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ (hn_eq.trans heq)
    have ha12 := lesser_twin_mod_twelve_of_ne_three ⟨ha1, ha2⟩ hne3.1
    have hb12 := lesser_twin_mod_twelve_of_ne_three ⟨hb1, hb2⟩ hne3.2
    rcases ha12 with ha5 | ha11 <;> rcases hb12 with hb5 | hb11
    · exact ⟨a, b, ha1, ha2, hb1, hb2, by omega, heq⟩
    · omega
    · omega
    · exact ⟨a, b, ha1, ha2, hb1, hb2, by omega, heq⟩
  · rintro ⟨a, b, ha1, ha2, hb1, hb2, _, heq⟩
    exact ⟨a, b, ha1, ha2, hb1, hb2, heq⟩

private lemma not_isRep_four : ¬ IsRep 4 := by
  rintro ⟨a, b, ha1, ha2, hb1, _, heq⟩
  have ha2_le : 2 ≤ a := ha1.two_le
  have hb2_le : 2 ≤ b := hb1.two_le
  have ha_eq : a = 2 := by omega
  rw [ha_eq] at ha2
  exact (by norm_num : ¬ Nat.Prime 4) ha2

private lemma not_isRep_94 : ¬ IsRep 94 := by
  rintro ⟨a, b, ha1, ha2, hb1, hb2, heq⟩
  wlog hab : a ≤ b generalizing a b
  · exact this b a hb1 hb2 ha1 ha2 (by omega) (by omega)
  have hne3 := no_three_in_six_n_sub_two (n := 16) (by omega)
    ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ (by omega)
  have ha6 : a % 6 = 5 := by
    rcases lesser_twin_mod_six ⟨ha1, ha2⟩ with rfl | h5
    · exact False.elim (hne3.1 rfl)
    · exact h5
  have ha_le : a ≤ 47 := by omega
  have ha_cases :
      a = 5 ∨ a = 11 ∨ a = 17 ∨ a = 23 ∨ a = 29 ∨ a = 35 ∨ a = 41 ∨ a = 47 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb_eq : b + 2 = 91 := by omega
    rw [hb_eq] at hb2
    exact (by norm_num : ¬ Nat.Prime 91) hb2
  · have hb_eq : b + 2 = 85 := by omega
    rw [hb_eq] at hb2
    exact (by norm_num : ¬ Nat.Prime 85) hb2
  · have hb_eq : b = 77 := by omega
    rw [hb_eq] at hb1
    exact (by norm_num : ¬ Nat.Prime 77) hb1
  · exact (by norm_num : ¬ Nat.Prime 25) ha2
  · have hb_eq : b = 65 := by omega
    rw [hb_eq] at hb1
    exact (by norm_num : ¬ Nat.Prime 65) hb1
  · exact (by norm_num : ¬ Nat.Prime 35) ha1
  · have hb_eq : b + 2 = 55 := by omega
    rw [hb_eq] at hb2
    exact (by norm_num : ¬ Nat.Prime 55) hb2
  · exact (by norm_num : ¬ Nat.Prime 49) ha2

private lemma isRep_witness {m a b : ℕ}
    (ha1 : a.Prime) (ha2 : (a + 2).Prime)
    (hb1 : b.Prime) (hb2 : (b + 2).Prime)
    (heq : m = a + b) : IsRep m :=
  ⟨a, b, ha1, ha2, hb1, hb2, heq⟩

private lemma isRep_six_n_sub_two_between {n : ℕ} (hn2 : 2 ≤ n) (hn15 : n ≤ 15) :
    IsRep (6 * n - 2) := by
  have hn_cases :
      n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isRep_witness (a := 5) (b := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 5) (b := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 5) (b := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 11) (b := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 5) (b := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 11) (b := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 5) (b := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 11) (b := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 17) (b := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 5) (b := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 11) (b := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 5) (b := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 11) (b := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  · exact isRep_witness (a := 17) (b := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl

private def K1Set : Set ℕ :=
  {k : ℕ | 8 ≤ k ∧ ¬ ∃ a b : ℕ,
    a.Prime ∧ (a + 2).Prime ∧ a % 12 = 5 ∧
    b.Prime ∧ (b + 2).Prime ∧ b % 12 = 11 ∧ 12 * k + 4 = a + b}

private def K2Set : Set ℕ :=
  {k : ℕ | 8 ≤ k ∧ ¬ ∃ a b : ℕ,
    a.Prime ∧ (a + 2).Prime ∧ b.Prime ∧ (b + 2).Prime ∧
    a % 12 = b % 12 ∧ 12 * k + 10 = a + b}

private lemma excSet_eq :
    ExcSet = ({4, 94} : Set ℕ) ∪ ((fun k => 12 * k + 4) '' K1Set) ∪
      ((fun k => 12 * k + 10) '' K2Set) := by
  ext m
  simp only [ExcSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_ofPred_eq, K1Set, K2Set]
  constructor
  · rintro ⟨⟨n, hn1, rfl⟩, hnot⟩
    by_cases hn16 : n ≤ 16
    · rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
      · exact Or.inl (Or.inl (Or.inl rfl))
      · rcases eq_or_lt_of_le hn16 with rfl | hn_lt16
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact False.elim (hnot (isRep_six_n_sub_two_between (by omega) (by omega)))
    · by_cases hpar : n % 2 = 1
      · left
        right
        set k := (n - 1) / 2
        refine ⟨k, ⟨by omega, ?_⟩, by omega⟩
        have hm_eq : 6 * n - 2 = 12 * k + 4 := by omega
        rw [hm_eq, rep_12k_add_4_iff] at hnot
        exact hnot
      · right
        set k := (n - 2) / 2
        refine ⟨k, ⟨by omega, ?_⟩, by omega⟩
        have hm_eq : 6 * n - 2 = 12 * k + 10 := by omega
        rw [hm_eq, rep_12k_add_10_iff] at hnot
        exact hnot
  · rintro (((rfl | rfl) | ⟨k, ⟨hk8, hnot1⟩, rfl⟩) | ⟨k, ⟨hk8, hnot2⟩, rfl⟩)
    · exact ⟨⟨1, le_refl 1, rfl⟩, not_isRep_four⟩
    · exact ⟨⟨16, by omega, rfl⟩, not_isRep_94⟩
    · refine ⟨⟨2 * k + 1, by omega, by omega⟩, ?_⟩
      rwa [rep_12k_add_4_iff]
    · refine ⟨⟨2 * k + 2, by omega, by omega⟩, ?_⟩
      rwa [rep_12k_add_10_iff]

private lemma twin_primes_infinite_of_main
    (hmain : type_of% @OMA.S_oeis_a321221.main) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
  intro hfin
  let B : ℕ := hfin.toFinset.sup id
  have hle_B : ∀ p : ℕ, p.Prime ∧ (p + 2).Prime → p ≤ B := by
    intro p hp
    have hmem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr hp
    exact Finset.le_sup (f := id) hmem
  let f : ℕ → ℕ := fun j => 6 * (B + j + 2) - 2
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    omega
  have hf_mem : Set.range f ⊆ ExcSet := by
    rintro m ⟨j, rfl⟩
    refine ⟨⟨B + j + 2, by omega, rfl⟩, ?_⟩
    rintro ⟨a, b, ha1, ha2, hb1, hb2, heq⟩
    have haB : a ≤ B := hle_B a ⟨ha1, ha2⟩
    have hbB : b ≤ B := hle_B b ⟨hb1, hb2⟩
    dsimp [f] at heq
    omega
  have hinf_range : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  have hfin_exc : ExcSet.Finite := hmain
  exact hinf_range (hfin_exc.subset hf_mem)

private lemma main_from_hyps
    (h1 : Set.Finite K1Set)
    (h2 : Set.Finite K2Set) :
    type_of% @OMA.S_oeis_a321221.main := by
  change ExcSet.Finite
  rw [excSet_eq]
  have h4_94 : ({4, 94} : Set ℕ).Finite :=
    (Set.finite_singleton 94).insert 4
  exact (h4_94.union (h1.image (fun k => 12 * k + 4))).union (h2.image (fun k => 12 * k + 10))

namespace OMA.R_oeis_a321221_R1

/-- Finiteness of non-representable indices k ≥ 8 in the cross-class progression 12k + 4,
where one twin-prime lesser is ≡ 5 (mod 12) and the other is ≡ 11 (mod 12). -/
def H1 : Prop :=
  Set.Finite {k : ℕ | 8 ≤ k ∧ ¬ ∃ a b : ℕ,
    a.Prime ∧ (a + 2).Prime ∧ a % 12 = 5 ∧
    b.Prime ∧ (b + 2).Prime ∧ b % 12 = 11 ∧ 12 * k + 4 = a + b}

/-- Finiteness of non-representable indices k ≥ 8 in the same-class progression 12k + 10,
where both twin-prime lessers share the same residue mod 12. -/
def H2 : Prop :=
  Set.Finite {k : ℕ | 8 ≤ k ∧ ¬ ∃ a b : ℕ,
    a.Prime ∧ (a + 2).Prime ∧ b.Prime ∧ (b + 2).Prime ∧
    a % 12 = b % 12 ∧ 12 * k + 10 = a + b}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321221.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a321221.main) :
    H1 ∧ H2 := by
  have _htwin_inf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} :=
    twin_primes_infinite_of_main hmain
  have hexc : ExcSet.Finite := hmain
  rw [excSet_eq] at hexc
  refine ⟨?_, ?_⟩
  · have himg : ((fun k => 12 * k + 4) '' K1Set).Finite :=
      hexc.subset (fun x hx => Or.inl (Or.inr hx))
    exact himg.of_finite_image (fun i _ j _ hij => by dsimp at hij; omega)
  · have himg : ((fun k => 12 * k + 10) '' K2Set).Finite :=
      hexc.subset (fun x hx => Or.inr hx)
    exact himg.of_finite_image (fun i _ j _ hij => by dsimp at hij; omega)

end OMA.R_oeis_a321221_R1
