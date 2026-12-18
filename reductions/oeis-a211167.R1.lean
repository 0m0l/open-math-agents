import OMAStatements.S_oeis_a211167

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def IsCube (n : ℕ) : Prop :=
  ∃ m : ℕ, n = m ^ 3

private def IsPrimeAddPosCube (n : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ n = p + m ^ 3

private def ExcSet : Set ℕ :=
  {n : ℕ | (¬ ∃ m : ℕ, n = m ^ 3) ∧ ¬ ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ n = p + m ^ 3}

private lemma cube_even_iff (k : ℕ) :
    IsCube (2 * k) ↔ ∃ r : ℕ, k = 4 * r ^ 3 := by
  constructor
  · rintro ⟨m, hm⟩
    have hm_even : m % 2 = 0 := by
      by_contra hodd
      have hm1 : m % 2 = 1 := by omega
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
      have hexp : (2 * r + 1) ^ 3 = 2 * (4 * r ^ 3 + 6 * r ^ 2 + 3 * r) + 1 := by ring
      omega
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
    exact ⟨r, by linarith [show (2 * r) ^ 3 = 8 * r ^ 3 by ring]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨2 * r, by ring⟩

private lemma cube_odd_iff (k : ℕ) :
    IsCube (2 * k + 1) ↔ ∃ r : ℕ, 2 * k + 1 = (2 * r + 1) ^ 3 := by
  constructor
  · rintro ⟨m, hm⟩
    have hm_odd : m % 2 = 1 := by
      by_contra heven
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      have hexp : (2 * r) ^ 3 = 8 * r ^ 3 := by ring
      omega
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
    exact ⟨r, hm⟩
  · rintro ⟨r, hr⟩
    exact ⟨2 * r + 1, hr⟩

private lemma prime_eq_two_or_odd {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ (3 ≤ p ∧ p % 2 = 1) := by
  by_cases h2 : 2 ∣ p
  · rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | hself
    · omega
    · exact Or.inl hself.symm
  · right
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_odd : p % 2 = 1 := by
      by_contra hev
      exact h2 ⟨p / 2, by omega⟩
    exact ⟨by omega, hp_odd⟩

private lemma even_rep_iff (k : ℕ) :
    IsPrimeAddPosCube (2 * k) ↔
      (∃ r : ℕ, 1 ≤ r ∧ k = 4 * r ^ 3 + 1) ∨
        (∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ 2 * k = p + (2 * r + 1) ^ 3) := by
  constructor
  · rintro ⟨p, m, hp, hm_pos, heq⟩
    rcases prime_eq_two_or_odd hp with rfl | ⟨hp3, hp_odd⟩
    · left
      have hm_even : m % 2 = 0 := by
        by_contra hodd
        obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
        have hexp : (2 * r + 1) ^ 3 = 2 * (4 * r ^ 3 + 6 * r ^ 2 + 3 * r) + 1 := by ring
        omega
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      exact ⟨r, by omega, by linarith [show (2 * r) ^ 3 = 8 * r ^ 3 by ring]⟩
    · right
      have hm_odd : m % 2 = 1 := by
        by_contra hev
        obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
        have hexp : (2 * r) ^ 3 = 8 * r ^ 3 := by ring
        omega
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
      exact ⟨p, r, hp, hp3, heq⟩
  · rintro (⟨r, hr1, rfl⟩ | ⟨p, r, hp, _, heq⟩)
    · exact ⟨2, 2 * r, by norm_num, by omega, by ring⟩
    · exact ⟨p, 2 * r + 1, hp, by omega, heq⟩

private lemma odd_rep_iff (k : ℕ) :
    IsPrimeAddPosCube (2 * k + 1) ↔
      (∃ r : ℕ, 2 * k + 1 = (2 * r + 1) ^ 3 + 2) ∨
        (∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ r ∧ 2 * k + 1 = p + 8 * r ^ 3) := by
  constructor
  · rintro ⟨p, m, hp, hm_pos, heq⟩
    rcases prime_eq_two_or_odd hp with rfl | ⟨hp3, hp_odd⟩
    · left
      have hm_odd : m % 2 = 1 := by
        by_contra hev
        obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
        have hexp : (2 * r) ^ 3 = 8 * r ^ 3 := by ring
        omega
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
      exact ⟨r, by linarith⟩
    · right
      have hm_even : m % 2 = 0 := by
        by_contra hodd
        obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
        have hexp : (2 * r + 1) ^ 3 = 2 * (4 * r ^ 3 + 6 * r ^ 2 + 3 * r) + 1 := by ring
        omega
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      exact ⟨p, r, hp, hp3, by omega, by linarith [show (2 * r) ^ 3 = 8 * r ^ 3 by ring]⟩
  · rintro (⟨r, hr⟩ | ⟨p, r, hp, _, hr1, heq⟩)
    · exact ⟨2, 2 * r + 1, by norm_num, by omega, by linarith⟩
    · exact ⟨p, 2 * r, hp, by omega, by linarith [show (2 * r) ^ 3 = 8 * r ^ 3 by ring]⟩

private lemma cube_le_28_bound {m : ℕ} (hm : m ^ 3 ≤ 28) : m ≤ 3 := by
  by_contra hgt
  have hm4 : 4 ≤ m := by omega
  have h64 : 4 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm4 3
  norm_num at h64
  omega

private lemma mem_exc_of_small {n : ℕ} (hn_le : n ≤ 28)
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hn8 : n ≠ 8) (hn27 : n ≠ 27)
    (hp1 : ∀ p : ℕ, n = p + 1 → ¬ p.Prime)
    (hp8 : ∀ p : ℕ, n = p + 8 → ¬ p.Prime)
    (hp27 : ∀ p : ℕ, n = p + 27 → ¬ p.Prime) :
    n ∈ ExcSet := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    have hm3 : m ≤ 3 := cube_le_28_bound hn_le
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hn0 rfl
    · exact hn1 rfl
    · exact hn8 rfl
    · exact hn27 rfl
  · rintro ⟨p, m, hp, hm_pos, heq⟩
    have hm_cube_le : m ^ 3 ≤ 28 := by omega
    have hm3 : m ≤ 3 := cube_le_28_bound hm_cube_le
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
    · exact hp1 p heq hp
    · exact hp8 p heq hp
    · exact hp27 p heq hp

private lemma not_prime_of_add_eq {n c p : ℕ} (h : n = p + c) (hnp : c ≤ n → ¬ (n - c).Prime) :
    ¬ p.Prime := by
  by_cases hle : c ≤ n
  · have hp_eq : p = n - c := by omega
    rw [hp_eq]
    exact hnp hle
  · omega

private lemma small_exc_mem {n : ℕ}
    (h : n ∈ ({2, 5, 7, 9, 16, 17, 22, 23, 26, 28} : Set ℕ)) :
    n ∈ ExcSet := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_exc_of_small (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun p hp => not_prime_of_add_eq hp (fun _ => by norm_num))
      (fun p hp => not_prime_of_add_eq hp (fun _ => by norm_num))
      (fun p hp => not_prime_of_add_eq hp (fun _ => by norm_num))

private lemma not_mem_exc_cube (m : ℕ) : m ^ 3 ∉ ExcSet := by
  intro h
  exact h.1 ⟨m, rfl⟩

private lemma not_mem_exc_prime_cube {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    p + m ^ 3 ∉ ExcSet := by
  intro h
  exact h.2 ⟨p, m, hp, hm, rfl⟩

private lemma small_lt_32_iff (n : ℕ) (hn : n < 32) :
    n ∈ ExcSet ↔ n ∈ ({2, 5, 7, 9, 16, 17, 22, 23, 26, 28} : Set ℕ) := by
  constructor
  · intro hmem
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
    have hcases :
        n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨
        n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨
        n = 24 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_exc_cube 0 hmem
    · exact not_mem_exc_cube 1 hmem
    · exact not_mem_exc_prime_cube (p := 2) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 3) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 5) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_cube 2 hmem
    · exact not_mem_exc_prime_cube (p := 2) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 3) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 11) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 5) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 13) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 7) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 17) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 11) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 19) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 13) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 23) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 17) (m := 2) (by norm_num) (by omega) hmem
    · exact not_mem_exc_cube 3 hmem
    · exact not_mem_exc_prime_cube (p := 2) (m := 3) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 29) (m := 1) (by norm_num) (by omega) hmem
    · exact not_mem_exc_prime_cube (p := 23) (m := 2) (by norm_num) (by omega) hmem
  · exact small_exc_mem

private def EvenExcIdx : Set ℕ :=
  {k : ℕ | 16 ≤ k ∧ (¬ ∃ r : ℕ, k = 4 * r ^ 3) ∧
    (¬ ∃ r : ℕ, 1 ≤ r ∧ k = 4 * r ^ 3 + 1) ∧
    ¬ ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ 2 * k = p + (2 * r + 1) ^ 3}

private def OddExcIdx : Set ℕ :=
  {k : ℕ | 16 ≤ k ∧ (¬ ∃ r : ℕ, 2 * k + 1 = (2 * r + 1) ^ 3) ∧
    (¬ ∃ r : ℕ, 2 * k + 1 = (2 * r + 1) ^ 3 + 2) ∧
    ¬ ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ r ∧ 2 * k + 1 = p + 8 * r ^ 3}

private lemma excSet_eq :
    ExcSet = ({2, 5, 7, 9, 16, 17, 22, 23, 26, 28} : Set ℕ) ∪
      ((fun k => 2 * k) '' EvenExcIdx) ∪
      ((fun k => 2 * k + 1) '' OddExcIdx) := by
  ext n
  constructor
  · intro hmem
    by_cases hn32 : n < 32
    · exact Or.inl (Or.inl ((small_lt_32_iff n hn32).mp hmem))
    · by_cases hev : n % 2 = 0
      · left
        right
        set k := n / 2
        have hn_eq : n = 2 * k := by omega
        refine ⟨k, ⟨by omega, ?_, ?_, ?_⟩, hn_eq.symm⟩
        · intro hr
          exact hmem.1 (hn_eq ▸ (cube_even_iff k).mpr hr)
        · intro hr
          exact hmem.2 (hn_eq ▸ (even_rep_iff k).mpr (Or.inl hr))
        · intro hr
          exact hmem.2 (hn_eq ▸ (even_rep_iff k).mpr (Or.inr hr))
      · right
        set k := n / 2
        have hn_eq : n = 2 * k + 1 := by omega
        refine ⟨k, ⟨by omega, ?_, ?_, ?_⟩, hn_eq.symm⟩
        · intro hr
          exact hmem.1 (hn_eq ▸ (cube_odd_iff k).mpr hr)
        · intro hr
          exact hmem.2 (hn_eq ▸ (odd_rep_iff k).mpr (Or.inl hr))
        · intro hr
          exact hmem.2 (hn_eq ▸ (odd_rep_iff k).mpr (Or.inr hr))
  · rintro ((hsmall | ⟨k, ⟨_, hnc, hn2, hno⟩, rfl⟩) | ⟨k, ⟨_, hnc, hn2, hno⟩, rfl⟩)
    · exact small_exc_mem hsmall
    · refine ⟨?_, ?_⟩
      · intro hc
        exact hnc ((cube_even_iff k).mp hc)
      · intro hrep
        rcases (even_rep_iff k).mp hrep with hr2 | hro
        · exact hn2 hr2
        · exact hno hro
    · refine ⟨?_, ?_⟩
      · intro hc
        exact hnc ((cube_odd_iff k).mp hc)
      · intro hrep
        rcases (odd_rep_iff k).mp hrep with hr2 | hro
        · exact hn2 hr2
        · exact hno hro

private lemma small_exc_finite :
    ({2, 5, 7, 9, 16, 17, 22, 23, 26, 28} : Set ℕ).Finite := by
  exact ((((((((((Set.finite_singleton 28).insert 26).insert 23).insert 22).insert 17).insert 16).insert 9).insert 7).insert 5).insert 2)

private lemma main_from_hyps
    (h1 : EvenExcIdx.Finite)
    (h2 : OddExcIdx.Finite) :
    type_of% @OMA.S_oeis_a211167.main := by
  change ExcSet.Finite
  rw [excSet_eq]
  exact (small_exc_finite.union (h1.image (fun k => 2 * k))).union
    (h2.image (fun k => 2 * k + 1))

namespace OMA.R_oeis_a211167_R1

/-- Finiteness of even Conjecture-L exceptions 2k ≥ 32: indices k ≥ 16 not of the form 4r^3 or
4r^3 + 1 (r ≥ 1) such that 2k is not the sum of an odd prime and an odd cube (2r + 1)^3. -/
def H1 : Prop :=
  {k : ℕ | 16 ≤ k ∧ (¬ ∃ r : ℕ, k = 4 * r ^ 3) ∧
    (¬ ∃ r : ℕ, 1 ≤ r ∧ k = 4 * r ^ 3 + 1) ∧
    ¬ ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ 2 * k = p + (2 * r + 1) ^ 3}.Finite

/-- Finiteness of odd Conjecture-L exceptions 2k + 1 ≥ 33: indices k ≥ 16 where 2k + 1 is not
(2r + 1)^3 or (2r + 1)^3 + 2 and is not the sum of an odd prime and an even cube 8r^3 (r ≥ 1). -/
def H2 : Prop :=
  {k : ℕ | 16 ≤ k ∧ (¬ ∃ r : ℕ, 2 * k + 1 = (2 * r + 1) ^ 3) ∧
    (¬ ∃ r : ℕ, 2 * k + 1 = (2 * r + 1) ^ 3 + 2) ∧
    ¬ ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ r ∧ 2 * k + 1 = p + 8 * r ^ 3}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211167.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a211167.main) :
    H1 ∧ H2 := by
  have hexc : ExcSet.Finite := hmain
  rw [excSet_eq] at hexc
  refine ⟨?_, ?_⟩
  · have himg : ((fun k => 2 * k) '' EvenExcIdx).Finite :=
      hexc.subset (fun x hx => Or.inl (Or.inr hx))
    exact himg.of_finite_image (fun i _ j _ hij => by dsimp at hij; omega)
  · have himg : ((fun k => 2 * k + 1) '' OddExcIdx).Finite :=
      hexc.subset (fun x hx => Or.inr hx)
    exact himg.of_finite_image (fun i _ j _ hij => by dsimp at hij; omega)

end OMA.R_oeis_a211167_R1
