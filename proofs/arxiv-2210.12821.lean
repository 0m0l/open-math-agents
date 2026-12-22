import OMAStatements.S_arxiv_2210_12821

namespace OMA.Aux

lemma three_ne_zero_of_card {K : Type} [Field K] [Fintype K] (h : Fintype.card K % 3 ≠ 0) :
    (3 : K) ≠ 0 := by
  intro h3
  have hd : ringChar K ∣ 3 := ringChar.dvd (by exact_mod_cast h3)
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : 3 ∣ Fintype.card K := (prime_dvd_char_iff_dvd_card (R := K) 3).1 (by rw [h1])
    omega

lemma roots_eq {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) (hb : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  constructor
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have : t ^ 3 - 3 * β * t ^ 2 - 1 = (t - 2 * β) ^ 2 * (t + β) := by
      linear_combination (-1 : K) * hb
    rw [this]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        linear_combination this
      · left; linear_combination h
    · rintro (h | h)
      · rw [h]; ring
      · rw [h]; ring
  · intro h
    have : (3 : K) * β = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h3 h'
    · rw [h'] at hb; norm_num at hb

lemma case_aux {K : Type} [Field K] (h3 : (3 : K) ≠ 0) {β r s : K}
    (hβ : 3 * β = 2 * r + s) (hr : r ^ 3 - 3 * β * r ^ 2 - 1 = 0)
    (hE : r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s) = 0) : 1 + 4 * β ^ 3 = 0 := by
  have h1 : r * (r + 2 * s) = 0 := by linear_combination -hE + (-(r + s)) * hβ
  have hr0 : r ≠ 0 := by
    rintro rfl; norm_num at hr
  have h2 : r = -2 * s := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hr0
    · linear_combination h
  have h4 : 3 * (β + s) = 0 := by linear_combination hβ + 2 * h2
  have h5 : β = -s := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h h3
    · linear_combination h
  subst h5 h2
  linear_combination -hr

lemma ncard_two_iff {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2 ↔ 1 + 4 * β ^ 3 = 0 := by
  constructor
  · intro h
    obtain ⟨r, s, hrs, hS⟩ := Set.ncard_eq_two.1 h
    have hr : r ^ 3 - 3 * β * r ^ 2 - 1 = 0 := by
      have : r ∈ ({r, s} : Set K) := by simp
      rw [← hS] at this; exact this
    have hs : s ^ 3 - 3 * β * s ^ 2 - 1 = 0 := by
      have : s ∈ ({r, s} : Set K) := by simp
      rw [← hS] at this; exact this
    have hE : r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s) = 0 := by
      have : (r - s) * (r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s)) = 0 := by
        linear_combination hr - hs
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (sub_eq_zero.1 h') hrs
      · exact h'
    have huF : (3 * β - r - s) ^ 3 - 3 * β * (3 * β - r - s) ^ 2 - 1 = 0 := by
      linear_combination (3 * β - r - s - r) * hE + hr
    have hmem : (3 * β - r - s) ∈ ({r, s} : Set K) := by rw [← hS]; exact huF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h' | h'
    · exact case_aux h3 (by linear_combination h') hr hE
    · exact case_aux (r := s) (s := r) h3 (by linear_combination h') hs (by linear_combination hE)
  · intro hb
    obtain ⟨h1, h2⟩ := roots_eq h3 β hb
    rw [h1]; exact Set.ncard_pair h2

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hq
    have h3 : (3 : K) ≠ 0 := OMA.Aux.three_ne_zero_of_card (by omega)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    set q := Fintype.card K with hqdef
    set k := q / 3 with hk
    have hqk : q = 3 * k + 2 := by omega
    have hpow : ∀ x : K, (x ^ 3) ^ (2 * k + 1) = x := by
      intro x
      rw [← pow_mul]
      by_cases hx : x = 0
      · subst hx; simp
      · have h1 := FiniteField.pow_card_sub_one_eq_one x hx
        rw [← hqdef, hqk] at h1
        have : 3 * (2 * k + 1) = (3 * k + 2 - 1) * 2 + 1 := by omega
        rw [this, pow_succ, pow_mul, h1]; simp
    rw [Set.ncard_eq_one]
    refine ⟨(-1 / 4 : K) ^ (2 * k + 1), ?_⟩
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, OMA.Aux.ncard_two_iff h3]
    constructor
    · intro hb
      have : β ^ 3 = -1 / 4 := by field_simp; linear_combination hb
      rw [← this, hpow]
    · intro hb
      have : β ^ 3 = -1 / 4 := by
        rw [hb, ← pow_mul, mul_comm, pow_mul, hpow]
      rw [this]; field_simp; ring
  · intro K _ _ h2 hq hc
    have h3 : (3 : K) ≠ 0 := OMA.Aux.three_ne_zero_of_card (by omega)
    rw [Set.ncard_eq_zero]
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, OMA.Aux.ncard_two_iff h3]
    intro hb
    exact hc ⟨-2 * β, by linear_combination (-2 : K) * hb⟩
  · intro K _ h3 β hb
    exact OMA.Aux.roots_eq h3 β hb
