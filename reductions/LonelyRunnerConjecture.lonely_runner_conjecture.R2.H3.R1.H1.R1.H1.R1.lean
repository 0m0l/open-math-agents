import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H1.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H1
-- Credit: @danwahl

/-!
# Split the Sparse Prime Frontier (`11 ≤ k + 1 < 19`) into `k = 10`, `k = 12`, and `k = 16`

Classifies `10 ≤ k`, `Nat.Prime (k + 1)`, `k + 1 < 19` into the three exact runner counts
`k = 10` (`q = 11`), `k = 12` (`q = 13`), and `k = 16` (`q = 17`), extracts explicit
max-speed, even-multiplicity, and singleton-sum bounds, eliminates the impossible
high-multiplicity `p`-adic branch at `p = 19` (`k = 10`), `p = 23` (`k = 12`), and `p = 31`
(`k = 16`) via the erase-one `gcd = 1` guard, and strips the vacuous `2 * (k + 1) < 23`
disjunct from the `mod 23` covering hypothesis for `k = 12` and `k = 16`.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1

open Finset

private lemma prime_k_cases {k : ℕ} (h10 : 10 ≤ k) (hp : Nat.Prime (k + 1)) (h19 : k + 1 < 19) :
    k = 10 ∨ k = 12 ∨ k = 16 := by
  have hcases : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hp (by decide)

private lemma filter_dvd_card_le_sub_two {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℕ)
    (herase : ∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) (p : ℕ) (hp : 2 ≤ p) :
    (Finset.univ.filter fun i : Fin k => p ∣ w i).card ≤ k - 2 := by
  by_contra hlt
  set F := Finset.univ.filter fun i : Fin k => p ∣ w i
  have hge : k - 1 ≤ F.card := by omega
  have hcompl : Fᶜ.card ≤ 1 := by
    have := Finset.card_compl F
    simp only [Fintype.card_fin] at this
    omega
  have hex : ∃ i₀ : Fin k, Finset.univ.erase i₀ ⊆ F := by
    by_cases h0 : Fᶜ = ∅
    · refine ⟨⟨0, by omega⟩, fun i _ => ?_⟩
      by_contra hi
      have : i ∈ Fᶜ := Finset.mem_compl.mpr hi
      rw [h0] at this
      exact Finset.notMem_empty i this
    · have h1 : Fᶜ.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      refine ⟨i₀, fun i hi => ?_⟩
      by_contra hni
      have hmem : i ∈ Fᶜ := Finset.mem_compl.mpr hni
      rw [hi₀, Finset.mem_singleton] at hmem
      exact (Finset.mem_erase.mp hi).1 hmem
  obtain ⟨i₀, hi₀⟩ := hex
  have hpdvd : p ∣ (Finset.univ.erase i₀).gcd w :=
    Finset.dvd_gcd fun i hi => (Finset.mem_filter.mp (hi₀ hi)).2
  rw [herase i₀] at hpdvd
  have := Nat.le_of_dvd (by decide) hpdvd
  omega

private lemma max_speed_ge {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ)
    (hpos : ∀ i, 0 < w i) (hmono : StrictMono w)
    (hdiv : ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i, j ∣ w i) :
    k + 1 ≤ w ⟨k - 1, by omega⟩ := by
  obtain ⟨i, hi⟩ := hdiv (k + 1) (by omega) le_rfl
  have hle : k + 1 ≤ w i := Nat.le_of_dvd (hpos i) hi
  have hfin : i ≤ ⟨k - 1, by omega⟩ := by
    change i.val ≤ k - 1
    omega
  exact le_trans hle (hmono.monotone hfin)

private lemma singleton_sum_le {k : ℕ} (w : Fin k → ℕ) (hpos : ∀ i, 0 < w i) :
    (∑ i : Fin k, w i) + (2 ^ k - 1 - k) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w := by
  let P := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let P1 := (Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))
  have hsub : P1 ⊆ P := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  have hsplit : ∑ S ∈ P, S.gcd w = (∑ S ∈ P1, S.gcd w) + (∑ S ∈ P \ P1, S.gcd w) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hsum1 : ∑ S ∈ P1, S.gcd w = ∑ i : Fin k, w i := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hcardP : P.card = 2 ^ k - 1 := by
    have hempty : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem hempty, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hcardP1 : P1.card = k := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]
  have hcardP2 : (P \ P1).card = 2 ^ k - 1 - k := by
    rw [Finset.card_sdiff_of_subset hsub, hcardP, hcardP1]
  have hsum2 : (P \ P1).card ≤ ∑ S ∈ P \ P1, S.gcd w := by
    calc (P \ P1).card = ∑ _S ∈ P \ P1, 1 := by simp
      _ ≤ ∑ S ∈ P \ P1, S.gcd w := Finset.sum_le_sum fun S hS => by
        have hne : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hS).1).1
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hne0 : S.gcd w ≠ 0 := by
          intro h0
          have := (Finset.gcd_eq_zero_iff.mp h0) i hi
          have := hpos i
          omega
        omega
  rw [hsplit, hsum1]
  omega

private lemma elim_top_prime_branch {k p : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p) (hp_ge : 2 * k - 1 ≤ p)
    (w : Fin k → ℕ) (herase : ∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1)
    (hbranch :
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) :
    ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
      (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card := by
  rcases hbranch with ⟨m, hm1, _, hcard⟩ | h2
  · exfalso
    have hsub : Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i) ⊆
        Finset.univ.filter (fun i : Fin k => p ∣ w i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact dvd_trans (dvd_pow_self p (by omega)) hi
    have hle1 := Finset.card_le_card hsub
    have hle2 := filter_dvd_card_le_sub_two hk w herase p hp.two_le
    omega
  · exact h2

def H1 : Prop :=
  ∀ (w : Fin 10 → ℕ),
    (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 10, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 11 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 11 ∣ w i)).card ≤ 4 →
    (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 8 →
    11 ≤ w 9 →
    (∑ i : Fin 10, w i) + 1013 ≤ 55 ^ 9 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 11 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    ((∃ i, 19 ∣ w i) → ∃ j : ℕ, (∃ i, 19 ^ (j + 1) ∣ w i) ∧
      4 < (Finset.univ.filter (fun i => 19 ^ j ∣ w i ∧ ¬ (19 ^ (j + 1) ∣ w i))).card) →
    (∃ i j : Fin 10, i.val + 1 = j.val ∧ j.val + 1 < 10 ∧ 9 * w j < 20 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 10)).powerset.erase ∅, S.gcd w) ≤ 55 ^ 9 →
    ((∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
      ∃ i, let s := min (w i % 23) (23 - w i % 23)
           s = b.val ∨ s = min (2 * b.val % 23) (23 - 2 * b.val % 23)) →
    ∃ (i : Fin 10) (a : Fin (w i)), ∀ j,
      let d := 11 * w i; let r := ((11 * a.val + 1) * w j) % d; d ≤ 11 * r ∧ 11 * r ≤ 10 * d

def H2 : Prop :=
  ∀ (w : Fin 12 → ℕ),
    (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 12, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 13 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 13 ∣ w i)).card ≤ 5 →
    (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 10 →
    13 ≤ w 11 →
    (∑ i : Fin 12, w i) + 4083 ≤ 78 ^ 11 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 13 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    ((∃ i, 23 ∣ w i) → ∃ j : ℕ, (∃ i, 23 ^ (j + 1) ∣ w i) ∧
      5 < (Finset.univ.filter (fun i => 23 ^ j ∣ w i ∧ ¬ (23 ^ (j + 1) ∣ w i))).card) →
    (∃ i j : Fin 12, i.val + 1 = j.val ∧ j.val + 1 < 12 ∧ 11 * w j < 24 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 12)).powerset.erase ∅, S.gcd w) ≤ 78 ^ 11 →
    ((∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
      ∃ i, min (w i % 23) (23 - w i % 23) = b.val) →
    ∃ (i : Fin 12) (a : Fin (w i)), ∀ j,
      let d := 13 * w i; let r := ((13 * a.val + 1) * w j) % d; d ≤ 13 * r ∧ 13 * r ≤ 12 * d

def H3 : Prop :=
  ∀ (w : Fin 16 → ℕ),
    (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 16, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 17 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 17 ∣ w i)).card ≤ 7 →
    (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 14 →
    17 ≤ w 15 →
    (∑ i : Fin 16, w i) + 65519 ≤ 136 ^ 15 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 17 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    ((∃ i, 31 ∣ w i) → ∃ j : ℕ, (∃ i, 31 ^ (j + 1) ∣ w i) ∧
      7 < (Finset.univ.filter (fun i => 31 ^ j ∣ w i ∧ ¬ (31 ^ (j + 1) ∣ w i))).card) →
    (∃ i j : Fin 16, i.val + 1 = j.val ∧ j.val + 1 < 16 ∧ 15 * w j < 32 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset.erase ∅, S.gcd w) ≤ 136 ^ 15 →
    ((∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
      ∃ i, min (w i % 23) (23 - w i % 23) = b.val) →
    ∃ (i : Fin 16) (a : Fin (w i)), ∀ j,
      let d := 17 * w i; let r := ((17 * a.val + 1) * w j) % d; d ≤ 17 * r ∧ 17 * r ≤ 16 * d

theorem main :
    H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 k h10 hp w hpos hmono hgcd herase hdiv hqcap hpadic_lo hpadic_hi hlac hsum h19 h23
  rcases prime_k_cases h10 hp h19 with rfl | rfl | rfl
  · have hsum' : (∑ S ∈ (Finset.univ : Finset (Fin 10)).powerset.erase ∅, S.gcd w) ≤ 55 ^ 9 := by
      have hch : Nat.choose 11 2 = 55 := by decide
      simpa [hch] using hsum
    have hsing : (∑ i : Fin 10, w i) + 1013 ≤ 55 ^ 9 :=
      le_trans (singleton_sum_le w hpos) hsum'
    have h2cap := filter_dvd_card_le_sub_two (by omega) w herase 2 le_rfl
    have hmax := max_speed_ge (by omega) w hpos hmono hdiv
    have h19b : (∃ i, 19 ∣ w i) → ∃ j : ℕ, (∃ i, 19 ^ (j + 1) ∣ w i) ∧
        4 < (Finset.univ.filter (fun i => 19 ^ j ∣ w i ∧ ¬ (19 ^ (j + 1) ∣ w i))).card := fun hex =>
      elim_top_prime_branch (by omega) (by decide) (by omega) w herase
        (hpadic_hi 19 (by decide) (by omega) (by omega) hex)
    have h23' : (∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
        ∃ i, let s := min (w i % 23) (23 - w i % 23)
             s = b.val ∨ s = min (2 * b.val % 23) (23 - 2 * b.val % 23) := by
      rcases h23 with h0 | hall
      · exact Or.inl h0
      · right; intro b hb1 hb2
        obtain ⟨i, hi⟩ := hall b hb1 hb2
        exact ⟨i, by rcases hi with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h⟩
    exact hH1 w hpos hmono hgcd herase hdiv hqcap h2cap hmax hsing hpadic_lo h19b hlac hsum' h23'
  · have hsum' : (∑ S ∈ (Finset.univ : Finset (Fin 12)).powerset.erase ∅, S.gcd w) ≤ 78 ^ 11 := by
      have hch : Nat.choose 13 2 = 78 := by decide
      simpa [hch] using hsum
    have hsing : (∑ i : Fin 12, w i) + 4083 ≤ 78 ^ 11 :=
      le_trans (singleton_sum_le w hpos) hsum'
    have h2cap := filter_dvd_card_le_sub_two (by omega) w herase 2 le_rfl
    have hmax := max_speed_ge (by omega) w hpos hmono hdiv
    have h23b : (∃ i, 23 ∣ w i) → ∃ j : ℕ, (∃ i, 23 ^ (j + 1) ∣ w i) ∧
        5 < (Finset.univ.filter (fun i => 23 ^ j ∣ w i ∧ ¬ (23 ^ (j + 1) ∣ w i))).card := fun hex =>
      elim_top_prime_branch (by omega) (by decide) (by omega) w herase
        (hpadic_hi 23 (by decide) (by omega) (by omega) hex)
    have h23' : (∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
        ∃ i, min (w i % 23) (23 - w i % 23) = b.val := by
      rcases h23 with h0 | hall
      · exact Or.inl h0
      · right; intro b hb1 hb2
        obtain ⟨i, hi⟩ := hall b hb1 hb2
        rcases hi with h | ⟨hbad, _⟩
        · exact ⟨i, h⟩
        · omega
    exact hH2 w hpos hmono hgcd herase hdiv hqcap h2cap hmax hsing hpadic_lo h23b hlac hsum' h23'
  · have hsum' : (∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset.erase ∅, S.gcd w) ≤ 136 ^ 15 := by
      have hch : Nat.choose 17 2 = 136 := by decide
      simpa [hch] using hsum
    have hsing : (∑ i : Fin 16, w i) + 65519 ≤ 136 ^ 15 :=
      le_trans (singleton_sum_le w hpos) hsum'
    have h2cap := filter_dvd_card_le_sub_two (by omega) w herase 2 le_rfl
    have hmax := max_speed_ge (by omega) w hpos hmono hdiv
    have h31b : (∃ i, 31 ∣ w i) → ∃ j : ℕ, (∃ i, 31 ^ (j + 1) ∣ w i) ∧
        7 < (Finset.univ.filter (fun i => 31 ^ j ∣ w i ∧ ¬ (31 ^ (j + 1) ∣ w i))).card := fun hex =>
      elim_top_prime_branch (by omega) (by decide) (by omega) w herase
        (hpadic_hi 31 (by decide) (by omega) (by omega) hex)
    have h23' : (∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
        ∃ i, min (w i % 23) (23 - w i % 23) = b.val := by
      rcases h23 with h0 | hall
      · exact Or.inl h0
      · right; intro b hb1 hb2
        obtain ⟨i, hi⟩ := hall b hb1 hb2
        rcases hi with h | ⟨hbad, _⟩
        · exact ⟨i, h⟩
        · omega
    exact hH3 w hpos hmono hgcd herase hdiv hqcap h2cap hmax hsing hpadic_lo h31b hlac hsum' h23'

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1
