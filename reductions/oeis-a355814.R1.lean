import OMAStatements.S_oeis_a355814

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma isSol_symm {t p q : ℕ} (h : OMA.S_oeis_a355814.IsSol t p q) :
    OMA.S_oeis_a355814.IsSol t q p := by
  rcases h with ⟨s, hs, heq⟩
  exact ⟨s, hs, by linarith⟩

private lemma isSol_scale {t p q : ℕ} (h : OMA.S_oeis_a355814.IsSol t p q)
    {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a355814.IsSol (k * t) (k * p) (k * q) := by
  rcases h with ⟨s, hs, heq⟩
  refine ⟨k * s, Nat.mul_pos hk hs, ?_⟩
  have hsq : ∀ a : ℕ, (1 : ℚ) / ((k * a : ℕ) : ℚ) ^ 2 = ((1 : ℚ) / (k : ℚ) ^ 2) * (1 / (a : ℚ) ^ 2) := by
    intro a
    push_cast
    ring
  rw [hsq s, hsq t, hsq p, hsq q, ← mul_add, ← mul_add, heq]

private lemma numSols_le_numSols_mul (t : ℕ) {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a355814.numSols t ≤ OMA.S_oeis_a355814.numSols (k * t) := by
  classical
  unfold OMA.S_oeis_a355814.numSols
  let f : ℕ × ℕ → ℕ × ℕ := fun pq => (k * pq.1, k * pq.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
    dsimp [f] at heq
    injection heq with hp hq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk hp) (Nat.eq_of_mul_eq_mul_left hk hq)
  rw [← Finset.card_image_of_injective _ hf_inj]
  refine Finset.card_le_card ?_
  intro xy hxy
  rcases Finset.mem_image.mp hxy with ⟨⟨p, q⟩, hpq, rfl⟩
  dsimp only [f] at hpq ⊢
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hpq ⊢
  dsimp only at hpq
  refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
  exact isSol_scale hpq.2 hk

private noncomputable def diagFinset (t : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ico 1 t).filter (fun p => OMA.S_oeis_a355814.IsSol t p p)

private lemma odd_numSols_iff_odd_diag (t : ℕ) :
    Odd (OMA.S_oeis_a355814.numSols t) ↔ Odd (diagFinset t).card := by
  classical
  unfold OMA.S_oeis_a355814.numSols diagFinset
  set S := (Finset.Ico 1 t ×ˢ Finset.Ico 1 t).filter (fun pq => OMA.S_oeis_a355814.IsSol t pq.1 pq.2)
  let D := S.filter (fun pq => pq.1 = pq.2)
  let L := S.filter (fun pq => pq.1 < pq.2)
  let U := S.filter (fun pq => pq.2 < pq.1)
  have hSU : S = D ∪ (L ∪ U) := by
    ext ⟨p, q⟩
    dsimp only [D, L, U]
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpq
      rcases lt_trichotomy p q with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hpq, hlt⟩)
      · exact Or.inl ⟨hpq, heq⟩
      · exact Or.inr (Or.inr ⟨hpq, hgt⟩)
    · rintro (⟨hpq, _⟩ | ⟨hpq, _⟩ | ⟨hpq, _⟩) <;> exact hpq
  have hdisj_LU : Disjoint L U := by
    refine Finset.disjoint_left.mpr fun xy hL hU => ?_
    dsimp only [L, U] at hL hU
    rw [Finset.mem_filter] at hL hU
    omega
  have hdisj_D : Disjoint D (L ∪ U) := by
    refine Finset.disjoint_left.mpr fun xy hD hLU => ?_
    dsimp only [D, L, U] at hD hLU
    rw [Finset.mem_filter] at hD
    rcases Finset.mem_union.mp hLU with hL | hU
    · rw [Finset.mem_filter] at hL; omega
    · rw [Finset.mem_filter] at hU; omega
  have hcard_S : S.card = D.card + (L.card + U.card) := by
    rw [hSU, Finset.card_union_of_disjoint hdisj_D, Finset.card_union_of_disjoint hdisj_LU]
  have hcard_LU : L.card = U.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hL
      dsimp only [L, U, S] at hL ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hL ⊢
      exact ⟨⟨⟨hL.1.1.2, hL.1.1.1⟩, isSol_symm hL.1.2⟩, hL.2⟩
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      injection heq with h1 h2
      exact Prod.ext h2 h1
    · rintro ⟨p, q⟩ hU
      refine ⟨(q, p), ?_, rfl⟩
      dsimp only [L, U, S] at hU ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hU ⊢
      exact ⟨⟨⟨hU.1.1.2, hU.1.1.1⟩, isSol_symm hU.1.2⟩, hU.2⟩
  have hcard_D : D.card = ((Finset.Ico 1 t).filter (fun p => OMA.S_oeis_a355814.IsSol t p p)).card := by
    symm
    refine Finset.card_bij (fun p _ => (p, p)) ?_ ?_ ?_
    · intro p hp
      dsimp only [D, S] at hp ⊢
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1, hp.1⟩, hp.2⟩, trivial⟩
    · intro p₁ _ p₂ _ heq
      injection heq
    · rintro ⟨p, q⟩ hD
      dsimp only [D, S] at hD
      simp only [Finset.mem_filter, Finset.mem_product] at hD
      rcases hD with ⟨⟨⟨hp, _⟩, hsol⟩, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hsol⟩, rfl⟩
  rw [hcard_S, hcard_LU, hcard_D]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m - L.card, by omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + L.card, by omega⟩

private lemma diag_isSol_iff {t p : ℕ} (hp1 : 1 ≤ p) (hpt : p < t) :
    OMA.S_oeis_a355814.IsSol t p p ↔
      ∃ r : ℕ, 0 < r ∧ r < 2 * t ∧ r ^ 2 + p ^ 2 = 2 * t ^ 2 ∧ r ∣ p * t := by
  have hp_pos : 0 < p := by omega
  have ht_pos : 0 < t := by omega
  constructor
  · rintro ⟨s, hs, heq⟩
    have hs_ne : (s : ℚ) ≠ 0 := by positivity
    have ht_ne : (t : ℚ) ≠ 0 := by positivity
    have hp_ne : (p : ℚ) ≠ 0 := by positivity
    have hmul_q : ((p : ℚ) ^ 2 * ((t : ℚ) ^ 2 + (s : ℚ) ^ 2)) = 2 * (s : ℚ) ^ 2 * (t : ℚ) ^ 2 := by
      have hclear := congrArg (fun v : ℚ => (s : ℚ) ^ 2 * (t : ℚ) ^ 2 * (p : ℚ) ^ 2 * v) heq
      field_simp [hs_ne, ht_ne, hp_ne] at hclear
      linarith
    have hmul_nat : p ^ 2 * (t ^ 2 + s ^ 2) = 2 * s ^ 2 * t ^ 2 := by exact_mod_cast hmul_q
    have hp2_lt : p ^ 2 < 2 * t ^ 2 := by nlinarith
    have hsub_nat : s ^ 2 * (2 * t ^ 2 - p ^ 2) = (p * t) ^ 2 := by
      have hle : p ^ 2 ≤ 2 * t ^ 2 := le_of_lt hp2_lt
      zify [hle] at hmul_nat ⊢
      linarith
    obtain ⟨g, s₁, r, hg_pos, hcop, hs_eq, hpt_eq⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (p * t) hs)
    have hpt_pos : 0 < p * t := Nat.mul_pos hp_pos ht_pos
    have hr_pos : 0 < r := by
      by_contra hr0
      have hrz : r = 0 := by omega
      rw [hrz, zero_mul] at hpt_eq
      omega
    have hcancel : s₁ ^ 2 * (2 * t ^ 2 - p ^ 2) = r ^ 2 := by
      have h1 : g ^ 2 * (s₁ ^ 2 * (2 * t ^ 2 - p ^ 2)) = g ^ 2 * r ^ 2 := by
        calc
          g ^ 2 * (s₁ ^ 2 * (2 * t ^ 2 - p ^ 2)) = (s₁ * g) ^ 2 * (2 * t ^ 2 - p ^ 2) := by ring
          _ = s ^ 2 * (2 * t ^ 2 - p ^ 2) := by rw [← hs_eq]
          _ = (p * t) ^ 2 := hsub_nat
          _ = (r * g) ^ 2 := by rw [hpt_eq]
          _ = g ^ 2 * r ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2) h1
    have hs1_dvd : s₁ ^ 2 ∣ r ^ 2 := ⟨2 * t ^ 2 - p ^ 2, hcancel.symm⟩
    have hs1_eq1 : s₁ ^ 2 = 1 :=
      Nat.eq_one_of_dvd_coprimes (hcop.pow 2 2) (dvd_refl _) hs1_dvd
    rw [hs1_eq1, one_mul] at hcancel
    have hr_sq : r ^ 2 + p ^ 2 = 2 * t ^ 2 := by omega
    have hr_lt : r < 2 * t := by nlinarith
    exact ⟨r, hr_pos, hr_lt, hr_sq, ⟨g, hpt_eq⟩⟩
  · rintro ⟨r, hr_pos, _, hr_sq, ⟨s, hs_eq⟩⟩
    have hs_pos : 0 < s := by
      by_contra hs0
      have hsz : s = 0 := by omega
      rw [hsz, mul_zero] at hs_eq
      nlinarith
    refine ⟨s, hs_pos, ?_⟩
    have hs_ne : (s : ℚ) ≠ 0 := by positivity
    have ht_ne : (t : ℚ) ≠ 0 := by positivity
    have hp_ne : (p : ℚ) ≠ 0 := by positivity
    have hpoly : (p : ℚ) ^ 2 * ((t : ℚ) ^ 2 + (s : ℚ) ^ 2) = 2 * (s : ℚ) ^ 2 * (t : ℚ) ^ 2 := by
      have hrs_q : (r : ℚ) * (s : ℚ) = (p : ℚ) * (t : ℚ) := by exact_mod_cast hs_eq.symm
      have hr2_q : (r : ℚ) ^ 2 + (p : ℚ) ^ 2 = 2 * (t : ℚ) ^ 2 := by exact_mod_cast hr_sq
      calc
        (p : ℚ) ^ 2 * ((t : ℚ) ^ 2 + (s : ℚ) ^ 2)
            = ((p : ℚ) * (t : ℚ)) ^ 2 + (p : ℚ) ^ 2 * (s : ℚ) ^ 2 := by ring
        _ = ((r : ℚ) * (s : ℚ)) ^ 2 + (p : ℚ) ^ 2 * (s : ℚ) ^ 2 := by rw [hrs_q]
        _ = (s : ℚ) ^ 2 * ((r : ℚ) ^ 2 + (p : ℚ) ^ 2) := by ring
        _ = (s : ℚ) ^ 2 * (2 * (t : ℚ) ^ 2) := by rw [hr2_q]
        _ = 2 * (s : ℚ) ^ 2 * (t : ℚ) ^ 2 := by ring
    field_simp [hs_ne, ht_ne, hp_ne]
    linarith

private def hasDiagBool (t : ℕ) : Bool :=
  (List.range t).any fun p =>
    decide (1 ≤ p) &&
      (List.range (2 * t)).any fun r =>
        decide (0 < r ∧ r ^ 2 + p ^ 2 = 2 * t ^ 2 ∧ r ∣ p * t)

private lemma no_diag_lt_35 :
    ∀ t ∈ List.range 35, hasDiagBool t = false := by
  decide

private lemma not_odd_numSols_lt_35 {t : ℕ} (ht : t < 35) :
    ¬ Odd (OMA.S_oeis_a355814.numSols t) := by
  classical
  rw [odd_numSols_iff_odd_diag]
  intro hodd
  have hpos : 0 < (diagFinset t).card := by
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  unfold diagFinset at hp
  rw [Finset.mem_filter, Finset.mem_Ico] at hp
  obtain ⟨r, hr0, hr_lt, hr_sq, hr_dvd⟩ := (diag_isSol_iff hp.1.1 hp.1.2).mp hp.2
  have htrue : hasDiagBool t = true := by
    unfold hasDiagBool
    rw [List.any_eq_true]
    refine ⟨p, List.mem_range.mpr hp.1.2, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨hp.1.1, ⟨r, List.mem_range.mpr hr_lt, decide_eq_true ⟨hr0, hr_sq, hr_dvd⟩⟩⟩
  have hfalse := no_diag_lt_35 t (List.mem_range.mpr ht)
  rw [hfalse] at htrue
  contradiction

private lemma isSol_35_7_7 : OMA.S_oeis_a355814.IsSol 35 7 7 := by
  rw [diag_isSol_iff (by omega) (by omega)]
  exact ⟨49, by omega, by omega, by norm_num, ⟨5, by norm_num⟩⟩

private lemma main_from_hyps
    (h1 : ∀ n t : ℕ, Odd n → 36 ≤ t →
      IsLeast {u : ℕ | 1 ≤ u ∧ OMA.S_oeis_a355814.numSols u = n} t → 5 ∣ t)
    (h2 : ∀ n t : ℕ, Odd n → 36 ≤ t →
      IsLeast {u : ℕ | 1 ≤ u ∧ OMA.S_oeis_a355814.numSols u = n} t → 7 ∣ t) :
    type_of% @OMA.S_oeis_a355814.main := by
  intro n t hn hleast
  have ht_mem := hleast.1
  have hodd_t : Odd (OMA.S_oeis_a355814.numSols t) := by
    rw [ht_mem.2]
    exact hn
  have ht35 : 35 ≤ t := by
    by_contra hlt
    exact not_odd_numSols_lt_35 (by omega) hodd_t
  rcases eq_or_lt_of_le ht35 with rfl | ht_gt
  · exact dvd_refl 35
  · have ht36 : 36 ≤ t := by omega
    have h5 : 5 ∣ t := h1 n t hn ht36 hleast
    have h7 : 7 ∣ t := h2 n t hn ht36 hleast
    have hcop : Nat.Coprime 5 7 := by decide
    have h35 : 5 * 7 ∣ t := hcop.mul_dvd_of_dvd_of_dvd h5 h7
    simpa using h35

namespace OMA.R_oeis_a355814_R1

/-- 5-adic divisibility (from the hypotenuse factor 5 in 1^2 + 7^2 = 2 * 5^2) for least odd-count witnesses t ≥ 36. -/
def H1 : Prop :=
  ∀ n t : ℕ, Odd n → 36 ≤ t →
    IsLeast {u : ℕ | 1 ≤ u ∧ OMA.S_oeis_a355814.numSols u = n} t → 5 ∣ t

/-- 7-adic divisibility (from the leg factor 7 in 1^2 + 7^2 = 2 * 5^2) for least odd-count witnesses t ≥ 36. -/
def H2 : Prop :=
  ∀ n t : ℕ, Odd n → 36 ≤ t →
    IsLeast {u : ℕ | 1 ≤ u ∧ OMA.S_oeis_a355814.numSols u = n} t → 7 ∣ t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355814.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a355814.main) :
    H1 ∧ H2 := by
  have _hscale := @numSols_le_numSols_mul
  have _h35 := @isSol_35_7_7
  refine ⟨?_, ?_⟩
  · intro n t hn _ hleast
    exact dvd_trans ⟨7, by norm_num⟩ (hmain n t hn hleast)
  · intro n t hn _ hleast
    exact dvd_trans ⟨5, by norm_num⟩ (hmain n t hn hleast)

end OMA.R_oeis_a355814_R1
