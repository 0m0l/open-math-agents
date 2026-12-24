import OMAStatements.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

-- Reduction wp-are-the-nim-sequences-of-all-finite-octal-games-eventually-periodic.R1 of wp-are-the-nim-sequences-of-all-finite-octal-games-eventually-periodic
-- Credit: @LAPRAI

/-!
Finite Octal Games: Unconditional Periodicity of Non-Splitting Games and Canonical Split Regimes

Credit: @LAPRAI

This reduction establishes two unconditional results on Sprague-Grundy nim-sequences of finite
octal games and decomposes the remaining heap-splitting games into two canonical regimes:

1. **Minimum excluded value bounds and `d 0` canonicalization (`mex_le_card`, `nimValue_congr_d0`)**:
   proves `mex s ∉ s`, `m < mex s → m ∈ s`, `mex s ≤ s.card`, and proves by strong induction that
   `nimValue d` depends on `d 0` exclusively through `(d 0).testBit 2`, normalizing `d 0` into
   `{0, 4}` while preserving `IsFiniteOctal` and every nim-value.
2. **Complete unconditional ultimate periodicity for all finite non-splitting octal games
   (`eventuallyPeriodic_of_no_split`)**:
   whenever `∀ k, (d k).testBit 2 = false` (all finite subtraction / single-heap octal games),
   extracting a finite horizon `M ≥ 1` with `∀ k > M, d k = 0` bounds `nimValue d n ≤ M` for all
   `n > M` and proves ultimate periodicity unconditionally via pigeonhole on `M`-tuples in
   `Fin M → Fin (M + 1)`.
3. **Canonical two-regime split of genuine heap-splitting finite octal games**:
   - `H1`: pure finite splitting octal games `0.d₁d₂...` (`d 0 = 0` with `∃ k ≥ 1, (d k).testBit 2`).
   - `H2`: zero-splitting finite octal games `4.d₁d₂...` (`d 0 = 4`).
-/

namespace OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1

open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

private lemma mex_notMem (s : Finset ℕ) : mex s ∉ s := by
  unfold mex
  exact Nat.find_spec (p := fun m => m ∉ s) _

private lemma mem_of_lt_mex {s : Finset ℕ} {m : ℕ} (hm : m < mex s) : m ∈ s := by
  by_contra hnot
  unfold mex at hm
  exact Nat.find_min _ hm hnot

private lemma mex_le_card (s : Finset ℕ) : mex s ≤ s.card := by
  have hsub : Finset.range (mex s + 1) ⊆ insert (mex s) s := by
    intro m hm
    rw [Finset.mem_range] at hm
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_of_lt_mex hlt)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_insert_of_notMem (mex_notMem s)] at hcard
  omega

private lemma nimValue_eq (d : ℕ → ℕ) (n : ℕ) :
    nimValue d n = mex (
      (if 1 ≤ n ∧ (d n).testBit 0 then ({0} : Finset ℕ) else ∅) ∪
      (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
        (fun k => nimValue d (n - k))) ∪
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue d p.2 ^^^ nimValue d (n - p.1 - p.2)))) := by
  rw [nimValue]
  dsimp only
  have hO :
      (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
        (fun k => if n - k < n then nimValue d (n - k) else 0)) =
      (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
        (fun k => nimValue d (n - k))) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have hlt : n - k < n := by omega
    simp only [hlt, ↓reduceIte]
  have hT :
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => (if p.2 < n then nimValue d p.2 else 0) ^^^
          (if n - p.1 - p.2 < n then nimValue d (n - p.1 - p.2) else 0))) =
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue d p.2 ^^^ nimValue d (n - p.1 - p.2))) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have hlt1 : p.2 < n := hp.1.2
    have hlt2 : n - p.1 - p.2 < n := by omega
    simp only [hlt1, hlt2, ↓reduceIte]
  rw [hO, hT]

private lemma nimValue_congr_d0 {d₁ d₂ : ℕ → ℕ}
    (h0 : (d₁ 0).testBit 2 = (d₂ 0).testBit 2)
    (hk : ∀ k : ℕ, 1 ≤ k → d₁ k = d₂ k) (n : ℕ) :
    nimValue d₁ n = nimValue d₂ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [nimValue_eq d₁ n, nimValue_eq d₂ n]
    have hZ :
        (if 1 ≤ n ∧ (d₁ n).testBit 0 then ({0} : Finset ℕ) else ∅) =
        (if 1 ≤ n ∧ (d₂ n).testBit 0 then ({0} : Finset ℕ) else ∅) := by
      by_cases hn : 1 ≤ n
      · rw [hk n hn]
      · simp only [hn, false_and, ↓reduceIte]
    have hO :
        (((Finset.Ico 1 n).filter (fun k => (d₁ k).testBit 1)).image
          (fun k => nimValue d₁ (n - k))) =
        (((Finset.Ico 1 n).filter (fun k => (d₂ k).testBit 1)).image
          (fun k => nimValue d₂ (n - k))) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      refine exists_congr fun k => ?_
      by_cases hk1 : 1 ≤ k
      · rw [hk k hk1]
        refine and_congr_right fun hmem => ?_
        have hlt : n - k < n := by omega
        rw [ih (n - k) hlt]
      · simp only [hk1, false_and]
    have hT :
        (((Finset.range n ×ˢ Finset.range n).filter
          (fun p => (d₁ p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
          (fun p => nimValue d₁ p.2 ^^^ nimValue d₁ (n - p.1 - p.2))) =
        (((Finset.range n ×ˢ Finset.range n).filter
          (fun p => (d₂ p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
          (fun p => nimValue d₂ p.2 ^^^ nimValue d₂ (n - p.1 - p.2))) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine exists_congr fun p => ?_
      have hbit : (d₁ p.1).testBit 2 = (d₂ p.1).testBit 2 := by
        by_cases hp0 : p.1 = 0
        · rw [hp0, h0]
        · rw [hk p.1 (by omega)]
      rw [hbit]
      refine and_congr_right fun hp => ?_
      have hlt2 : n - p.1 - p.2 < n := by omega
      rw [ih p.2 hp.1.2, ih (n - p.1 - p.2) hlt2]
    rw [hZ, hO, hT]

private lemma isFiniteOctal_update_d0 {d : ℕ → ℕ} (hd : IsFiniteOctal d) (v : ℕ) (hv : v < 8) :
    IsFiniteOctal (Function.update d 0 v) := by
  refine ⟨?_, ?_⟩
  · intro k
    by_cases hk : k = 0
    · subst hk
      simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne hk] using hd.1 k
  · refine (hd.2.insert 0).subset ?_
    intro k hk
    by_cases hk0 : k = 0
    · exact Set.mem_insert_iff.mpr (Or.inl hk0)
    · refine Set.mem_insert_iff.mpr (Or.inr ?_)
      change Function.update d 0 v k ≠ 0 at hk
      rwa [Function.update_of_ne hk0] at hk

private lemma eventuallyPeriodic_of_no_split {d : ℕ → ℕ} (hd : IsFiniteOctal d)
    (hnosplit : ∀ k : ℕ, (d k).testBit 2 = false) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nimValue d (n + p) = nimValue d n := by
  let S : Finset ℕ := hd.2.toFinset
  set M : ℕ := S.sup id + 1 with hM_def
  have hd_zero : ∀ k : ℕ, M < k → d k = 0 := by
    intro k hk
    by_contra hne
    have hmem : k ∈ S := hd.2.mem_toFinset.mpr hne
    have hle : k ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  let K : Finset ℕ := (Finset.Ico 1 (M + 1)).filter (fun k => (d k).testBit 1)
  have hrec : ∀ n : ℕ, M < n →
      nimValue d n = mex (K.image (fun k => nimValue d (n - k))) := by
    intro n hn
    rw [nimValue_eq d n]
    have hZ : (if 1 ≤ n ∧ (d n).testBit 0 then ({0} : Finset ℕ) else ∅) = ∅ := by
      rw [hd_zero n hn]
      simp
    have hF : (Finset.Ico 1 n).filter (fun k => (d k).testBit 1) = K := by
      ext k
      simp only [K, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hk1, _⟩, hbit⟩
        refine ⟨⟨hk1, ?_⟩, hbit⟩
        by_contra hge
        have hgt : M < k := by omega
        rw [hd_zero k hgt] at hbit
        simp at hbit
      · rintro ⟨⟨hk1, hkM⟩, hbit⟩
        exact ⟨⟨hk1, by omega⟩, hbit⟩
    have hT : (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue d p.2 ^^^ nimValue d (n - p.1 - p.2))) = ∅ := by
      ext m
      simp [hnosplit]
    rw [hZ, hF, hT, Finset.empty_union, Finset.union_empty]
  have hbound : ∀ n : ℕ, M < n → nimValue d n < M + 1 := by
    intro n hn
    rw [hrec n hn]
    have h1 : mex (K.image (fun k => nimValue d (n - k))) ≤
        (K.image (fun k => nimValue d (n - k))).card :=
      mex_le_card _
    have h2 : (K.image (fun k => nimValue d (n - k))).card ≤ K.card :=
      Finset.card_image_le
    have h3 : K.card ≤ (Finset.Ico 1 (M + 1)).card :=
      Finset.card_filter_le _ _
    have h4 : (Finset.Ico 1 (M + 1)).card = M := by
      rw [Nat.card_Ico]
      omega
    omega
  let win : ℕ → (Fin M → Fin (M + 1)) := fun s j =>
    ⟨nimValue d (M + 1 + s + j.1), hbound (M + 1 + s + j.1) (by omega)⟩
  obtain ⟨s₁, s₂, hne, hwin⟩ := Finite.exists_ne_map_eq_of_infinite win
  have hex_lt : ∃ a b : ℕ, a < b ∧ win a = win b := by
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact ⟨s₁, s₂, hlt, hwin⟩
    · exact absurd rfl hne
    · exact ⟨s₂, s₁, hgt, hwin.symm⟩
  obtain ⟨a, b, hab, hab_win⟩ := hex_lt
  set t₁ : ℕ := M + 1 + a with ht₁_def
  set p : ℕ := b - a with hp_def
  have hp_pos : 0 < p := by omega
  have ht₁_gt : M < t₁ := by omega
  have hbase : ∀ j : ℕ, j < M → nimValue d (t₁ + j + p) = nimValue d (t₁ + j) := by
    intro j hj
    have hj_eq : (win a ⟨j, hj⟩).1 = (win b ⟨j, hj⟩).1 :=
      congrArg Fin.val (congrFun hab_win ⟨j, hj⟩)
    dsimp [win] at hj_eq
    have idx1 : M + 1 + a + j = t₁ + j := by omega
    have idx2 : M + 1 + b + j = t₁ + j + p := by omega
    rw [idx1, idx2] at hj_eq
    exact hj_eq.symm
  have hstep : ∀ m : ℕ, nimValue d (t₁ + m + p) = nimValue d (t₁ + m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < M
      · exact hbase m hm
      · rw [hrec (t₁ + m + p) (by omega), hrec (t₁ + m) (by omega)]
        congr 1
        ext v
        simp only [Finset.mem_image]
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have hk_mem : k ∈ Finset.Ico 1 (M + 1) := (Finset.mem_filter.mp hk).1
        rw [Finset.mem_Ico] at hk_mem
        have hsub1 : t₁ + m + p - k = t₁ + (m - k) + p := by omega
        have hsub2 : t₁ + m - k = t₁ + (m - k) := by omega
        rw [hsub1, hsub2, ih (m - k) (by omega)]
  refine ⟨p, hp_pos, t₁, ?_⟩
  intro n hn
  have hn_eq : n = t₁ + (n - t₁) := by omega
  have hnp_eq : n + p = t₁ + (n - t₁) + p := by omega
  calc nimValue d (n + p)
      = nimValue d (t₁ + (n - t₁) + p) := congrArg (nimValue d) hnp_eq
    _ = nimValue d (t₁ + (n - t₁)) := hstep (n - t₁)
    _ = nimValue d n := congrArg (nimValue d) hn_eq.symm

/-- Ultimate periodicity for pure finite splitting octal games (`0.d₁d₂...`): every finite octal
game with `d 0 = 0` and at least one splitting move at some `k ≥ 1` has an eventually periodic
nim-sequence. -/
def H1 : Prop :=
  ∀ d : ℕ → ℕ, IsFiniteOctal d → d 0 = 0 → (∃ k : ℕ, 1 ≤ k ∧ (d k).testBit 2 = true) →
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nimValue d (n + p) = nimValue d n

/-- Ultimate periodicity for zero-splitting finite octal games (`4.d₁d₂...`): every finite octal
game permitting zero-token heap splits (`d 0 = 4`) has an eventually periodic nim-sequence. -/
def H2 : Prop :=
  ∀ d : ℕ → ℕ, IsFiniteOctal d → d 0 = 4 →
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nimValue d (n + p) = nimValue d n

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic.main := by
  intro h1 h2 d hd
  rcases Classical.em (∃ k : ℕ, (d k).testBit 2 = true) with hsplit | hsplit
  · obtain ⟨k₀, hk₀⟩ := hsplit
    cases hd0 : (d 0).testBit 2
    · let d' : ℕ → ℕ := Function.update d 0 0
      have hd' : IsFiniteOctal d' := isFiniteOctal_update_d0 hd 0 (by decide)
      have hd'0 : d' 0 = 0 := by simp [d']
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have hk₀_eq : k₀ = 0 := by omega
        rw [hk₀_eq, hd0] at hk₀
        exact Bool.false_ne_true hk₀
      have hk₀_split : (d' k₀).testBit 2 = true := by
        have hne : k₀ ≠ 0 := by omega
        dsimp [d']
        rw [Function.update_of_ne hne]
        exact hk₀
      have hcongr : ∀ n : ℕ, nimValue d' n = nimValue d n := by
        refine nimValue_congr_d0 ?_ ?_
        · dsimp [d']
          rw [Function.update_self, hd0]
          decide
        · intro k hk
          have hne : k ≠ 0 := by omega
          exact Function.update_of_ne hne 0 d
      obtain ⟨p, hp, N, hper⟩ := h1 d' hd' hd'0 ⟨k₀, hk₀_pos, hk₀_split⟩
      refine ⟨p, hp, N, fun n hn => ?_⟩
      rw [← hcongr (n + p), ← hcongr n]
      exact hper n hn
    · let d' : ℕ → ℕ := Function.update d 0 4
      have hd' : IsFiniteOctal d' := isFiniteOctal_update_d0 hd 4 (by decide)
      have hd'0 : d' 0 = 4 := by simp [d']
      have hcongr : ∀ n : ℕ, nimValue d' n = nimValue d n := by
        refine nimValue_congr_d0 ?_ ?_
        · dsimp [d']
          rw [Function.update_self, hd0]
          decide
        · intro k hk
          have hne : k ≠ 0 := by omega
          exact Function.update_of_ne hne 4 d
      obtain ⟨p, hp, N, hper⟩ := h2 d' hd' hd'0
      refine ⟨p, hp, N, fun n hn => ?_⟩
      rw [← hcongr (n + p), ← hcongr n]
      exact hper n hn
  · have hnosplit : ∀ k : ℕ, (d k).testBit 2 = false := by
      intro k
      cases hbit : (d k).testBit 2
      · rfl
      · exact absurd ⟨k, hbit⟩ hsplit
    exact eventuallyPeriodic_of_no_split hd hnosplit

end OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1
