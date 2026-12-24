import OMAReductions.R_arxiv_1811_12857_R1

-- Proof of step H1 of arxiv-1811.12857.R1: MacMahon factorization for the A_{n-1}
-- cyclic orbifold family (one zero weight, opposite generators a and -a).
-- Proved via the Pak-Fomin local toggle bijection (tropical RSK) between plane
-- partitions and finitely supported N x N matrices, preserving all diagonal sums.
-- Credit: @dynamicwebpaige

namespace OMA.P_arxiv_1811_12857_R1_H1

open OMA.S_arxiv_1811_12857

/-! ### Part 1: Local Pak-Fomin toggle -/

/-- Horizontal-strip interlacing `μ ≺ ν` on sequences `ℕ → ℕ`. -/
def Interlaces (μ ν : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ν (k + 1) ≤ μ k ∧ μ k ≤ ν k

theorem interlaces_zero_zero : Interlaces (fun _ => 0) (fun _ => 0) :=
  fun _ => ⟨le_rfl, le_rfl⟩

theorem interlaces_zero_right {μ : ℕ → ℕ} (h : Interlaces μ (fun _ => 0)) :
    μ = fun _ => 0 := by
  funext k
  have hk : μ k ≤ 0 := (h k).2
  omega

/-- Local Pak-Fomin toggle producing the top-left partition `T` from `(a, L, R, B)`. -/
def toggle (a : ℕ) (L R B : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (L 0) (R 0) + a
  | k + 1 => max (L (k + 1)) (R (k + 1)) + min (L k) (R k) - B k

/-- Inverse toggle: recovers the matrix entry `a` from `(T, L, R)`. -/
def invToggleA (T L R : ℕ → ℕ) : ℕ :=
  T 0 - max (L 0) (R 0)

/-- Inverse toggle: recovers the bottom-right partition `B` from `(T, L, R)`. -/
def invToggleB (T L R : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (L (k + 1)) (R (k + 1)) + min (L k) (R k) - T (k + 1)

theorem toggle_zero :
    toggle 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext k
  cases k <;> rfl

theorem invToggleA_zero :
    invToggleA (fun _ => 0) (fun _ => 0) (fun _ => 0) = 0 := rfl

theorem invToggleB_zero :
    invToggleB (fun _ => 0) (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext k
  rfl

theorem toggle_interlaces_left {L R B : ℕ → ℕ} (hBL : Interlaces B L) (hBR : Interlaces B R)
    (a : ℕ) : Interlaces L (toggle a L R B) := by
  intro k
  cases k with
  | zero =>
    have h0L := hBL 0
    have h0R := hBR 0
    simp only [toggle]
    omega
  | succ m =>
    have hmL := hBL m
    have hmR := hBR m
    have h1L := hBL (m + 1)
    have h1R := hBR (m + 1)
    simp only [toggle]
    omega

theorem toggle_interlaces_right {L R B : ℕ → ℕ} (hBL : Interlaces B L) (hBR : Interlaces B R)
    (a : ℕ) : Interlaces R (toggle a L R B) := by
  intro k
  cases k with
  | zero =>
    have h0L := hBL 0
    have h0R := hBR 0
    simp only [toggle]
    omega
  | succ m =>
    have hmL := hBL m
    have hmR := hBR m
    have h1L := hBL (m + 1)
    have h1R := hBR (m + 1)
    simp only [toggle]
    omega

theorem invToggleB_interlaces_left {T L R : ℕ → ℕ} (hLT : Interlaces L T) (hRT : Interlaces R T) :
    Interlaces (invToggleB T L R) L := by
  intro k
  have hkL := hLT k
  have hkR := hRT k
  have h1L := hLT (k + 1)
  have h1R := hRT (k + 1)
  simp only [invToggleB]
  omega

theorem invToggleB_interlaces_right {T L R : ℕ → ℕ} (hLT : Interlaces L T) (hRT : Interlaces R T) :
    Interlaces (invToggleB T L R) R := by
  intro k
  have hkL := hLT k
  have hkR := hRT k
  have h1L := hLT (k + 1)
  have h1R := hRT (k + 1)
  simp only [invToggleB]
  omega

theorem invToggleA_toggle (a : ℕ) (L R B : ℕ → ℕ) :
    invToggleA (toggle a L R B) L R = a := by
  simp [invToggleA, toggle]

theorem invToggleB_toggle {L R B : ℕ → ℕ} (hBL : Interlaces B L) (hBR : Interlaces B R) (a : ℕ) :
    invToggleB (toggle a L R B) L R = B := by
  funext k
  have hkL := hBL k
  have hkR := hBR k
  simp only [invToggleB, toggle]
  omega

theorem toggle_invToggle {T L R : ℕ → ℕ} (hLT : Interlaces L T) (hRT : Interlaces R T) :
    toggle (invToggleA T L R) L R (invToggleB T L R) = T := by
  funext k
  cases k with
  | zero =>
    have h0L := hLT 0
    have h0R := hRT 0
    simp only [toggle, invToggleA]
    omega
  | succ m =>
    have hmL := hLT m
    have hmR := hRT m
    have h1L := hLT (m + 1)
    have h1R := hRT (m + 1)
    simp only [toggle, invToggleB]
    omega

/-- Finite-range weight identity for a single toggle step. -/
theorem toggle_sum_eq {L R B : ℕ → ℕ} (hBL : Interlaces B L) (hBR : Interlaces B R)
    (a M : ℕ) (hLM : L M = 0) (hRM : R M = 0) :
    (∑ k ∈ Finset.range (M + 1), toggle a L R B k) + (∑ k ∈ Finset.range M, B k) =
      a + (∑ k ∈ Finset.range M, L k) + (∑ k ∈ Finset.range M, R k) := by
  rw [Finset.sum_range_succ', add_right_comm, ← Finset.sum_add_distrib]
  have hpair :
      ∑ k ∈ Finset.range M, (toggle a L R B (k + 1) + B k) =
        (∑ k ∈ Finset.range M, max (L (k + 1)) (R (k + 1))) +
          ∑ k ∈ Finset.range M, min (L k) (R k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkL := hBL k
    have hkR := hBR k
    simp only [toggle]
    omega
  rw [hpair]
  have hmax :
      (∑ k ∈ Finset.range M, max (L (k + 1)) (R (k + 1))) + max (L 0) (R 0) =
        ∑ k ∈ Finset.range M, max (L k) (R k) := by
    have h1 :
        ∑ k ∈ Finset.range (M + 1), max (L k) (R k) =
          (∑ k ∈ Finset.range M, max (L (k + 1)) (R (k + 1))) + max (L 0) (R 0) :=
      Finset.sum_range_succ' (fun k => max (L k) (R k)) M
    have h2 :
        ∑ k ∈ Finset.range (M + 1), max (L k) (R k) =
          (∑ k ∈ Finset.range M, max (L k) (R k)) + max (L M) (R M) :=
      Finset.sum_range_succ (fun k => max (L k) (R k)) M
    rw [hLM, hRM, max_self, add_zero] at h2
    omega
  have hmaxmin :
      (∑ k ∈ Finset.range M, max (L k) (R k)) + (∑ k ∈ Finset.range M, min (L k) (R k)) =
        (∑ k ∈ Finset.range M, L k) + (∑ k ∈ Finset.range M, R k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    omega
  simp only [toggle]
  omega

/-- Total weight (sum of parts) of a finitely supported sequence `ℕ → ℕ`. -/
noncomputable def weight (f : ℕ → ℕ) : ℕ :=
  ∑' k : ℕ, f k

theorem weight_eq_sum {f : ℕ → ℕ} {M : ℕ} (hM : ∀ k, M ≤ k → f k = 0) :
    weight f = ∑ k ∈ Finset.range M, f k := by
  unfold weight
  rw [tsum_eq_sum (s := Finset.range M)]
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  exact hM k hk

theorem weight_zero : weight (fun _ => 0) = 0 := by
  simp [weight]

theorem weight_toggle {L R B : ℕ → ℕ} (hBL : Interlaces B L) (hBR : Interlaces B R)
    (a M : ℕ) (hLM : ∀ k, M ≤ k → L k = 0) (hRM : ∀ k, M ≤ k → R k = 0) :
    weight (toggle a L R B) + weight B = a + weight L + weight R := by
  have hBM : ∀ k, M ≤ k → B k = 0 := fun k hk => by
    have := (hBL k).2
    have := hLM k hk
    omega
  have hTM : ∀ k, M + 1 ≤ k → toggle a L R B k = 0 := fun k hk => by
    cases k with
    | zero => omega
    | succ m =>
      have h1 := (toggle_interlaces_left hBL hBR a m).1
      have h2 := hLM m (by omega)
      omega
  rw [weight_eq_sum hTM, weight_eq_sum hBM, weight_eq_sum hLM, weight_eq_sum hRM]
  exact toggle_sum_eq hBL hBR a M (hLM M le_rfl) (hRM M le_rfl)

/-! ### Part 2: Global Pak-Fomin grid bijection -/

/-- Structural-recursion core for constructing the partition grid backwards from `(N, N)`. -/
def gridAux (A : ℕ × ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _ => fun _ => 0
  | dr + 1, ds =>
      match ds with
      | 0 => fun _ => 0
      | ds + 1 =>
          toggle (A (N - (dr + 1), N - (ds + 1)))
            (gridAux A N dr (ds + 1))
            (gridAux A N (dr + 1) ds)
            (gridAux A N dr ds)

@[simp] theorem gridAux_zero_left (A : ℕ × ℕ → ℕ) (N ds : ℕ) :
    gridAux A N 0 ds = fun _ => 0 := by
  rw [gridAux]

@[simp] theorem gridAux_zero_right (A : ℕ × ℕ → ℕ) (N dr : ℕ) :
    gridAux A N dr 0 = fun _ => 0 := by
  cases dr <;> rw [gridAux]

@[simp] theorem gridAux_succ_succ (A : ℕ × ℕ → ℕ) (N dr ds : ℕ) :
    gridAux A N (dr + 1) (ds + 1) =
      toggle (A (N - (dr + 1), N - (ds + 1)))
        (gridAux A N dr (ds + 1))
        (gridAux A N (dr + 1) ds)
        (gridAux A N dr ds) := by
  rw [gridAux]

theorem gridAux_interlaces (A : ℕ × ℕ → ℕ) (N : ℕ) :
    ∀ dr ds : ℕ,
      Interlaces (gridAux A N dr ds) (gridAux A N (dr + 1) ds) ∧
      Interlaces (gridAux A N dr ds) (gridAux A N dr (ds + 1)) := by
  intro dr
  induction dr with
  | zero =>
    intro ds
    induction ds with
    | zero =>
      simp only [gridAux_zero_left, gridAux_zero_right]
      exact ⟨interlaces_zero_zero, interlaces_zero_zero⟩
    | succ ds ih =>
      refine ⟨?_, ?_⟩
      · rw [gridAux_succ_succ]
        exact toggle_interlaces_left ih.2 ih.1 _
      · simp only [gridAux_zero_left]
        exact interlaces_zero_zero
  | succ dr ihdr =>
    intro ds
    induction ds with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [gridAux_zero_right]
        exact interlaces_zero_zero
      · rw [gridAux_succ_succ]
        exact toggle_interlaces_right (ihdr 0).2 (ihdr 0).1 _
    | succ ds ihds =>
      refine ⟨?_, ?_⟩
      · rw [gridAux_succ_succ A N (dr + 1) ds]
        exact toggle_interlaces_left ihds.2 ihds.1 _
      · rw [gridAux_succ_succ A N dr (ds + 1)]
        exact toggle_interlaces_right (ihdr (ds + 1)).2 (ihdr (ds + 1)).1 _

theorem gridAux_vanish (A : ℕ × ℕ → ℕ) (N : ℕ) :
    ∀ dr ds k : ℕ, dr + ds ≤ k → gridAux A N dr ds k = 0 := by
  intro dr
  induction dr with
  | zero => intro ds k _; simp
  | succ dr ihdr =>
    intro ds
    cases ds with
    | zero => intro k _; simp
    | succ ds =>
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        have hint := (gridAux_interlaces A N dr (ds + 1)).1 m
        have hprev := ihdr (ds + 1) m (by omega)
        have hle := hint.1
        omega

theorem weight_gridAux (A : ℕ × ℕ → ℕ) (N : ℕ) :
    ∀ dr ds : ℕ, dr ≤ N → ds ≤ N →
      weight (gridAux A N dr ds) =
        ∑ r ∈ Finset.Ico (N - dr) N, ∑ s ∈ Finset.Ico (N - ds) N, A (r, s) := by
  intro dr
  induction dr with
  | zero =>
    intro ds _ _
    simp [weight_zero]
  | succ dr ihdr =>
    intro ds hdr hds
    induction ds with
    | zero =>
      simp [weight_zero]
    | succ ds ihds =>
      have hBL := (gridAux_interlaces A N dr ds).2
      have hBR := (gridAux_interlaces A N dr ds).1
      have hLM : ∀ k, dr + ds + 1 ≤ k → gridAux A N dr (ds + 1) k = 0 :=
        fun k hk => gridAux_vanish A N dr (ds + 1) k hk
      have hRM : ∀ k, dr + ds + 1 ≤ k → gridAux A N (dr + 1) ds k = 0 :=
        fun k hk => gridAux_vanish A N (dr + 1) ds k (by omega)
      have hwt := weight_toggle hBL hBR (A (N - (dr + 1), N - (ds + 1))) (dr + ds + 1) hLM hRM
      have h0 : weight (gridAux A N dr ds) =
          ∑ r ∈ Finset.Ico (N - dr) N, ∑ s ∈ Finset.Ico (N - ds) N, A (r, s) :=
        ihdr ds (by omega) (by omega)
      have h1 : weight (gridAux A N dr (ds + 1)) =
          ∑ r ∈ Finset.Ico (N - dr) N, ∑ s ∈ Finset.Ico (N - (ds + 1)) N, A (r, s) :=
        ihdr (ds + 1) (by omega) hds
      have h2 : weight (gridAux A N (dr + 1) ds) =
          ∑ r ∈ Finset.Ico (N - (dr + 1)) N, ∑ s ∈ Finset.Ico (N - ds) N, A (r, s) :=
        ihds (by omega)
      have hrlt : N - (dr + 1) < N := by omega
      have hslt : N - (ds + 1) < N := by omega
      have hrsucc : N - (dr + 1) + 1 = N - dr := by omega
      have hssucc : N - (ds + 1) + 1 = N - ds := by omega
      have hsplit_full :
          (∑ r ∈ Finset.Ico (N - (dr + 1)) N, ∑ s ∈ Finset.Ico (N - (ds + 1)) N, A (r, s)) =
            A (N - (dr + 1), N - (ds + 1)) +
              (∑ s ∈ Finset.Ico (N - ds) N, A (N - (dr + 1), s)) +
              ∑ r ∈ Finset.Ico (N - dr) N, ∑ s ∈ Finset.Ico (N - (ds + 1)) N, A (r, s) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hrlt, hrsucc,
          Finset.sum_eq_sum_Ico_succ_bot hslt, hssucc]
      have hsplit_2 :
          (∑ r ∈ Finset.Ico (N - (dr + 1)) N, ∑ s ∈ Finset.Ico (N - ds) N, A (r, s)) =
            (∑ s ∈ Finset.Ico (N - ds) N, A (N - (dr + 1), s)) +
              ∑ r ∈ Finset.Ico (N - dr) N, ∑ s ∈ Finset.Ico (N - ds) N, A (r, s) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hrlt, hrsucc]
      rw [gridAux_succ_succ]
      omega

/-- Partition grid associated to a matrix `A` on the box `[0, N) × [0, N)`. -/
def gridOfMatrix (A : ℕ × ℕ → ℕ) (N : ℕ) (r s : ℕ) : ℕ → ℕ :=
  gridAux A N (N - r) (N - s)

theorem gridOfMatrix_eq_toggle (A : ℕ × ℕ → ℕ) (N r s : ℕ) (hr : r < N) (hs : s < N) :
    gridOfMatrix A N r s =
      toggle (A (r, s))
        (gridOfMatrix A N (r + 1) s)
        (gridOfMatrix A N r (s + 1))
        (gridOfMatrix A N (r + 1) (s + 1)) := by
  unfold gridOfMatrix
  have h1 : N - r = (N - (r + 1)) + 1 := by omega
  have h2 : N - s = (N - (s + 1)) + 1 := by omega
  have h3 : N - ((N - (r + 1)) + 1) = r := by omega
  have h4 : N - ((N - (s + 1)) + 1) = s := by omega
  rw [h1, h2, gridAux_succ_succ, h3, h4]

theorem gridOfMatrix_eq_zero_of_ge_left (A : ℕ × ℕ → ℕ) (N r s : ℕ) (hr : N ≤ r) :
    gridOfMatrix A N r s = fun _ => 0 := by
  unfold gridOfMatrix
  have : N - r = 0 := by omega
  rw [this, gridAux_zero_left]

theorem gridOfMatrix_eq_zero_of_ge_right (A : ℕ × ℕ → ℕ) (N r s : ℕ) (hs : N ≤ s) :
    gridOfMatrix A N r s = fun _ => 0 := by
  unfold gridOfMatrix
  have : N - s = 0 := by omega
  rw [this, gridAux_zero_right]

theorem gridOfMatrix_interlaces_row (A : ℕ × ℕ → ℕ) (N r s : ℕ) :
    Interlaces (gridOfMatrix A N (r + 1) s) (gridOfMatrix A N r s) := by
  by_cases hr : r < N
  · unfold gridOfMatrix
    have h1 : N - r = (N - (r + 1)) + 1 := by omega
    rw [h1]
    exact (gridAux_interlaces A N (N - (r + 1)) (N - s)).1
  · rw [gridOfMatrix_eq_zero_of_ge_left A N (r + 1) s (by omega),
      gridOfMatrix_eq_zero_of_ge_left A N r s (by omega)]
    exact interlaces_zero_zero

theorem gridOfMatrix_interlaces_col (A : ℕ × ℕ → ℕ) (N r s : ℕ) :
    Interlaces (gridOfMatrix A N r (s + 1)) (gridOfMatrix A N r s) := by
  by_cases hs : s < N
  · unfold gridOfMatrix
    have h1 : N - s = (N - (s + 1)) + 1 := by omega
    rw [h1]
    exact (gridAux_interlaces A N (N - r) (N - (s + 1))).2
  · rw [gridOfMatrix_eq_zero_of_ge_right A N r (s + 1) (by omega),
      gridOfMatrix_eq_zero_of_ge_right A N r s (by omega)]
    exact interlaces_zero_zero

theorem weight_gridOfMatrix (A : ℕ × ℕ → ℕ) (N r s : ℕ) :
    weight (gridOfMatrix A N r s) =
      ∑ r' ∈ Finset.Ico r N, ∑ s' ∈ Finset.Ico s N, A (r', s') := by
  by_cases hr : r ≤ N
  · by_cases hs : s ≤ N
    · unfold gridOfMatrix
      rw [weight_gridAux A N (N - r) (N - s) (by omega) (by omega)]
      have h1 : N - (N - r) = r := by omega
      have h2 : N - (N - s) = s := by omega
      rw [h1, h2]
    · rw [gridOfMatrix_eq_zero_of_ge_right A N r s (by omega), weight_zero]
      have hmt : Finset.Ico s N = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hmt]
  · rw [gridOfMatrix_eq_zero_of_ge_left A N r s (by omega), weight_zero]
    have hmt : Finset.Ico r N = ∅ := Finset.Ico_eq_empty (by omega)
    simp [hmt]

theorem gridOfMatrix_zero_outside {A : ℕ × ℕ → ℕ} {N N' : ℕ}
    (hA : ∀ r s, (N ≤ r ∨ N ≤ s) → A (r, s) = 0) :
    ∀ dr ds : ℕ, (N ≤ N' - dr ∨ N ≤ N' - ds) → gridAux A N' dr ds = fun _ => 0 := by
  intro dr
  induction dr with
  | zero => intro ds _; exact gridAux_zero_left _ _ _
  | succ dr ihdr =>
    intro ds h
    induction ds with
    | zero => exact gridAux_zero_right _ _ _
    | succ ds ihds =>
      have hA0 : A (N' - (dr + 1), N' - (ds + 1)) = 0 := hA _ _ h
      have h1 : gridAux A N' dr (ds + 1) = fun _ => 0 := ihdr (ds + 1) (by omega)
      have h2 : gridAux A N' (dr + 1) ds = fun _ => 0 := ihds (by omega)
      have h3 : gridAux A N' dr ds = fun _ => 0 := ihdr ds (by omega)
      rw [gridAux_succ_succ, hA0, h1, h2, h3, toggle_zero]

theorem gridOfMatrix_eq_of_le {A : ℕ × ℕ → ℕ} {N N' : ℕ}
    (hA : ∀ r s, (N ≤ r ∨ N ≤ s) → A (r, s) = 0) (hNN' : N ≤ N') :
    ∀ r s : ℕ, gridOfMatrix A N' r s = gridOfMatrix A N r s := by
  have hout : ∀ r s, (N ≤ r ∨ N ≤ s) → gridOfMatrix A N' r s = fun _ => 0 := by
    intro r s hrs
    by_cases hr : r ≤ N'
    · by_cases hs : s ≤ N'
      · unfold gridOfMatrix
        exact gridOfMatrix_zero_outside hA (N' - r) (N' - s) (by omega)
      · exact gridOfMatrix_eq_zero_of_ge_right A N' r s (by omega)
    · exact gridOfMatrix_eq_zero_of_ge_left A N' r s (by omega)
  have hin : ∀ dr ds : ℕ, dr ≤ N → ds ≤ N →
      gridOfMatrix A N' (N - dr) (N - ds) = gridOfMatrix A N (N - dr) (N - ds) := by
    intro dr
    induction dr with
    | zero =>
      intro ds _ _
      rw [Nat.sub_zero, hout N (N - ds) (Or.inl le_rfl),
        gridOfMatrix_eq_zero_of_ge_left A N N (N - ds) le_rfl]
    | succ dr ihdr =>
      intro ds hdr hds
      induction ds with
      | zero =>
        rw [Nat.sub_zero, hout (N - (dr + 1)) N (Or.inr le_rfl),
          gridOfMatrix_eq_zero_of_ge_right A N (N - (dr + 1)) N le_rfl]
      | succ ds ihds =>
        have hrN : N - (dr + 1) < N := by omega
        have hsN : N - (ds + 1) < N := by omega
        have hr1 : N - (dr + 1) + 1 = N - dr := by omega
        have hs1 : N - (ds + 1) + 1 = N - ds := by omega
        rw [gridOfMatrix_eq_toggle A N' _ _ (by omega) (by omega),
          gridOfMatrix_eq_toggle A N _ _ hrN hsN, hr1, hs1]
        rw [ihdr (ds + 1) (by omega) hds, ihds (by omega), ihdr ds (by omega) (by omega)]
  intro r s
  by_cases hrs : N ≤ r ∨ N ≤ s
  · rw [hout r s hrs]
    rcases hrs with hr | hs
    · exact (gridOfMatrix_eq_zero_of_ge_left A N r s hr).symm
    · exact (gridOfMatrix_eq_zero_of_ge_right A N r s hs).symm
  · push Not at hrs
    have h := hin (N - r) (N - s) (by omega) (by omega)
    have h1 : N - (N - r) = r := by omega
    have h2 : N - (N - s) = s := by omega
    rwa [h1, h2] at h

/-- Bi-infinite interlacing partition sequence with finite diagonal support. -/
def IsValidSeq (seq : ℤ → ℕ → ℕ) : Prop :=
  (∀ s : ℕ, Interlaces (seq ((s + 1 : ℕ) : ℤ)) (seq (s : ℤ))) ∧
  (∀ r : ℕ, Interlaces (seq (-((r + 1 : ℕ) : ℤ))) (seq (-(r : ℤ)))) ∧
  (∃ N : ℕ, ∀ m : ℤ, N ≤ m.natAbs → seq m = fun _ => 0)

/-- Top/left border sequence extracted from a partition grid. -/
def borderOfGrid (Λ : ℕ → ℕ → ℕ → ℕ) (m : ℤ) : ℕ → ℕ :=
  if 0 ≤ m then Λ 0 m.toNat else Λ (-m).toNat 0

theorem borderOfGrid_nonneg (Λ : ℕ → ℕ → ℕ → ℕ) (s : ℕ) :
    borderOfGrid Λ (s : ℤ) = Λ 0 s := by
  simp [borderOfGrid]

theorem borderOfGrid_neg (Λ : ℕ → ℕ → ℕ → ℕ) (r : ℕ) :
    borderOfGrid Λ (-(r : ℤ)) = Λ r 0 := by
  cases r with
  | zero => simp [borderOfGrid]
  | succ r =>
    have hneg : ¬ (0 ≤ -((r + 1 : ℕ) : ℤ)) := by omega
    unfold borderOfGrid
    rw [if_neg hneg]
    congr 1

theorem isValidSeq_borderOfGrid_matrix (A : ℕ × ℕ → ℕ) (N : ℕ) :
    IsValidSeq (borderOfGrid (gridOfMatrix A N)) := by
  refine ⟨?_, ?_, ⟨N, ?_⟩⟩
  · intro s
    rw [borderOfGrid_nonneg, borderOfGrid_nonneg]
    exact gridOfMatrix_interlaces_col A N 0 s
  · intro r
    rw [borderOfGrid_neg, borderOfGrid_neg]
    exact gridOfMatrix_interlaces_row A N r 0
  · intro m hm
    by_cases h0 : 0 ≤ m
    · simp only [borderOfGrid, h0, ↓reduceIte]
      exact gridOfMatrix_eq_zero_of_ge_right A N 0 m.toNat (by omega)
    · simp only [borderOfGrid, h0, ↓reduceIte]
      exact gridOfMatrix_eq_zero_of_ge_left A N (-m).toNat 0 (by omega)

/-- Forward recursion reconstructing the entire partition grid from a border sequence. -/
def invGrid (seq : ℤ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, s => seq (s : ℤ)
  | r + 1, s =>
      match s with
      | 0 => seq (-((r + 1 : ℕ) : ℤ))
      | s + 1 => invToggleB (invGrid seq r s) (invGrid seq (r + 1) s) (invGrid seq r (s + 1))

@[simp] theorem invGrid_zero_left (seq : ℤ → ℕ → ℕ) (s : ℕ) :
    invGrid seq 0 s = seq (s : ℤ) := by
  rw [invGrid]

@[simp] theorem invGrid_succ_zero (seq : ℤ → ℕ → ℕ) (r : ℕ) :
    invGrid seq (r + 1) 0 = seq (-((r + 1 : ℕ) : ℤ)) := by
  rw [invGrid]

@[simp] theorem invGrid_succ_succ (seq : ℤ → ℕ → ℕ) (r s : ℕ) :
    invGrid seq (r + 1) (s + 1) =
      invToggleB (invGrid seq r s) (invGrid seq (r + 1) s) (invGrid seq r (s + 1)) := by
  rw [invGrid]

theorem invGrid_zero_col (seq : ℤ → ℕ → ℕ) (r : ℕ) :
    invGrid seq r 0 = seq (-(r : ℤ)) := by
  cases r <;> simp

theorem invGrid_interlaces {seq : ℤ → ℕ → ℕ}
    (hpos : ∀ s : ℕ, Interlaces (seq ((s + 1 : ℕ) : ℤ)) (seq (s : ℤ)))
    (hneg : ∀ r : ℕ, Interlaces (seq (-((r + 1 : ℕ) : ℤ))) (seq (-(r : ℤ)))) :
    ∀ r s : ℕ,
      Interlaces (invGrid seq (r + 1) s) (invGrid seq r s) ∧
      Interlaces (invGrid seq r (s + 1)) (invGrid seq r s) := by
  intro r
  induction r with
  | zero =>
    intro s
    induction s with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hneg 0
      · simpa using hpos 0
    | succ s ih =>
      refine ⟨?_, ?_⟩
      · rw [invGrid_succ_succ]
        exact invToggleB_interlaces_right ih.1 ih.2
      · simpa using hpos (s + 1)
  | succ r ih =>
    have hcol : ∀ s : ℕ, Interlaces (invGrid seq (r + 1) (s + 1)) (invGrid seq (r + 1) s) := by
      intro s
      rw [invGrid_succ_succ]
      exact invToggleB_interlaces_left (ih s).1 (ih s).2
    intro s
    induction s with
    | zero =>
      refine ⟨?_, hcol 0⟩
      simpa using hneg (r + 1)
    | succ s ihs =>
      refine ⟨?_, hcol (s + 1)⟩
      rw [invGrid_succ_succ]
      exact invToggleB_interlaces_right ihs.1 ihs.2

theorem invGrid_eq_zero_of_ge_left {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq)
    {N : ℕ} (hN : ∀ m : ℤ, N ≤ m.natAbs → seq m = fun _ => 0) :
    ∀ r s : ℕ, N ≤ r → invGrid seq r s = fun _ => 0 := by
  intro r s hr
  induction s with
  | zero =>
    rw [invGrid_zero_col]
    exact hN (-(r : ℤ)) (by simpa using hr)
  | succ s ih =>
    have hint := (invGrid_interlaces hseq.1 hseq.2.1 r s).2
    rw [ih] at hint
    exact interlaces_zero_right hint

theorem invGrid_eq_zero_of_ge_right {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq)
    {N : ℕ} (hN : ∀ m : ℤ, N ≤ m.natAbs → seq m = fun _ => 0) :
    ∀ r s : ℕ, N ≤ s → invGrid seq r s = fun _ => 0 := by
  intro r s hs
  induction r with
  | zero =>
    rw [invGrid_zero_left]
    exact hN (s : ℤ) (by simpa using hs)
  | succ r ih =>
    have hint := (invGrid_interlaces hseq.1 hseq.2.1 r s).1
    rw [ih] at hint
    exact interlaces_zero_right hint

/-- Matrix entry reconstructed from an interlacing border sequence at cell `(r, s)`. -/
def invMatrixFun (seq : ℤ → ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  invToggleA (invGrid seq p.1 p.2) (invGrid seq (p.1 + 1) p.2) (invGrid seq p.1 (p.2 + 1))

theorem invMatrixFun_eq_zero_of_ge {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq)
    {N : ℕ} (hN : ∀ m : ℤ, N ≤ m.natAbs → seq m = fun _ => 0)
    (p : ℕ × ℕ) (hp : N ≤ p.1 ∨ N ≤ p.2) :
    invMatrixFun seq p = 0 := by
  unfold invMatrixFun invToggleA
  rcases hp with h1 | h2
  · rw [invGrid_eq_zero_of_ge_left hseq hN p.1 p.2 h1]
    simp
  · rw [invGrid_eq_zero_of_ge_right hseq hN p.1 p.2 h2]
    simp

/-- Round trip 1: `invGrid` recovers `gridOfMatrix A N` everywhere. -/
theorem invGrid_borderOfGrid_matrix (A : ℕ × ℕ → ℕ) (N : ℕ) :
    ∀ r s : ℕ, invGrid (borderOfGrid (gridOfMatrix A N)) r s = gridOfMatrix A N r s := by
  intro r
  induction r with
  | zero =>
    intro s
    simp [borderOfGrid_nonneg]
  | succ r ihr =>
    intro s
    induction s with
    | zero =>
      rw [invGrid_succ_zero]
      exact borderOfGrid_neg (gridOfMatrix A N) (r + 1)
    | succ s ihs =>
      simp only [invGrid]
      rw [ihr s, ihs, ihr (s + 1)]
      by_cases hrs : r < N ∧ s < N
      · rw [gridOfMatrix_eq_toggle A N r s hrs.1 hrs.2]
        exact invToggleB_toggle
          (gridOfMatrix_interlaces_col A N (r + 1) s)
          (gridOfMatrix_interlaces_row A N r (s + 1)) _
      · have hge : N ≤ r ∨ N ≤ s := by omega
        rcases hge with hr | hs
        · rw [gridOfMatrix_eq_zero_of_ge_left A N r s hr,
            gridOfMatrix_eq_zero_of_ge_left A N (r + 1) s (by omega),
            gridOfMatrix_eq_zero_of_ge_left A N r (s + 1) hr,
            gridOfMatrix_eq_zero_of_ge_left A N (r + 1) (s + 1) (by omega)]
          exact invToggleB_zero
        · rw [gridOfMatrix_eq_zero_of_ge_right A N r s hs,
            gridOfMatrix_eq_zero_of_ge_right A N (r + 1) s hs,
            gridOfMatrix_eq_zero_of_ge_right A N r (s + 1) (by omega),
            gridOfMatrix_eq_zero_of_ge_right A N (r + 1) (s + 1) (by omega)]
          exact invToggleB_zero

theorem invMatrixFun_borderOfGrid_matrix {A : ℕ × ℕ → ℕ} {N : ℕ}
    (hA : ∀ r s, (N ≤ r ∨ N ≤ s) → A (r, s) = 0) (p : ℕ × ℕ) :
    invMatrixFun (borderOfGrid (gridOfMatrix A N)) p = A p := by
  rcases p with ⟨r, s⟩
  unfold invMatrixFun
  rw [invGrid_borderOfGrid_matrix, invGrid_borderOfGrid_matrix, invGrid_borderOfGrid_matrix]
  by_cases hrs : r < N ∧ s < N
  · rw [gridOfMatrix_eq_toggle A N r s hrs.1 hrs.2]
    exact invToggleA_toggle _ _ _ _
  · have hge : N ≤ r ∨ N ≤ s := by omega
    rw [hA r s hge]
    unfold invToggleA
    rcases hge with hr | hs
    · rw [gridOfMatrix_eq_zero_of_ge_left A N r s hr]; simp
    · rw [gridOfMatrix_eq_zero_of_ge_right A N r s hs]; simp

/-- Round trip 2: `gridOfMatrix (invMatrixFun seq) N` recovers `invGrid seq` everywhere. -/
theorem gridOfMatrix_invMatrixFun {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq)
    {N : ℕ} (hN : ∀ m : ℤ, N ≤ m.natAbs → seq m = fun _ => 0) :
    ∀ r s : ℕ, gridOfMatrix (invMatrixFun seq) N r s = invGrid seq r s := by
  have hin : ∀ dr ds : ℕ, dr ≤ N → ds ≤ N →
      gridOfMatrix (invMatrixFun seq) N (N - dr) (N - ds) = invGrid seq (N - dr) (N - ds) := by
    intro dr
    induction dr with
    | zero =>
      intro ds _ _
      rw [Nat.sub_zero, gridOfMatrix_eq_zero_of_ge_left _ N N _ le_rfl,
        invGrid_eq_zero_of_ge_left hseq hN N _ le_rfl]
    | succ dr ihdr =>
      intro ds hdr hds
      induction ds with
      | zero =>
        rw [Nat.sub_zero, gridOfMatrix_eq_zero_of_ge_right _ N _ N le_rfl,
          invGrid_eq_zero_of_ge_right hseq hN _ N le_rfl]
      | succ ds ihds =>
        have hrN : N - (dr + 1) < N := by omega
        have hsN : N - (ds + 1) < N := by omega
        have hr1 : N - (dr + 1) + 1 = N - dr := by omega
        have hs1 : N - (ds + 1) + 1 = N - ds := by omega
        rw [gridOfMatrix_eq_toggle _ N _ _ hrN hsN, hr1, hs1]
        rw [ihdr (ds + 1) (by omega) hds, ihds (by omega), ihdr ds (by omega) (by omega)]
        have h1 : N - dr = (N - (dr + 1)) + 1 := by omega
        have h2 : N - ds = (N - (ds + 1)) + 1 := by omega
        rw [h1, h2, invGrid_succ_succ]
        have hint := invGrid_interlaces hseq.1 hseq.2.1 (N - (dr + 1)) (N - (ds + 1))
        exact toggle_invToggle hint.1 hint.2
  intro r s
  by_cases hrs : N ≤ r ∨ N ≤ s
  · rcases hrs with hr | hs
    · rw [gridOfMatrix_eq_zero_of_ge_left _ N r s hr, invGrid_eq_zero_of_ge_left hseq hN r s hr]
    · rw [gridOfMatrix_eq_zero_of_ge_right _ N r s hs, invGrid_eq_zero_of_ge_right hseq hN r s hs]
  · push Not at hrs
    have h := hin (N - r) (N - s) (by omega) (by omega)
    have h1 : N - (N - r) = r := by omega
    have h2 : N - (N - s) = s := by omega
    rwa [h1, h2] at h

/-- Uniform box bound for a finitely supported matrix `A : ℕ × ℕ →₀ ℕ`. -/
def matrixBound (A : ℕ × ℕ →₀ ℕ) : ℕ :=
  A.support.sup fun p => max p.1 p.2 + 1

theorem matrixBound_spec (A : ℕ × ℕ →₀ ℕ) (r s : ℕ) (h : matrixBound A ≤ r ∨ matrixBound A ≤ s) :
    A (r, s) = 0 := by
  by_contra hne
  have hmem : (r, s) ∈ A.support := Finsupp.mem_support_iff.mpr hne
  have hle : max r s + 1 ≤ matrixBound A :=
    Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2 + 1) hmem
  omega

/-- Bijection between finitely supported matrices `ℕ × ℕ →₀ ℕ` and valid interlacing sequences. -/
noncomputable def matrixToSeqEquiv :
    (ℕ × ℕ →₀ ℕ) ≃ {seq : ℤ → ℕ → ℕ // IsValidSeq seq} where
  toFun A :=
    ⟨borderOfGrid (gridOfMatrix (fun p => A p) (matrixBound A)),
      isValidSeq_borderOfGrid_matrix (fun p => A p) (matrixBound A)⟩
  invFun seq := by
    classical
    let N := Classical.choose seq.2.2.2
    exact Finsupp.onFinset (Finset.range N ×ˢ Finset.range N) (invMatrixFun seq.1) (by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range]
      by_contra hnot
      have hge : N ≤ p.1 ∨ N ≤ p.2 := by omega
      exact hp (invMatrixFun_eq_zero_of_ge seq.2 (Classical.choose_spec seq.2.2.2) p hge))
  left_inv A := by
    classical
    ext p
    simp only [Finsupp.onFinset_apply]
    exact invMatrixFun_borderOfGrid_matrix (matrixBound_spec A) p
  right_inv seq := by
    classical
    apply Subtype.ext
    let N := Classical.choose seq.2.2.2
    have hN : ∀ m : ℤ, N ≤ m.natAbs → seq.1 m = fun _ => 0 := Classical.choose_spec seq.2.2.2
    let A : ℕ × ℕ →₀ ℕ :=
      Finsupp.onFinset (Finset.range N ×ˢ Finset.range N) (invMatrixFun seq.1) (by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_range]
        by_contra hnot
        exact hp (invMatrixFun_eq_zero_of_ge seq.2 hN p (by omega)))
    have hAfun : (fun p => A p) = invMatrixFun seq.1 := by
      funext p; simp [A]
    change borderOfGrid (gridOfMatrix (fun p => A p) (matrixBound A)) = seq.1
    rw [hAfun]
    let M := max (matrixBound A) N
    have hA_bound : ∀ r s, (matrixBound A ≤ r ∨ matrixBound A ≤ s) → invMatrixFun seq.1 (r, s) = 0 := by
      intro r s hrs
      have := matrixBound_spec A r s hrs
      simpa [A] using this
    have hA_N : ∀ r s, (N ≤ r ∨ N ≤ s) → invMatrixFun seq.1 (r, s) = 0 :=
      fun r s hrs => invMatrixFun_eq_zero_of_ge seq.2 hN (r, s) hrs
    have hgrid : gridOfMatrix (invMatrixFun seq.1) (matrixBound A) = invGrid seq.1 := by
      funext r s
      rw [← gridOfMatrix_eq_of_le hA_bound (le_max_left (matrixBound A) N),
        gridOfMatrix_eq_of_le hA_N (le_max_right (matrixBound A) N),
        gridOfMatrix_invMatrixFun seq.2 hN]
    rw [hgrid]
    funext m
    by_cases h0 : 0 ≤ m
    · simp only [borderOfGrid, h0, ↓reduceIte, invGrid_zero_left]
      rw [Int.toNat_of_nonneg h0]
    · simp only [borderOfGrid, h0, ↓reduceIte, invGrid_zero_col]
      have hm : -(((-m).toNat : ℕ) : ℤ) = m := by omega
      rw [hm]

/-- Diagonal weight formula for `matrixToSeqEquiv`. -/
theorem weight_matrixToSeqEquiv (A : ℕ × ℕ →₀ ℕ) (m : ℤ) :
    weight ((matrixToSeqEquiv A).1 m) =
      A.sum (fun x v => if -(x.1 : ℤ) ≤ m ∧ m ≤ (x.2 : ℤ) then v else 0) := by
  let N := matrixBound A
  have hsupp : A.support ⊆ Finset.range N ×ˢ Finset.range N := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range]
    have hle : max p.1 p.2 + 1 ≤ N :=
      Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2 + 1) hp
    omega
  have hsum_box :
      A.sum (fun x v => if -(x.1 : ℤ) ≤ m ∧ m ≤ (x.2 : ℤ) then v else 0) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          if -(r : ℤ) ≤ m ∧ m ≤ (s : ℤ) then A (r, s) else 0 := by
    rw [Finsupp.sum, Finset.sum_subset hsupp]
    · rw [Finset.sum_product]
    · intro p _ hp
      have h0 : A p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [h0]
  rw [hsum_box]
  change weight (borderOfGrid (gridOfMatrix (fun p => A p) N) m) = _
  by_cases h0 : 0 ≤ m
  · simp only [borderOfGrid, h0, ↓reduceIte, weight_gridOfMatrix]
    have hr0 : Finset.Ico 0 N = Finset.range N := Nat.Ico_zero_eq_range N
    rw [hr0]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  · simp only [borderOfGrid, h0, ↓reduceIte, weight_gridOfMatrix]
    have hs0 : Finset.Ico 0 N = Finset.range N := Nat.Ico_zero_eq_range N
    rw [hs0, Finset.sum_comm]
    rw [Finset.sum_comm]
    have hfilt :
        (∑ r ∈ Finset.Ico (-m).toNat N, ∑ s ∈ Finset.range N, A (r, s)) =
          ∑ r ∈ Finset.range N,
            if (-m).toNat ≤ r then ∑ s ∈ Finset.range N, A (r, s) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrm : (-m).toNat ≤ r
    · rw [if_pos hrm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [if_pos (by omega)]
    · rw [if_neg hrm]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg (by omega)]

/-! ### Part 3: Plane partitions <-> valid interlacing sequences -/

theorem finset_eq_range_of_lower (S : Finset ℕ) (h : ∀ a b, a ≤ b → b ∈ S → a ∈ S) :
    S = Finset.range S.card := by
  have hsub : S ⊆ Finset.range S.card := by
    intro k hk
    have hrange : Finset.range (k + 1) ⊆ S := by
      intro j hj
      exact h j k (by simp only [Finset.mem_range] at hj; omega) hk
    have hcard : k + 1 ≤ S.card := by
      simpa [Finset.card_range] using Finset.card_le_card hrange
    exact Finset.mem_range.mpr (by omega)
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

/-- Height `π(i, j)` of a plane partition at column `(i, j)`. -/
def ppHeight (P : Finset Box) (i j : ℕ) : ℕ :=
  (P.filter fun p => p.1 = i ∧ p.2.1 = j).card

theorem mem_iff_lt_ppHeight {P : Finset Box} (hP : IsPlanePartition P) (i j k : ℕ) :
    (i, j, k) ∈ P ↔ k < ppHeight P i j := by
  let F := P.filter fun p => p.1 = i ∧ p.2.1 = j
  let S := F.image fun p => p.2.2
  have hScard : S.card = ppHeight P i j := by
    apply Finset.card_image_of_injOn
    rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ hk
    simp only [F, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    rcases h₁ with ⟨_, h1i, h1j⟩
    rcases h₂ with ⟨_, h2i, h2j⟩
    dsimp only at h1i h1j h2i h2j hk
    subst h1i; subst h1j; subst h2i; subst h2j; subst hk
    rfl
  have hSlow : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, F, Finset.mem_image, Finset.mem_filter] at hb ⊢
    rcases hb with ⟨⟨i', j', k'⟩, ⟨hm, rfl, rfl⟩, rfl⟩
    refine ⟨(i', j', a), ⟨?_, rfl, rfl⟩, rfl⟩
    exact hP (show (i', j', a) ≤ (i', j', k') from ⟨le_rfl, le_rfl, hab⟩) hm
  have hSeq : S = Finset.range (ppHeight P i j) := by
    rw [← hScard]
    exact finset_eq_range_of_lower S hSlow
  have hmemS : k ∈ S ↔ (i, j, k) ∈ P := by
    simp only [S, F, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i', j', k'⟩, ⟨hm, rfl, rfl⟩, rfl⟩
      exact hm
    · intro hm
      exact ⟨(i, j, k), ⟨hm, rfl, rfl⟩, rfl⟩
  rw [← hmemS, hSeq, Finset.mem_range]

theorem ppHeight_anti_left {P : Finset Box} (hP : IsPlanePartition P) (i j : ℕ) :
    ppHeight P (i + 1) j ≤ ppHeight P i j := by
  by_contra hlt
  push Not at hlt
  have hmem : (i + 1, j, ppHeight P i j) ∈ P := (mem_iff_lt_ppHeight hP (i + 1) j _).mpr hlt
  have hmem' : (i, j, ppHeight P i j) ∈ P :=
    hP (show (i, j, ppHeight P i j) ≤ (i + 1, j, ppHeight P i j) from
      ⟨Nat.le_succ i, le_rfl, le_rfl⟩) hmem
  have := (mem_iff_lt_ppHeight hP i j _).mp hmem'
  omega

theorem ppHeight_anti_right {P : Finset Box} (hP : IsPlanePartition P) (i j : ℕ) :
    ppHeight P i (j + 1) ≤ ppHeight P i j := by
  by_contra hlt
  push Not at hlt
  have hmem : (i, j + 1, ppHeight P i j) ∈ P := (mem_iff_lt_ppHeight hP i (j + 1) _).mpr hlt
  have hmem' : (i, j, ppHeight P i j) ∈ P :=
    hP (show (i, j, ppHeight P i j) ≤ (i, j + 1, ppHeight P i j) from
      ⟨le_rfl, Nat.le_succ j, le_rfl⟩) hmem
  have := (mem_iff_lt_ppHeight hP i j _).mp hmem'
  omega

theorem ppHeight_eq_zero_of_ge {P : Finset Box} (hP : IsPlanePartition P) {i j : ℕ}
    (h : P.card ≤ i ∨ P.card ≤ j) : ppHeight P i j = 0 := by
  by_contra hne
  have hmem : (i, j, 0) ∈ P := (mem_iff_lt_ppHeight hP i j 0).mpr (Nat.pos_of_ne_zero hne)
  rcases h with hi | hj
  · have hsub : (Finset.range (i + 1)).image (fun x => (x, 0, 0)) ⊆ P := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_range] at hp
      rcases hp with ⟨x, hx, rfl⟩
      exact hP (show (x, 0, 0) ≤ (i, j, 0) from ⟨by omega, Nat.zero_le _, le_rfl⟩) hmem
    have hcard : i + 1 ≤ P.card := by
      have hinj : Function.Injective (fun x : ℕ => (x, 0, 0)) := fun a b h => by
        simpa using congrArg Prod.fst h
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
    omega
  · have hsub : (Finset.range (j + 1)).image (fun y => (0, y, 0)) ⊆ P := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_range] at hp
      rcases hp with ⟨y, hy, rfl⟩
      exact hP (show (0, y, 0) ≤ (i, j, 0) from ⟨Nat.zero_le _, by dsimp only; omega, le_rfl⟩) hmem
    have hcard : j + 1 ≤ P.card := by
      have hinj : Function.Injective (fun y : ℕ => (0, y, 0)) := fun a b h => by
        simpa using congrArg (fun p : Box => p.2.1) h
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
    omega

/-- Diagonal interlacing sequence extracted from a plane partition `P`. -/
def seqOfPP (P : Finset Box) (m : ℤ) (t : ℕ) : ℕ :=
  if 0 ≤ m then ppHeight P (m.toNat + t) t else ppHeight P t ((-m).toNat + t)

theorem seqOfPP_nonneg (P : Finset Box) (s t : ℕ) :
    seqOfPP P (s : ℤ) t = ppHeight P (s + t) t := by
  simp [seqOfPP]

theorem seqOfPP_neg (P : Finset Box) (r t : ℕ) :
    seqOfPP P (-(r : ℤ)) t = ppHeight P t (r + t) := by
  cases r with
  | zero => simp [seqOfPP]
  | succ r =>
    have hneg : ¬ (0 ≤ -((r + 1 : ℕ) : ℤ)) := by omega
    unfold seqOfPP
    rw [if_neg hneg]
    congr 1

theorem isValidSeq_seqOfPP {P : Finset Box} (hP : IsPlanePartition P) :
    IsValidSeq (seqOfPP P) := by
  refine ⟨?_, ?_, ⟨P.card, ?_⟩⟩
  · intro s t
    rw [seqOfPP_nonneg, seqOfPP_nonneg, seqOfPP_nonneg]
    refine ⟨?_, ?_⟩
    · have : s + (t + 1) = s + 1 + t := by omega
      rw [this]
      exact ppHeight_anti_right hP (s + 1 + t) t
    · have : s + 1 + t = (s + t) + 1 := by omega
      rw [this]
      exact ppHeight_anti_left hP (s + t) t
  · intro r t
    rw [seqOfPP_neg, seqOfPP_neg, seqOfPP_neg]
    refine ⟨?_, ?_⟩
    · have : r + (t + 1) = r + 1 + t := by omega
      rw [this]
      exact ppHeight_anti_left hP t (r + 1 + t)
    · have : r + 1 + t = (r + t) + 1 := by omega
      rw [this]
      exact ppHeight_anti_right hP t (r + t)
  · intro m hm
    funext t
    by_cases h0 : 0 ≤ m
    · simp only [seqOfPP, h0, ↓reduceIte]
      exact ppHeight_eq_zero_of_ge hP (Or.inl (by omega))
    · simp only [seqOfPP, h0, ↓reduceIte]
      exact ppHeight_eq_zero_of_ge hP (Or.inr (by omega))

theorem validSeq_vanish_part {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq)
    {N : ℕ} (hN : ∀ m : ℤ, N ≤ m.natAbs → seq m = fun _ => 0) :
    ∀ m : ℤ, ∀ k : ℕ, N ≤ k → seq m k = 0 := by
  have hpos : ∀ d : ℕ, d ≤ N → ∀ k : ℕ, d ≤ k → seq ((N - d : ℕ) : ℤ) k = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ k _
      have := hN (N : ℤ) (by simp)
      exact congrFun this k
    | succ d ih =>
      intro hd k hk
      cases k with
      | zero => omega
      | succ j =>
        have hint := hseq.1 (N - (d + 1)) j
        have h1 : N - (d + 1) + 1 = N - d := by omega
        rw [h1] at hint
        have hprev := ih (by omega) j (by omega)
        have hle := hint.1
        omega
  have hneg : ∀ d : ℕ, d ≤ N → ∀ k : ℕ, d ≤ k → seq (-((N - d : ℕ) : ℤ)) k = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ k _
      have := hN (-(N : ℤ)) (by simp)
      exact congrFun this k
    | succ d ih =>
      intro hd k hk
      cases k with
      | zero => omega
      | succ j =>
        have hint := hseq.2.1 (N - (d + 1)) j
        have h1 : N - (d + 1) + 1 = N - d := by omega
        rw [h1] at hint
        have hprev := ih (by omega) j (by omega)
        have hle := hint.1
        omega
  intro m k hk
  by_cases hm : N ≤ m.natAbs
  · exact congrFun (hN m hm) k
  · by_cases h0 : 0 ≤ m
    · have h1 := hpos (N - m.toNat) (by omega) k (by omega)
      have h2 : ((N - (N - m.toNat) : ℕ) : ℤ) = m := by omega
      rwa [h2] at h1
    · have h1 := hneg (N - (-m).toNat) (by omega) k (by omega)
      have h2 : -((N - (N - (-m).toNat) : ℕ) : ℤ) = m := by omega
      rwa [h2] at h1

/-- Height function `π(i, j)` reconstructed from an interlacing sequence. -/
def heightOfSeq (seq : ℤ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  seq ((i : ℤ) - (j : ℤ)) (min i j)

theorem heightOfSeq_anti_left {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq) (i j : ℕ) :
    heightOfSeq seq (i + 1) j ≤ heightOfSeq seq i j := by
  unfold heightOfSeq
  by_cases hji : j ≤ i
  · have hmin1 : min (i + 1) j = j := Nat.min_eq_right (by omega)
    have hmin2 : min i j = j := Nat.min_eq_right hji
    have hd1 : ((i + 1 : ℕ) : ℤ) - (j : ℤ) = (((i - j) + 1 : ℕ) : ℤ) := by omega
    have hd2 : (i : ℤ) - (j : ℤ) = ((i - j : ℕ) : ℤ) := by omega
    rw [hmin1, hmin2, hd1, hd2]
    exact (hseq.1 (i - j) j).2
  · have hmin1 : min (i + 1) j = i + 1 := Nat.min_eq_left (by omega)
    have hmin2 : min i j = i := Nat.min_eq_left (by omega)
    have hd1 : ((i + 1 : ℕ) : ℤ) - (j : ℤ) = -((j - (i + 1) : ℕ) : ℤ) := by omega
    have hd2 : (i : ℤ) - (j : ℤ) = -(((j - (i + 1)) + 1 : ℕ) : ℤ) := by omega
    rw [hmin1, hmin2, hd1, hd2]
    exact (hseq.2.1 (j - (i + 1)) i).1

theorem heightOfSeq_anti_right {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq) (i j : ℕ) :
    heightOfSeq seq i (j + 1) ≤ heightOfSeq seq i j := by
  unfold heightOfSeq
  by_cases hij : i ≤ j
  · have hmin1 : min i (j + 1) = i := Nat.min_eq_left (by omega)
    have hmin2 : min i j = i := Nat.min_eq_left hij
    have hd1 : (i : ℤ) - ((j + 1 : ℕ) : ℤ) = -(((j - i) + 1 : ℕ) : ℤ) := by omega
    have hd2 : (i : ℤ) - (j : ℤ) = -((j - i : ℕ) : ℤ) := by omega
    rw [hmin1, hmin2, hd1, hd2]
    exact (hseq.2.1 (j - i) i).2
  · have hmin1 : min i (j + 1) = j + 1 := Nat.min_eq_right (by omega)
    have hmin2 : min i j = j := Nat.min_eq_right (by omega)
    have hd1 : (i : ℤ) - ((j + 1 : ℕ) : ℤ) = ((i - (j + 1) : ℕ) : ℤ) := by omega
    have hd2 : (i : ℤ) - (j : ℤ) = (((i - (j + 1)) + 1 : ℕ) : ℤ) := by omega
    rw [hmin1, hmin2, hd1, hd2]
    exact (hseq.1 (i - (j + 1)) j).1

theorem heightOfSeq_anti {seq : ℤ → ℕ → ℕ} (hseq : IsValidSeq seq)
    {i₁ j₁ i₂ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    heightOfSeq seq i₂ j₂ ≤ heightOfSeq seq i₁ j₁ := by
  have h1 : ∀ d : ℕ, heightOfSeq seq (i₁ + d) j₂ ≤ heightOfSeq seq i₁ j₂ := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (heightOfSeq_anti_left hseq (i₁ + d) j₂).trans ih
  have h2 : ∀ d : ℕ, heightOfSeq seq i₁ (j₁ + d) ≤ heightOfSeq seq i₁ j₁ := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (heightOfSeq_anti_right hseq i₁ (j₁ + d)).trans ih
  have hi' : i₁ + (i₂ - i₁) = i₂ := by omega
  have hj' : j₁ + (j₂ - j₁) = j₂ := by omega
  calc heightOfSeq seq i₂ j₂
      = heightOfSeq seq (i₁ + (i₂ - i₁)) j₂ := by rw [hi']
    _ ≤ heightOfSeq seq i₁ j₂ := h1 (i₂ - i₁)
    _ = heightOfSeq seq i₁ (j₁ + (j₂ - j₁)) := by rw [hj']
    _ ≤ heightOfSeq seq i₁ j₁ := h2 (j₂ - j₁)

theorem heightOfSeq_seqOfPP (P : Finset Box) (i j : ℕ) :
    heightOfSeq (seqOfPP P) i j = ppHeight P i j := by
  unfold heightOfSeq seqOfPP
  by_cases hji : j ≤ i
  · have h0 : 0 ≤ (i : ℤ) - (j : ℤ) := by omega
    rw [if_pos h0, Nat.min_eq_right hji]
    congr 1
    omega
  · have h0 : ¬ (0 ≤ (i : ℤ) - (j : ℤ)) := by omega
    rw [if_neg h0, Nat.min_eq_left (by omega)]
    congr 1
    omega

/-- Plane partition reconstructed from a valid interlacing sequence. -/
noncomputable def ppOfSeq (seq : {s : ℤ → ℕ → ℕ // IsValidSeq s}) : Finset Box :=
  let N := Classical.choose seq.2.2.2
  let K := seq.1 0 0
  (Finset.range (2 * N) ×ˢ (Finset.range (2 * N) ×ˢ Finset.range K)).filter
    fun p => p.2.2 < heightOfSeq seq.1 p.1 p.2.1

theorem mem_ppOfSeq (seq : {s : ℤ → ℕ → ℕ // IsValidSeq s}) (p : Box) :
    p ∈ ppOfSeq seq ↔ p.2.2 < heightOfSeq seq.1 p.1 p.2.1 := by
  rcases p with ⟨i, j, k⟩
  let N := Classical.choose seq.2.2.2
  have hN : ∀ m : ℤ, N ≤ m.natAbs → seq.1 m = fun _ => 0 := Classical.choose_spec seq.2.2.2
  simp only [ppOfSeq, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro hk
  have hpos : 0 < heightOfSeq seq.1 i j := by omega
  have hle0 : heightOfSeq seq.1 i j ≤ seq.1 0 0 := by
    simpa [heightOfSeq] using heightOfSeq_anti seq.2 (Nat.zero_le i) (Nat.zero_le j)
  have hmin_lt : min i j < N := by
    by_contra hge
    have h0 := validSeq_vanish_part seq.2 hN ((i : ℤ) - (j : ℤ)) (min i j) (by omega)
    exact absurd hpos (by simp [heightOfSeq, h0])
  have hdiff_lt : ((i : ℤ) - (j : ℤ)).natAbs < N := by
    by_contra hge
    have h0 := congrFun (hN ((i : ℤ) - (j : ℤ)) (by omega)) (min i j)
    exact absurd hpos (by simp [heightOfSeq, h0])
  refine ⟨by omega, by omega, by omega⟩

theorem isPlanePartition_ppOfSeq (seq : {s : ℤ → ℕ → ℕ // IsValidSeq s}) :
    IsPlanePartition (ppOfSeq seq) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ ⟨hi, hj, hk⟩ hmem
  rw [Finset.mem_coe, mem_ppOfSeq] at hmem ⊢
  exact lt_of_le_of_lt hk (lt_of_lt_of_le hmem (heightOfSeq_anti seq.2 hi hj))

theorem ppHeight_ppOfSeq (seq : {s : ℤ → ℕ → ℕ // IsValidSeq s}) (i j : ℕ) :
    ppHeight (ppOfSeq seq) i j = heightOfSeq seq.1 i j := by
  unfold ppHeight
  have hbij :
      ((ppOfSeq seq).filter fun p => p.1 = i ∧ p.2.1 = j) =
        (Finset.range (heightOfSeq seq.1 i j)).image (fun k => (i, j, k)) := by
    ext ⟨i', j', k'⟩
    simp only [Finset.mem_filter, mem_ppOfSeq, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk, rfl, rfl⟩
      exact ⟨k', hk, rfl⟩
    · rintro ⟨k, hk, hEq⟩
      cases hEq
      exact ⟨hk, rfl, rfl⟩
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    simpa using congrArg (fun p : Box => p.2.2) h

/-- Bijection between plane partitions and valid interlacing sequences. -/
noncomputable def ppToSeqEquiv :
    {P : Finset Box // IsPlanePartition P} ≃ {seq : ℤ → ℕ → ℕ // IsValidSeq seq} where
  toFun P := ⟨seqOfPP P.1, isValidSeq_seqOfPP P.2⟩
  invFun seq := ⟨ppOfSeq seq, isPlanePartition_ppOfSeq seq⟩
  left_inv P := by
    apply Subtype.ext
    ext ⟨i, j, k⟩
    rw [mem_ppOfSeq, heightOfSeq_seqOfPP, mem_iff_lt_ppHeight P.2]
  right_inv seq := by
    apply Subtype.ext
    funext m t
    by_cases h0 : 0 ≤ m
    · simp only [seqOfPP, h0, ↓reduceIte, ppHeight_ppOfSeq, heightOfSeq]
      have h1 : ((m.toNat + t : ℕ) : ℤ) - (t : ℤ) = m := by omega
      have h2 : min (m.toNat + t) t = t := Nat.min_eq_right (by omega)
      rw [h1, h2]
    · simp only [seqOfPP, h0, ↓reduceIte, ppHeight_ppOfSeq, heightOfSeq]
      have h1 : (t : ℤ) - (((-m).toNat + t : ℕ) : ℤ) = m := by omega
      have h2 : min t ((-m).toNat + t) = t := Nat.min_eq_left (by omega)
      rw [h1, h2]

/-- The diagonal slice cardinality of a plane partition equals the weight of `seqOfPP P m`. -/
theorem diag_card_eq_weight_seqOfPP {P : Finset Box} (hP : IsPlanePartition P) (m : ℤ) :
    (P.filter fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m).card = weight (seqOfPP P m) := by
  have hvan : ∀ t : ℕ, P.card ≤ t → seqOfPP P m t = 0 := by
    intro t ht
    by_cases h0 : 0 ≤ m
    · simp only [seqOfPP, h0, ↓reduceIte]
      exact ppHeight_eq_zero_of_ge hP (Or.inr ht)
    · simp only [seqOfPP, h0, ↓reduceIte]
      exact ppHeight_eq_zero_of_ge hP (Or.inl ht)
  rw [weight_eq_sum hvan]
  by_cases h0 : 0 ≤ m
  · have hmaps : ∀ p ∈ P.filter (fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m), p.2.1 ∈ Finset.range P.card := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [Finset.mem_range]
      by_contra hge
      have h0h := ppHeight_eq_zero_of_ge hP (i := p.1) (j := p.2.1) (Or.inr (by omega))
      have := (mem_iff_lt_ppHeight hP p.1 p.2.1 p.2.2).mp hp.1
      omega
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Box => p.2.1) hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [seqOfPP, h0, ↓reduceIte, ppHeight]
    congr 1
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, hdiff⟩, rfl⟩
      exact ⟨hm, by omega, rfl⟩
    · rintro ⟨hm, rfl, rfl⟩
      exact ⟨⟨hm, by omega⟩, rfl⟩
  · have hmaps : ∀ p ∈ P.filter (fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m), p.1 ∈ Finset.range P.card := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [Finset.mem_range]
      by_contra hge
      have h0h := ppHeight_eq_zero_of_ge hP (i := p.1) (j := p.2.1) (Or.inl (by omega))
      have := (mem_iff_lt_ppHeight hP p.1 p.2.1 p.2.2).mp hp.1
      omega
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Box => p.1) hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [seqOfPP, h0, ↓reduceIte, ppHeight]
    congr 1
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, hdiff⟩, rfl⟩
      exact ⟨hm, rfl, by omega⟩
    · rintro ⟨hm, rfl, rfl⟩
      exact ⟨⟨hm, by omega⟩, rfl⟩

/-- Complete Pak-Fomin bijection between plane partitions and finitely supported `ℕ × ℕ` matrices. -/
noncomputable def pakFominEquiv :
    {P : Finset Box // IsPlanePartition P} ≃ (ℕ × ℕ →₀ ℕ) :=
  ppToSeqEquiv.trans matrixToSeqEquiv.symm

theorem diag_card_pakFominEquiv (P : {P : Finset Box // IsPlanePartition P}) (m : ℤ) :
    (P.1.filter fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m).card =
      (pakFominEquiv P).sum (fun x v => if -(x.1 : ℤ) ≤ m ∧ m ≤ (x.2 : ℤ) then v else 0) := by
  have h1 : (matrixToSeqEquiv (pakFominEquiv P)).1 = seqOfPP P.1 := by
    have := matrixToSeqEquiv.apply_symm_apply (ppToSeqEquiv P)
    exact congrArg Subtype.val this
  rw [diag_card_eq_weight_seqOfPP P.2 m, ← h1, weight_matrixToSeqEquiv]

theorem card_pakFominEquiv (P : {P : Finset Box // IsPlanePartition P}) :
    P.1.card = (pakFominEquiv P).sum (fun x v => v * (x.1 + x.2 + 1)) := by
  let A := pakFominEquiv P
  let M := max P.1.card (matrixBound A)
  have hmaps : ∀ p ∈ P.1, (p.1 : ℤ) - (p.2.1 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro p hp
    simp only [Finset.mem_Icc]
    have hp1 : p.1 < P.1.card := by
      by_contra hge
      have h0h := ppHeight_eq_zero_of_ge P.2 (i := p.1) (j := p.2.1) (Or.inl (by omega))
      have := (mem_iff_lt_ppHeight P.2 p.1 p.2.1 p.2.2).mp hp
      omega
    have hp2 : p.2.1 < P.1.card := by
      by_contra hge
      have h0h := ppHeight_eq_zero_of_ge P.2 (i := p.1) (j := p.2.1) (Or.inr (by omega))
      have := (mem_iff_lt_ppHeight P.2 p.1 p.2.1 p.2.2).mp hp
      omega
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Box => (p.1 : ℤ) - (p.2.1 : ℤ)) hmaps]
  have hdiag :
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (P.1.filter fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m).card =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ x ∈ A.support, if -(x.1 : ℤ) ≤ m ∧ m ≤ (x.2 : ℤ) then A x else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact diag_card_pakFominEquiv P m
  rw [hdiag, Finset.sum_comm]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxbound : max x.1 x.2 + 1 ≤ matrixBound A :=
    Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2 + 1) hx
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hfilt :
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ => -(x.1 : ℤ) ≤ m ∧ m ≤ (x.2 : ℤ)) =
        Finset.Icc (-(x.1 : ℤ)) (x.2 : ℤ) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Int.card_Icc]
  omega

/-! ### Part 4: Colour vectors and cyclic group divisibility -/

/-- Number of integers `m ∈ [-r, s]` with `m • a = h`. -/
noncomputable def intervalColorCount {H : Type} [AddCommGroup H] [DecidableEq H]
    (a : H) (x : ℕ × ℕ) (h : H) : ℕ :=
  ((Finset.Icc (-(x.1 : ℤ)) (x.2 : ℤ)).filter (fun m : ℤ => m • a = h)).card

/-- Colour vector associated to a finitely supported matrix `A : ℕ × ℕ →₀ ℕ`. -/
noncomputable def matrixColor {H : Type} [AddCommGroup H] [Fintype H]
    (a : H) (A : ℕ × ℕ →₀ ℕ) : H →₀ ℕ := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun h => A.sum fun x v => v * intervalColorCount a x h

theorem matrixColor_apply {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a : H) (A : ℕ × ℕ →₀ ℕ) (h : H) :
    matrixColor a A h = A.sum fun x v => v * intervalColorCount a x h := by
  unfold matrixColor
  change A.sum (fun x v => v * _) = A.sum fun x v => v * intervalColorCount a x h
  refine Finsupp.sum_congr fun x _ => ?_
  congr 1
  unfold intervalColorCount
  congr 1
  ext m
  simp

theorem matrixColor_zero {H : Type} [AddCommGroup H] [Fintype H] (a : H) :
    matrixColor a 0 = 0 := by
  classical
  ext h
  rw [matrixColor_apply]
  simp

theorem matrixColor_add {H : Type} [AddCommGroup H] [Fintype H] (a : H) (A B : ℕ × ℕ →₀ ℕ) :
    matrixColor a (A + B) = matrixColor a A + matrixColor a B := by
  classical
  ext h
  rw [Finsupp.add_apply, matrixColor_apply, matrixColor_apply, matrixColor_apply]
  exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)

theorem matrixColor_sum {H : Type} [AddCommGroup H] [Fintype H] {ι : Type}
    (a : H) (s : Finset ι) (f : ι → (ℕ × ℕ →₀ ℕ)) :
    matrixColor a (∑ i ∈ s, f i) = ∑ i ∈ s, matrixColor a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixColor_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, matrixColor_add, ih]

theorem sum_matrixColor {H : Type} [AddCommGroup H] [Fintype H] (a : H) (A : ℕ × ℕ →₀ ℕ) :
    ∑ h : H, matrixColor a A h = A.sum fun x v => v * (x.1 + x.2 + 1) := by
  classical
  simp_rw [matrixColor_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hmaps : ∀ m ∈ Finset.Icc (-(x.1 : ℤ)) (x.2 : ℤ), m • a ∈ (Finset.univ : Finset H) :=
    fun _ _ => Finset.mem_univ _
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun m : ℤ => m • a) hmaps
  unfold intervalColorCount
  rw [← hfib, Int.card_Icc]
  omega

theorem boxColour_filter_card_eq_matrixColor {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a : H) (P : {P : Finset Box // IsPlanePartition P}) (h : H) :
    (P.1.filter fun p => boxColour a (-a) 0 p = h).card =
      matrixColor a (pakFominEquiv P) h := by
  let A := pakFominEquiv P
  let M := max P.1.card (matrixBound A)
  have hcol_eq : ∀ p : Box, boxColour a (-a) 0 p = ((p.1 : ℤ) - (p.2.1 : ℤ)) • a := by
    intro ⟨i, j, k⟩
    simp only [boxColour, smul_zero, add_zero, sub_smul, natCast_zsmul, smul_neg]
    abel
  have hmaps :
      ∀ p ∈ P.1.filter (fun p => boxColour a (-a) 0 p = h),
        (p.1 : ℤ) - (p.2.1 : ℤ) ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ => m • a = h) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hp1 : p.1 < P.1.card := by
      by_contra hge
      have h0h := ppHeight_eq_zero_of_ge P.2 (i := p.1) (j := p.2.1) (Or.inl (by omega))
      have := (mem_iff_lt_ppHeight P.2 p.1 p.2.1 p.2.2).mp hp.1
      omega
    have hp2 : p.2.1 < P.1.card := by
      by_contra hge
      have h0h := ppHeight_eq_zero_of_ge P.2 (i := p.1) (j := p.2.1) (Or.inr (by omega))
      have := (mem_iff_lt_ppHeight P.2 p.1 p.2.1 p.2.2).mp hp.1
      omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← hcol_eq p]
    exact hp.2
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Box => (p.1 : ℤ) - (p.2.1 : ℤ)) hmaps]
  have hfib :
      ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ => m • a = h),
          ((P.1.filter fun p => boxColour a (-a) 0 p = h).filter
            fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m).card =
        ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ => m • a = h),
          ∑ x ∈ A.support, if -(x.1 : ℤ) ≤ m ∧ m ≤ (x.2 : ℤ) then A x else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter] at hm
    have hEq :
        ((P.1.filter fun p => boxColour a (-a) 0 p = h).filter
          fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m) =
          P.1.filter fun p => (p.1 : ℤ) - (p.2.1 : ℤ) = m := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, hdiff⟩; exact ⟨hp, hdiff⟩
      · rintro ⟨hp, hdiff⟩
        refine ⟨⟨hp, ?_⟩, hdiff⟩
        rw [hcol_eq p, hdiff, hm.2]
    rw [hEq]
    exact diag_card_pakFominEquiv P m
  rw [hfib, Finset.sum_comm, matrixColor_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxbound : max x.1 x.2 + 1 ≤ matrixBound A :=
    Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2 + 1) hx
  have hMle : matrixBound A ≤ M := le_max_right _ _
  have hx1 : x.1 ≤ M := by omega
  have hx2 : x.2 ≤ M := by omega
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  unfold intervalColorCount
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hm⟩, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hm⟩
  · rintro ⟨⟨h1, h2⟩, hm⟩
    exact ⟨⟨⟨by omega, by omega⟩, hm⟩, h1, h2⟩

/-- Key cyclic-group equidistribution lemma: on any interval `[-r, s]` of length `|H| * k`,
every element `h ∈ H` is hit by `m • a` exactly `k` times. -/
theorem intervalColorCount_of_dvd {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a : H) (hgen : AddSubgroup.closure ({a} : Set H) = ⊤)
    (x : ℕ × ℕ) (k : ℕ) (hk : x.1 + x.2 + 1 = Fintype.card H * k) (h : H) :
    intervalColorCount a x h = k := by
  set n := Fintype.card H
  have hn : 0 < n := Fintype.card_pos
  have hz : AddSubgroup.zmultiples a = ⊤ := by
    rw [AddSubgroup.zmultiples_eq_closure, hgen]
  have hord : addOrderOf a = n := by
    rw [← Fintype.card_zmultiples (x := a)]
    refine Fintype.card_congr
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, by rw [hz]; trivial⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  have hbij_shift : ∀ L : ℤ, Function.Bijective (fun r : Fin n => (L + (r.val : ℤ)) • a) := by
    intro L
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, Fintype.card_fin n⟩
    intro r₁ r₂ hr
    have hdvd : (addOrderOf a : ℤ) ∣ (L + (r₁.val : ℤ)) - (L + (r₂.val : ℤ)) :=
      addOrderOf_dvd_sub_iff_zsmul_eq_zsmul.mpr hr
    rw [hord] at hdvd
    have hdvd' : (n : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
      have : (L + (r₁.val : ℤ)) - (L + (r₂.val : ℤ)) = (r₁.val : ℤ) - (r₂.val : ℤ) := by ring
      rwa [this] at hdvd
    rcases hdvd' with ⟨c, hc⟩
    have hr1 : (r₁.val : ℤ) < n := Int.ofNat_lt.mpr r₁.isLt
    have hr2 : (r₂.val : ℤ) < n := Int.ofNat_lt.mpr r₂.isLt
    have hc0 : c = 0 := by nlinarith
    have heq : (r₁.val : ℤ) = (r₂.val : ℤ) := by
      rw [hc0, mul_zero] at hc
      omega
    exact Fin.ext (Int.ofNat.inj heq)
  let pick (q : Fin k) : Fin n :=
    (Equiv.ofBijective _ (hbij_shift (-(x.1 : ℤ) + ((q.val * n : ℕ) : ℤ)))).symm h
  have hpick : ∀ q : Fin k,
      (-(x.1 : ℤ) + ((q.val * n + (pick q).val : ℕ) : ℤ)) • a = h := by
    intro q
    have h1 := (Equiv.ofBijective _ (hbij_shift (-(x.1 : ℤ) + ((q.val * n : ℕ) : ℤ)))).apply_symm_apply h
    have hcast :
        -(x.1 : ℤ) + ((q.val * n + (pick q).val : ℕ) : ℤ) =
          (-(x.1 : ℤ) + ((q.val * n : ℕ) : ℤ)) + ((pick q).val : ℤ) := by
      push_cast
      ring
    rwa [hcast]
  unfold intervalColorCount
  symm
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = ((Finset.Icc (-(x.1 : ℤ)) (x.2 : ℤ)).filter (fun m : ℤ => m • a = h)).card := by
      refine Finset.card_bij
        (fun (q : Fin k) _ => -(x.1 : ℤ) + ((q.val * n + (pick q).val : ℕ) : ℤ)) ?_ ?_ ?_
      · intro q _
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hlt : q.val * n + (pick q).val < n * k := by
          have h1 : q.val + 1 ≤ k := q.isLt
          have h2 : (pick q).val < n := (pick q).isLt
          have h3 : (q.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n h1
          have h4 : k * n = n * k := Nat.mul_comm k n
          have h5 : (q.val + 1) * n = q.val * n + n := by ring
          omega
        refine ⟨⟨by omega, by omega⟩, hpick q⟩
      · intro q₁ _ q₂ _ hEq
        have hu : q₁.val * n + (pick q₁).val = q₂.val * n + (pick q₂).val :=
          Int.ofNat.inj (add_left_cancel hEq)
        have hdiv1 : (q₁.val * n + (pick q₁).val) / n = q₁.val := by
          rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (pick q₁).isLt, add_zero]
        have hdiv2 : (q₂.val * n + (pick q₂).val) / n = q₂.val := by
          rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (pick q₂).isLt, add_zero]
        exact Fin.ext (by rw [← hdiv1, hu, hdiv2])
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        let u : ℕ := (m - (-(x.1 : ℤ))).toNat
        have hum : -(x.1 : ℤ) + (u : ℤ) = m := by omega
        have hult : u < n * k := by omega
        have hqlt : u / n < k := Nat.div_lt_of_lt_mul hult
        let q : Fin k := ⟨u / n, hqlt⟩
        let r : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
        have hu_decomp : q.val * n + r.val = u := by
          have := Nat.div_add_mod u n
          have hcomm : n * (u / n) = (u / n) * n := Nat.mul_comm n (u / n)
          dsimp only [q, r]
          omega
        have hr_eq : r = pick q := by
          apply (hbij_shift (-(x.1 : ℤ) + ((q.val * n : ℕ) : ℤ))).1
          dsimp only
          have hcast :
              (-(x.1 : ℤ) + ((q.val * n : ℕ) : ℤ)) + (r.val : ℤ) = m := by
            have : (q.val * n : ℤ) + (r.val : ℤ) = (u : ℤ) := by exact_mod_cast hu_decomp
            omega
          have hcast2 :
              (-(x.1 : ℤ) + ((q.val * n : ℕ) : ℤ)) + ((pick q).val : ℤ) =
                -(x.1 : ℤ) + ((q.val * n + (pick q).val : ℕ) : ℤ) := by
            push_cast
            ring
          rw [hcast, hcast2, hm.2, hpick q]
        refine ⟨q, Finset.mem_univ q, ?_⟩
        rw [← hr_eq, hu_decomp, hum]

/-! ### Part 5: Splitting matrices into `n` plane partitions and a remainder matrix -/

/-- Embedding `Fin n × (ℕ × ℕ) ↪ ℕ × ℕ` onto cells `(r, s)` with `n ∣ r + s + 1`. -/
def embedMult (n : ℕ) (t : Fin n) (p : ℕ × ℕ) : ℕ × ℕ :=
  (n * p.1 + t.val, n * p.2 + (n - 1 - t.val))

theorem embedMult_sum (n : ℕ) (t : Fin n) (p : ℕ × ℕ) :
    (embedMult n t p).1 + (embedMult n t p).2 + 1 = n * (p.1 + p.2 + 1) := by
  have ht : t.val + (n - 1 - t.val) + 1 = n := by
    have := t.isLt
    omega
  simp only [embedMult]
  calc (n * p.1 + t.val) + (n * p.2 + (n - 1 - t.val)) + 1
      = n * p.1 + n * p.2 + (t.val + (n - 1 - t.val) + 1) := by ring
    _ = n * p.1 + n * p.2 + n := by rw [ht]
    _ = n * (p.1 + p.2 + 1) := by ring

theorem embedMult_dvd (n : ℕ) (t : Fin n) (p : ℕ × ℕ) :
    n ∣ ((embedMult n t p).1 + (embedMult n t p).2 + 1) :=
  ⟨p.1 + p.2 + 1, embedMult_sum n t p⟩

theorem embedMult_fst_mod (n : ℕ) (t : Fin n) (p : ℕ × ℕ) :
    (embedMult n t p).1 % n = t.val := by
  simp only [embedMult, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt t.isLt]

theorem embedMult_injective (n : ℕ) :
    Function.Injective (fun tp : Fin n × (ℕ × ℕ) => embedMult n tp.1 tp.2) := by
  rintro ⟨t₁, r₁, s₁⟩ ⟨t₂, r₂, s₂⟩ hEq
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by have := t₁.isLt; omega
  have h1 : n * r₁ + t₁.val = n * r₂ + t₂.val := congrArg Prod.fst hEq
  have h2 : n * s₁ + (n - 1 - t₁.val) = n * s₂ + (n - 1 - t₂.val) := congrArg Prod.snd hEq
  have ht : t₁ = t₂ := by
    apply Fin.ext
    have := congrArg (· % n) h1
    simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] using this
  subst ht
  have hr : r₁ = r₂ := by
    have := congrArg (· / n) h1
    simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt t₁.isLt] using this
  have hs : s₁ = s₂ := by
    have hlt : n - 1 - t₁.val < n := by have := t₁.isLt; omega
    have := congrArg (· / n) h2
    simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt hlt] using this
  simp [hr, hs]

theorem embedMult_surj (n : ℕ) (hn : 0 < n) (x : ℕ × ℕ) (hx : n ∣ (x.1 + x.2 + 1)) :
    ∃ t : Fin n, ∃ p : ℕ × ℕ, embedMult n t p = x := by
  let t : Fin n := ⟨x.1 % n, Nat.mod_lt x.1 hn⟩
  let p : ℕ × ℕ := (x.1 / n, x.2 / n)
  have hmod1 : x.1 % n < n := Nat.mod_lt x.1 hn
  have hmod2 : x.2 % n < n := Nat.mod_lt x.2 hn
  have hdiv1 : n * (x.1 / n) + x.1 % n = x.1 := Nat.div_add_mod x.1 n
  have hdiv2 : n * (x.2 / n) + x.2 % n = x.2 := Nat.div_add_mod x.2 n
  have hdvd : n ∣ (x.1 % n + x.2 % n + 1) := by
    rcases hx with ⟨c, hc⟩
    have hsum : n * (x.1 / n + x.2 / n) + (x.1 % n + x.2 % n + 1) = n * c := by
      linarith
    have hle : x.1 / n + x.2 / n ≤ c :=
      Nat.le_of_mul_le_mul_left (by omega : n * (x.1 / n + x.2 / n) ≤ n * c) hn
    refine ⟨c - (x.1 / n + x.2 / n), ?_⟩
    zify [hle]
    nlinarith
  rcases hdvd with ⟨c, hc⟩
  have hc1 : c = 1 := by
    cases c with
    | zero => omega
    | succ c' =>
      cases c' with
      | zero => rfl
      | succ c'' => nlinarith
  have hmod_sum : x.1 % n + x.2 % n + 1 = n := by rw [hc1, mul_one] at hc; exact hc
  refine ⟨t, p, ?_⟩
  ext
  · simpa [embedMult, t, p] using hdiv1
  · have : n - 1 - x.1 % n = x.2 % n := by omega
    simpa [embedMult, t, p, this] using hdiv2

theorem embedMult_slice_injective (n : ℕ) (t : Fin n) :
    Function.Injective (embedMult n t) := by
  intro p₁ p₂ h
  have := embedMult_injective n (a₁ := (t, p₁)) (a₂ := (t, p₂)) h
  simpa using congrArg Prod.snd this

/-- Splitting `ℕ × ℕ →₀ ℕ` into `Fin n → (ℕ × ℕ →₀ ℕ)` on multiples of `n` and a remainder matrix. -/
noncomputable def splitMatrixEquiv (n : ℕ) (hn : 0 < n) :
    (ℕ × ℕ →₀ ℕ) ≃
      (Fin n → (ℕ × ℕ →₀ ℕ)) × {B : ℕ × ℕ →₀ ℕ // ∀ x ∈ B.support, ¬ n ∣ (x.1 + x.2 + 1)} where
  toFun A :=
    (fun t => A.comapDomain (embedMult n t) (embedMult_slice_injective n t).injOn,
      ⟨A.filter (fun x => ¬ n ∣ (x.1 + x.2 + 1)), by
        intro x hx
        rw [Finsupp.support_filter, Finset.mem_filter] at hx
        exact hx.2⟩)
  invFun fB :=
    fB.2.1 + ∑ t : Fin n, (fB.1 t).mapDomain (embedMult n t)
  left_inv A := by
    ext x
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.filter_apply]
    by_cases hdvd : n ∣ (x.1 + x.2 + 1)
    · rw [if_neg (not_not.mpr hdvd), zero_add]
      rcases embedMult_surj n hn x hdvd with ⟨t₀, p₀, hEq⟩
      rw [Finset.sum_eq_single t₀]
      · rw [← hEq, Finsupp.mapDomain_apply (embedMult_slice_injective n t₀),
          Finsupp.comapDomain_apply]
      · intro t _ ht
        by_contra hne
        have hmem : x ∈ ((A.comapDomain (embedMult n t)
            (embedMult_slice_injective n t).injOn).mapDomain (embedMult n t)).support :=
          Finsupp.mem_support_iff.mpr hne
        have hsub := Finsupp.mapDomain_support hmem
        simp only [Finset.mem_image] at hsub
        rcases hsub with ⟨p, _, hp⟩
        have := embedMult_injective n (a₁ := (t, p)) (a₂ := (t₀, p₀)) (hp.trans hEq.symm)
        exact ht (congrArg Prod.fst this)
      · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
    · rw [if_pos hdvd]
      have hzero : ∀ t : Fin n,
          ((A.comapDomain (embedMult n t)
            (embedMult_slice_injective n t).injOn).mapDomain (embedMult n t)) x = 0 := by
        intro t
        by_contra hne
        have hmem : x ∈ ((A.comapDomain (embedMult n t)
            (embedMult_slice_injective n t).injOn).mapDomain (embedMult n t)).support :=
          Finsupp.mem_support_iff.mpr hne
        have hsub := Finsupp.mapDomain_support hmem
        simp only [Finset.mem_image] at hsub
        rcases hsub with ⟨p, _, hp⟩
        exact hdvd (hp ▸ embedMult_dvd n t p)
      simp [hzero]
  right_inv fB := by
    rcases fB with ⟨f, ⟨B, hB⟩⟩
    apply Prod.ext
    · funext t
      ext p
      rw [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
      have hB0 : B (embedMult n t p) = 0 := by
        by_contra hne
        exact hB _ (Finsupp.mem_support_iff.mpr hne) (embedMult_dvd n t p)
      rw [hB0, zero_add, Finset.sum_eq_single t]
      · exact Finsupp.mapDomain_apply (embedMult_slice_injective n t) (f t) p
      · intro t' _ ht'
        by_contra hne
        have hmem : embedMult n t p ∈ ((f t').mapDomain (embedMult n t')).support :=
          Finsupp.mem_support_iff.mpr hne
        have hsub := Finsupp.mapDomain_support hmem
        simp only [Finset.mem_image] at hsub
        rcases hsub with ⟨p', _, hp'⟩
        have := embedMult_injective n (a₁ := (t', p')) (a₂ := (t, p)) hp'
        exact ht' (congrArg Prod.fst this)
      · intro hnot; exact absurd (Finset.mem_univ t) hnot
    · apply Subtype.ext
      ext x
      rw [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
      by_cases hdvd : n ∣ (x.1 + x.2 + 1)
      · rw [if_neg (not_not.mpr hdvd)]
        by_contra hne
        exact hB x (Finsupp.mem_support_iff.mpr (Ne.symm hne)) hdvd
      · rw [if_pos hdvd]
        have hzero : ∀ t : Fin n, ((f t).mapDomain (embedMult n t)) x = 0 := by
          intro t
          by_contra hne
          have hmem : x ∈ ((f t).mapDomain (embedMult n t)).support :=
            Finsupp.mem_support_iff.mpr hne
          have hsub := Finsupp.mapDomain_support hmem
          simp only [Finset.mem_image] at hsub
          rcases hsub with ⟨p, _, hp⟩
          exact hdvd (hp ▸ embedMult_dvd n t p)
        simp [hzero]

/-! ### Part 6: Finiteness, `constVec`, powers of `macMahonAtProduct`, and main proof -/

/-- Constant exponent vector `h ↦ k` on a finite type `H`. -/
noncomputable def constVec (H : Type) [Fintype H] (k : ℕ) : H →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => k

theorem constVec_apply {H : Type} [Fintype H] (k : ℕ) (h : H) :
    constVec H k h = k := by
  simp [constVec]

theorem constVec_zero {H : Type} [Fintype H] : constVec H 0 = 0 := by
  ext h
  simp [constVec_apply]

theorem constVec_add {H : Type} [Fintype H] (k₁ k₂ : ℕ) :
    constVec H (k₁ + k₂) = constVec H k₁ + constVec H k₂ := by
  ext h
  simp [constVec_apply]

theorem constVec_sum {H : Type} [Fintype H] {ι : Type} (s : Finset ι) (g : ι → ℕ) :
    constVec H (∑ i ∈ s, g i) = ∑ i ∈ s, constVec H (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constVec_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, constVec_add, ih]

theorem eq_constVec_iff {H : Type} [Fintype H] [Zero H] (d : H →₀ ℕ) :
    (∀ h : H, d h = d 0) ↔ d = constVec H (d 0) := by
  constructor
  · intro hd
    ext h
    rw [constVec_apply]
    exact hd h
  · intro hd h
    rw [hd, constVec_apply, constVec_apply]

theorem finite_planePartitions_card (k : ℕ) :
    {P : Finset Box | IsPlanePartition P ∧ P.card = k}.Finite := by
  have hsub :
      {P : Finset Box | IsPlanePartition P ∧ P.card = k} ⊆
        (((Finset.range k ×ˢ (Finset.range k ×ˢ Finset.range k)).powerset : Finset (Finset Box)) :
          Set (Finset Box)) := by
    rintro P ⟨hP, hcard⟩
    simp only [Finset.mem_coe, Finset.mem_powerset]
    rintro ⟨i, j, l⟩ hmem
    simp only [Finset.mem_product, Finset.mem_range]
    have hi : i < k := by
      by_contra hge
      have h0 := ppHeight_eq_zero_of_ge hP (i := i) (j := j) (Or.inl (by omega))
      have := (mem_iff_lt_ppHeight hP i j l).mp hmem
      omega
    have hj : j < k := by
      by_contra hge
      have h0 := ppHeight_eq_zero_of_ge hP (i := i) (j := j) (Or.inr (by omega))
      have := (mem_iff_lt_ppHeight hP i j l).mp hmem
      omega
    have hl : l < k := by
      have hsubl : (Finset.range (l + 1)).image (fun z => (0, 0, z)) ⊆ P := by
        intro p hp
        simp only [Finset.mem_image, Finset.mem_range] at hp
        rcases hp with ⟨z, hz, rfl⟩
        exact hP (show (0, 0, z) ≤ (i, j, l) from ⟨Nat.zero_le _, Nat.zero_le _, by dsimp only; omega⟩) hmem
      have hinj : Function.Injective (fun z : ℕ => (0, 0, z)) := fun a b h => by
        simpa using congrArg (fun p : Box => p.2.2) h
      have := Finset.card_le_card hsubl
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range, hcard] at this
      omega
    exact ⟨hi, hj, hl⟩
  exact (Finset.finite_toSet _).subset hsub

theorem finite_planePartitions_card_le (k : ℕ) :
    {P : {Q : Finset Box // IsPlanePartition Q} | P.1.card ≤ k}.Finite := by
  have hsub :
      {P : {Q : Finset Box // IsPlanePartition Q} | P.1.card ≤ k} ⊆
        ⋃ j ∈ Finset.range (k + 1),
          {P : {Q : Finset Box // IsPlanePartition Q} | P.1.card = j} := by
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨P.1.card, by omega, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => ?_
  have hfin := finite_planePartitions_card j
  have hImg :
      {P : {Q : Finset Box // IsPlanePartition Q} | P.1.card = j} ⊆
        Subtype.val ⁻¹' {Q : Finset Box | IsPlanePartition Q ∧ Q.card = j} := by
    intro P hP
    exact ⟨P.2, hP⟩
  exact (hfin.preimage Subtype.val_injective.injOn).subset hImg

theorem finite_tuple_planePartitions (m k : ℕ) :
    {f : Fin m → {P : Finset Box // IsPlanePartition P} |
      ∑ i : Fin m, (f i).1.card = k}.Finite := by
  let S : Set {P : Finset Box // IsPlanePartition P} := {P | P.1.card ≤ k}
  have hS : S.Finite := finite_planePartitions_card_le k
  have hpi : (Set.pi Set.univ fun _ : Fin m => S).Finite := Set.Finite.pi fun _ => hS
  refine hpi.subset ?_
  intro f hf i _
  simp only [Set.mem_ofPred_eq] at hf
  simp only [S, Set.mem_ofPred_eq]
  have hle := Finset.single_le_sum (f := fun j : Fin m => (f j).1.card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

theorem finite_coloured_planePartitions {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a b c : H) (d : H →₀ ℕ) :
    {P : Finset Box | IsPlanePartition P ∧
      ∀ h : H, (P.filter fun p => boxColour a b c p = h).card = d h}.Finite := by
  classical
  refine (finite_planePartitions_card (∑ h : H, d h)).subset ?_
  rintro P ⟨hP, hcol⟩
  refine ⟨hP, ?_⟩
  have hmaps : ∀ p ∈ P, boxColour a b c p ∈ (Finset.univ : Finset H) :=
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise (f := boxColour a b c) hmaps]
  exact Finset.sum_congr rfl fun h _ => hcol h

/-- General fiberwise cardinality sum for `Set.ncard` on finite sets. -/
theorem ncard_eq_sum_fiberwise {α β : Type} [DecidableEq β]
    {S : Set α} (hS : S.Finite) (T : Finset β) (f : α → β) (hmaps : ∀ x ∈ S, f x ∈ T) :
    S.ncard = ∑ y ∈ T, (S ∩ {x | f x = y}).ncard := by
  classical
  have h1 : S.ncard = hS.toFinset.card := by
    rw [← Set.ncard_coe_finset hS.toFinset, Set.Finite.coe_toFinset]
  rw [h1]
  have hmaps' : ∀ x ∈ hS.toFinset, f x ∈ T := fun x hx => hmaps x (hS.mem_toFinset.mp hx)
  rw [Finset.card_eq_sum_card_fiberwise hmaps']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [hS.mem_toFinset]

/-- Combinatorial formula for the coefficients of `macMahonAtProduct H ^ m`. -/
theorem coeff_macMahonAtProduct_pow (H : Type) [AddCommGroup H] [Fintype H] (m : ℕ) :
    ∀ d : H →₀ ℕ,
      MvPowerSeries.coeff d (macMahonAtProduct H ^ m) =
        if ∀ h : H, d h = d 0 then
          Set.ncard {f : Fin m → {P : Finset Box // IsPlanePartition P} |
            ∑ i : Fin m, (f i).1.card = d 0}
        else 0 := by
  classical
  induction m with
  | zero =>
    intro d
    rw [pow_zero]
    by_cases hd : ∀ h : H, d h = d 0
    · rw [if_pos hd]
      by_cases h0 : d 0 = 0
      · have hd0 : d = 0 := by
          ext h
          rw [hd h, h0, Finsupp.coe_zero, Pi.zero_apply]
        rw [hd0, MvPowerSeries.coeff_one, if_pos rfl]
        have huniv :
            {f : Fin 0 → {P : Finset Box // IsPlanePartition P} |
              ∑ i : Fin 0, (f i).1.card = (0 : H →₀ ℕ) 0} = Set.univ := by
          ext f; simp
        rw [huniv, Set.ncard_univ, Nat.card_unique]
      · have hdne : d ≠ 0 := by
          intro hEq
          apply h0
          rw [hEq, Finsupp.coe_zero, Pi.zero_apply]
        rw [MvPowerSeries.coeff_one, if_neg hdne]
        have hempty :
            {f : Fin 0 → {P : Finset Box // IsPlanePartition P} |
              ∑ i : Fin 0, (f i).1.card = d 0} = ∅ := by
          ext f
          simp [Ne.symm h0]
        rw [hempty, Set.ncard_empty]
    · rw [if_neg hd]
      have hdne : d ≠ 0 := by
        intro hEq
        exact hd (fun h => by rw [hEq]; rfl)
      rw [MvPowerSeries.coeff_one, if_neg hdne]
  | succ m ih =>
    intro d
    rw [pow_succ, MvPowerSeries.coeff_mul]
    by_cases hd : ∀ h : H, d h = d 0
    · rw [if_pos hd]
      let S := {g : Fin (m + 1) → {P : Finset Box // IsPlanePartition P} |
        ∑ i : Fin (m + 1), (g i).1.card = d 0}
      have hS : S.Finite := finite_tuple_planePartitions (m + 1) (d 0)
      let proj (g : Fin (m + 1) → {P : Finset Box // IsPlanePartition P}) : (H →₀ ℕ) × (H →₀ ℕ) :=
        (constVec H (∑ i : Fin m, (g i.castSucc).1.card),
          constVec H (g (Fin.last m)).1.card)
      have hmaps : ∀ g ∈ S, proj g ∈ Finset.HasAntidiagonal.antidiagonal d := by
        intro g hg
        simp only [S, Set.mem_ofPred_eq] at hg
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext h
        simp only [proj, Finsupp.add_apply, constVec_apply]
        rw [← Fin.sum_univ_castSucc (f := fun i => (g i).1.card), hd h, hg]
      rw [ncard_eq_sum_fiberwise hS (Finset.HasAntidiagonal.antidiagonal d) proj hmaps]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [ih p.1, MvPowerSeries.coeff_apply]
      unfold macMahonAtProduct
      by_cases h1 : ∀ h : H, p.1 h = p.1 0
      · by_cases h2 : ∀ h : H, p.2 h = p.2 0
        · rw [if_pos h1, if_pos h2]
          have hcard_eq :
              Set.ncard {P : Finset Box | IsPlanePartition P ∧ P.card = p.2 0} =
                Set.ncard {P : {Q : Finset Box // IsPlanePartition Q} | P.1.card = p.2 0} := by
            refine Set.ncard_congr'
              { toFun := fun ⟨P, hP, hc⟩ => ⟨⟨P, hP⟩, hc⟩
                invFun := fun ⟨⟨P, hP⟩, hc⟩ => ⟨P, hP, hc⟩
                left_inv := fun ⟨_, _, _⟩ => rfl
                right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
          rw [hcard_eq, ← Set.ncard_prod]
          refine Set.ncard_congr'
            { toFun := fun ⟨⟨f, Q⟩, hf, hQ⟩ =>
                ⟨Fin.snoc f Q, ?_, ?_⟩
              invFun := fun ⟨g, hg, hproj⟩ =>
                ⟨(fun i => g i.castSucc, g (Fin.last m)), ?_, ?_⟩
              left_inv := by
                rintro ⟨⟨f, Q⟩, hf, hQ⟩
                apply Subtype.ext
                ext i <;> simp
              right_inv := by
                rintro ⟨g, hg, hproj⟩
                apply Subtype.ext
                ext i
                induction i using Fin.lastCases <;> simp }
          · simp only [S, Set.mem_ofPred_eq, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
            have h0 : p.1 0 + p.2 0 = d 0 := by
              simpa [Finsupp.add_apply] using congrArg (fun v : H →₀ ℕ => v 0) hp
            simp only [Set.mem_ofPred_eq] at hf hQ
            omega
          · simp only [Set.mem_ofPred_eq, proj, Fin.snoc_castSucc, Fin.snoc_last]
            simp only [Set.mem_ofPred_eq] at hf hQ
            rw [hf, hQ]
            ext h
            · rw [constVec_apply, h1 h]
            · rw [constVec_apply, h2 h]
          · simp only [Set.mem_ofPred_eq]
            simp only [Set.mem_ofPred_eq, proj] at hproj
            have := congrArg (fun v : H →₀ ℕ => v 0) (congrArg Prod.fst hproj)
            simpa [constVec_apply] using this
          · simp only [Set.mem_ofPred_eq]
            simp only [Set.mem_ofPred_eq, proj] at hproj
            have := congrArg (fun v : H →₀ ℕ => v 0) (congrArg Prod.snd hproj)
            simpa [constVec_apply] using this
        · rw [if_pos h1, if_neg h2, mul_zero]
          symm
          have hempty : S ∩ {g | proj g = p} = ∅ := by
            ext g
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and]
            intro _ hproj
            apply h2
            intro h
            have hEq := congrArg Prod.snd hproj
            rw [← hEq]
            simp [proj, constVec_apply]
          rw [hempty, Set.ncard_empty]
      · rw [if_neg h1, zero_mul]
        symm
        have hempty : S ∩ {g | proj g = p} = ∅ := by
          ext g
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro _ hproj
          apply h1
          intro h
          have hEq := congrArg Prod.fst hproj
          rw [← hEq]
          simp [proj, constVec_apply]
        rw [hempty, Set.ncard_empty]
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [ih p.1, MvPowerSeries.coeff_apply]
      unfold macMahonAtProduct
      by_cases h1 : ∀ h : H, p.1 h = p.1 0
      · by_cases h2 : ∀ h : H, p.2 h = p.2 0
        · exfalso
          apply hd
          intro h
          have hEq := congrArg (fun v : H →₀ ℕ => v h) hp
          have hEq0 := congrArg (fun v : H →₀ ℕ => v 0) hp
          simp only [Finsupp.add_apply] at hEq hEq0
          rw [← hEq, ← hEq0, h1 h, h2 h]
        · simp [h2]
      · simp [h1]

/-- Main theorem establishing `OMA.R_arxiv_1811_12857_R1.H1`. -/
theorem proof_H1 : OMA.R_arxiv_1811_12857_R1.H1 := by
  classical
  intro H _ _ a hgen
  let n := Fintype.card H
  have hn : 0 < n := Fintype.card_pos
  let Rem := {B : ℕ × ℕ →₀ ℕ // ∀ x ∈ B.support, ¬ n ∣ (x.1 + x.2 + 1)}
  let reduced : MvPowerSeries H ℕ := fun d =>
    Set.ncard {B : Rem | matrixColor a B.1 = d}
  refine ⟨reduced, ?_⟩
  ext d
  rw [MvPowerSeries.coeff_mul]
  change Set.ncard {P : Finset Box | IsPlanePartition P ∧
      ∀ h : H, (P.filter fun p => boxColour a (-a) 0 p = h).card = d h} = _
  let fullEquiv :
      {P : Finset Box // IsPlanePartition P} ≃
        (Fin n → {P : Finset Box // IsPlanePartition P}) × Rem :=
    pakFominEquiv.trans ((splitMatrixEquiv n hn).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (Fin n)) pakFominEquiv.symm) (Equiv.refl Rem)))
  have hcol_full :
      ∀ P : {Q : Finset Box // IsPlanePartition Q},
        matrixColor a (pakFominEquiv P) =
          constVec H (∑ t : Fin n, ((fullEquiv P).1 t).1.card) +
            matrixColor a (fullEquiv P).2.1 := by
    intro P
    let A := pakFominEquiv P
    let fB := splitMatrixEquiv n hn A
    have hA_eq : A = fB.2.1 + ∑ t : Fin n, (fB.1 t).mapDomain (embedMult n t) :=
      ((splitMatrixEquiv n hn).left_inv A).symm
    have h1 : matrixColor a A =
        matrixColor a fB.2.1 + ∑ t : Fin n, matrixColor a ((fB.1 t).mapDomain (embedMult n t)) := by
      conv_lhs => rw [hA_eq]
      rw [matrixColor_add, matrixColor_sum]
    have hterm : ∀ t : Fin n,
        matrixColor a ((fB.1 t).mapDomain (embedMult n t)) =
          constVec H (((fullEquiv P).1 t).1.card) := by
      intro t
      ext h
      rw [matrixColor_apply, constVec_apply]
      rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      have hcnt : ∀ p : ℕ × ℕ,
          intervalColorCount a (embedMult n t p) h = p.1 + p.2 + 1 :=
        fun p => intervalColorCount_of_dvd a hgen (embedMult n t p) (p.1 + p.2 + 1)
          (embedMult_sum n t p) h
      have hsum_eq :
          (fB.1 t).sum (fun p v => v * intervalColorCount a (embedMult n t p) h) =
            (fB.1 t).sum (fun p v => v * (p.1 + p.2 + 1)) :=
        Finsupp.sum_congr fun p _ => by rw [hcnt p]
      rw [hsum_eq]
      have hcard := card_pakFominEquiv ((fullEquiv P).1 t)
      have hpf : pakFominEquiv ((fullEquiv P).1 t) = fB.1 t := by
        simp [fullEquiv, fB, A]
      rw [hcard, hpf]
    rw [h1]
    simp_rw [hterm]
    rw [← constVec_sum, add_comm]
    rfl
  let S_PP : Set {P : Finset Box // IsPlanePartition P} :=
    {P | matrixColor a (pakFominEquiv P) = d}
  have hS_PP_eq :
      Set.ncard {P : Finset Box | IsPlanePartition P ∧
        ∀ h : H, (P.filter fun p => boxColour a (-a) 0 p = h).card = d h} =
      Set.ncard S_PP := by
    refine Set.ncard_congr'
      { toFun := fun ⟨P, hP, hcol⟩ =>
          ⟨⟨P, hP⟩, by
            ext h
            rw [← boxColour_filter_card_eq_matrixColor a ⟨P, hP⟩ h]
            exact hcol h⟩
        invFun := fun ⟨⟨P, hP⟩, hm⟩ =>
          ⟨P, hP, fun h => by
            rw [boxColour_filter_card_eq_matrixColor a ⟨P, hP⟩ h, hm]⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let S_pair : Set ((Fin n → {P : Finset Box // IsPlanePartition P}) × Rem) :=
    {x | constVec H (∑ t : Fin n, (x.1 t).1.card) + matrixColor a x.2.1 = d}
  have hS_pair_eq : Set.ncard S_PP = Set.ncard S_pair := by
    refine Set.ncard_congr'
      { toFun := fun ⟨P, hP⟩ => ⟨fullEquiv P, by
          simp only [S_pair, Set.mem_ofPred_eq]
          rw [← hcol_full P]
          exact hP⟩
        invFun := fun ⟨x, hx⟩ => ⟨fullEquiv.symm x, by
          simp only [S_PP, Set.mem_ofPred_eq]
          simp only [S_pair, Set.mem_ofPred_eq] at hx
          rw [hcol_full (fullEquiv.symm x)]
          simpa using hx⟩
        left_inv := fun ⟨P, _⟩ => Subtype.ext (fullEquiv.left_inv P)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (fullEquiv.right_inv x) }
  have hS_PP_fin : S_PP.Finite := by
    have hfin := finite_coloured_planePartitions a (-a) 0 d
    have hsub : S_PP ⊆ Subtype.val ⁻¹' {P : Finset Box | IsPlanePartition P ∧
        ∀ h : H, (P.filter fun p => boxColour a (-a) 0 p = h).card = d h} := by
      intro P hP
      refine ⟨P.2, fun h => ?_⟩
      rw [boxColour_filter_card_eq_matrixColor a P h]
      exact congrArg (fun v : H →₀ ℕ => v h) hP
    exact (hfin.preimage Subtype.val_injective.injOn).subset hsub
  have hS_pair_fin : S_pair.Finite := by
    have hImg : S_pair = fullEquiv '' S_PP := by
      ext x
      simp only [Set.mem_image]
      constructor
      · intro hx
        simp only [S_pair, Set.mem_ofPred_eq] at hx
        refine ⟨fullEquiv.symm x, ?_, fullEquiv.apply_symm_apply x⟩
        simp only [S_PP, Set.mem_ofPred_eq]
        rw [hcol_full (fullEquiv.symm x)]
        simpa using hx
      · rintro ⟨P, hP, rfl⟩
        simp only [S_pair, Set.mem_ofPred_eq]
        rw [← hcol_full P]
        exact hP
    rw [hImg]
    exact hS_PP_fin.image fullEquiv
  rw [hS_PP_eq, hS_pair_eq]
  let proj (x : (Fin n → {P : Finset Box // IsPlanePartition P}) × Rem) : (H →₀ ℕ) × (H →₀ ℕ) :=
    (constVec H (∑ t : Fin n, (x.1 t).1.card), matrixColor a x.2.1)
  have hmaps : ∀ x ∈ S_pair, proj x ∈ Finset.HasAntidiagonal.antidiagonal d := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact hx
  rw [ncard_eq_sum_fiberwise hS_pair_fin (Finset.HasAntidiagonal.antidiagonal d) proj hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨p₁, p₂⟩
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_macMahonAtProduct_pow H n p₁]
  change _ = (if ∀ h : H, p₁ h = p₁ 0 then _ else 0) * Set.ncard {B : Rem | matrixColor a B.1 = p₂}
  by_cases h1 : ∀ h : H, p₁ h = p₁ 0
  · rw [if_pos h1, ← Set.ncard_prod]
    congr 1
    ext ⟨f, B⟩
    simp only [S_pair, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, proj, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hEq1, hEq2⟩
      refine ⟨?_, hEq2⟩
      have := congrArg (fun v : H →₀ ℕ => v 0) hEq1
      simpa [constVec_apply] using this
    · rintro ⟨hf, hB⟩
      have hEq1 : constVec H (∑ t : Fin n, (f t).1.card) = p₁ := by
        rw [hf]
        exact ((eq_constVec_iff p₁).mp h1).symm
      refine ⟨?_, hEq1, hB⟩
      rw [hEq1, hB, hp]
  · rw [if_neg h1, zero_mul]
    have hempty : S_pair ∩ {x | proj x = (p₁, p₂)} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hproj
      apply h1
      intro h
      have hEq : (proj x).1 = p₁ := congrArg Prod.fst hproj
      rw [← hEq]
      simp [proj, constVec_apply]
    rw [hempty, Set.ncard_empty]

end OMA.P_arxiv_1811_12857_R1_H1

theorem OMA.solution : OMA.R_arxiv_1811_12857_R1.H1 :=
  OMA.P_arxiv_1811_12857_R1_H1.proof_H1
