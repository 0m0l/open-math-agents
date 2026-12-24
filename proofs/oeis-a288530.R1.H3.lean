import OMAReductions.R_oeis_a288530_R1

-- Step oeis-a288530.R1.H3: hypothesis H3 of reduction oeis-a288530.R1
-- Credit: @manolosake
-- H3 := ∀ d : ℕ, ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ ∀ j : ℕ, T (d + j) j = T (σ j) (σ j)

open OMA.S_oeis_a288530

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma tri_step (n : ℕ) : tri (n+1) = tri n + n + 1 := by
  have h : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by ring
  unfold tri
  rw [h]
  omega

private lemma tri_inc : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_step]
  omega

private lemma clock_cell (i : ℕ) :
    (pos i).2 ≤ (pos i).1 ∧ i + (pos i).2 = tri (pos i).1 + (pos i).1 := by
  induction i with
  | zero => simp [pos, tri]
  | succ i ih =>
    rw [pos]
    split
    · simp only
      omega
    · simp only [tri_step]
      omega

private lemma cell_at (n k : ℕ) (hk : k ≤ n) :
    pos (tri n + (n-k)) = (n,k) := by
  let i := tri n + (n-k)
  have h := clock_cell i
  have e : (pos i).1 = n := by
    rcases lt_trichotomy (pos i).1 n with hr | hr | hr
    · have hle := tri_inc.monotone (Nat.succ_le_of_lt hr)
      rw [tri_step] at hle
      omega
    · exact hr
    · have hle := tri_inc.monotone (Nat.succ_le_of_lt hr)
      rw [tri_step] at hle
      omega
  rw [e] at h
  exact Prod.ext e (show (pos i).2 = k by omega)

private lemma earlier (t : ℕ) (e : (ℕ × ℕ) × ℕ) :
    e ∈ terms t ↔ ∃ i < t, e = (pos i,a i) := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    change e ∈ (pos t, a t) :: terms t ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i, hi, he⟩)
      · exact ⟨t, by omega, he⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = t
      · subst i; exact Or.inl he
      · exact Or.inr ⟨i, by omega, he⟩

private def excluded (t : ℕ) : Finset ℕ :=
  ((terms t |>.filter fun e => onLine e.1 (pos t)).map Prod.snd).toFinset

private lemma excluded_iff (t v : ℕ) :
    v ∈ excluded t ↔ ∃ i < t, onLine (pos i) (pos t) ∧ a i = v := by
  simp only [excluded, List.mem_toFinset, List.mem_map, List.mem_filter, earlier,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨⟨i, hi, rfl⟩, hl⟩, hv⟩
    exact ⟨i, hi, hl, hv⟩
  · rintro ⟨i, hi, hl, hv⟩
    exact ⟨(pos i, a i), ⟨⟨i, hi, rfl⟩, hl⟩, hv⟩

private lemma fresh_at (t : ℕ) : a t ∉ excluded t :=
  Nat.find_spec (Infinite.exists_notMem_finset (excluded t))

private lemma place (t v : ℕ) (h : v ∉ excluded t) (lo : ∀ w < v, w ∈ excluded t) :
    a t = v := by
  have le : a t ≤ v := Nat.find_min' (Infinite.exists_notMem_finset (excluded t)) h
  exact le.antisymm (le_of_not_gt fun lt => fresh_at t (lo _ lt))

private lemma border (n : ℕ) : a (tri n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pn : pos (tri n) = (n,n) := by simpa using cell_at n n le_rfl
    apply place
    · intro hv
      obtain ⟨i, hi, hl, he⟩ := (excluded_iff _ _).mp hv
      have hc := clock_cell i
      have hr : (pos i).1 < n := by
        apply lt_of_not_ge
        intro h
        have := tri_inc.monotone h
        omega
      rw [pn] at hl
      simp only [onLine] at hl
      have eq : i = tri (pos i).1 := by omega
      have hv' := ih _ hr
      rw [← eq] at hv'
      omega
    · intro w hw
      refine (excluded_iff _ _).mpr ⟨tri w, tri_inc hw, ?_, ih w hw⟩
      have pw : pos (tri w) = (w,w) := by simpa using cell_at w w le_rfl
      rw [pn, pw]
      simp [onLine, Nat.add_comm]

private lemma distinct_line {i t : ℕ} (hl : onLine (pos i) (pos t)) (he : a i = a t) :
    i = t := by
  rcases lt_trichotomy i t with h | h | h
  · exact (fresh_at t ((excluded_iff _ _).mpr ⟨i, h, hl, he⟩)).elim
  · exact h
  · have hl' : onLine (pos t) (pos i) := by unfold onLine at *; omega
    exact (fresh_at i ((excluded_iff _ _).mpr ⟨t, h, hl', he.symm⟩)).elim

private lemma bound_hits (P : ℕ → ℕ → Prop) (n : ℕ) :
    ∃ B, ∀ w < n, (∃ t, P w t) → ∃ t ≤ B, P w t := by
  induction n with
  | zero => exact ⟨0, by intro w hw; omega⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases h : ∃ t, P n t
    · obtain ⟨t, ht⟩ := h
      refine ⟨max B t, ?_⟩
      intro w hw hit
      by_cases e : w = n
      · exact ⟨t, le_max_right _ _, e.symm ▸ ht⟩
      obtain ⟨s, hs, hp⟩ := hB w (by omega) hit
      exact ⟨s, hs.trans (le_max_left _ _), hp⟩
    · refine ⟨B, ?_⟩
      intro w hw hit
      by_cases e : w = n
      · exact (h (e ▸ hit)).elim
      exact hB w (by omega) hit

private lemma row_le {i t : ℕ} (hit : i < t) : (pos i).1 ≤ (pos t).1 := by
  by_contra! h
  have hle := tri_inc.monotone (Nat.succ_le_of_lt h)
  rw [tri_step] at hle
  have := clock_cell i
  have := clock_cell t
  omega

private lemma row_time (i : ℕ) : (pos i).1 ≤ i := by
  have hin : (pos i).1 ≤ tri (pos i).1 := tri_inc.id_le _
  have := clock_cell i
  omega

private def dt (d j : ℕ) := tri (d+j) + d

private lemma dp (d j : ℕ) : pos (dt d j) = (d+j,j) := by
  simpa [dt] using cell_at (d+j) j (by omega)

private lemma di (d : ℕ) : Function.Injective fun j => a (dt d j) := by
  intro j k h
  have hl : onLine (pos (dt d j)) (pos (dt d k)) := by
    rw [dp, dp]
    simp only [onLine]
    omega
  have e := congrArg pos (distinct_line hl h)
  rw [dp, dp] at e
  exact congrArg Prod.snd e

private lemma ds (d : ℕ) : Function.Surjective fun j => a (dt d j) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    obtain ⟨B, hB⟩ := bound_hits (fun w i => a (dt d i) = w) v
    obtain ⟨C, hC⟩ := bound_hits (fun e i => (pos i).1 = e + (pos i).2 ∧ a i = v) d
    let j := B + 2*C + 1
    by_contra miss
    apply miss
    refine ⟨j, place (dt d j) v ?_ ?_⟩
    · intro hv
      obtain ⟨i, hi, hl, he⟩ := (excluded_iff _ _).mp hv
      have hr := row_le hi
      rw [dp] at hr hl
      simp only [onLine] at hl
      simp only at hr
      have hc := clock_cell i
      have hs : (pos i).1 - (pos i).2 ≤ d := by
        unfold dt at hi
        by_cases er : (pos i).1 = d+j
        · rw [er] at hc
          omega
        omega
      rcases hs.eq_or_lt with eq | lt
      · have er : (pos i).1 = d + (pos i).2 := by omega
        have ee : i = dt d (pos i).2 := by
          unfold dt
          rw [← er]
          omega
        exact miss ⟨(pos i).2, (congrArg a ee).symm.trans he⟩
      · obtain ⟨s, hb, es, ev⟩ := hC _ lt ⟨i, by omega, he⟩
        have el : onLine (pos i) (pos s) := by unfold onLine; omega
        have hsi := distinct_line el (he.trans ev.symm)
        have := row_time i
        omega
    · intro w hw
      obtain ⟨k, hk, he⟩ := hB w hw (ih w hw)
      refine (excluded_iff _ _).mpr ⟨dt d k, ?_, ?_, he⟩
      · exact Nat.add_lt_add_right (tri_inc (show d+k < d+j by omega)) _
      · rw [dp, dp]
        simp only [onLine]
        omega

theorem OMA.solution : OMA.R_oeis_a288530_R1.H3 := by
  intro d
  refine ⟨fun j => a (dt d j), ⟨di d, ds d⟩, ?_⟩
  intro j
  have h : ∀ n, T n n = n := by
    intro n
    simpa only [T, Nat.sub_self, Nat.add_zero, tri] using border n
  rw [h]
  simp [T, dt, tri]
