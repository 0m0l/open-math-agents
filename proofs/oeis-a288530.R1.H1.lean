import OMAReductions.R_oeis_a288530_R1

-- Step oeis-a288530.R1.H1: hypothesis H1 of reduction oeis-a288530.R1
-- Credit: @manolosake
-- H1 := ∀ k : ℕ, Function.Bijective fun j : ℕ => T (k + j) k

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

-- The sum of m distinct nonnegative integers is at least m(m-1)/2.
private lemma spread (s : Finset ℕ) :
    s.card ^ 2 ≤ 2 * (∑ i ∈ s, i) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ha : a ∉ s := fun h => (lt a h).false
    have hs : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (lt x hx)
    have hc := Finset.card_le_card hs
    rw [Finset.card_range] at hc
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith

private lemma spread_map {s : Finset ℕ} {f : ℕ → ℕ} (h : Set.InjOn f ↑s) :
    s.card ^ 2 ≤ 2 * (∑ i ∈ s, f i) + s.card := by
  have hs := spread (s.image f)
  rw [Finset.card_image_iff.mpr h, Finset.sum_image h] at hs
  exact hs

-- All selected occurrences of one symbol on different rows (or different
-- antidiagonals) have different columns and different diagonal offsets.
private lemma cost (s : Finset ℕ) (t : ℕ → ℕ) (v u L : ℕ) (hv : ∀ n, a (t n) = v)
    (hw : ∀ n ∈ s, (pos (t n)).1 - (pos (t n)).2 + u * (pos (t n)).2 = n + L) :
    (1 + u) * s.card^2 ≤ 2 * (∑ n ∈ s, n) + 2 * s.card * L + (1 + u) * s.card := by
  let D := fun n => (pos (t n)).1 - (pos (t n)).2
  let C := fun n => (pos (t n)).2
  have uniq : ∀ i ∈ s, ∀ j ∈ s, onLine (pos (t i)) (pos (t j)) → i = j := by
    intro i hi j hj hl
    have he := distinct_line hl ((hv i).trans (hv j).symm)
    have hi' := hw i hi
    rw [he, hw j hj] at hi'
    omega
  have hd : Set.InjOn D ↑s := by
    intro i hi j hj he
    apply uniq i hi j hj
    have h1 := clock_cell (t i)
    have h2 := clock_cell (t j)
    unfold D at he
    unfold onLine
    omega
  have hc : Set.InjOn C ↑s := by
    intro i hi j hj he
    exact uniq i hi j hj (Or.inr (Or.inl he))
  have eq : ∑ i ∈ s, (D i + u * C i) = ∑ i ∈ s, (i + L) :=
    Finset.sum_congr rfl hw
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul] at eq
  nlinarith only [spread_map hd, Nat.mul_le_mul_left u (spread_map hc), eq]

private lemma quadratic (x y : ℕ) :
    6 * (x+y)^2 ≤ 5 * (2*x^2 + 3*y^2) := by
  zify
  nlinarith [sq_nonneg (2*(x : ℤ)-3*y)]

-- One occurrence may block both a row and an antidiagonal. Partition the
-- rows by which kind of blocker was chosen, and count within each class.
private lemma no_cover (k L v : ℕ) (t : ℕ → ℕ) (hv : ∀ n, a (t n) = v)
    (hc : ∀ n, (pos (t n)).1 = n + L ∨
      (pos (t n)).1 + (pos (t n)).2 = n + L + k) : False := by
  classical
  let N := 20 * (L+k+1)
  let p := fun n => (pos (t n)).1 = n + L
  let S := (Finset.range N).filter p
  let U := (Finset.range N).filter (fun n => ¬p n)
  have hS := cost S t v 1 L hv (by
    intro n hn
    have h : (pos (t n)).1 = n + L := (Finset.mem_filter.mp hn).2
    have := clock_cell (t n)
    omega)
  have hU := cost U t v 2 (L+k) hv (by
    intro n hn
    have h := (hc n).resolve_left (Finset.mem_filter.mp hn).2
    have := clock_cell (t n)
    omega)
  have hcard : S.card + U.card = N := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range N) p)
  have hsum : (∑ i ∈ S, i) + (∑ i ∈ U, i) = ∑ i ∈ Finset.range N, i :=
    Finset.sum_filter_add_sum_filter_not _ p _
  have hr : (∑ i ∈ Finset.range N, i) * 2 ≤ N^2 := by
    rw [Finset.sum_range_id_mul_two, sq]
    exact Nat.mul_le_mul_left N (Nat.sub_le _ _)
  have hq := quadratic S.card U.card
  rw [hcard] at hq
  have hc' : (S.card + U.card) * (L+k) = N * (L+k) := by rw [hcard]
  have bound : 6*N^2 ≤ 5*(N^2 + 2*N*(L+k) + 3*N) := by
    nlinarith only [hS, hU, hcard, hsum, hr, hq, hc', Nat.zero_le (S.card*k),
      Nat.zero_le S.card]
  unfold N at bound
  nlinarith

private def ct (k j : ℕ) := tri (k+j) + j

private lemma cp (k j : ℕ) : pos (ct k j) = (k+j,k) := by
  simpa [ct] using cell_at (k+j) k (by omega)

private lemma ci (k : ℕ) : Function.Injective fun j => a (ct k j) := by
  intro j l h
  have hl : onLine (pos (ct k j)) (pos (ct k l)) := by
    rw [cp, cp]
    exact Or.inr (Or.inl rfl)
  have e := congrArg pos (distinct_line hl h)
  rw [cp, cp, Prod.mk.injEq] at e
  omega

private lemma cs (k : ℕ) : Function.Surjective fun j => a (ct k j) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    obtain ⟨B, hB⟩ := bound_hits (fun w i => a (ct k i) = w) v
    obtain ⟨C, hC⟩ := bound_hits (fun e i => (pos i).2 = e ∧ a i = v) k
    by_contra miss
    -- After this threshold every smaller symbol has appeared in the column,
    -- and no occurrence in a smaller column can lie on the current diagonal.
    let L := k + B + C + 1
    have cover : ∀ n, ∃ i, a i = v ∧
        ((pos i).1 = n + L ∨ (pos i).1 + (pos i).2 = n + L + k) := by
      intro n
      let j := n + B + C + 1
      have e : k+j = n+L := by omega
      have blocked : v ∈ excluded (ct k j) := by
        by_contra hv
        apply miss
        refine ⟨j, place (ct k j) v hv ?_⟩
        intro w hw
        obtain ⟨l, hl, he⟩ := hB w hw (ih w hw)
        refine (excluded_iff _ _).mpr ⟨ct k l, ?_, ?_, he⟩
        · have hlt := tri_inc (show k+l < k+j by omega)
          unfold ct
          omega
        · rw [cp, cp]
          exact Or.inr (Or.inl rfl)
      obtain ⟨i, hi, hl, he⟩ := (excluded_iff _ _).mp blocked
      refine ⟨i, he, ?_⟩
      have hr := row_le hi
      rw [cp] at hr hl
      simp only [onLine] at hl
      simp only at hr
      have hc := clock_cell i
      by_cases col : (pos i).2 = k
      · have ee : i = ct k ((pos i).1-k) := by
          unfold ct
          rw [Nat.add_sub_of_le (by omega : k ≤ (pos i).1)]
          omega
        exact (miss ⟨(pos i).1-k, (congrArg a ee).symm.trans he⟩).elim
      by_cases small : (pos i).2 < k
      · obtain ⟨s, hs, es, ev⟩ := hC _ small ⟨i, rfl, he⟩
        have el : onLine (pos i) (pos s) := Or.inr (Or.inl es.symm)
        have hsi := distinct_line el (he.trans ev.symm)
        have := row_time i
        omega
      omega
    choose t ht hcov using cover
    exact no_cover k L v t ht hcov

theorem OMA.solution : OMA.R_oeis_a288530_R1.H1 := by
  intro k
  have h : (fun j => T (k+j) k) = (fun j => a (ct k j)) := by
    funext j
    simp [T, ct, tri]
  rw [h]
  exact ⟨ci k, cs k⟩
