import OMAStatements.S_mo_279794


/-!
# The ballot theorem for the simple walk: no return to the origin

Among the walks of `T` steps `+1` or `-1` that end at `N`, the proportion of those that never
return to `0` is `|N| / T`.

Plan of the proof, adapted from #50743.
* `walks T` lists the walks of length `T`; counting a subtype of `List.Vector Bool T` is counting
  in `walks T` (`card_vector`), and a count over `walks (T + 1)` splits by the first step
  (`card_split`).
* `c T N` is the number of walks of length `T` ending at `N`, and `g T N h` the number of those
  whose positions after `1, ..., T` steps all differ from `h`. Splitting by the first step gives
  `c (T + 1) N = c T (N - 1) + c T (N + 1)` and a similar rule for `g`, where the level `h` is
  shifted by the first step.
* By induction on `T` (the reflection principle in recursive form), for `h ≥ 1`:
  `g T N h = c T N - c T (2 h - N)` if `N < h`, and `g T N h = 0` otherwise.
* Also by induction, `(T - M) c T M = (T + M + 2) c T (M + 2)`.
* A walk of `T + 1` steps that avoids `0` starts with a step up and then avoids `-1`, or starts
  with a step down and then avoids `1`. With the two facts above this gives
  `(T + 1) g (T + 1) N 0 = |N| c (T + 1) N`.
-/

namespace OMA.B279794

open OMA.S_mo_279794

/-- The end point of a walk. -/
def tot (w : List Bool) : ℤ := (w.map step).sum

/-- `avB h w`: the positions of `w` after `1, ..., length w` steps all differ from `h`. -/
def avB : ℤ → List Bool → Bool
  | _, [] => true
  | h, b :: w => decide (step b ≠ h) && avB (h - step b) w

/-- The walks of length `T`. -/
def walks : ℕ → Finset (List Bool)
  | 0 => {[]}
  | T + 1 => (walks T).image (fun w => true :: w) ∪ (walks T).image (fun w => false :: w)

theorem mem_walks (T : ℕ) (w : List Bool) : w ∈ walks T ↔ w.length = T := by
  induction T generalizing w with
  | zero => simp [walks]
  | succ T ih =>
    cases w with
    | nil => simp [walks]
    | cons b w => cases b <;> simp [walks, ih]

/-- A count over the walks of length `T + 1` splits by the first step. -/
theorem card_split (T : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((walks (T + 1)).filter P).card =
      ((walks T).filter (fun w => P (true :: w))).card +
        ((walks T).filter (fun w => P (false :: w))).card := by
  have hd : Disjoint (((walks T).image (fun w => true :: w)).filter P)
      (((walks T).image (fun w => false :: w)).filter P) := by
    simp [Finset.disjoint_left]
  have inj (b : Bool) : Function.Injective (fun w : List Bool => b :: w) :=
    fun _ _ h => by simpa using h
  rw [walks, Finset.filter_union, Finset.card_union_of_disjoint hd, Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ (inj true), Finset.card_image_of_injective _ (inj false)]

/-- Counting walks in `List.Vector Bool T` is counting in `walks T`. -/
theorem card_vector (T : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    Nat.card {w : List.Vector Bool T // P w.toList} = ((walks T).filter P).card := by
  have e : {w : List.Vector Bool T // P w.toList} ≃ {l : List Bool // l ∈ (walks T).filter P} :=
    { toFun := fun w => ⟨w.1.1, Finset.mem_filter.mpr ⟨(mem_walks T _).mpr w.1.2, w.2⟩⟩
      invFun := fun l => ⟨⟨l.1, (mem_walks T l.1).mp (Finset.mem_filter.mp l.2).1⟩,
        (Finset.mem_filter.mp l.2).2⟩
      left_inv := fun w => rfl
      right_inv := fun l => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of walks of length `T` ending at `N`. -/
def c (T : ℕ) (N : ℤ) : ℤ := (((walks T).filter (fun w => tot w = N)).card : ℤ)

/-- The number of walks of length `T` ending at `N` that avoid `h` after the start. -/
def g (T : ℕ) (N h : ℤ) : ℤ :=
  (((walks T).filter (fun w => tot w = N ∧ avB h w = true)).card : ℤ)

theorem tot_cons (b : Bool) (w : List Bool) : tot (b :: w) = step b + tot w := by
  simp [tot]

theorem c_zero (N : ℤ) : c 0 N = if N = 0 then 1 else 0 := by
  rw [c, walks, Finset.filter_singleton]
  simp only [tot, List.map_nil, List.sum_nil, show (0 : ℤ) = N ↔ N = 0 from eq_comm]
  split <;> simp

theorem g_zero (N h : ℤ) : g 0 N h = if N = 0 then 1 else 0 := by
  rw [g, walks, Finset.filter_singleton]
  simp only [tot, List.map_nil, List.sum_nil, avB, and_true, show (0 : ℤ) = N ↔ N = 0 from eq_comm]
  split <;> simp

theorem c_succ (T : ℕ) (N : ℤ) : c (T + 1) N = c T (N - 1) + c T (N + 1) := by
  unfold c
  rw [card_split]
  simp [tot_cons, step, show ∀ z : ℤ, 1 + z = N ↔ z = N - 1 by intro z; omega,
    show ∀ z : ℤ, -1 + z = N ↔ z = N + 1 by intro z; omega]

theorem g_succ (T : ℕ) (N h : ℤ) :
    g (T + 1) N h = (if h = 1 then 0 else g T (N - 1) (h - 1)) +
      (if h = -1 then 0 else g T (N + 1) (h + 1)) := by
  unfold g
  rw [card_split, Nat.cast_add]
  congr 1
  · by_cases e : h = 1
    · simp [e, avB, step]
    · simp [e, Ne.symm e, tot_cons, avB, step, show ∀ z : ℤ, 1 + z = N ↔ z = N - 1 by intro z; omega]
  · by_cases e : h = -1
    · simp [e, avB, step]
    · simp [e, Ne.symm e, tot_cons, avB, step, show ∀ z : ℤ, -1 + z = N ↔ z = N + 1 by intro z; omega]

theorem c_symm : ∀ (T : ℕ) (N : ℤ), c T (-N) = c T N := by
  intro T
  induction T with
  | zero =>
    intro N
    rw [c_zero, c_zero]
    simp
  | succ T ih =>
    intro N
    rw [c_succ, c_succ, show -N - 1 = -(N + 1) by ring, show -N + 1 = -(N - 1) by ring, ih, ih]
    ring

theorem g_symm : ∀ (T : ℕ) (N h : ℤ), g T (-N) (-h) = g T N h := by
  intro T
  induction T with
  | zero =>
    intro N h
    rw [g_zero, g_zero]
    simp
  | succ T ih =>
    intro N h
    rw [g_succ, g_succ, show -N - 1 = -(N + 1) by ring, show -h - 1 = -(h + 1) by ring,
      show -N + 1 = -(N - 1) by ring, show -h + 1 = -(h - 1) by ring, ih, ih]
    simp only [show -h = 1 ↔ h = -1 by omega, neg_inj]
    exact add_comm _ _

/-- The reflection principle in recursive form. -/
theorem g_reflect : ∀ (T : ℕ) (h N : ℤ), 1 ≤ h →
    g T N h = if N < h then c T N - c T (2 * h - N) else 0 := by
  intro T
  induction T with
  | zero =>
    intro h N hh
    rw [g_zero, c_zero, c_zero]
    split_ifs <;> omega
  | succ T ih =>
    intro h N hh
    rw [g_succ, if_neg (by omega : h ≠ -1), c_succ, c_succ, ih (h + 1) (N + 1) (by omega),
      show 2 * (h + 1) - (N + 1) = 2 * h - N + 1 by ring]
    simp only [add_lt_add_iff_right]
    by_cases e : h = 1
    · subst h
      rw [if_pos rfl, show (2 : ℤ) * 1 - N - 1 = -(N - 1) by ring, c_symm]
      split <;> ring
    · rw [if_neg e, ih (h - 1) (N - 1) (by omega),
        show 2 * (h - 1) - (N - 1) = 2 * h - N - 1 by ring]
      simp only [sub_lt_sub_iff_right]
      split <;> ring

theorem c_ratio : ∀ (T : ℕ) (M : ℤ),
    ((T : ℤ) - M) * c T M = ((T : ℤ) + M + 2) * c T (M + 2) := by
  intro T
  induction T with
  | zero =>
    intro M
    rw [c_zero, c_zero]
    split_ifs <;> simp_all
  | succ T ih =>
    intro M
    have h1 := ih (M - 1)
    have h2 := ih (M + 1)
    rw [show M - 1 + 2 = M + 1 by ring] at h1
    rw [c_succ, c_succ, show M + 2 - 1 = M + 1 by ring, show M + 2 + 1 = M + 1 + 2 by ring]
    push_cast
    linear_combination h1 + h2

/-- The ballot identity. -/
theorem ballot (T : ℕ) (N : ℤ) : ((T : ℤ) + 1) * g (T + 1) N 0 = |N| * c (T + 1) N := by
  have hs := g_symm T (-(N - 1)) 1
  rw [neg_neg] at hs
  rw [g_succ, if_neg (by decide), if_neg (by decide), c_succ, zero_sub, zero_add, hs,
    g_reflect T 1 (-(N - 1)) le_rfl, g_reflect T 1 (N + 1) le_rfl,
    show (2 : ℤ) * 1 - -(N - 1) = N + 1 by ring,
    show (2 : ℤ) * 1 - (N + 1) = -(N - 1) by ring, c_symm]
  have key := c_ratio T (N - 1)
  rw [show N - 1 + 2 = N + 1 by ring] at key
  rcases lt_trichotomy N 0 with h | rfl | h
  · rw [if_neg (by omega), if_pos (by omega), abs_of_neg h]
    linear_combination -key
  · norm_num
  · rw [if_pos (by omega), if_neg (by omega), abs_of_pos h]
    linear_combination key

theorem pos_cons (b : Bool) (w : List Bool) (k : ℕ) :
    pos (b :: w) (k + 1) = step b + pos w k := by
  simp [pos]

theorem pos_zero (w : List Bool) : pos w 0 = 0 := by
  simp [pos]

theorem pos_length (w : List Bool) : pos w w.length = tot w := by
  simp [pos, tot]

/-- `avB h w` says that the positions of `w` after `1, ..., length w` steps differ from `h`. -/
theorem avB_iff : ∀ (w : List Bool) (h : ℤ),
    (∀ k, 0 < k → k ≤ w.length → pos w k ≠ h) ↔ avB h w = true := by
  intro w
  induction w with
  | nil =>
    intro h
    simp only [avB, iff_true]
    intro k hk hk'
    simp at hk'
    omega
  | cons b w ih =>
    intro h
    have e : avB h (b :: w) = true ↔ step b ≠ h ∧ avB (h - step b) w = true := by
      simp [avB]
    rw [e, ← ih (h - step b)]
    constructor
    · intro H
      refine ⟨?_, ?_⟩
      · have k1 := H 1 (by norm_num) (by simp)
        rw [pos_cons, pos_zero] at k1
        intro hc
        exact k1 (by linarith)
      · intro k hk hk' hc
        have k1 := H (k + 1) (by omega) (by simpa using hk')
        rw [pos_cons] at k1
        exact k1 (by linarith)
    · rintro ⟨H1, H2⟩ k hk hk'
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pos_cons]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [pos_zero]
        intro hc
        exact H1 (by linarith)
      · intro hc
        exact H2 j hj (by simpa using hk') (by linarith)

end OMA.B279794

open OMA.S_mo_279794 OMA.B279794 in
theorem OMA.solution : type_of% @OMA.S_mo_279794.main := by
  intro T N hT hC
  classical
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hc : Nat.card {w : List.Vector Bool (S + 1) // pos w.toList (S + 1) = N} =
      ((walks (S + 1)).filter (fun w => tot w = N)).card := by
    rw [card_vector (S + 1) (fun l => pos l (S + 1) = N)]
    congr 1
    apply Finset.filter_congr
    intro w hw
    rw [← (mem_walks (S + 1) w).mp hw, pos_length]
  have hg : Nat.card {w : List.Vector Bool (S + 1) //
      pos w.toList (S + 1) = N ∧ NoReturn w.toList} =
      ((walks (S + 1)).filter (fun w => tot w = N ∧ avB 0 w = true)).card := by
    rw [card_vector (S + 1) (fun l => pos l (S + 1) = N ∧ NoReturn l)]
    congr 1
    apply Finset.filter_congr
    intro w hw
    have e1 : pos w (S + 1) = tot w := by
      rw [← (mem_walks (S + 1) w).mp hw, pos_length]
    have e2 : NoReturn w ↔ avB 0 w = true := avB_iff w 0
    rw [e1, e2]
  have key := ballot S N
  unfold g c at key
  rw [hc] at hC
  rw [hc, hg]
  have hC' : (((walks (S + 1)).filter (fun w => tot w = N)).card : ℚ) ≠ 0 := by
    exact_mod_cast hC.ne'
  have hT' : ((S + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero S
  rw [div_eq_div_iff hC' hT']
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  push_cast
  linarith
