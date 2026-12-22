import OMAStatements.S_mo_363032

/-!
# Disproof of MathOverflow 363032

We refute the first conjunct of `OMA.S_mo_363032.main` at `p = 1`:
1. Using the cyclic rank of a remaining player relative to the current shooter, we show that at
   `p = 1` the winning probability `s 1 n (k + 1)` satisfies the exact recurrence `w n k`.
2. With weight `gam n k = n + (k + 2) / (n - 1)`, the rescaled operator `stepV n` is an exact
   `L^∞` contraction (`row sum ≤ 1`) for all `n ≥ 40`, with row-sum deficit `≤ 2 / (n * (n - 1))`.
3. The traveling cosine wave `gWave n k = 1 + (9 / 20) * cos (2 * π * (k / n - H_n))` has
   one-step residual `≤ 13 / (n * (n - 1))` for all `n ≥ 50`.
4. Exact single-pass integer interval arithmetic verified by `decide` at `n = 50` shows
   `|gam 50 k * w 50 k - gWave 50 k| ≤ 7 / 100`, whence telescoping gives
   `|gam n k * w n k - gWave n k| ≤ 33 / 100` for all `n ≥ 50` and `k < n`.
5. Assuming `B(n) / n → L`, divergence of the harmonic series `H_n` produces arbitrarily large `n`
   where `gWave n (B n - 1)` is near its trough `1 - 9 / 20` while some `k_* < n` is near its peak
   `1 + 9 / 20`, yielding `s 1 n (k_* + 1) > s 1 n (B n)` and contradicting `IsBest 1 n (B n)`.
-/

namespace MO363032

open Filter Topology
open scoped Classical

section CyclicRank

/-- Strict cyclic order starting at `i`: `[i, n)` precedes `[0, i)`. -/
def cycLt {n : ℕ} (i x y : Fin n) : Prop :=
  (i ≤ x ∧ x < y) ∨ (y < i ∧ i ≤ x) ∨ (x < y ∧ y < i)

/-- Cyclic rank of `k` among `A` starting from shooter `i`. -/
noncomputable def cyclicRank {n : ℕ} (A : Finset (Fin n)) (i k : Fin n) : ℕ :=
  (A.filter fun x ↦ cycLt i x k).card

lemma cycLt_irrefl {n : ℕ} (i x : Fin n) : ¬ cycLt i x x := by
  unfold cycLt
  omega

lemma cycLt_asymm {n : ℕ} {i x y : Fin n} (h : cycLt i x y) : ¬ cycLt i y x := by
  unfold cycLt at h ⊢
  omega

lemma cycLt_trichotomy {n : ℕ} (i x y : Fin n) (hne : x ≠ y) :
    cycLt i x y ∨ cycLt i y x := by
  unfold cycLt
  have hval : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
  omega

lemma cycLt_self_left {n : ℕ} {i x : Fin n} (hne : x ≠ i) : cycLt i i x := by
  unfold cycLt
  have hval : x.val ≠ i.val := fun h ↦ hne (Fin.ext h)
  omega

lemma cyclicRank_self {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    cyclicRank A i i = 0 := by
  unfold cyclicRank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  unfold cycLt
  omega

lemma cyclicRank_lt_card {n : ℕ} {A : Finset (Fin n)} {i k : Fin n} (hk : k ∈ A) :
    cyclicRank A i k < A.card := by
  unfold cyclicRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro hEq
  have hk' : k ∈ A.filter (fun x ↦ cycLt i x k) := hEq.symm ▸ hk
  exact cycLt_irrefl i k (Finset.mem_filter.mp hk').2

lemma cyclicRank_pos_of_ne {n : ℕ} {A : Finset (Fin n)} {i k : Fin n}
    (hi : i ∈ A) (hne : k ≠ i) : 0 < cyclicRank A i k := by
  unfold cyclicRank
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, cycLt_self_left hne⟩⟩

lemma cyclicRank_univ_zero {n : ℕ} (h0 : 0 < n) (k : Fin n) :
    cyclicRank (Finset.univ : Finset (Fin n)) ⟨0, h0⟩ k = k.val := by
  unfold cyclicRank
  have hfilt :
      (Finset.univ.filter fun x : Fin n ↦ cycLt ⟨0, h0⟩ x k) = Finset.Iio k := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Iio]
    simp only [Finset.mem_univ, true_and, cycLt]
    constructor
    · intro h
      rcases h with ⟨_, hlt⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩
      · exact hlt
      · exact (Nat.not_lt_zero k.val hlt).elim
      · exact hlt
    · intro hlt
      left
      exact ⟨Nat.zero_le x.val, hlt⟩
  rw [hfilt, Fin.card_Iio]

lemma nextShooter_mem {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) (i : Fin n) :
    OMA.S_mo_363032.nextShooter A i ∈ A := by
  unfold OMA.S_mo_363032.nextShooter
  split_ifs with h1
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h1)).1
  · exact Finset.min'_mem _ hA

lemma nextShooter_cycLt_i {n : ℕ} {A : Finset (Fin n)} {i x : Fin n}
    (hcard : 2 ≤ A.card) (hx : x ∈ A) :
    cycLt (OMA.S_mo_363032.nextShooter A i) x i ↔ x ≠ i := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  unfold OMA.S_mo_363032.nextShooter
  split_ifs with h1
  · set i' := (A.filter fun j ↦ i < j).min' h1
    have hi'mem : i' ∈ A.filter fun j ↦ i < j := Finset.min'_mem _ h1
    have hi'gt : i < i' := (Finset.mem_filter.mp hi'mem).2
    constructor
    · intro h hxi
      rw [hxi] at h
      exact cycLt_irrefl i' i h
    · intro hne
      by_cases hix : i < x
      · have hle : i' ≤ x := Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx, hix⟩)
        unfold cycLt
        right; left
        exact ⟨hi'gt, hle⟩
      · have hxi : x < i := by
          have : x.val ≠ i.val := fun h ↦ hne (Fin.ext h)
          change ¬ (i.val < x.val) at hix
          change x.val < i.val
          omega
        unfold cycLt
        right; right
        exact ⟨hxi, hi'gt⟩
  · set i' := A.min' hA
    have hnoGt : ∀ y ∈ A, y ≤ i := by
      intro y hy
      by_contra hlt
      exact h1 ⟨y, Finset.mem_filter.mpr ⟨hy, lt_of_not_ge hlt⟩⟩
    have hExNe : ∃ y ∈ A, y ≠ i := by
      by_contra hall
      push Not at hall
      have hsub : A ⊆ {i} := fun y hy ↦ Finset.mem_singleton.mpr (hall y hy)
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨y0, hy0A, hy0ne⟩ := hExNe
    have hi'lt : i' < i := by
      have h1' : i' ≤ y0 := Finset.min'_le _ y0 hy0A
      have h2' : y0 ≤ i := hnoGt y0 hy0A
      exact lt_of_le_of_lt h1' (lt_of_le_of_ne h2' hy0ne)
    constructor
    · intro h hxi
      rw [hxi] at h
      exact cycLt_irrefl i' i h
    · intro hne
      have hle1 : i' ≤ x := Finset.min'_le _ x hx
      have hle2 : x ≤ i := hnoGt x hx
      have hlt : x < i := lt_of_le_of_ne hle2 hne
      unfold cycLt
      left
      exact ⟨hle1, hlt⟩

lemma nextShooter_cycLt_ne {n : ℕ} {A : Finset (Fin n)} {i k x : Fin n}
    (hcard : 2 ≤ A.card) (hk : k ∈ A) (hki : k ≠ i) (hx : x ∈ A) :
    cycLt (OMA.S_mo_363032.nextShooter A i) x k ↔ cycLt i x k ∧ x ≠ i := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  unfold OMA.S_mo_363032.nextShooter
  split_ifs with h1
  · set i' := (A.filter fun j ↦ i < j).min' h1
    have hi'mem : i' ∈ A.filter fun j ↦ i < j := Finset.min'_mem _ h1
    have hi'gt : i < i' := (Finset.mem_filter.mp hi'mem).2
    have hmin : ∀ y ∈ A, i < y → i' ≤ y := fun y hy hiy ↦
      Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hiy⟩)
    have hiff_x : i' ≤ x ↔ i < x :=
      ⟨fun h ↦ lt_of_lt_of_le hi'gt h, fun h ↦ hmin x hx h⟩
    have hiff_k : i' ≤ k ↔ i < k :=
      ⟨fun h ↦ lt_of_lt_of_le hi'gt h, fun h ↦ hmin k hk h⟩
    unfold cycLt
    by_cases hik : i < k
    · have hi'k : i' ≤ k := hiff_k.mpr hik
      constructor
      · intro h
        have h12 : i' ≤ x ∧ x < k := by omega
        exact ⟨by left; exact ⟨le_of_lt (hiff_x.mp h12.1), h12.2⟩,
          ne_of_gt (hiff_x.mp h12.1)⟩
      · intro ⟨h, hxi⟩
        have hix : i < x := by
          have : x.val ≠ i.val := fun e ↦ hxi (Fin.ext e)
          omega
        have hxk : x < k := by omega
        left
        exact ⟨hiff_x.mpr hix, hxk⟩
    · have hki' : k < i := by
        have : k.val ≠ i.val := fun e ↦ hki (Fin.ext e)
        change ¬ (i.val < k.val) at hik
        change k.val < i.val
        omega
      have hki'' : k < i' := lt_trans hki' hi'gt
      constructor
      · intro h
        rcases h with ⟨h1', h2'⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact (lt_asymm hki'' (lt_of_le_of_lt h1' h2')).elim
        · exact ⟨by right; left; exact ⟨hki', le_of_lt (hiff_x.mp h2')⟩,
            ne_of_gt (hiff_x.mp h2')⟩
        · exact ⟨by right; right; exact ⟨h1', hki'⟩, ne_of_lt (lt_trans h1' hki')⟩
      · intro ⟨h, hxi⟩
        have hxne : x.val ≠ i.val := fun e ↦ hxi (Fin.ext e)
        rcases h with ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact (by omega : False).elim
        · have hix : i < x := by
            change i.val ≤ x.val at h2'
            change i.val < x.val
            omega
          right; left
          exact ⟨hki'', hiff_x.mpr hix⟩
        · right; right
          exact ⟨h1', hki''⟩
  · set i' := A.min' hA
    have hnoGt : ∀ y ∈ A, y ≤ i := by
      intro y hy
      by_contra hlt
      exact h1 ⟨y, Finset.mem_filter.mpr ⟨hy, lt_of_not_ge hlt⟩⟩
    have hki' : k < i := lt_of_le_of_ne (hnoGt k hk) hki
    have hxi_le : x ≤ i := hnoGt x hx
    have hi'x : i' ≤ x := Finset.min'_le _ x hx
    have hi'k : i' ≤ k := Finset.min'_le _ k hk
    unfold cycLt
    constructor
    · intro h
      have hxk : x < k := by omega
      exact ⟨by right; right; exact ⟨hxk, hki'⟩, ne_of_lt (lt_trans hxk hki')⟩
    · intro ⟨h, hxi⟩
      have hxk : x < k := by
        have : x.val ≠ i.val := fun e ↦ hxi (Fin.ext e)
        omega
      left
      exact ⟨hi'x, hxk⟩

lemma cyclicRank_after_erase_self {n : ℕ} {A : Finset (Fin n)} {i u : Fin n}
    (hi : i ∈ A) (hu : u ∈ A.erase i) :
    cyclicRank (A.erase u) (OMA.S_mo_363032.nextShooter (A.erase u) i) i = A.card - 2 := by
  have huA : u ∈ A := Finset.mem_of_mem_erase hu
  have hui : u ≠ i := Finset.ne_of_mem_erase hu
  have hi' : i ∈ A.erase u := Finset.mem_erase.mpr ⟨hui.symm, hi⟩
  have hcard : (A.erase u).card = A.card - 1 := Finset.card_erase_of_mem huA
  by_cases h1 : (A.erase u).card = 1
  · have hEq : A.erase u = {i} := Finset.card_eq_one.mp h1 |>.elim fun a ha ↦ by
      have : i = a := Finset.mem_singleton.mp (ha ▸ hi')
      rw [← this] at ha
      exact ha
    have hnext : OMA.S_mo_363032.nextShooter (A.erase u) i = i := by
      rw [hEq]
      unfold OMA.S_mo_363032.nextShooter
      have hemp : ¬ (({i} : Finset (Fin n)).filter fun j ↦ i < j).Nonempty := by
        simp [Finset.filter_eq_empty_iff]
      simp [hemp]
    rw [hnext, cyclicRank_self]
    omega
  · have hge2 : 2 ≤ (A.erase u).card := by
      have hpos : 0 < (A.erase u).card := Finset.card_pos.mpr ⟨i, hi'⟩
      omega
    unfold cyclicRank
    have hfilt :
        ((A.erase u).filter fun x ↦
          cycLt (OMA.S_mo_363032.nextShooter (A.erase u) i) x i) = (A.erase u).erase i := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro ⟨hx, hlt⟩
        exact Finset.mem_erase.mpr ⟨(nextShooter_cycLt_i hge2 hx).mp hlt, hx⟩
      · intro h
        rcases Finset.mem_erase.mp h with ⟨hne, hx⟩
        exact ⟨hx, (nextShooter_cycLt_i hge2 hx).mpr hne⟩
    rw [hfilt, Finset.card_erase_of_mem hi', hcard]
    omega

lemma cyclicRank_after_erase_ne {n : ℕ} {A : Finset (Fin n)} {i u k : Fin n}
    (hi : i ∈ A) (hu : u ∈ A.erase i) (hk : k ∈ A) (hki : k ≠ i) (hku : k ≠ u) :
    cyclicRank (A.erase u) (OMA.S_mo_363032.nextShooter (A.erase u) i) k =
      if cycLt i u k then cyclicRank A i k - 2 else cyclicRank A i k - 1 := by
  have huA : u ∈ A := Finset.mem_of_mem_erase hu
  have hui : u ≠ i := Finset.ne_of_mem_erase hu
  have hi' : i ∈ A.erase u := Finset.mem_erase.mpr ⟨hui.symm, hi⟩
  have hk' : k ∈ A.erase u := Finset.mem_erase.mpr ⟨hku, hk⟩
  have hge2 : 2 ≤ (A.erase u).card := by
    have hsub : ({i, k} : Finset (Fin n)) ⊆ A.erase u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi'
      · rw [Finset.mem_singleton.mp hx]; exact hk'
    have h2 : ({i, k} : Finset (Fin n)).card = 2 := Finset.card_pair hki.symm
    have := Finset.card_le_card hsub
    omega
  unfold cyclicRank
  have hfilt :
      ((A.erase u).filter fun x ↦
          cycLt (OMA.S_mo_363032.nextShooter (A.erase u) i) x k) =
        ((A.filter fun x ↦ cycLt i x k).erase i).erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨⟨hxu, hxA⟩, hlt⟩
      have h1 := (nextShooter_cycLt_ne hge2 hk' hki (Finset.mem_erase.mpr ⟨hxu, hxA⟩)).mp hlt
      exact ⟨hxu, h1.2, hxA, h1.1⟩
    · intro ⟨hxu, hxi, hxA, hlt⟩
      have hx' : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hxA⟩
      exact ⟨⟨hxu, hxA⟩, (nextShooter_cycLt_ne hge2 hk' hki hx').mpr ⟨hlt, hxi⟩⟩
  rw [hfilt]
  have hi_mem : i ∈ A.filter fun x ↦ cycLt i x k :=
    Finset.mem_filter.mpr ⟨hi, cycLt_self_left hki⟩
  by_cases huk : cycLt i u k
  · simp only [huk, ↓reduceIte]
    have hu_mem : u ∈ (A.filter fun x ↦ cycLt i x k).erase i :=
      Finset.mem_erase.mpr ⟨hui, Finset.mem_filter.mpr ⟨huA, huk⟩⟩
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem hi_mem]
    omega
  · simp only [huk, ↓reduceIte]
    have hu_not : u ∉ (A.filter fun x ↦ cycLt i x k).erase i := by
      intro hmem
      exact huk (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2
    rw [Finset.erase_eq_of_notMem hu_not, Finset.card_erase_of_mem hi_mem]

end CyclicRank

section ExactRecurrence

open OMA.S_mo_363032

/-- Exact winning probability `w n k = winProb 1 n ⟨k, _⟩` for `n` players and index `k < n`. -/
noncomputable def w : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 0 then 1 else 0
  | m + 2, 0 => w (m + 1) m
  | m + 2, k + 1 =>
      ((k : ℝ) * w (m + 1) (k - 1) + ((m - k : ℕ) : ℝ) * w (m + 1) k) / ((m + 1 : ℕ) : ℝ)

lemma w_zero_pos (m : ℕ) : w (m + 2) 0 = w (m + 1) m := rfl

lemma w_succ_pos (m k : ℕ) :
    w (m + 2) (k + 1) =
      ((k : ℝ) * w (m + 1) (k - 1) + ((m - k : ℕ) : ℝ) * w (m + 1) k) / ((m + 1 : ℕ) : ℝ) := rfl

lemma w_nonneg : ∀ n k : ℕ, 0 ≤ w n k
  | 0, _ => le_refl 0
  | 1, k => by
    unfold w
    split_ifs <;> norm_num
  | m + 2, 0 => w_nonneg (m + 1) m
  | m + 2, k + 1 => by
    unfold w
    refine div_nonneg (add_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg (m + 1) (k - 1))
    · exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg (m + 1) k)

/-- Probability of being absorbed in `{k}` after exactly `t` steps from state `x` at `p = 1`. -/
noncomputable def probAt (n t : ℕ) (x : State n) (k : Fin n) : ℝ :=
  ∑ j : Fin n, (step 1 n ^ t) x ({k}, j)

lemma probAt_succ (n t : ℕ) (x : State n) (k : Fin n) :
    probAt n (t + 1) x k = ∑ y : State n, step 1 n x y * probAt n t y k := by
  unfold probAt
  simp_rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma probAt_exact (n : ℕ) :
    ∀ (t : ℕ) (A : Finset (Fin n)) (i k : Fin n), i ∈ A →
      probAt n t (A, i) k =
        if t < A.card - 1 then 0
        else if k ∈ A then w A.card (cyclicRank A i k) else 0 := by
  intro t
  induction t with
  | zero =>
    intro A i k hi
    unfold probAt
    simp only [pow_zero, Matrix.one_apply]
    by_cases hcard : A.card ≤ 1
    · have h1 : A.card = 1 := by
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      have hA : A = {i} := Finset.card_eq_one.mp h1 |>.elim fun a ha ↦ by
        have : i = a := Finset.mem_singleton.mp (ha ▸ hi)
        rw [← this] at ha
        exact ha
      have hnotlt : ¬ (0 < A.card - 1) := by omega
      simp only [hnotlt, ↓reduceIte]
      by_cases hkA : k ∈ A
      · have hki : k = i := Finset.mem_singleton.mp (hA ▸ hkA)
        subst hki
        simp only [hkA, ↓reduceIte, h1, cyclicRank_self, w]
        rw [Finset.sum_eq_single k]
        · simp [hA]
        · intro j _ hjk
          simp [hA, hjk.symm]
        · intro h
          exact (h (Finset.mem_univ k)).elim
      · have hki : k ≠ i := fun h ↦ hkA (h ▸ hi)
        simp only [hkA, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (A, i) ≠ ({k}, j) := by
          intro h
          have h1' : A = {k} := congrArg Prod.fst h
          exact hki (Finset.mem_singleton.mp (h1' ▸ hi)).symm
        simp [hne]
    · have hlt : 0 < A.card - 1 := by omega
      simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (A, i) ≠ ({k}, j) := by
        intro h
        have h1' : A = {k} := congrArg Prod.fst h
        have := congrArg Finset.card h1'
        simp only [Finset.card_singleton] at this
        omega
      simp [hne]
  | succ t ih =>
    intro A i k hi
    rw [probAt_succ]
    by_cases hcard : A.card ≤ 1
    · have hstep : ∀ y : State n, step 1 n (A, i) y = if y = (A, i) then 1 else 0 := by
        intro y
        unfold step
        simp [hcard]
      simp_rw [hstep]
      rw [Finset.sum_eq_single (A, i)]
      · simp only [↓reduceIte, one_mul]
        rw [ih A i k hi]
        have h1' : ¬ (t + 1 < A.card - 1) := by omega
        have h2' : ¬ (t < A.card - 1) := by omega
        simp [h1', h2']
      · intro y _ hy
        simp [hy]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · have hstep :
          ∀ y : State n,
            step 1 n (A, i) y =
              ∑ u ∈ A.erase i,
                (1 : ℝ) / ((A.card : ℝ) - 1) *
                  if y = (A.erase u, nextShooter (A.erase u) i) then 1 else 0 := by
        intro y
        unfold step
        have hcond : ¬ (A.card ≤ 1 ∨ i ∉ A) := by
          push Not
          exact ⟨by omega, hi⟩
        simp [hcond]
      simp_rw [hstep, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcollapse :
          ∑ u ∈ A.erase i,
              ∑ y : State n,
                ((1 : ℝ) / ((A.card : ℝ) - 1) *
                    if y = (A.erase u, nextShooter (A.erase u) i) then 1 else 0) *
                  probAt n t y k =
            ((1 : ℝ) / ((A.card : ℝ) - 1)) *
              ∑ u ∈ A.erase i, probAt n t (A.erase u, nextShooter (A.erase u) i) k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single (A.erase u, nextShooter (A.erase u) i)]
        · simp
        · intro y _ hy
          simp [hy]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rw [hcollapse]
      have hterm :
          ∀ u ∈ A.erase i,
            probAt n t (A.erase u, nextShooter (A.erase u) i) k =
              if t < A.card - 2 then 0
              else if k ∈ A.erase u then
                w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
              else 0 := by
        intro u hu
        have huA : u ∈ A := Finset.mem_of_mem_erase hu
        have hui : u ≠ i := Finset.ne_of_mem_erase hu
        have hne_u : (A.erase u).Nonempty := ⟨i, Finset.mem_erase.mpr ⟨hui.symm, hi⟩⟩
        have hmem_next : nextShooter (A.erase u) i ∈ A.erase u := nextShooter_mem hne_u i
        rw [ih (A.erase u) (nextShooter (A.erase u) i) k hmem_next,
          Finset.card_erase_of_mem huA]
        have hsub : A.card - 1 - 1 = A.card - 2 := by omega
        rw [hsub]
      rw [Finset.sum_congr rfl hterm]
      by_cases hlt : t + 1 < A.card - 1
      · have hlt' : t < A.card - 2 := by omega
        simp [hlt, hlt']
      · have hnotlt' : ¬ (t < A.card - 2) := by omega
        simp only [hlt, hnotlt', ↓reduceIte]
        by_cases hkA : k ∈ A
        · simp only [hkA, ↓reduceIte]
          obtain ⟨m, hm⟩ : ∃ m : ℕ, A.card = m + 2 := ⟨A.card - 2, by omega⟩
          have hcard_erase : (A.erase i).card = m + 1 := by
            rw [Finset.card_erase_of_mem hi, hm]
            omega
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hdenom : (A.card : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by
            rw [hm]
            push_cast
            ring
          by_cases hki : k = i
          · subst hki
            have hconst :
                ∀ u ∈ A.erase k,
                  (if k ∈ A.erase u then
                      w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) k) k)
                    else 0) = w (m + 1) m := by
              intro u hu
              have huk : u ≠ k := Finset.ne_of_mem_erase hu
              have hk' : k ∈ A.erase u := Finset.mem_erase.mpr ⟨huk.symm, hi⟩
              simp only [hk', ↓reduceIte]
              rw [cyclicRank_after_erase_self hi hu, hm]
              rfl
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_erase, nsmul_eq_mul,
              hdenom, cyclicRank_self, hm, w_zero_pos]
            field_simp [ne_of_gt hm1_pos]
          · set r := cyclicRank A i k
            have hr_pos : 0 < r := cyclicRank_pos_of_ne hi hki
            have hr_lt : r < m + 2 := hm ▸ cyclicRank_lt_card hkA
            obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
            have hpart :
                ∑ u ∈ A.erase i,
                    (if k ∈ A.erase u then
                        w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
                      else 0) =
                  ((r' : ℝ) * w (m + 1) (r' - 1) + ((m - r' : ℕ) : ℝ) * w (m + 1) r') := by
              set S_lt := (A.erase i).filter fun u ↦ cycLt i u k
              set S_gt := (A.erase i).filter fun u ↦ cycLt i k u
              have hdisj1 : Disjoint S_lt S_gt := by
                rw [Finset.disjoint_left]
                intro u hu1 hu2
                exact cycLt_asymm (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
              have hdisj2 : Disjoint (S_lt ∪ S_gt) {k} := by
                rw [Finset.disjoint_singleton_right]
                intro hkmem
                rcases Finset.mem_union.mp hkmem with hk1 | hk2
                · exact cycLt_irrefl i k (Finset.mem_filter.mp hk1).2
                · exact cycLt_irrefl i k (Finset.mem_filter.mp hk2).2
              have hunion : A.erase i = (S_lt ∪ S_gt) ∪ {k} := by
                ext u
                simp only [Finset.mem_union, Finset.mem_singleton, S_lt, S_gt, Finset.mem_filter]
                constructor
                · intro hu
                  by_cases huk : u = k
                  · right; exact huk
                  · left
                    rcases cycLt_trichotomy i u k huk with h | h
                    · left; exact ⟨hu, h⟩
                    · right; exact ⟨hu, h⟩
                · intro hu
                  rcases hu with (⟨hu, _⟩ | ⟨hu, _⟩) | rfl
                  · exact hu
                  · exact hu
                  · exact Finset.mem_erase.mpr ⟨hki, hkA⟩
              have hcard_lt : S_lt.card = r' := by
                have hEq : S_lt = (A.filter fun u ↦ cycLt i u k).erase i := by
                  ext u
                  simp only [S_lt, Finset.mem_filter, Finset.mem_erase, and_assoc]
                have hi_mem : i ∈ A.filter fun u ↦ cycLt i u k :=
                  Finset.mem_filter.mpr ⟨hi, cycLt_self_left hki⟩
                rw [hEq, Finset.card_erase_of_mem hi_mem]
                change r - 1 = r'
                omega
              have hcard_gt : S_gt.card = m - r' := by
                have hc := congrArg Finset.card hunion
                rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
                  Finset.card_singleton, hcard_erase, hcard_lt] at hc
                omega
              rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
              have hk_self :
                  (if k ∈ A.erase k then
                      w (A.card - 1) (cyclicRank (A.erase k) (nextShooter (A.erase k) i) k)
                    else 0) = 0 := by
                simp
              have hsum_lt :
                  ∑ u ∈ S_lt,
                      (if k ∈ A.erase u then
                          w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
                        else 0) = (r' : ℝ) * w (m + 1) (r' - 1) := by
                have hconst :
                    ∀ u ∈ S_lt,
                      (if k ∈ A.erase u then
                          w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
                        else 0) = w (m + 1) (r' - 1) := by
                  intro u hu
                  have hu1 := (Finset.mem_filter.mp hu).1
                  have hu2 := (Finset.mem_filter.mp hu).2
                  have hku : k ≠ u := fun e ↦ cycLt_irrefl i k (e ▸ hu2)
                  have hk' : k ∈ A.erase u := Finset.mem_erase.mpr ⟨hku, hkA⟩
                  simp only [hk', ↓reduceIte]
                  rw [cyclicRank_after_erase_ne hi hu1 hkA hki hku]
                  simp only [hu2, ↓reduceIte, hm]
                  have h1' : m + 2 - 1 = m + 1 := by omega
                  have h2' : cyclicRank A i k - 2 = r' - 1 := by
                    change r - 2 = r' - 1
                    omega
                  rw [h1', h2']
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_lt, nsmul_eq_mul]
              have hsum_gt :
                  ∑ u ∈ S_gt,
                      (if k ∈ A.erase u then
                          w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
                        else 0) = ((m - r' : ℕ) : ℝ) * w (m + 1) r' := by
                have hconst :
                    ∀ u ∈ S_gt,
                      (if k ∈ A.erase u then
                          w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
                        else 0) = w (m + 1) r' := by
                  intro u hu
                  have hu1 := (Finset.mem_filter.mp hu).1
                  have hu2 := (Finset.mem_filter.mp hu).2
                  have hku : k ≠ u := fun e ↦ cycLt_irrefl i k (e ▸ hu2)
                  have hnotlt : ¬ cycLt i u k := cycLt_asymm hu2
                  have hk' : k ∈ A.erase u := Finset.mem_erase.mpr ⟨hku, hkA⟩
                  simp only [hk', ↓reduceIte]
                  rw [cyclicRank_after_erase_ne hi hu1 hkA hki hku]
                  simp only [hnotlt, ↓reduceIte, hm]
                  have h1' : m + 2 - 1 = m + 1 := by omega
                  have h2' : cyclicRank A i k - 1 = r' := by
                    change r - 1 = r'
                    omega
                  rw [h1', h2']
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_gt, nsmul_eq_mul]
              rw [hsum_lt, hsum_gt, hk_self, add_zero]
            rw [hpart, hdenom, hm]
            change ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * _ = w (m + 2) r
            rw [hr', w_succ_pos]
            ring
        · simp only [hkA, ↓reduceIte]
          have hzero :
              ∀ u ∈ A.erase i,
                (if k ∈ A.erase u then
                    w (A.card - 1) (cyclicRank (A.erase u) (nextShooter (A.erase u) i) k)
                  else 0) = 0 := by
            intro u _
            have hnot : k ∉ A.erase u := fun h ↦ hkA (Finset.mem_of_mem_erase h)
            simp [hnot]
          rw [Finset.sum_eq_zero hzero, mul_zero]

lemma winProb_one_eq_w {n : ℕ} (k : Fin n) : winProb 1 n k = w n k.val := by
  unfold winProb
  have h0 : 0 < n := Fin.pos k
  have hprob :
      ∀ t : ℕ,
        (∑ j : Fin n, (step 1 n ^ t) (Finset.univ, ⟨0, h0⟩) ({k}, j)) =
          if t < n - 1 then 0 else w n k.val := by
    intro t
    have h := probAt_exact n t Finset.univ ⟨0, h0⟩ k (Finset.mem_univ _)
    unfold probAt at h
    rw [h, Finset.card_univ, Fintype.card_fin, cyclicRank_univ_zero h0 k]
    simp
  simp_rw [hprob]
  apply le_antisymm
  · refine ciSup_le fun t ↦ ?_
    split_ifs
    · exact w_nonneg n k.val
    · exact le_refl _
  · have hbdd : BddAbove (Set.range fun t : ℕ ↦ if t < n - 1 then (0 : ℝ) else w n k.val) := by
      refine ⟨w n k.val, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only
      split_ifs
      · exact w_nonneg n k.val
      · exact le_refl _
    have hge := le_ciSup hbdd (n - 1)
    simpa using hge

lemma s_one_eq_w {n k : ℕ} (hk : k < n) : s 1 n (k + 1) = w n k := by
  unfold s
  have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ n := by omega
  rw [dif_pos hcond, winProb_one_eq_w]
  rfl

end ExactRecurrence

section WeightedContraction

/-- Exact `L^∞` contraction weight `gam n k = n + (k + 2) / (n - 1)`. -/
noncomputable def gam (n k : ℕ) : ℝ :=
  (n : ℝ) + ((k : ℝ) + 2) / ((n : ℝ) - 1)

lemma gam_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < gam n k := by
  unfold gam
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h3 : 0 < ((k : ℝ) + 2) / ((n : ℝ) - 1) := div_pos h2 h1
  linarith

lemma gam_ge_n {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : (n : ℝ) ≤ gam n k := by
  unfold gam
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : 0 ≤ ((k : ℝ) + 2) / ((n : ℝ) - 1) := div_nonneg (by positivity) h1.le
  linarith

lemma gam_le_n_add_two {n k : ℕ} (hn : 4 ≤ n) (hk : k < n) :
    gam n k ≤ (n : ℝ) + 2 := by
  unfold gam
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have : k + 1 ≤ n := hk
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiv : ((k : ℝ) + 2) / ((n : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

lemma gam_eq_frac {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    gam n k = ((n : ℝ) * ((n : ℝ) - 1) + (k : ℝ) + 2) / ((n : ℝ) - 1) := by
  unfold gam
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma gam_pred_eq_frac {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    gam (n - 1) j = (((n : ℝ) - 1) * ((n : ℝ) - 2) + (j : ℝ) + 2) / ((n : ℝ) - 2) := by
  unfold gam
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hsub : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
  have hne : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [h1, hsub]
  field_simp [hne]
  ring

/-- Rescaled one-step linear operator on `v(k) = gam n k * w n k`. -/
noncomputable def stepV (n : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then
    (gam n 0 / gam (n - 1) (n - 2)) * v (n - 2)
  else
    (gam n k / ((n : ℝ) - 1)) *
      (((k : ℝ) - 1) / gam (n - 1) (k - 2) * v (k - 2) +
        (((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1)) * v (k - 1))

/-- Rescaled sequence `vSeq n k = gam n k * w n k`. -/
noncomputable def vSeq (n k : ℕ) : ℝ :=
  gam n k * w n k

lemma vSeq_step {n k : ℕ} (hn : 4 ≤ n) (hk : k < n) :
    vSeq n k = stepV n (vSeq (n - 1)) k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hm2 : 2 ≤ m + 1 := by omega
  unfold vSeq stepV
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Nat.add_sub_cancel]
    have hg : gam (m + 1) m ≠ 0 := ne_of_gt (gam_pos hm2 m)
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1, w_zero_pos]
    field_simp [hg]
  · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
    have hk'le : k' ≤ m := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hg1 : gam (m + 1) (k' - 1) ≠ 0 := ne_of_gt (gam_pos hm2 (k' - 1))
    have hg2 : gam (m + 1) k' ≠ 0 := ne_of_gt (gam_pos hm2 k')
    have hsub1 : ((k' + 1 : ℕ) : ℝ) - 1 = (k' : ℝ) := by push_cast; ring
    have hsub3 : ((m + 2 : ℕ) : ℝ) - 1 - ((k' + 1 : ℕ) : ℝ) = ((m - k' : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk'le]
      push_cast
      ring
    have hsub2 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hidx : k' + 1 - 2 = k' - 1 := by omega
    have hidxm : m + 2 - 1 = m + 1 := by omega
    rw [hsub3, hsub1, hsub2, hidx, hidxm, w_succ_pos]
    have hm1ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hg1, hg2, hm1ne]

/-- Row sum of `stepV n` at row `k`. -/
noncomputable def rowSumV (n k : ℕ) : ℝ :=
  if k = 0 then
    gam n 0 / gam (n - 1) (n - 2)
  else
    (gam n k / ((n : ℝ) - 1)) *
      (((k : ℝ) - 1) / gam (n - 1) (k - 2) + ((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1))

lemma rowSumV_k0_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ rowSumV n 0 ∧ rowSumV n 0 ≤ 1 := by
  have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2p : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h0p : (0 : ℝ) < (n : ℝ) := by linarith
  unfold rowSumV
  simp only [↓reduceIte]
  have hG0 : gam n 0 = ((n : ℝ) * ((n : ℝ) - 1) + 2) / ((n : ℝ) - 1) := by
    simpa using gam_eq_frac (by omega : 2 ≤ n) 0
  have h2n : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hG1 : gam (n - 1) (n - 2) = (((n : ℝ) - 1) * ((n : ℝ) - 2) + (n : ℝ)) / ((n : ℝ) - 2) := by
    rw [gam_pred_eq_frac (by omega : 3 ≤ n) (n - 2), h2n]
    ring
  have hG1pos : 0 < gam (n - 1) (n - 2) := gam_pos (by omega) (n - 2)
  have hdiff :
      gam (n - 1) (n - 2) - gam n 0 = 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    rw [hG0, hG1]
    field_simp [ne_of_gt h1p, ne_of_gt h2p]
    ring
  constructor
  · have hle : gam (n - 1) (n - 2) - gam n 0 ≤
        2 / ((n : ℝ) * ((n : ℝ) - 1)) * gam (n - 1) (n - 2) := by
      rw [hdiff, hG1]
      have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
      have hR : 2 / ((n : ℝ) * ((n : ℝ) - 1)) *
            ((((n : ℝ) - 1) * ((n : ℝ) - 2) + (n : ℝ)) / ((n : ℝ) - 2)) =
            (2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + (n : ℝ))) /
              ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        field_simp [ne_of_gt h0p, ne_of_gt h1p, ne_of_gt h2p]
      have hL : 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) =
            (2 * (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        field_simp [ne_of_gt h0p, ne_of_gt h1p, ne_of_gt h2p]
      rw [hR, hL]
      exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
    rw [le_div_iff₀ hG1pos]
    linarith
  · rw [div_le_one hG1pos]
    have hpos : 0 < 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by positivity
    linarith

lemma rowSumV_k1_bounds {n : ℕ} (hn : 40 ≤ n) :
    1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ rowSumV n 1 ∧ rowSumV n 1 ≤ 1 := by
  have hx : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have h0p : (0 : ℝ) < (n : ℝ) := by linarith
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2p : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  unfold rowSumV
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, sub_self, zero_div, zero_add, Nat.sub_self]
  have hG0 : gam n 1 = ((n : ℝ) * ((n : ℝ) - 1) + 3) / ((n : ℝ) - 1) := by
    have := gam_eq_frac (by omega : 2 ≤ n) 1
    rw [this]; norm_num; ring
  have hG2 : gam (n - 1) 0 = (((n : ℝ) - 1) * ((n : ℝ) - 2) + 2) / ((n : ℝ) - 2) := by
    have := gam_pred_eq_frac (by omega : 3 ≤ n) 0
    rw [this]; norm_num
  have hG2n_pos : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) + 2 := by nlinarith
  have hden_pos : 0 < ((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + 2) := by positivity
  have hrew :
      gam n 1 / ((n : ℝ) - 1) * (((n : ℝ) - 1 - 1) / gam (n - 1) 0) =
        (((n : ℝ) - 2) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) + 3)) /
          (((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + 2)) := by
    rw [hG0, hG2]
    field_simp [ne_of_gt h1p, ne_of_gt h2p, ne_of_gt hG2n_pos]
    ring
  rw [hrew]
  constructor
  · have hsc_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by positivity
    rw [sub_div' (ne_of_gt hsc_pos), div_le_div_iff₀ hsc_pos hden_pos]
    have hpoly :
        ((n : ℝ) * ((n : ℝ) - 1) - 2) *
            (((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + 2)) ≤
          ((n : ℝ) - 2) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) + 3) * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hdiff :
          ((n : ℝ) - 2) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) + 3) * ((n : ℝ) * ((n : ℝ) - 1)) -
            ((n : ℝ) * ((n : ℝ) - 1) - 2) *
              (((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) * ((n : ℝ) - 2) + 2)) =
            (n : ℝ) ^ 3 * (2 * (n : ℝ) - 15) + (n : ℝ) * (35 * (n : ℝ) - 30) + 8 := by ring
      have t1 : 0 ≤ (n : ℝ) ^ 3 * (2 * (n : ℝ) - 15) :=
        mul_nonneg (pow_nonneg h0p.le 3) (by linarith)
      have t2 : 0 ≤ (n : ℝ) * (35 * (n : ℝ) - 30) :=
        mul_nonneg h0p.le (by linarith)
      linarith
    simpa [one_mul] using hpoly
  · rw [div_le_one hden_pos]
    nlinarith

lemma rowSumV_kge2_bounds {n k : ℕ} (hn : 40 ≤ n) (hk2 : 2 ≤ k) (hkn : k < n) :
    1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ rowSumV n k ∧ rowSumV n k ≤ 1 := by
  have hx : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hy2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hyn : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have : k + 1 ≤ n := hkn
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have h0p : (0 : ℝ) < (n : ℝ) := by linarith
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2p : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hk0 : k ≠ 0 := by omega
  unfold rowSumV
  simp only [hk0, ↓reduceIte]
  have hG0 : gam n k = ((n : ℝ) * ((n : ℝ) - 1) + (k : ℝ) + 2) / ((n : ℝ) - 1) :=
    gam_eq_frac (by omega : 2 ≤ n) k
  have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
  have hG1 : gam (n - 1) (k - 2) =
      (((n : ℝ) - 1) * ((n : ℝ) - 2) + (k : ℝ)) / ((n : ℝ) - 2) := by
    rw [gam_pred_eq_frac (by omega : 3 ≤ n) (k - 2), hk2']; ring
  have hG2 : gam (n - 1) (k - 1) =
      (((n : ℝ) - 1) * ((n : ℝ) - 2) + (k : ℝ) + 1) / ((n : ℝ) - 2) := by
    rw [gam_pred_eq_frac (by omega : 3 ≤ n) (k - 1), hk1']; ring
  set x : ℝ := (n : ℝ)
  set y : ℝ := (k : ℝ)
  set G0n : ℝ := x * (x - 1) + y + 2
  set G1n : ℝ := (x - 1) * (x - 2) + y
  set G2n : ℝ := (x - 1) * (x - 2) + y + 1
  have hG1n_pos : 0 < G1n := by dsimp [G1n]; nlinarith
  have hG2n_pos : 0 < G2n := by dsimp [G2n]; nlinarith
  have hD_pos : 0 < (x - 1) ^ 2 * G1n * G2n := by positivity
  have hrew :
      gam n k / (x - 1) * ((y - 1) / gam (n - 1) (k - 2) + (x - 1 - y) / gam (n - 1) (k - 1)) =
        ((x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n)) / ((x - 1) ^ 2 * G1n * G2n) := by
    rw [hG0, hG1, hG2]
    field_simp [ne_of_gt h1p, ne_of_gt h2p, ne_of_gt hG1n_pos, ne_of_gt hG2n_pos]
  rw [hrew]
  have hdiffA :
      (x - 1) ^ 2 * G1n * G2n - (x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n) =
        (x - 1) * y ^ 2 + (x ^ 3 - 6 * x ^ 2 + 13 * x - 9) * y +
          (4 * x ^ 3 - 17 * x ^ 2 + 25 * x - 14) := by
    dsimp [G0n, G1n, G2n]
    ring
  have hA_nn :
      0 ≤ (x - 1) ^ 2 * G1n * G2n - (x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n) := by
    rw [hdiffA]
    have h1' : 0 ≤ (x - 1) * y ^ 2 := mul_nonneg h1p.le (sq_nonneg y)
    have h2' : 0 ≤ x ^ 3 - 6 * x ^ 2 + 13 * x - 9 := by nlinarith
    have h3' : 0 ≤ 4 * x ^ 3 - 17 * x ^ 2 + 25 * x - 14 := by nlinarith
    nlinarith
  constructor
  · have hsc_pos : 0 < x * (x - 1) := mul_pos h0p h1p
    rw [sub_div' (ne_of_gt hsc_pos), div_le_div_iff₀ hsc_pos hD_pos]
    have hB :
        0 ≤ 2 * (x - 1) * G1n * G2n -
            x * ((x - 1) ^ 2 * G1n * G2n -
              (x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n)) := by
      rw [hdiffA]
      have hexp :
          2 * (x - 1) * G1n * G2n -
              x * ((x - 1) * y ^ 2 + (x ^ 3 - 6 * x ^ 2 + 13 * x - 9) * y +
                (4 * x ^ 3 - 17 * x ^ 2 + 25 * x - 14)) =
            x ^ 4 * (x - 18) + x ^ 4 * (x - y) + x ^ 2 * y * (10 * x - y - 29) +
              x ^ 2 * (57 * x - 83) + y ^ 2 * (3 * x - 2) + y * (31 * x - 10) +
              (56 * x - 12) := by
        dsimp [G1n, G2n]
        ring
      rw [hexp]
      have t1 : 0 ≤ x ^ 4 * (x - 18) := mul_nonneg (pow_nonneg h0p.le 4) (by linarith)
      have t2 : 0 ≤ x ^ 4 * (x - y) := mul_nonneg (pow_nonneg h0p.le 4) (by linarith)
      have t3 : 0 ≤ x ^ 2 * y * (10 * x - y - 29) :=
        mul_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith)
      have t4 : 0 ≤ x ^ 2 * (57 * x - 83) := mul_nonneg (sq_nonneg x) (by linarith)
      have t5 : 0 ≤ y ^ 2 * (3 * x - 2) := mul_nonneg (sq_nonneg y) (by linarith)
      have t6 : 0 ≤ y * (31 * x - 10) := by nlinarith
      linarith
    have hlink :
        (x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n) * (x * (x - 1)) -
          (x * (x - 1) - 2) * ((x - 1) ^ 2 * G1n * G2n) =
        (x - 1) * (2 * (x - 1) * G1n * G2n -
          x * ((x - 1) ^ 2 * G1n * G2n -
            (x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n))) := by ring
    have hmul : 0 ≤ (x - 1) * (2 * (x - 1) * G1n * G2n -
        x * ((x - 1) ^ 2 * G1n * G2n -
          (x - 2) * G0n * ((y - 1) * G2n + (x - 1 - y) * G1n))) :=
      mul_nonneg h1p.le hB
    linarith
  · rw [div_le_one hD_pos]
    linarith

lemma rowSumV_pos_bounds {n k : ℕ} (hn : 40 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ rowSumV n k ∧ rowSumV n k ≤ 1 := by
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    exact rowSumV_k1_bounds hn
  · exact rowSumV_kge2_bounds hn (by omega) hkn

lemma stepV_contraction {n : ℕ} (hn : 40 ≤ n) {u v : ℕ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (huv : ∀ j, j < n - 1 → |u j - v j| ≤ E) :
    ∀ k, k < n → |stepV n u k - stepV n v k| ≤ E := by
  intro k hkn
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  by_cases hk0 : k = 0
  · subst hk0
    unfold stepV
    simp only [↓reduceIte]
    have hgam0 : 0 ≤ gam n 0 / gam (n - 1) (n - 2) :=
      div_nonneg (gam_pos (by omega) 0).le (gam_pos (by omega) (n - 2)).le
    have hr : gam n 0 / gam (n - 1) (n - 2) ≤ 1 := by
      have := (rowSumV_k0_bounds (by omega : 4 ≤ n)).2
      simpa [rowSumV] using this
    rw [← mul_sub, abs_mul, abs_of_nonneg hgam0]
    have hlt : n - 2 < n - 1 := by omega
    calc
      gam n 0 / gam (n - 1) (n - 2) * |u (n - 2) - v (n - 2)|
          ≤ 1 * E := mul_le_mul hr (huv (n - 2) hlt) (abs_nonneg _) (by norm_num)
      _ = E := one_mul E
  · have hk1 : 1 ≤ k := by omega
    have hy1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hyn : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : k + 1 ≤ n := hkn
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    unfold stepV
    simp only [hk0, ↓reduceIte]
    set c1 : ℝ := (gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / gam (n - 1) (k - 2))
    set c2 : ℝ := (gam n k / ((n : ℝ) - 1)) * (((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1))
    have hc1 : 0 ≤ c1 :=
      mul_nonneg (div_nonneg (gam_pos (by omega) k).le h1p.le)
        (div_nonneg (by linarith) (gam_pos (by omega) (k - 2)).le)
    have hc2 : 0 ≤ c2 :=
      mul_nonneg (div_nonneg (gam_pos (by omega) k).le h1p.le)
        (div_nonneg (by linarith) (gam_pos (by omega) (k - 1)).le)
    have hsum_le : c1 + c2 ≤ 1 := by
      have := (rowSumV_pos_bounds hn hk1 hkn).2
      unfold rowSumV at this
      simp only [hk0, ↓reduceIte] at this
      dsimp [c1, c2]
      linarith
    have hrew :
        gam n k / ((n : ℝ) - 1) *
            (((k : ℝ) - 1) / gam (n - 1) (k - 2) * u (k - 2) +
              ((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1) * u (k - 1)) -
          gam n k / ((n : ℝ) - 1) *
            (((k : ℝ) - 1) / gam (n - 1) (k - 2) * v (k - 2) +
              ((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1) * v (k - 1)) =
        c1 * (u (k - 2) - v (k - 2)) + c2 * (u (k - 1) - v (k - 1)) := by
      dsimp [c1, c2]
      ring
    rw [hrew]
    have h1_bound : c1 * |u (k - 2) - v (k - 2)| ≤ c1 * E := by
      by_cases hk_eq1 : k = 1
      · subst hk_eq1
        have : c1 = 0 := by simp [c1]
        simp [this]
      · exact mul_le_mul_of_nonneg_left (huv (k - 2) (by omega)) hc1
    have h2_bound : c2 * |u (k - 1) - v (k - 1)| ≤ c2 * E := by
      by_cases hk_top : k = n - 1
      · subst hk_top
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        have : c2 = 0 := by simp [c2, hsub]
        simp [this]
      · exact mul_le_mul_of_nonneg_left (huv (k - 1) (by omega)) hc2
    calc
      |c1 * (u (k - 2) - v (k - 2)) + c2 * (u (k - 1) - v (k - 1))|
          ≤ |c1 * (u (k - 2) - v (k - 2))| + |c2 * (u (k - 1) - v (k - 1))| := abs_add_le _ _
      _ = c1 * |u (k - 2) - v (k - 2)| + c2 * |u (k - 1) - v (k - 1)| := by
            rw [abs_mul c1, abs_mul c2, abs_of_nonneg hc1, abs_of_nonneg hc2]
      _ ≤ c1 * E + c2 * E := add_le_add h1_bound h2_bound
      _ = (c1 + c2) * E := by ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right hsum_le hE
      _ = E := one_mul E

end WeightedContraction

section TrigBoundsAndResidual

lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x ↦ (hd x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact hnn x (le_of_lt (by simpa [interior_Ici] using hx))
  intro x hx
  have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  rwa [h0] at this

lemma sin_le_id_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ t - Real.sin t) (f' := fun t ↦ 1 - Real.cos t)
    (by simp)
    (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ by linarith [Real.cos_le_one t])
    x hx
  linarith

lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t ↦ t - Real.sin t)
    (by simp)
    (fun t ↦ by
      have h1 := Real.hasDerivAt_cos t
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact (h1.sub h2).congr_deriv (by ring))
    (fun t ht ↦ by linarith [sin_le_id_nonneg ht])
    x hx
  linarith

lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t ↦ by
      have h1 := Real.hasDerivAt_sin t
      have h2 := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
      exact (h1.sub h2).congr_deriv (by ring))
    (fun t ht ↦ by linarith [one_sub_sq_div_two_le_cos ht])
    x hx
  linarith

lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t ↦ by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (fun t ht ↦ by linarith [sub_cube_div_six_le_sin ht])
    x hx
  linarith

lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by simp)
    (fun t ↦ by
      have h1 := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
      exact (h1.sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
    (fun t ht ↦ by linarith [cos_le_deg4 ht])
    x hx
  linarith

lemma deg6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by simp)
    (fun t ↦ by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
      exact ((Real.hasDerivAt_cos t).sub h1).congr_deriv (by ring))
    (fun t ht ↦ by linarith [sin_le_deg5 ht])
    x hx
  linarith

lemma cos_taylor2_bound (a h : ℝ) :
    |Real.cos (a + h) - Real.cos a + h * Real.sin a| ≤ h ^ 2 / 2 := by
  have hpos : ∀ a' : ℝ, ∀ t : ℝ, 0 ≤ t →
      |Real.cos (a' + t) - Real.cos a' + t * Real.sin a'| ≤ t ^ 2 / 2 := by
    intro a' t ht
    have hadd_d : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ a' + u) 1 s := fun s ↦
      ((hasDerivAt_const s a').add (hasDerivAt_id s)).congr_deriv (by ring)
    have hlow : 0 ≤ Real.cos (a' + t) - Real.cos a' + t * Real.sin a' + t ^ 2 / 2 := by
      have hd1 : ∀ s, 0 ≤ s → 0 ≤ -Real.sin (a' + s) + Real.sin a' + s :=
        nonneg_of_deriv_nonneg_Ici
          (f := fun s ↦ -Real.sin (a' + s) + Real.sin a' + s)
          (f' := fun s ↦ -Real.cos (a' + s) + 1)
          (by simp)
          (fun s ↦ by
            have h2 := (Real.hasDerivAt_sin (a' + s)).comp s (hadd_d s)
            exact ((h2.neg.add (hasDerivAt_const s (Real.sin a'))).add
              (hasDerivAt_id s)).congr_deriv (by ring))
          (fun s _ ↦ by linarith [Real.cos_le_one (a' + s)])
      exact nonneg_of_deriv_nonneg_Ici
        (f := fun s ↦ Real.cos (a' + s) - Real.cos a' + s * Real.sin a' + s ^ 2 / 2)
        (f' := fun s ↦ -Real.sin (a' + s) + Real.sin a' + s)
        (by simp)
        (fun s ↦ by
          have h2 := (Real.hasDerivAt_cos (a' + s)).comp s (hadd_d s)
          have h3 := (hasDerivAt_id s).mul_const (Real.sin a')
          have h4 := (hasDerivAt_pow 2 s).div_const 2
          exact (((h2.sub (hasDerivAt_const s (Real.cos a'))).add h3).add h4).congr_deriv
            (by ring))
        hd1 t ht
    have hhi : 0 ≤ t ^ 2 / 2 - (Real.cos (a' + t) - Real.cos a' + t * Real.sin a') := by
      have hd1 : ∀ s, 0 ≤ s → 0 ≤ s + Real.sin (a' + s) - Real.sin a' :=
        nonneg_of_deriv_nonneg_Ici
          (f := fun s ↦ s + Real.sin (a' + s) - Real.sin a')
          (f' := fun s ↦ 1 + Real.cos (a' + s))
          (by simp)
          (fun s ↦ by
            have h2 := (Real.hasDerivAt_sin (a' + s)).comp s (hadd_d s)
            exact (((hasDerivAt_id s).add h2).sub
              (hasDerivAt_const s (Real.sin a'))).congr_deriv (by ring))
          (fun s _ ↦ by linarith [Real.neg_one_le_cos (a' + s)])
      exact nonneg_of_deriv_nonneg_Ici
        (f := fun s ↦ s ^ 2 / 2 - (Real.cos (a' + s) - Real.cos a' + s * Real.sin a'))
        (f' := fun s ↦ s + Real.sin (a' + s) - Real.sin a')
        (by simp)
        (fun s ↦ by
          have h2 := (Real.hasDerivAt_cos (a' + s)).comp s (hadd_d s)
          have h3 := (hasDerivAt_id s).mul_const (Real.sin a')
          have h4 := (hasDerivAt_pow 2 s).div_const 2
          exact (h4.sub ((h2.sub (hasDerivAt_const s (Real.cos a'))).add h3)).congr_deriv
            (by ring))
        hd1 t ht
    rw [abs_le]
    constructor <;> linarith
  by_cases hh : 0 ≤ h
  · exact hpos a h hh
  · have hneg : 0 ≤ -h := by linarith
    have h1 := hpos (-a) (-h) hneg
    have heq : Real.cos (-a + -h) - Real.cos (-a) + -h * Real.sin (-a) =
        Real.cos (a + h) - Real.cos a + h * Real.sin a := by
      have : -a + -h = -(a + h) := by ring
      rw [this, Real.cos_neg, Real.cos_neg, Real.sin_neg]
      ring
    rw [heq] at h1
    simpa [neg_sq] using h1

/-- Harmonic sum `H_n = ∑_{i=0}^{n-1} 1 / (i + 1)`. -/
noncomputable def harm (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)

lemma harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  unfold harm
  rw [Finset.sum_range_succ]

lemma harm_sub_pred {n : ℕ} (hn : 1 ≤ n) : harm n - harm (n - 1) = 1 / (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, harm_succ]
  push_cast
  ring

/-- Traveling cosine wave approximation to `vSeq n k`. -/
noncomputable def gWave (n k : ℕ) : ℝ :=
  1 + (9 / 20 : ℝ) * Real.cos (2 * Real.pi * ((k : ℝ) / (n : ℝ) - harm n))

lemma abs_gWave_le (n k : ℕ) : |gWave n k| ≤ 29 / 20 := by
  unfold gWave
  have h1 := Real.abs_cos_le_one (2 * Real.pi * ((k : ℝ) / (n : ℝ) - harm n))
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

lemma residual_k0 {n : ℕ} (hn : 50 ≤ n) :
    |stepV n (gWave (n - 1)) 0 - gWave n 0| ≤ 13 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hx : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have h0p : (0 : ℝ) < (n : ℝ) := by linarith
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsc_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos h0p h1p
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have h2n : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hharm : harm n - harm (n - 1) = 1 / (n : ℝ) := harm_sub_pred (by omega)
  unfold stepV
  simp only [↓reduceIte]
  set r0 : ℝ := gam n 0 / gam (n - 1) (n - 2)
  have hr0 := rowSumV_k0_bounds (by omega : 4 ≤ n)
  unfold rowSumV at hr0
  simp only [↓reduceIte] at hr0
  have hsplit :
      r0 * gWave (n - 1) (n - 2) - gWave n 0 =
        (r0 - 1) * gWave (n - 1) (n - 2) + (gWave (n - 1) (n - 2) - gWave n 0) := by ring
  rw [hsplit]
  have hterm1 : |(r0 - 1) * gWave (n - 1) (n - 2)| ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [abs_mul]
    have habs : |r0 - 1| ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [abs_le]; constructor <;> linarith
    calc
      |r0 - 1| * |gWave (n - 1) (n - 2)|
          ≤ (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (29 / 20) :=
            mul_le_mul habs (abs_gWave_le (n - 1) (n - 2)) (abs_nonneg _) (by positivity)
      _ ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [show 2 / ((n : ℝ) * ((n : ℝ) - 1)) * (29 / 20) =
                (29 / 10) / ((n : ℝ) * ((n : ℝ) - 1)) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hsc_pos.le
  have hterm2 : |gWave (n - 1) (n - 2) - gWave n 0| ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    unfold gWave
    simp only [Nat.cast_zero, zero_div, zero_sub]
    have hsub :
        1 + (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) -
              harm (n - 1))) -
            (1 + (9 / 20 : ℝ) * Real.cos (2 * Real.pi * -harm n)) =
          (9 / 20 : ℝ) * (Real.cos (2 * Real.pi * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) -
                harm (n - 1))) -
            Real.cos (2 * Real.pi * -harm n + 2 * Real.pi)) := by
      rw [Real.cos_add_two_pi]
      ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)]
    have hlip := Real.abs_cos_sub_cos_le
      (2 * Real.pi * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - harm (n - 1)))
      (2 * Real.pi * -harm n + 2 * Real.pi)
    have hang :
        2 * Real.pi * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - harm (n - 1)) -
            (2 * Real.pi * -harm n + 2 * Real.pi) =
          -(2 * Real.pi) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [h1n, h2n]
      have hcalc : ((n : ℝ) - 2) / ((n : ℝ) - 1) - harm (n - 1) + harm n - 1 =
          -1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        have hhd : -harm (n - 1) + harm n = 1 / (n : ℝ) := by linarith
        rw [show ((n : ℝ) - 2) / ((n : ℝ) - 1) - harm (n - 1) + harm n - 1 =
            ((n : ℝ) - 2) / ((n : ℝ) - 1) + (-harm (n - 1) + harm n) - 1 by ring, hhd]
        field_simp [ne_of_gt h0p, ne_of_gt h1p]
        ring
      calc
        2 * Real.pi * (((n : ℝ) - 2) / ((n : ℝ) - 1) - harm (n - 1)) -
            (2 * Real.pi * -harm n + 2 * Real.pi)
            = 2 * Real.pi * (((n : ℝ) - 2) / ((n : ℝ) - 1) - harm (n - 1) + harm n - 1) := by ring
        _ = 2 * Real.pi * (-1 / ((n : ℝ) * ((n : ℝ) - 1))) := by rw [hcalc]
        _ = -(2 * Real.pi) / ((n : ℝ) * ((n : ℝ) - 1)) := by ring
    rw [hang, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos hsc_pos] at hlip
    calc
      (9 / 20 : ℝ) * |Real.cos _ - Real.cos _|
          ≤ (9 / 20 : ℝ) * ((2 * Real.pi) / ((n : ℝ) * ((n : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hlip (by norm_num)
      _ ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [show (9 / 20 : ℝ) * ((2 * Real.pi) / ((n : ℝ) * ((n : ℝ) - 1))) =
                ((9 / 10) * Real.pi) / ((n : ℝ) * ((n : ℝ) - 1)) by ring]
            exact div_le_div_of_nonneg_right (by linarith) hsc_pos.le
  calc
    |(r0 - 1) * gWave (n - 1) (n - 2) + (gWave (n - 1) (n - 2) - gWave n 0)|
        ≤ |(r0 - 1) * gWave (n - 1) (n - 2)| + |gWave (n - 1) (n - 2) - gWave n 0| :=
          abs_add_le _ _
    _ ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) + 3 / ((n : ℝ) * ((n : ℝ) - 1)) :=
          add_le_add hterm1 hterm2
    _ ≤ 13 / ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) hsc_pos.le

lemma residual_lin_bound {n k : ℕ} (hn : 50 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    let w1 := (gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / gam (n - 1) (k - 2))
    let w2 := (gam n k / ((n : ℝ) - 1)) * (((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1))
    let h1 := 2 * Real.pi * ((k : ℝ) - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
    let h2 := 2 * Real.pi * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
    |w1 * h1 + w2 * h2| ≤ 14 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  intro w1 w2 h1 h2
  have hx : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hyn : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have : k + 1 ≤ n := hkn
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have h0p : (0 : ℝ) < (n : ℝ) := by linarith
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2p : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hsc_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos h0p h1p
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hw10 : w1 = 0 := by simp [w1]
    have hh20 : h2 = 0 := by simp [h2]
    rw [hw10, hh20]
    simp only [zero_mul, mul_zero, add_zero, abs_zero]
    positivity
  · have hk2 : 2 ≤ k := by omega
    have hG1pos : 0 < gam (n - 1) (k - 2) := gam_pos (by omega) (k - 2)
    have hG2pos : 0 < gam (n - 1) (k - 1) := gam_pos (by omega) (k - 1)
    have hG1ge : (n : ℝ) - 1 ≤ gam (n - 1) (k - 2) := by
      simpa [h1n] using gam_ge_n (by omega : 2 ≤ n - 1) (k - 2)
    have hG2ge : (n : ℝ) - 1 ≤ gam (n - 1) (k - 1) := by
      simpa [h1n] using gam_ge_n (by omega : 2 ≤ n - 1) (k - 1)
    have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
    have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
    have hGdiff : gam (n - 1) (k - 1) - gam (n - 1) (k - 2) = 1 / ((n : ℝ) - 2) := by
      rw [gam_pred_eq_frac (by omega : 3 ≤ n) (k - 1),
        gam_pred_eq_frac (by omega : 3 ≤ n) (k - 2), hk1', hk2']
      field_simp [ne_of_gt h2p]
      ring
    set G1 := gam (n - 1) (k - 2)
    set G2 := gam (n - 1) (k - 1)
    have hG2eq : G2 = G1 + 1 / ((n : ℝ) - 2) := by linarith
    have hbrack :
        ((k : ℝ) - (n : ℝ) - 1) / G1 + ((n : ℝ) - 1 - (k : ℝ)) / G2 =
          -2 / G2 + ((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2) := by
      field_simp [ne_of_gt hG1pos, ne_of_gt hG2pos, ne_of_gt h2p]
      rw [hG2eq]
      field_simp [ne_of_gt h2p]
      ring
    have hcomb :
        w1 * h1 + w2 * h2 =
          (2 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / ((n : ℝ) - 1))) *
            (((n : ℝ) - 1) * (((k : ℝ) - (n : ℝ) - 1) / G1 + ((n : ℝ) - 1 - (k : ℝ)) / G2)) := by
      dsimp [w1, w2, h1, h2, G1, G2]
      field_simp [ne_of_gt h0p, ne_of_gt h1p, ne_of_gt hG1pos, ne_of_gt hG2pos]
    rw [hcomb, hbrack, abs_mul, abs_mul]
    have hbrack_abs :
        |((n : ℝ) - 1) * (-2 / G2 + ((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2))| ≤
          (41 / 20 : ℝ) := by
      rw [abs_mul, abs_of_pos h1p]
      have ht1 : |-2 / G2| ≤ 2 / ((n : ℝ) - 1) := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hG2pos]
        exact div_le_div_of_nonneg_left (by norm_num) h1p hG2ge
      have ht2 :
          |((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2)| ≤
            (1 / 20 : ℝ) / ((n : ℝ) - 1) := by
        have hden_pos : 0 < ((n : ℝ) - 2) * G1 * G2 := by positivity
        rw [abs_div, abs_of_pos hden_pos]
        have hnum : |(k : ℝ) - (n : ℝ) - 1| ≤ (n : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have hden : 20 * (n : ℝ) * ((n : ℝ) - 1) ≤ ((n : ℝ) - 2) * G1 * G2 := by
          have hGG : ((n : ℝ) - 1) ^ 2 ≤ G1 * G2 := by nlinarith
          have h3 : ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) - 2) * (G1 * G2) :=
            mul_le_mul_of_nonneg_left hGG h2p.le
          nlinarith [sq_nonneg (n : ℝ)]
        rw [div_le_div_iff₀ hden_pos h1p]
        nlinarith
      have hsum :
          |-2 / G2 + ((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2)| ≤
            (41 / 20 : ℝ) / ((n : ℝ) - 1) := by
        calc
          |-2 / G2 + ((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2)|
              ≤ |-2 / G2| + |((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2)| := abs_add_le _ _
          _ ≤ 2 / ((n : ℝ) - 1) + (1 / 20 : ℝ) / ((n : ℝ) - 1) := add_le_add ht1 ht2
          _ = (41 / 20 : ℝ) / ((n : ℝ) - 1) := by ring
      calc
        ((n : ℝ) - 1) * |-2 / G2 + ((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2)|
            ≤ ((n : ℝ) - 1) * ((41 / 20 : ℝ) / ((n : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hsum h1p.le
        _ = 41 / 20 := by field_simp [ne_of_gt h1p]
    have hfac :
        |(gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / ((n : ℝ) - 1))| ≤ 105 / 100 := by
      have hnn : 0 ≤ (gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) :=
        mul_nonneg (div_nonneg (gam_pos (by omega) k).le h1p.le)
          (div_nonneg (by linarith) h1p.le)
      rw [abs_of_nonneg hnn]
      have hg_le : gam n k ≤ (n : ℝ) + 2 := gam_le_n_add_two (by omega) hkn
      have h1' : gam n k / ((n : ℝ) - 1) ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_right hg_le h1p.le
      have h2' : ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith) h1p.le
      have hprod :
          gam n k / ((n : ℝ) - 1) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ≤
            (((n : ℝ) + 2) * ((n : ℝ) - 2)) / ((n : ℝ) - 1) ^ 2 := by
        calc
          gam n k / ((n : ℝ) - 1) * (((k : ℝ) - 1) / ((n : ℝ) - 1))
              ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) :=
                mul_le_mul h1' h2' (div_nonneg (by linarith) h1p.le) (by positivity)
          _ = (((n : ℝ) + 2) * ((n : ℝ) - 2)) / ((n : ℝ) - 1) ^ 2 := by
                field_simp [ne_of_gt h1p]
      have hle1 : (((n : ℝ) + 2) * ((n : ℝ) - 2)) / ((n : ℝ) - 1) ^ 2 ≤ 105 / 100 := by
        rw [div_le_iff₀ (pow_pos h1p 2)]
        nlinarith
      linarith
    have hcoeff_pos : 0 < 2 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hpi_pos) hsc_pos
    rw [abs_of_pos hcoeff_pos]
    have hA :
        2 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
            |(gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / ((n : ℝ) - 1))| ≤
          (2 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1))) * (105 / 100) :=
      mul_le_mul_of_nonneg_left hfac hcoeff_pos.le
    have hpi_bound : ((2 * (105 / 100) * (41 / 20)) * Real.pi : ℝ) ≤ 14 := by
      linarith only [hpi_hi]
    calc
      2 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          |(gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / ((n : ℝ) - 1))| *
          |((n : ℝ) - 1) * (-2 / G2 + ((k : ℝ) - (n : ℝ) - 1) / (((n : ℝ) - 2) * G1 * G2))|
          ≤ (2 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1))) * (105 / 100) * (41 / 20) :=
            mul_le_mul hA hbrack_abs (abs_nonneg _) (mul_nonneg hcoeff_pos.le (by norm_num))
      _ = ((2 * (105 / 100) * (41 / 20)) * Real.pi) / ((n : ℝ) * ((n : ℝ) - 1)) := by ring
      _ ≤ 14 / ((n : ℝ) * ((n : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hpi_bound hsc_pos.le

lemma residual_quad_bound {n k : ℕ} (hn : 50 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    let w1 := (gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / gam (n - 1) (k - 2))
    let w2 := (gam n k / ((n : ℝ) - 1)) * (((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1))
    let h1 := 2 * Real.pi * ((k : ℝ) - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
    let h2 := 2 * Real.pi * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
    w1 * (h1 ^ 2 / 2) + w2 * (h2 ^ 2 / 2) ≤ 7 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  intro w1 w2 h1 h2
  have hx : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hyn : (k : ℝ) ≤ (n : ℝ) - 1 := by
    have : k + 1 ≤ n := hkn
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have h0p : (0 : ℝ) < (n : ℝ) := by linarith
  have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsc_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos h0p h1p
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hsharp : w1 * h1 ^ 2 + w2 * h2 ^ 2 ≤ 12 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hw10 : w1 = 0 := by simp [w1]
      have hh20 : h2 = 0 := by simp [h2]
      rw [hw10, hh20]
      simp only [zero_mul, sq, mul_zero, add_zero]
      positivity
    · have hG1ge : (n : ℝ) - 1 ≤ gam (n - 1) (k - 2) := by
        simpa [h1n] using gam_ge_n (by omega : 2 ≤ n - 1) (k - 2)
      have hG2ge : (n : ℝ) - 1 ≤ gam (n - 1) (k - 1) := by
        simpa [h1n] using gam_ge_n (by omega : 2 ≤ n - 1) (k - 1)
      have hg_le : gam n k ≤ (n : ℝ) + 2 := gam_le_n_add_two (by omega) hkn
      have hw1_le : w1 ≤ (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) := by
        dsimp [w1]
        have h1' : gam n k / ((n : ℝ) - 1) ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right hg_le h1p.le
        have h2' : ((k : ℝ) - 1) / gam (n - 1) (k - 2) ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by linarith) h1p hG1ge
        calc
          gam n k / ((n : ℝ) - 1) * (((k : ℝ) - 1) / gam (n - 1) (k - 2))
              ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) :=
                mul_le_mul h1' h2' (div_nonneg (by linarith) (gam_pos (by omega) (k - 2)).le)
                  (by positivity)
          _ = (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) := by
                field_simp [ne_of_gt h1p]
      have hw2_le : w2 ≤ (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((n : ℝ) - 1 - (k : ℝ)) := by
        dsimp [w2]
        have h1' : gam n k / ((n : ℝ) - 1) ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right hg_le h1p.le
        have h2' : ((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1) ≤
            ((n : ℝ) - 1 - (k : ℝ)) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by linarith) h1p hG2ge
        calc
          gam n k / ((n : ℝ) - 1) * (((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1))
              ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) * (((n : ℝ) - 1 - (k : ℝ)) / ((n : ℝ) - 1)) :=
                mul_le_mul h1' h2' (div_nonneg (by linarith) (gam_pos (by omega) (k - 1)).le)
                  (by positivity)
          _ = (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((n : ℝ) - 1 - (k : ℝ)) := by
                field_simp [ne_of_gt h1p]
      have hpoly :
          ((k : ℝ) - 1) * ((k : ℝ) - (n : ℝ) - 1) ^ 2 +
              ((n : ℝ) - 1 - (k : ℝ)) * ((k : ℝ) - 1) ^ 2 ≤
            ((n : ℝ) + 1) ^ 3 / 4 := by
        have hfac :
            ((k : ℝ) - 1) * ((k : ℝ) - (n : ℝ) - 1) ^ 2 +
                ((n : ℝ) - 1 - (k : ℝ)) * ((k : ℝ) - 1) ^ 2 =
              ((k : ℝ) - 1) * ((n : ℝ) + 1 - (k : ℝ)) * (n : ℝ) -
                2 * ((k : ℝ) - 1) ^ 2 := by ring
        have hamgm : ((k : ℝ) - 1) * ((n : ℝ) + 1 - (k : ℝ)) ≤ ((n : ℝ) / 2) ^ 2 := by
          nlinarith [sq_nonneg ((k : ℝ) - 1 - (n : ℝ) / 2)]
        have hn3 : ((n : ℝ) / 2) ^ 2 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 / 4 := by
          nlinarith [sq_nonneg (n : ℝ)]
        nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have hbound :
          w1 * h1 ^ 2 + w2 * h2 ^ 2 ≤
            (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) *
              ((2 * Real.pi) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2) *
              (((n : ℝ) + 1) ^ 3 / 4) := by
        have h1' : w1 * h1 ^ 2 + w2 * h2 ^ 2 ≤
            (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) * h1 ^ 2 +
            (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((n : ℝ) - 1 - (k : ℝ)) * h2 ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hw1_le (sq_nonneg h1))
            (mul_le_mul_of_nonneg_right hw2_le (sq_nonneg h2))
        have h2' :
            (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) * h1 ^ 2 +
              (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) * ((n : ℝ) - 1 - (k : ℝ)) * h2 ^ 2 =
            (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) *
              ((2 * Real.pi) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2) *
              (((k : ℝ) - 1) * ((k : ℝ) - (n : ℝ) - 1) ^ 2 +
                ((n : ℝ) - 1 - (k : ℝ)) * ((k : ℝ) - 1) ^ 2) := by
          dsimp [h1, h2]
          field_simp [ne_of_gt h0p, ne_of_gt h1p]
        rw [h2'] at h1'
        exact h1'.trans (mul_le_mul_of_nonneg_left hpoly (by positivity))
      have hclean :
          (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) *
              ((2 * Real.pi) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2) *
              (((n : ℝ) + 1) ^ 3 / 4) ≤
            12 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        have hpi2 : (2 * Real.pi) ^ 2 ≤ 40 := by nlinarith
        have hnum : ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ 3 ≤
            (12 / 10 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) ^ 3 := by
          have hexp2 :
              (12 / 10 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) ^ 3 - ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ 3 =
                (1 / 5 : ℝ) * (n : ℝ) ^ 3 * ((n : ℝ) - 43) -
                  (54 / 10 : ℝ) * (n : ℝ) ^ 2 - (82 / 10 : ℝ) * (n : ℝ) - 2 := by ring
          have h1' : (7 / 5 : ℝ) * (n : ℝ) ^ 3 ≤ (1 / 5 : ℝ) * (n : ℝ) ^ 3 * ((n : ℝ) - 43) := by
            have : (7 : ℝ) ≤ (n : ℝ) - 43 := by linarith
            nlinarith [pow_nonneg h0p.le 3]
          have h2' : (54 / 10 : ℝ) * (n : ℝ) ^ 2 + (82 / 10 : ℝ) * (n : ℝ) + 2 ≤
              (7 / 5 : ℝ) * (n : ℝ) ^ 3 := by
            nlinarith [sq_nonneg (n : ℝ)]
          linarith
        have hden4 : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 4 := by positivity
        rw [show (((n : ℝ) + 2) / ((n : ℝ) - 1) ^ 2) *
              ((2 * Real.pi) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2) *
              (((n : ℝ) + 1) ^ 3 / 4) =
            ((2 * Real.pi) ^ 2 / 4 * (((n : ℝ) + 2) * ((n : ℝ) + 1) ^ 3)) /
              ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 4) by
            field_simp [ne_of_gt h0p, ne_of_gt h1p]]
        rw [div_le_div_iff₀ hden4 hsc_pos]
        have hprod : (2 * Real.pi) ^ 2 / 4 * (((n : ℝ) + 2) * ((n : ℝ) + 1) ^ 3) ≤
            10 * ((12 / 10 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) ^ 3) :=
          mul_le_mul (by linarith) hnum (by positivity) (by norm_num)
        calc
          (2 * Real.pi) ^ 2 / 4 * (((n : ℝ) + 2) * ((n : ℝ) + 1) ^ 3) * ((n : ℝ) * ((n : ℝ) - 1))
              ≤ 10 * ((12 / 10 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) ^ 3) * ((n : ℝ) * ((n : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_right hprod hsc_pos.le
          _ = 12 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 4) := by ring
      exact hbound.trans hclean
  have h12 : 12 / ((n : ℝ) * ((n : ℝ) - 1)) / 2 ≤ 7 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [show 12 / ((n : ℝ) * ((n : ℝ) - 1)) / 2 = 6 / ((n : ℝ) * ((n : ℝ) - 1)) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hsc_pos.le
  linarith

lemma residual_bound {n k : ℕ} (hn : 50 ≤ n) (hkn : k < n) :
    |stepV n (gWave (n - 1)) k - gWave n k| ≤ 13 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0
    exact residual_k0 hn
  · have hk1 : 1 ≤ k := by omega
    have hx : (50 : ℝ) ≤ n := by exact_mod_cast hn
    have hy1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hyn : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : k + 1 ≤ n := hkn
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    have h0p : (0 : ℝ) < (n : ℝ) := by linarith
    have h1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hsc_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos h0p h1p
    have h1n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have hharm : harm n - harm (n - 1) = 1 / (n : ℝ) := harm_sub_pred (by omega)
    unfold stepV
    simp only [hk0, ↓reduceIte]
    set w1 : ℝ := (gam n k / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / gam (n - 1) (k - 2))
    set w2 : ℝ := (gam n k / ((n : ℝ) - 1)) * (((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1))
    have hw1_nn : 0 ≤ w1 := mul_nonneg
      (div_nonneg (gam_pos (by omega) k).le h1p.le)
      (div_nonneg (by linarith) (gam_pos (by omega) (k - 2)).le)
    have hw2_nn : 0 ≤ w2 := mul_nonneg
      (div_nonneg (gam_pos (by omega) k).le h1p.le)
      (div_nonneg (by linarith) (gam_pos (by omega) (k - 1)).le)
    have hr := rowSumV_pos_bounds (by omega : 40 ≤ n) hk1 hkn
    unfold rowSumV at hr
    simp only [hk0, ↓reduceIte] at hr
    have hsum_eq : w1 + w2 = (gam n k / ((n : ℝ) - 1)) *
        (((k : ℝ) - 1) / gam (n - 1) (k - 2) + ((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1)) := by
      dsimp [w1, w2]; ring
    rw [← hsum_eq] at hr
    set a : ℝ := 2 * Real.pi * ((k : ℝ) / (n : ℝ) - harm n)
    set h1 : ℝ := 2 * Real.pi * ((k : ℝ) - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
    set h2 : ℝ := 2 * Real.pi * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
    have ha2 : 2 * Real.pi * (((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - harm (n - 1)) = a + h2 := by
      have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
      rw [hk1', h1n]
      have hhd : -harm (n - 1) = -harm n + 1 / (n : ℝ) := by linarith
      dsimp [a, h2]
      calc
        2 * Real.pi * (((k : ℝ) - 1) / ((n : ℝ) - 1) - harm (n - 1))
            = 2 * Real.pi * (((k : ℝ) - 1) / ((n : ℝ) - 1) + (-harm n + 1 / (n : ℝ))) := by
              rw [sub_eq_add_neg, hhd]
        _ = 2 * Real.pi * ((k : ℝ) / (n : ℝ) - harm n) +
              2 * Real.pi * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp [ne_of_gt h0p, ne_of_gt h1p]
              ring
    have hsplit :
        gam n k / ((n : ℝ) - 1) *
            (((k : ℝ) - 1) / gam (n - 1) (k - 2) * gWave (n - 1) (k - 2) +
              ((n : ℝ) - 1 - (k : ℝ)) / gam (n - 1) (k - 1) * gWave (n - 1) (k - 1)) -
          gWave n k =
        (w1 + w2 - 1) * gWave n k +
          (w1 * (gWave (n - 1) (k - 2) - gWave n k) +
            w2 * (gWave (n - 1) (k - 1) - gWave n k)) := by
      dsimp [w1, w2]; ring
    rw [hsplit]
    have hT1 : |(w1 + w2 - 1) * gWave n k| ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [abs_mul]
      have habs : |w1 + w2 - 1| ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [abs_le]; constructor <;> linarith
      calc
        |w1 + w2 - 1| * |gWave n k|
            ≤ (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (29 / 20) :=
              mul_le_mul habs (abs_gWave_le n k) (abs_nonneg _) (by positivity)
        _ ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              rw [show 2 / ((n : ℝ) * ((n : ℝ) - 1)) * (29 / 20) =
                  (29 / 10) / ((n : ℝ) * ((n : ℝ) - 1)) by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hsc_pos.le
    have hcos1 :
        w1 * (gWave (n - 1) (k - 2) - gWave n k) =
          (9 / 20 : ℝ) * (w1 * (Real.cos (a + h1) - Real.cos a)) := by
      by_cases hk_eq1 : k = 1
      · subst hk_eq1
        have hw10 : w1 = 0 := by simp [w1]
        simp [hw10]
      · have hk2 : 2 ≤ k := by omega
        have ha1 : 2 * Real.pi * (((k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - harm (n - 1)) =
            a + h1 := by
          have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
          rw [hk2', h1n]
          have hhd : -harm (n - 1) = -harm n + 1 / (n : ℝ) := by linarith
          dsimp [a, h1]
          calc
            2 * Real.pi * (((k : ℝ) - 2) / ((n : ℝ) - 1) - harm (n - 1))
                = 2 * Real.pi * (((k : ℝ) - 2) / ((n : ℝ) - 1) + (-harm n + 1 / (n : ℝ))) := by
                  rw [sub_eq_add_neg, hhd]
            _ = 2 * Real.pi * ((k : ℝ) / (n : ℝ) - harm n) +
                  2 * Real.pi * ((k : ℝ) - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
                  field_simp [ne_of_gt h0p, ne_of_gt h1p]
                  ring
        unfold gWave
        rw [ha1]
        dsimp [a]
        ring
    have hcos2 :
        w2 * (gWave (n - 1) (k - 1) - gWave n k) =
          (9 / 20 : ℝ) * (w2 * (Real.cos (a + h2) - Real.cos a)) := by
      unfold gWave
      rw [ha2]
      dsimp [a]
      ring
    have hlin := residual_lin_bound hn hk1 hkn
    have hquad := residual_quad_bound hn hk1 hkn
    have hT23 :
        |w1 * (gWave (n - 1) (k - 2) - gWave n k) + w2 * (gWave (n - 1) (k - 1) - gWave n k)| ≤
          10 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [hcos1, hcos2, ← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)]
      set e1 := Real.cos (a + h1) - Real.cos a + h1 * Real.sin a
      set e2 := Real.cos (a + h2) - Real.cos a + h2 * Real.sin a
      have hdecomp :
          w1 * (Real.cos (a + h1) - Real.cos a) + w2 * (Real.cos (a + h2) - Real.cos a) =
            -(w1 * h1 + w2 * h2) * Real.sin a + (w1 * e1 + w2 * e2) := by
        dsimp [e1, e2]; ring
      rw [hdecomp]
      have habs_lin : |-(w1 * h1 + w2 * h2) * Real.sin a| ≤ 14 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [abs_mul, abs_neg]
        calc
          |w1 * h1 + w2 * h2| * |Real.sin a|
              ≤ (14 / ((n : ℝ) * ((n : ℝ) - 1))) * 1 :=
                mul_le_mul hlin (Real.abs_sin_le_one a) (abs_nonneg _) (by positivity)
          _ = 14 / ((n : ℝ) * ((n : ℝ) - 1)) := mul_one _
      have habs_quad : |w1 * e1 + w2 * e2| ≤ 7 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        calc
          |w1 * e1 + w2 * e2|
              ≤ |w1 * e1| + |w2 * e2| := abs_add_le _ _
          _ = w1 * |e1| + w2 * |e2| := by
                rw [abs_mul w1, abs_mul w2, abs_of_nonneg hw1_nn, abs_of_nonneg hw2_nn]
          _ ≤ w1 * (h1 ^ 2 / 2) + w2 * (h2 ^ 2 / 2) :=
                add_le_add (mul_le_mul_of_nonneg_left (cos_taylor2_bound a h1) hw1_nn)
                  (mul_le_mul_of_nonneg_left (cos_taylor2_bound a h2) hw2_nn)
          _ ≤ 7 / ((n : ℝ) * ((n : ℝ) - 1)) := hquad
      calc
        (9 / 20 : ℝ) * |-(w1 * h1 + w2 * h2) * Real.sin a + (w1 * e1 + w2 * e2)|
            ≤ (9 / 20 : ℝ) * (|-(w1 * h1 + w2 * h2) * Real.sin a| + |w1 * e1 + w2 * e2|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
        _ ≤ (9 / 20 : ℝ) * (14 / ((n : ℝ) * ((n : ℝ) - 1)) + 7 / ((n : ℝ) * ((n : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (add_le_add habs_lin habs_quad) (by norm_num)
        _ ≤ 10 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              rw [show (9 / 20 : ℝ) * (14 / ((n : ℝ) * ((n : ℝ) - 1)) +
                  7 / ((n : ℝ) * ((n : ℝ) - 1))) =
                  (189 / 20) / ((n : ℝ) * ((n : ℝ) - 1)) by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hsc_pos.le
    calc
      |(w1 + w2 - 1) * gWave n k +
          (w1 * (gWave (n - 1) (k - 2) - gWave n k) +
            w2 * (gWave (n - 1) (k - 1) - gWave n k))|
          ≤ |(w1 + w2 - 1) * gWave n k| +
              |w1 * (gWave (n - 1) (k - 2) - gWave n k) +
                w2 * (gWave (n - 1) (k - 1) - gWave n k)| := abs_add_le _ _
      _ ≤ 3 / ((n : ℝ) * ((n : ℝ) - 1)) + 10 / ((n : ℝ) * ((n : ℝ) - 1)) :=
            add_le_add hT1 hT23
      _ = 13 / ((n : ℝ) * ((n : ℝ) - 1)) := by ring

end TrigBoundsAndResidual

section BaseCase50

def scaleM : ℕ := 1000000

lemma nat_le_ceil_div_mul (a m : ℕ) : a ≤ (a + m) / (m + 1) * (m + 1) := by
  have h1 := Nat.div_add_mod (a + m) (m + 1)
  have h2 : (a + m) % (m + 1) < m + 1 := Nat.mod_lt (a + m) (by omega)
  have h3 : (m + 1) * ((a + m) / (m + 1)) = (a + m) / (m + 1) * (m + 1) := Nat.mul_comm _ _
  omega

/-- Single-pass linear tail step for lower-bound rows (depth `≤ n`). -/
def stepTailLo (m k prevKm1 : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => ((k * prevKm1 + (m - k) * x) / (m + 1)) :: stepTailLo m (k + 1) x xs

/-- Single-pass linear tail step for upper-bound rows (depth `≤ n`). -/
def stepTailHi (m k prevKm1 : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => ((k * prevKm1 + (m - k) * x + m) / (m + 1)) :: stepTailHi m (k + 1) x xs

def stepRowLo (m : ℕ) (prev : List ℕ) : List ℕ :=
  prev.getLastD 0 :: stepTailLo m 0 0 prev

def stepRowHi (m : ℕ) (prev : List ℕ) : List ℕ :=
  prev.getLastD 0 :: stepTailHi m 0 0 prev

def rowLo : ℕ → List ℕ
  | 0 => []
  | 1 => [scaleM]
  | m + 2 => stepRowLo m (rowLo (m + 1))

def rowHi : ℕ → List ℕ
  | 0 => []
  | 1 => [scaleM]
  | m + 2 => stepRowHi m (rowHi (m + 1))

lemma stepTailLo_length (m : ℕ) : ∀ (k prevKm1 : ℕ) (l : List ℕ),
    (stepTailLo m k prevKm1 l).length = l.length
  | _, _, [] => rfl
  | k, p, x :: xs => by
    simp only [stepTailLo, List.length_cons, stepTailLo_length m (k + 1) x xs]

lemma stepTailHi_length (m : ℕ) : ∀ (k prevKm1 : ℕ) (l : List ℕ),
    (stepTailHi m k prevKm1 l).length = l.length
  | _, _, [] => rfl
  | k, p, x :: xs => by
    simp only [stepTailHi, List.length_cons, stepTailHi_length m (k + 1) x xs]

lemma rowLo_length : ∀ n : ℕ, (rowLo n).length = n
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    simp only [rowLo, stepRowLo, List.length_cons, stepTailLo_length, rowLo_length (m + 1)]

lemma rowHi_length : ∀ n : ℕ, (rowHi n).length = n
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    simp only [rowHi, stepRowHi, List.length_cons, stepTailHi_length, rowHi_length (m + 1)]

lemma list_getLastD_eq_getD : ∀ (l : List ℕ) (d : ℕ), 0 < l.length →
    l.getLastD d = l.getD (l.length - 1) 0
  | [], _, hl => by simp at hl
  | [_], _, _ => rfl
  | x :: y :: ys, _, _ => by
    rw [List.getLastD_cons]
    have ih := list_getLastD_eq_getD (y :: ys) x (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [ih, List.getD_cons_succ]

lemma stepTailLo_getD (m : ℕ) :
    ∀ (l : List ℕ) (k prevKm1 j : ℕ), j < l.length →
      (stepTailLo m k prevKm1 l).getD j 0 =
        ((k + j) * (if j = 0 then prevKm1 else l.getD (j - 1) 0) +
          (m - (k + j)) * l.getD j 0) / (m + 1)
  | [], _, _, _, hj => by simp at hj
  | x :: xs, k, p, 0, _ => by
    simp [stepTailLo]
  | x :: xs, k, p, j + 1, hj => by
    have hj' : j < xs.length := by simpa using hj
    have ih := stepTailLo_getD m xs (k + 1) x j hj'
    simp only [stepTailLo, List.getD_cons_succ, ih, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    have hidx : k + 1 + j = k + (j + 1) := by omega
    rw [hidx]
    cases j with
    | zero => simp
    | succ j' => simp

lemma stepTailHi_getD (m : ℕ) :
    ∀ (l : List ℕ) (k prevKm1 j : ℕ), j < l.length →
      (stepTailHi m k prevKm1 l).getD j 0 =
        ((k + j) * (if j = 0 then prevKm1 else l.getD (j - 1) 0) +
          (m - (k + j)) * l.getD j 0 + m) / (m + 1)
  | [], _, _, _, hj => by simp at hj
  | x :: xs, k, p, 0, _ => by
    simp [stepTailHi]
  | x :: xs, k, p, j + 1, hj => by
    have hj' : j < xs.length := by simpa using hj
    have ih := stepTailHi_getD m xs (k + 1) x j hj'
    simp only [stepTailHi, List.getD_cons_succ, ih, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    have hidx : k + 1 + j = k + (j + 1) := by omega
    rw [hidx]
    cases j with
    | zero => simp
    | succ j' => simp

lemma rowLo_le_w :
    ∀ n k : ℕ, k < n → (((rowLo n).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ) ≤ w n k
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | 1, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rowLo, w, scaleM]
  | m + 2, 0, _ => by
    simp only [rowLo, stepRowLo, List.getD_cons_zero]
    have hlen : (rowLo (m + 1)).length = m + 1 := rowLo_length (m + 1)
    rw [list_getLastD_eq_getD _ 0 (by omega), hlen, Nat.add_sub_cancel]
    exact rowLo_le_w (m + 1) m (by omega)
  | m + 2, k + 1, hk => by
    have hkm : k < m + 1 := by omega
    have hlen : (rowLo (m + 1)).length = m + 1 := rowLo_length (m + 1)
    have hget :
        (rowLo (m + 2)).getD (k + 1) 0 =
          (k * (rowLo (m + 1)).getD (k - 1) 0 + (m - k) * (rowLo (m + 1)).getD k 0) / (m + 1) := by
      simp only [rowLo, stepRowLo, List.getD_cons_succ]
      rw [stepTailLo_getD m (rowLo (m + 1)) 0 0 k (by omega)]
      simp only [Nat.zero_add]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0]
    rw [hget]
    unfold w
    have hMpos : (0 : ℝ) < (scaleM : ℝ) := by norm_num [scaleM]
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv :
        (((k * (rowLo (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowLo (m + 1)).getD k 0) / (m + 1) : ℕ) : ℝ) ≤
          ((k * (rowLo (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowLo (m + 1)).getD k 0 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hmpos]
      exact_mod_cast Nat.div_mul_le_self _ (m + 1)
    have ih1 : (((rowLo (m + 1)).getD (k - 1) 0 : ℕ) : ℝ) / (scaleM : ℝ) ≤ w (m + 1) (k - 1) :=
      rowLo_le_w (m + 1) (k - 1) (by omega)
    have ih2 : (((rowLo (m + 1)).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ) ≤ w (m + 1) k :=
      rowLo_le_w (m + 1) k hkm
    calc
      (((k * (rowLo (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowLo (m + 1)).getD k 0) / (m + 1) : ℕ) : ℝ) / (scaleM : ℝ)
          ≤ (((k * (rowLo (m + 1)).getD (k - 1) 0 +
              (m - k) * (rowLo (m + 1)).getD k 0 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) / (scaleM : ℝ) :=
            div_le_div_of_nonneg_right hdiv hMpos.le
      _ = ((k : ℝ) * ((((rowLo (m + 1)).getD (k - 1) 0 : ℕ) : ℝ) / (scaleM : ℝ)) +
            ((m - k : ℕ) : ℝ) * ((((rowLo (m + 1)).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ))) /
            ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((k : ℝ) * w (m + 1) (k - 1) + ((m - k : ℕ) : ℝ) * w (m + 1) k) /
            ((m + 1 : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hmpos.le
            · exact mul_le_mul_of_nonneg_left ih1 (Nat.cast_nonneg _)
            · exact mul_le_mul_of_nonneg_left ih2 (Nat.cast_nonneg _)

lemma w_le_rowHi :
    ∀ n k : ℕ, k < n → w n k ≤ (((rowHi n).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ)
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | 1, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rowHi, w, scaleM]
  | m + 2, 0, _ => by
    simp only [rowHi, stepRowHi, List.getD_cons_zero]
    have hlen : (rowHi (m + 1)).length = m + 1 := rowHi_length (m + 1)
    rw [list_getLastD_eq_getD _ 0 (by omega), hlen, Nat.add_sub_cancel]
    exact w_le_rowHi (m + 1) m (by omega)
  | m + 2, k + 1, hk => by
    have hkm : k < m + 1 := by omega
    have hlen : (rowHi (m + 1)).length = m + 1 := rowHi_length (m + 1)
    have hget :
        (rowHi (m + 2)).getD (k + 1) 0 =
          (k * (rowHi (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowHi (m + 1)).getD k 0 + m) / (m + 1) := by
      simp only [rowHi, stepRowHi, List.getD_cons_succ]
      rw [stepTailHi_getD m (rowHi (m + 1)) 0 0 k (by omega)]
      simp only [Nat.zero_add]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0]
    rw [hget]
    unfold w
    have hMpos : (0 : ℝ) < (scaleM : ℝ) := by norm_num [scaleM]
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hceil :
        ((k * (rowHi (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowHi (m + 1)).getD k 0 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          (((k * (rowHi (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowHi (m + 1)).getD k 0 + m) / (m + 1) : ℕ) : ℝ) := by
      rw [div_le_iff₀ hmpos]
      exact_mod_cast nat_le_ceil_div_mul
        (k * (rowHi (m + 1)).getD (k - 1) 0 + (m - k) * (rowHi (m + 1)).getD k 0) m
    have ih1 : w (m + 1) (k - 1) ≤ (((rowHi (m + 1)).getD (k - 1) 0 : ℕ) : ℝ) / (scaleM : ℝ) :=
      w_le_rowHi (m + 1) (k - 1) (by omega)
    have ih2 : w (m + 1) k ≤ (((rowHi (m + 1)).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ) :=
      w_le_rowHi (m + 1) k hkm
    calc
      ((k : ℝ) * w (m + 1) (k - 1) + ((m - k : ℕ) : ℝ) * w (m + 1) k) / ((m + 1 : ℕ) : ℝ)
          ≤ ((k : ℝ) * ((((rowHi (m + 1)).getD (k - 1) 0 : ℕ) : ℝ) / (scaleM : ℝ)) +
              ((m - k : ℕ) : ℝ) * ((((rowHi (m + 1)).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ))) /
              ((m + 1 : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hmpos.le
            · exact mul_le_mul_of_nonneg_left ih1 (Nat.cast_nonneg _)
            · exact mul_le_mul_of_nonneg_left ih2 (Nat.cast_nonneg _)
      _ = (((k * (rowHi (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowHi (m + 1)).getD k 0 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) / (scaleM : ℝ) := by
            push_cast; ring
      _ ≤ (((k * (rowHi (m + 1)).getD (k - 1) 0 +
            (m - k) * (rowHi (m + 1)).getD k 0 + m) / (m + 1) : ℕ) : ℝ) / (scaleM : ℝ) :=
            div_le_div_of_nonneg_right hceil hMpos.le

def hSumLoList : ℕ → ℕ
  | 0 => 0
  | n + 1 => hSumLoList n + scaleM / (n + 1)

def hSumHiList : ℕ → ℕ
  | 0 => 0
  | n + 1 => hSumHiList n + (scaleM + n) / (n + 1)

lemma h50_bounds_int : 4499000 ≤ hSumLoList 50 ∧ hSumHiList 50 ≤ 4501000 := by
  decide

lemma hSumLoList_le_harm : ∀ n : ℕ, ((hSumLoList n : ℕ) : ℝ) / (scaleM : ℝ) ≤ harm n
  | 0 => by simp [hSumLoList, harm]
  | n + 1 => by
    rw [hSumLoList, harm_succ, Nat.cast_add, add_div]
    refine add_le_add (hSumLoList_le_harm n) ?_
    have hMpos : (0 : ℝ) < (scaleM : ℝ) := by norm_num [scaleM]
    have hipos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hMpos hipos, one_mul]
    have hreal : ((scaleM / (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (scaleM : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self scaleM (n + 1)
    simpa [Nat.cast_add, Nat.cast_one] using hreal

lemma harm_le_hSumHiList : ∀ n : ℕ, harm n ≤ ((hSumHiList n : ℕ) : ℝ) / (scaleM : ℝ)
  | 0 => by simp [hSumHiList, harm]
  | n + 1 => by
    rw [hSumHiList, harm_succ, Nat.cast_add, add_div]
    refine add_le_add (harm_le_hSumHiList n) ?_
    have hMpos : (0 : ℝ) < (scaleM : ℝ) := by norm_num [scaleM]
    have hipos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hipos hMpos, one_mul]
    have hreal : (scaleM : ℝ) ≤ (((scaleM + n) / (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast nat_le_ceil_div_mul scaleM n
    simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hreal

lemma harm_50_close : |harm 50 - 9 / 2| ≤ 1 / 1000 := by
  have hlo : ((hSumLoList 50 : ℕ) : ℝ) / 1000000 ≤ harm 50 := by
    simpa [scaleM] using hSumLoList_le_harm 50
  have hhi : harm 50 ≤ ((hSumHiList 50 : ℕ) : ℝ) / 1000000 := by
    simpa [scaleM] using harm_le_hSumHiList 50
  have h1 : (4499000 : ℝ) ≤ ((hSumLoList 50 : ℕ) : ℝ) := by exact_mod_cast h50_bounds_int.1
  have h2 : ((hSumHiList 50 : ℕ) : ℝ) ≤ 4501000 := by exact_mod_cast h50_bounds_int.2
  rw [abs_le]
  constructor <;> linarith

/-- Precomputed `10^4`-scaled lower and upper bounds on `cos (2 * π * r / 50)` for `r ≤ 12`. -/
def cLoList : List ℤ :=
  [10000, 9920, 9684, 9294, 8756, 8080, 7275, 6355, 5335, 4229, 3056, 1834, 581]

def cHiList : List ℤ :=
  [10000, 9922, 9687, 9299, 8765, 8093, 7295, 6385, 5377, 4292, 3150, 1975, 792]

lemma cos_table_bounds {r : ℕ} (hr : r ≤ 12) :
    ((cLoList.getD r 0 : ℤ) : ℝ) / 10000 ≤ Real.cos (2 * Real.pi * (r : ℝ) / 50) ∧
      Real.cos (2 * Real.pi * (r : ℝ) / 50) ≤ ((cHiList.getD r 0 : ℤ) : ℝ) / 10000 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  set xlo : ℝ := 157 * (r : ℝ) / 1250
  set xhi : ℝ := 63 * (r : ℝ) / 500
  set x : ℝ := 2 * Real.pi * (r : ℝ) / 50
  have hr_le : (r : ℝ) ≤ 12 := by exact_mod_cast hr
  have hxlo_nn : 0 ≤ xlo := by dsimp [xlo]; positivity
  have hxlo_le : xlo ≤ x := by
    dsimp [xlo, x]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hx_le : x ≤ xhi := by
    dsimp [x, xhi]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hxhi_le_pi : xhi ≤ Real.pi := by
    dsimp [xhi]
    linarith
  have hcos_ge : Real.cos xhi ≤ Real.cos x :=
    Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hxhi_le_pi⟩ hx_le
  have hcos_le : Real.cos x ≤ Real.cos xlo :=
    Real.antitoneOn_cos ⟨hxlo_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hxlo_le
  have hdeg6 := deg6_le_cos (by linarith : 0 ≤ xhi)
  have hdeg4 := cos_le_deg4 hxlo_nn
  have hpoly :
      ((cLoList.getD r 0 : ℤ) : ℝ) / 10000 ≤
          1 - xhi ^ 2 / 2 + xhi ^ 4 / 24 - xhi ^ 6 / 720 ∧
        1 - xlo ^ 2 / 2 + xlo ^ 4 / 24 ≤ ((cHiList.getD r 0 : ℤ) : ℝ) / 10000 := by
    dsimp only [xhi, xlo, cLoList, cHiList]
    interval_cases r <;> (simp only [List.getD_cons_zero, List.getD_cons_succ]; norm_num)
  exact ⟨hpoly.1.trans (hdeg6.trans hcos_ge), (hcos_le.trans hdeg4).trans hpoly.2⟩

def loTab : List (List ℕ) := [
  [1000000],
  [1000000, 0],
  [0, 500000, 500000],
  [500000, 0, 166666, 333333],
  [333333, 375000, 125000, 41666, 124999],
  [124999, 266666, 291666, 200000, 83333, 33332],
  [33332, 104165, 198610, 234721, 212499, 147222, 69444],
  [69444, 28570, 79165, 143252, 185713, 194840, 172816, 126190],
  [126190, 60763, 30108, 56620, 101312, 141268, 164780, 167732, 151214],
  [151214, 112168, 61281, 33574, 41491, 70192, 103373, 130796, 146799, 149095],
  [149095, 136092, 104855, 65330, 38528, 34175, 48822, 73127, 98520, 119316, 132119],
  [132119, 135540, 124902, 101002, 70170, 44771, 33046, 36394, 51012, 71096, 91454, 108469],
  [108469, 121109, 123959, 116266, 98560, 74599, 51623, 36154, 31408, 37015, 50108, 66867, 83832],
  [83832, 100125, 110820, 113985, 109097, 96426, 78076, 58256, 41702, 31912, 30285, 36182, 47542, 61723],
  [61723, 77844, 91809, 101376, 105165, 102700, 94063, 80363, 64004, 48182, 35926, 29283, 28964, 34409, 44146],
  [44146, 57608, 71579, 83826, 92704, 97143, 96675, 91246, 81398, 68461, 54463, 41701, 32202, 27288, 27396, 32115],
  [32115, 41386, 53166, 65358, 76290, 84690, 89684, 90808, 87918, 81234, 71459, 59807, 47868, 37313, 29575, 25589, 25683],
  [25683, 30225, 38406, 48652, 59361, 69230, 77237, 82645, 85003, 84106, 79994, 73005, 63828, 53479, 43189, 34207, 27600, 24083],
  [24083, 24256, 28293, 35363, 44241, 53683, 62642, 70277, 75950, 79232, 79881, 77834, 73220, 66400, 57982, 48792, 39791, 31939, 26066],
  [26066, 22815, 22970, 26378, 32385, 40043, 48372, 56515, 63765, 69564, 73507, 75335, 74922, 72280, 67571, 61133, 53479, 45276, 37283, 30258],
  [30258, 24762, 21836, 21806, 24547, 29564, 36126, 43454, 50839, 57676, 63476, 67860, 70562, 71423, 70383, 67488, 62904, 56928, 49984, 42612, 35418],
  [35418, 28817, 23844, 21074, 20771, 22856, 26961, 32530, 38942, 45604, 51999, 57691, 62332, 65657, 67488, 67724, 66342, 63401, 59054, 53555, 47252, 40582],
  [40582, 33808, 27807, 23212, 20493, 19881, 21343, 24615, 29279, 34840, 40805, 46728, 52222, 56967, 60707, 63255, 64484, 64331, 62791, 59926, 55869, 50834, 45104],
  [45104, 38817, 32632, 27119, 22802, 20074, 19149, 20033, 22548, 26383, 31149, 36437, 41863, 47085, 51808, 55791, 58843, 60825, 61647, 61266, 59687, 56967, 53221, 48623],
  [48623, 43224, 37461, 31787, 26678, 22571, 19805, 18582, 18940, 20770, 23845, 27865, 32495, 37405, 42294, 46894, 50977, 54356, 56886, 58461, 59014, 58515, 56973, 54437, 51003],
  [51003, 46678, 41711, 36423, 31196, 26428, 22489, 19676, 18181, 18067, 19280, 21661, 24981, 28972, 33355, 37864, 42258, 46324, 49884, 52788, 54925, 56211, 56593, 56051, 54592, 52259],
  [52259, 49041, 45049, 40488, 35632, 30800, 26328, 22533, 19676, 17941, 17411, 18071, 19820, 22487, 25862, 29712, 33806, 37928, 41883, 45500, 48635, 51168, 53010, 54093, 54374, 53839, 52492],
  [52492, 50323, 47343, 43676, 39495, 35031, 30554, 26346, 22682, 19793, 17854, 16962, 17132, 18308, 20370, 23154, 26472, 30127, 33927, 37695, 41269, 44511, 47302, 49545, 51167, 52110, 52340, 51844],
  [51844, 50617, 48603, 45865, 42509, 38681, 34577, 30422, 26457, 22918, 20014, 17908, 16706, 16447, 17108, 18611, 20835, 23630, 26831, 30272, 33791, 37242, 40489, 43419, 45933, 47949, 49406, 50257, 50470],
  [50470, 50056, 48913, 47065, 44566, 41506, 38007, 34233, 30375, 26638, 23226, 20325, 18089, 16627, 15995, 16198, 17191, 18889, 21176, 23918, 26973, 30198, 33458, 36629, 39598, 42268, 44557, 46396, 47731, 48524],
  [48524, 48787, 48401, 47358, 45680, 43413, 40632, 37439, 33972, 30391, 26871, 23589, 20711, 18380, 16706, 15756, 15556, 16088, 17297, 19097, 21384, 24037, 26933, 29952, 32976, 35902, 38634, 41087, 43194, 44893, 46139],
  [46139, 46958, 47204, 46864, 45931, 44422, 42378, 39859, 36952, 33770, 30450, 27139, 23992, 21156, 18764, 16923, 15707, 15157, 15277, 16037, 17377, 19218, 21464, 24008, 26745, 29571, 32384, 35096, 37625, 39897, 41855, 43444],
  [43444, 44697, 45464, 45713, 45431, 44612, 43269, 41436, 39164, 36524, 33609, 30535, 27429, 24422, 21647, 19224, 17257, 15824, 14975, 14732, 15084, 15996, 17409, 19249, 21429, 23856, 26439, 29086, 31711, 34236, 36591, 38711, 40547],
  [40547, 42127, 43304, 44039, 44305, 44088, 43384, 42202, 40569, 38528, 36137, 33473, 30634, 27727, 24866, 22168, 19742, 17687, 16082, 14984, 14425, 14413, 14930, 15939, 17383, 19194, 21294, 23602, 26038, 28522, 30979, 33341, 35546, 37537],
  [37537, 39354, 40841, 41961, 42678, 42970, 42823, 42232, 41204, 39760, 37935, 35777, 33350, 30735, 28023, 25312, 22706, 20303, 18194, 16458, 15156, 14329, 13996, 14156, 14787, 15852, 17297, 19061, 21075, 23266, 25564, 27899, 30206, 32425, 34500],
  [34500, 36464, 38177, 39589, 40666, 41376, 41700, 41624, 41143, 40261, 38995, 37372, 35433, 33229, 30828, 28307, 25750, 23248, 20890, 18758, 16930, 15466, 14415, 13805, 13646, 13931, 14638, 15729, 17155, 18861, 20785, 22863, 25033, 27233, 29406, 31498],
  [31498, 33541, 35396, 37021, 38371, 39416, 40128, 40487, 40482, 40107, 39363, 38263, 36829, 35095, 33101, 30905, 28571, 26171, 23783, 21488, 19362, 17475, 15890, 14656, 13811, 13372, 13346, 13720, 14473, 15569, 16962, 18604, 20438, 22408, 24459, 26536, 28589],
  [28589, 30646, 32579, 34339, 35888, 37188, 38209, 38928, 39324, 39388, 39114, 38500, 37555, 36298, 34755, 32960, 30960, 28808, 26566, 24301, 22085, 19987, 18073, 16402, 15026, 13985, 13307, 13003, 13076, 13512, 14289, 15374, 16725, 18299, 20045, 21913, 23854, 25818],
  [25818, 27836, 29785, 31619, 33296, 34780, 36038, 37042, 37771, 38205, 38336, 38156, 37664, 36865, 35772, 34408, 32801, 30987, 29012, 26928, 24794, 22670, 20620, 18705, 16981, 15499, 14301, 13420, 12876, 12678, 12823, 13299, 14084, 15147, 16450, 17955, 19615, 21387, 23226],
  [23226, 25156, 27070, 28921, 30667, 32270, 33697, 34920, 35912, 36652, 37125, 37319, 37228, 36849, 36186, 35247, 34050, 32619, 30983, 29179, 27252, 25252, 23232, 21247, 19354, 17606, 16051, 14732, 13685, 12936, 12500, 12382, 12579, 13078, 13859, 14892, 16143, 17579, 19157, 20838],
  [20838, 22645, 24478, 26297, 28059, 29725, 31262, 32640, 33832, 34815, 35569, 36078, 36332, 36324, 36050, 35513, 34717, 33677, 32411, 30944, 29306, 27534, 25670, 23762, 21857, 20005, 18258, 16660, 15254, 14075, 13155, 12514, 12163, 12106, 12339, 12848, 13615, 14613, 15811, 17178, 18678],
  [18678, 20329, 22048, 23791, 25522, 27202, 28796, 30274, 31608, 32774, 33750, 34517, 35061, 35371, 35440, 35264, 34843, 34180, 33286, 32176, 30869, 29390, 27770, 26044, 24252, 22439, 20646, 18920, 17306, 15842, 14565, 13507, 12693, 12140, 11856, 11844, 12100, 12609, 13355, 14315, 15458, 16759],
  [16759, 18233, 19805, 21441, 23100, 24749, 26354, 27882, 29306, 30601, 31743, 32714, 33494, 34070, 34432, 34573, 34487, 34173, 33634, 32876, 31912, 30756, 29429, 27957, 26369, 24698, 22983, 21264, 19579, 17969, 16475, 15130, 13966, 13010, 12285, 11803, 11572, 11592, 11860, 12362, 13082, 14001, 15089],
  [15089, 16369, 17774, 19271, 20828, 22408, 23981, 25517, 26984, 28359, 29618, 30739, 31704, 32497, 33103, 33513, 33719, 33716, 33502, 33077, 32446, 31618, 30605, 29423, 28094, 26642, 25095, 23485, 21848, 20220, 18636, 17134, 15747, 14507, 13441, 12572, 11920, 11496, 11305, 11347, 11619, 12108, 12799, 13675],
  [13675, 14746, 15967, 17306, 18730, 20213, 21719, 23221, 24692, 26104, 27433, 28658, 29760, 30720, 31524, 32157, 32611, 32877, 32950, 32828, 32508, 31995, 31294, 30415, 29372, 28180, 26861, 25438, 23939, 22393, 20833, 19292, 17802, 16397, 15107, 13959, 12977, 12182, 11591, 11213, 11051, 11107, 11377, 11848, 12508],
  [12508, 13371, 14394, 15557, 16832, 18187, 19599, 21035, 22471, 23881, 25241, 26528, 27721, 28804, 29760, 30573, 31231, 31724, 32045, 32188, 32150, 31927, 31523, 30941, 30188, 29275, 28216, 27026, 25726, 24339, 22891, 21410, 19924, 18465, 17062, 15745, 14541, 13474, 12564, 11832, 11291, 10949, 10809, 10872, 11134, 11584],
  [11584, 12236, 13061, 14036, 15142, 16355, 17644, 18988, 20359, 21732, 23085, 24396, 25643, 26807, 27871, 28822, 29643, 30323, 30852, 31222, 31429, 31467, 31334, 31030, 30559, 29924, 29134, 28201, 27136, 25958, 24684, 23337, 21942, 20524, 19110, 17728, 16404, 15167, 14039, 13042, 12195, 11515, 11015, 10701, 10576, 10641, 10891],
  [10891, 11337, 11961, 12748, 13675, 14725, 15877, 17104, 18383, 19692, 21006, 22305, 23570, 24779, 25914, 26961, 27905, 28732, 29431, 29992, 30408, 30672, 30780, 30729, 30518, 30149, 29625, 28951, 28136, 27193, 26132, 24972, 23728, 22424, 21082, 19726, 18379, 17069, 15818, 14652, 13591, 12656, 11863, 11227, 10760, 10468, 10352, 10414],
  [10414, 10664, 11091, 11685, 12433, 13312, 14308, 15402, 16568, 17786, 19036, 20294, 21542, 22762, 23935, 25043, 26072, 27008, 27840, 28555, 29145, 29601, 29917, 30089, 30113, 29987, 29713, 29291, 28726, 28025, 27196, 26250, 25200, 24063, 22853, 21593, 20303, 19006, 17723, 16478, 15294, 14192, 13190, 12309, 11562, 10963, 10523, 10247, 10136],
  [10136, 10201, 10441, 10847, 11410, 12118, 12950, 13894, 14931, 16039, 17199, 18392, 19597, 20796, 21973, 23111, 24192, 25203, 26132, 26966, 27695, 28309, 28801, 29164, 29394, 29486, 29439, 29252, 28925, 28462, 27867, 27148, 26312, 25371, 24337, 23226, 22052, 20836, 19597, 18356, 17132, 15948, 14824, 13779, 12830, 11996, 11289, 10721, 10302, 10037]
]

def hiTab : List (List ℕ) := [
  [1000000],
  [1000000, 0],
  [0, 500000, 500000],
  [500000, 0, 166667, 333334],
  [333334, 375000, 125000, 41667, 125001],
  [125001, 266668, 291667, 200000, 83334, 33334],
  [33334, 104168, 198613, 234723, 212501, 147223, 69445],
  [69445, 28572, 79168, 143256, 185716, 194842, 172819, 126192],
  [126192, 60765, 30110, 56623, 101316, 141272, 164783, 167734, 151217],
  [151217, 112171, 61283, 33577, 41494, 70196, 103378, 130800, 146802, 149097],
  [149097, 136096, 104859, 65333, 38532, 34178, 48826, 73131, 98525, 119321, 132122],
  [132122, 135543, 124906, 101006, 70174, 44775, 33050, 36398, 51016, 71100, 91459, 108474],
  [108474, 121112, 123963, 116270, 98564, 74604, 51627, 36159, 31412, 37020, 50112, 66872, 83838],
  [83838, 100130, 110824, 113989, 109102, 96431, 78081, 58261, 41707, 31917, 30290, 36187, 47547, 61728],
  [61728, 77850, 91815, 101381, 105169, 102706, 94069, 80369, 64010, 48188, 35931, 29289, 28969, 34414, 44151],
  [44151, 57613, 71586, 83832, 92710, 97148, 96680, 91253, 81405, 68468, 54469, 41707, 32208, 27294, 27401, 32120],
  [32120, 41392, 53171, 65366, 76297, 84697, 89690, 90813, 87924, 81242, 71466, 59815, 47875, 37320, 29581, 25595, 25689],
  [25689, 30231, 38412, 48658, 59369, 69237, 77245, 82652, 85009, 84112, 80001, 73013, 63836, 53488, 43197, 34215, 27607, 24090],
  [24090, 24262, 28300, 35369, 44248, 53691, 62650, 70285, 75958, 79239, 79888, 77841, 73228, 66408, 57990, 48802, 39800, 31948, 26074],
  [26074, 22823, 22976, 26386, 32392, 40050, 48381, 56524, 63773, 69572, 73515, 75342, 74930, 72288, 67580, 61141, 53488, 45286, 37292, 30267],
  [30267, 24771, 21845, 21812, 24556, 29572, 36133, 43463, 50848, 57685, 63484, 67868, 70571, 71431, 70391, 67497, 62914, 56936, 49994, 42622, 35428],
  [35428, 28826, 23854, 21084, 20779, 22864, 26970, 32538, 38950, 45614, 52008, 57700, 62340, 65666, 67498, 67733, 66350, 63410, 59065, 53564, 47263, 40593],
  [40593, 33818, 27816, 23222, 20504, 19890, 21351, 24625, 29288, 34848, 40815, 46738, 52232, 56976, 60716, 63265, 64494, 64340, 62800, 59936, 55881, 50843, 45115],
  [45115, 38829, 32643, 27129, 22812, 20086, 19159, 20042, 22558, 26393, 31158, 36447, 41874, 47095, 51818, 55800, 58852, 60835, 61657, 61275, 59696, 56978, 53233, 48633],
  [48633, 43236, 37474, 31799, 26688, 22581, 19817, 18593, 18950, 20780, 23856, 27875, 32505, 37416, 42305, 46904, 50987, 54366, 56896, 58472, 59025, 58525, 56983, 54448, 51015],
  [51015, 46688, 41723, 36436, 31209, 26439, 22500, 19688, 18192, 18078, 19290, 21672, 24992, 28983, 33366, 37875, 42269, 46335, 49894, 52799, 54936, 56222, 56604, 56061, 54603, 52271],
  [52271, 49053, 45059, 40501, 35645, 30813, 26340, 22544, 19688, 17953, 17423, 18082, 19831, 22499, 25873, 29723, 33817, 37940, 41895, 45512, 48646, 51180, 53021, 54104, 54386, 53849, 52503],
  [52503, 50336, 47356, 43686, 39508, 35045, 30567, 26359, 22694, 19806, 17867, 16974, 17144, 18320, 20382, 23166, 26484, 30139, 33939, 37707, 41282, 44523, 47314, 49558, 51178, 52122, 52352, 51855],
  [51855, 50628, 48616, 45878, 42519, 38694, 34591, 30435, 26470, 22931, 20027, 17922, 16719, 16459, 17120, 18624, 20848, 23643, 26844, 30285, 33804, 37255, 40503, 43432, 45945, 47962, 49418, 50269, 50483],
  [50483, 50067, 48925, 47079, 44580, 41517, 38020, 34248, 30389, 26652, 23239, 20338, 18103, 16641, 16008, 16211, 17204, 18903, 21190, 23932, 26987, 30212, 33472, 36643, 39612, 42281, 44570, 46409, 47744, 48536],
  [48536, 48801, 48412, 47371, 45695, 43428, 40644, 37453, 33987, 30406, 26885, 23603, 20724, 18394, 16720, 15770, 15570, 16101, 17311, 19112, 21398, 24051, 26948, 29966, 32991, 35917, 38648, 41101, 43207, 44907, 46153],
  [46153, 46971, 47219, 46876, 45944, 44438, 42393, 39872, 36966, 33786, 30465, 27154, 24007, 21170, 18778, 16937, 15721, 15171, 15291, 16050, 17392, 19233, 21478, 24023, 26761, 29585, 32399, 35111, 37639, 39912, 41869, 43459],
  [43459, 44711, 45478, 45728, 45444, 44625, 43285, 41452, 39178, 36538, 33625, 30551, 27444, 24437, 21661, 19238, 17271, 15838, 14990, 14746, 15098, 16010, 17424, 19264, 21444, 23872, 26455, 29101, 31726, 34251, 36605, 38726, 40561],
  [40561, 42143, 43319, 44054, 44320, 44102, 43397, 42217, 40585, 38543, 36151, 33489, 30650, 27743, 24882, 22183, 19757, 17702, 16097, 14999, 14440, 14428, 14945, 15954, 17398, 19209, 21310, 23619, 26055, 28538, 30995, 33356, 35561, 37553],
  [37553, 39369, 40857, 41976, 42694, 42986, 42837, 42246, 41219, 39776, 37950, 35792, 33366, 30751, 28039, 25329, 22722, 20318, 18209, 16474, 15172, 14345, 14012, 14171, 14803, 15867, 17313, 19077, 21091, 23283, 25581, 27916, 30223, 32440, 34516],
  [34516, 36481, 38193, 39605, 40681, 41393, 41717, 41639, 41158, 40277, 39011, 37388, 35448, 33245, 30844, 28323, 25767, 23265, 20906, 18774, 16946, 15483, 14432, 13821, 13662, 13947, 14654, 15745, 17172, 18878, 20802, 22881, 25051, 27251, 29423, 31514],
  [31514, 33558, 35414, 37037, 38388, 39432, 40145, 40505, 40498, 40122, 39379, 38280, 36846, 35110, 33118, 30921, 28587, 26188, 23801, 21505, 19378, 17491, 15907, 14674, 13828, 13389, 13362, 13737, 14490, 15586, 16980, 18621, 20456, 22427, 24478, 26555, 28606],
  [28606, 30663, 32596, 34357, 35905, 37205, 38226, 38945, 39343, 39405, 39130, 38516, 37573, 36316, 34772, 32977, 30976, 28824, 26583, 24319, 22103, 20004, 18090, 16419, 15044, 14004, 13324, 13020, 13093, 13529, 14306, 15391, 16743, 18317, 20063, 21932, 23873, 25838],
  [25838, 27854, 29802, 31637, 33314, 34798, 36055, 37059, 37788, 38224, 38354, 38173, 37681, 36883, 35791, 34426, 32818, 31004, 29029, 26945, 24812, 22688, 20638, 18723, 16999, 15517, 14320, 13439, 12894, 12695, 12841, 13317, 14101, 15164, 16469, 17973, 19634, 21406, 23245],
  [23245, 25176, 27089, 28938, 30685, 32288, 33716, 34938, 35929, 36670, 37144, 37338, 37246, 36867, 36204, 35266, 34069, 32637, 31000, 29197, 27270, 25270, 23250, 21266, 19373, 17625, 16070, 14751, 13705, 12955, 12518, 12400, 12598, 13097, 13876, 14910, 16163, 17598, 19176, 20858],
  [20858, 22664, 24499, 26317, 28076, 29744, 31281, 32659, 33851, 34833, 35587, 36097, 36352, 36343, 36069, 35531, 34737, 33697, 32430, 30962, 29324, 27552, 25689, 23780, 21876, 20025, 18277, 16679, 15273, 14095, 13175, 12533, 12182, 12125, 12358, 12867, 13633, 14632, 15831, 17198, 18697],
  [18697, 20350, 22068, 23812, 25543, 27220, 28816, 30294, 31628, 32793, 33768, 34536, 35080, 35391, 35460, 35283, 34862, 34200, 33307, 32196, 30888, 29408, 27788, 26063, 24271, 22457, 20666, 18940, 17325, 15861, 14585, 13527, 12713, 12159, 11876, 11864, 12119, 12628, 13374, 14334, 15479, 16779],
  [16779, 18252, 19827, 21461, 23121, 24770, 26373, 27902, 29327, 30621, 31763, 32732, 33513, 34090, 34453, 34593, 34507, 34193, 33654, 32897, 31933, 30776, 29448, 27975, 26388, 24718, 23003, 21283, 19599, 17990, 16495, 15150, 13986, 13031, 12305, 11823, 11592, 11612, 11879, 12381, 13102, 14020, 15111],
  [15111, 16389, 17794, 19293, 20848, 22429, 24003, 25536, 27005, 28380, 29639, 30759, 31723, 32516, 33123, 33534, 33740, 33737, 33522, 33097, 32467, 31639, 30626, 29443, 28113, 26661, 25115, 23506, 21869, 20240, 18657, 17155, 15768, 14527, 13461, 12593, 11941, 11516, 11325, 11367, 11638, 12127, 12819, 13694],
  [13694, 14768, 15988, 17326, 18753, 20233, 21740, 23243, 24712, 26125, 27454, 28680, 29780, 30740, 31543, 32178, 32632, 32899, 32972, 32849, 32529, 32016, 31316, 30437, 29393, 28200, 26881, 25458, 23960, 22414, 20854, 19313, 17824, 16419, 15128, 13979, 12998, 12204, 11612, 11233, 11072, 11128, 11396, 11868, 12528],
  [12528, 13390, 14416, 15579, 16852, 18210, 19619, 21056, 22493, 23902, 25262, 26549, 27743, 28825, 29780, 30593, 31252, 31746, 32068, 32211, 32171, 31949, 31544, 30963, 30210, 29297, 28237, 27046, 25747, 24360, 22913, 21431, 19946, 18487, 17085, 15768, 14563, 13494, 12586, 11854, 11312, 10970, 10830, 10893, 11154, 11605],
  [11605, 12256, 13081, 14058, 15165, 16375, 17667, 19009, 20380, 21755, 23107, 24418, 25665, 26829, 27893, 28842, 29663, 30344, 30874, 31245, 31452, 31490, 31356, 31052, 30581, 29947, 29157, 28223, 27158, 25978, 24705, 23359, 21964, 20546, 19132, 17750, 16428, 15190, 14061, 13063, 12217, 11538, 11037, 10723, 10598, 10662, 10912],
  [10912, 11359, 11982, 12768, 13697, 14749, 15898, 17127, 18405, 19714, 21029, 22328, 23592, 24801, 25937, 26983, 27926, 28753, 29453, 30015, 30431, 30695, 30804, 30752, 30541, 30171, 29648, 28974, 28160, 27215, 26154, 24992, 23750, 22447, 21105, 19748, 18402, 17092, 15842, 14675, 13614, 12678, 11885, 11250, 10783, 10490, 10374, 10436],
  [10436, 10685, 11114, 11707, 12453, 13335, 14333, 15424, 16591, 17809, 19058, 20317, 21566, 22785, 23957, 25066, 26094, 27030, 27862, 28577, 29168, 29624, 29941, 30113, 30137, 30011, 29736, 29314, 28750, 28049, 27219, 26273, 25222, 24084, 22876, 21616, 20327, 19029, 17746, 16502, 15318, 14215, 13214, 12332, 11585, 10987, 10547, 10270, 10158],
  [10158, 10224, 10462, 10870, 11432, 12138, 12973, 13919, 14954, 16062, 17222, 18415, 19620, 20820, 21997, 23134, 24215, 25226, 26154, 26988, 27717, 28332, 28824, 29188, 29418, 29511, 29463, 29276, 28949, 28486, 27892, 27172, 26336, 25394, 24359, 23248, 22075, 20860, 19621, 18379, 17156, 15972, 14848, 13803, 12855, 12020, 11312, 10745, 10327, 10061]
]


def checkStepsLo : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | _, [_] => true
  | m, r1 :: r2 :: rest => (stepRowLo m r1 == r2) && checkStepsLo (m + 1) (r2 :: rest)

def checkStepsHi : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | _, [_] => true
  | m, r1 :: r2 :: rest => (stepRowHi m r1 == r2) && checkStepsHi (m + 1) (r2 :: rest)

lemma checkStepsLo_getD : ∀ (l : List (List ℕ)) (m j : ℕ),
    checkStepsLo m l = true → j + 1 < l.length →
      stepRowLo (m + j) (l.getD j []) = l.getD (j + 1) []
  | [], _, _, _, hj => by simp at hj
  | [_], _, _, _, hj => by simp only [List.length_singleton] at hj; omega
  | r1 :: r2 :: rest, m, 0, h, _ => by
    simp only [checkStepsLo, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    exact h.1
  | r1 :: r2 :: rest, m, j + 1, h, hj => by
    simp only [checkStepsLo, Bool.and_eq_true] at h
    have hj' : j + 1 < (r2 :: rest).length := by
      simp only [List.length_cons] at hj ⊢
      omega
    have ih := checkStepsLo_getD (r2 :: rest) (m + 1) j h.2 hj'
    have hidx : m + 1 + j = m + (j + 1) := by omega
    rw [hidx] at ih
    simp only [List.getD_cons_succ]
    exact ih

lemma checkStepsHi_getD : ∀ (l : List (List ℕ)) (m j : ℕ),
    checkStepsHi m l = true → j + 1 < l.length →
      stepRowHi (m + j) (l.getD j []) = l.getD (j + 1) []
  | [], _, _, _, hj => by simp at hj
  | [_], _, _, _, hj => by simp only [List.length_singleton] at hj; omega
  | r1 :: r2 :: rest, m, 0, h, _ => by
    simp only [checkStepsHi, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    exact h.1
  | r1 :: r2 :: rest, m, j + 1, h, hj => by
    simp only [checkStepsHi, Bool.and_eq_true] at h
    have hj' : j + 1 < (r2 :: rest).length := by
      simp only [List.length_cons] at hj ⊢
      omega
    have ih := checkStepsHi_getD (r2 :: rest) (m + 1) j h.2 hj'
    have hidx : m + 1 + j = m + (j + 1) := by omega
    rw [hidx] at ih
    simp only [List.getD_cons_succ]
    exact ih

lemma loTab_length : loTab.length = 50 := by decide
lemma hiTab_length : hiTab.length = 50 := by decide
lemma checkStepsLo_true : checkStepsLo 0 loTab = true := by decide
lemma checkStepsHi_true : checkStepsHi 0 hiTab = true := by decide

lemma rowLo_eq_loTab : ∀ n : ℕ, 1 ≤ n → n ≤ 50 → rowLo n = loTab.getD (n - 1) []
  | 0, h1, _ => by omega
  | 1, _, _ => by decide
  | m + 2, _, h50 => by
    have ih := rowLo_eq_loTab (m + 1) (by omega) (by omega)
    have hstep := checkStepsLo_getD loTab 0 m checkStepsLo_true (by rw [loTab_length]; omega)
    simp only [Nat.zero_add] at hstep
    simp only [Nat.add_sub_cancel] at ih ⊢
    change stepRowLo m (rowLo (m + 1)) = loTab.getD (m + 1) []
    rw [ih, hstep]

lemma rowHi_eq_hiTab : ∀ n : ℕ, 1 ≤ n → n ≤ 50 → rowHi n = hiTab.getD (n - 1) []
  | 0, h1, _ => by omega
  | 1, _, _ => by decide
  | m + 2, _, h50 => by
    have ih := rowHi_eq_hiTab (m + 1) (by omega) (by omega)
    have hstep := checkStepsHi_getD hiTab 0 m checkStepsHi_true (by rw [hiTab_length]; omega)
    simp only [Nat.zero_add] at hstep
    simp only [Nat.add_sub_cancel] at ih ⊢
    change stepRowHi m (rowHi (m + 1)) = hiTab.getD (m + 1) []
    rw [ih, hstep]

def checkBase50 : Bool :=
  (List.range 50).all fun k ↦
    let vLo : ℤ := (2452 + (k : ℤ)) * (((loTab.getD 49 []).getD k 0 : ℕ) : ℤ)
    let vHi : ℤ := (2452 + (k : ℤ)) * (((hiTab.getD 49 []).getD k 0 : ℕ) : ℤ)
    let gLo : ℤ :=
      if k ≤ 12 then 245 * (200000 - 9 * cHiList.getD k 0)
      else if k ≤ 25 then 245 * (200000 + 9 * cLoList.getD (25 - k) 0)
      else if k ≤ 37 then 245 * (200000 + 9 * cLoList.getD (k - 25) 0)
      else 245 * (200000 - 9 * cHiList.getD (50 - k) 0)
    let gHi : ℤ :=
      if k ≤ 12 then 245 * (200000 - 9 * cLoList.getD k 0)
      else if k ≤ 25 then 245 * (200000 + 9 * cHiList.getD (25 - k) 0)
      else if k ≤ 37 then 245 * (200000 + 9 * cHiList.getD (k - 25) 0)
      else 245 * (200000 - 9 * cLoList.getD (50 - k) 0)
    decide (vHi - gLo ≤ 3283000 ∧ gHi - vLo ≤ 3283000)

lemma checkBase50_true : checkBase50 = true := by decide

lemma base50_error {k : ℕ} (hk : k < 50) : |vSeq 50 k - gWave 50 k| ≤ 7 / 100 := by
  have hall := List.all_eq_true.mp checkBase50_true k (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq] at hall
  have hlo50 : rowLo 50 = loTab.getD 49 [] := rowLo_eq_loTab 50 (by omega) (by omega)
  have hhi50 : rowHi 50 = hiTab.getD 49 [] := rowHi_eq_hiTab 50 (by omega) (by omega)
  rw [← hlo50, ← hhi50] at hall
  have hgam50 : gam 50 k = (2452 + (k : ℝ)) / 49 := by
    unfold gam
    norm_num
    ring
  have hv_lo : ((2452 + (k : ℝ)) * (((rowLo 50).getD k 0 : ℕ) : ℝ)) / 49000000 ≤ vSeq 50 k := by
    unfold vSeq
    rw [hgam50]
    have h1 := rowLo_le_w 50 k hk
    have h2 : (0 : ℝ) ≤ (2452 + (k : ℝ)) / 49 := by positivity
    calc
      ((2452 + (k : ℝ)) * (((rowLo 50).getD k 0 : ℕ) : ℝ)) / 49000000
          = ((2452 + (k : ℝ)) / 49) * ((((rowLo 50).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ)) := by
            norm_num [scaleM]; ring
      _ ≤ ((2452 + (k : ℝ)) / 49) * w 50 k := mul_le_mul_of_nonneg_left h1 h2
  have hv_hi : vSeq 50 k ≤ ((2452 + (k : ℝ)) * (((rowHi 50).getD k 0 : ℕ) : ℝ)) / 49000000 := by
    unfold vSeq
    rw [hgam50]
    have h1 := w_le_rowHi 50 k hk
    have h2 : (0 : ℝ) ≤ (2452 + (k : ℝ)) / 49 := by positivity
    calc
      ((2452 + (k : ℝ)) / 49) * w 50 k
          ≤ ((2452 + (k : ℝ)) / 49) * ((((rowHi 50).getD k 0 : ℕ) : ℝ) / (scaleM : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 h2
      _ = ((2452 + (k : ℝ)) * (((rowHi 50).getD k 0 : ℕ) : ℝ)) / 49000000 := by
            norm_num [scaleM]; ring
  have hcos_shift :
      |gWave 50 k - (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50))| ≤ 3 / 1000 := by
    unfold gWave
    have hcos_eq :
        -Real.cos (2 * Real.pi * (k : ℝ) / 50) =
          Real.cos (2 * Real.pi * ((k : ℝ) / 50 - 9 / 2)) := by
      have harg : 2 * Real.pi * ((k : ℝ) / 50 - 9 / 2) =
          (2 * Real.pi * (k : ℝ) / 50 - Real.pi) + (-4 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi]
    have hrew :
        1 + (9 / 20 : ℝ) * Real.cos (2 * Real.pi * ((k : ℝ) / 50 - harm 50)) -
            (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50)) =
          (9 / 20 : ℝ) * (Real.cos (2 * Real.pi * ((k : ℝ) / 50 - harm 50)) -
            Real.cos (2 * Real.pi * ((k : ℝ) / 50 - 9 / 2))) := by
      rw [← hcos_eq]
      ring
    norm_num at hrew ⊢
    rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)]
    have hlip := Real.abs_cos_sub_cos_le
      (2 * Real.pi * ((k : ℝ) / 50 - harm 50)) (2 * Real.pi * ((k : ℝ) / 50 - 9 / 2))
    have harg :
        2 * Real.pi * ((k : ℝ) / 50 - harm 50) - 2 * Real.pi * ((k : ℝ) / 50 - 9 / 2) =
          -(2 * Real.pi) * (harm 50 - 9 / 2) := by ring
    rw [harg, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
    have hpi := Real.pi_lt_d2
    have hh := harm_50_close
    have hprod : 2 * Real.pi * |harm 50 - 9 / 2| ≤ 63 / 10000 := by
      calc
        2 * Real.pi * |harm 50 - 9 / 2| ≤ (2 * 3.15) * (1 / 1000) :=
          mul_le_mul (by linarith) hh (abs_nonneg _) (by norm_num)
        _ = 63 / 10000 := by norm_num
    linarith
  have hmain67 :
      |vSeq 50 k - (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50))| ≤ 67 / 1000 := by
    by_cases h1 : k ≤ 12
    · simp only [h1, ↓reduceIte] at hall
      have hcb := cos_table_bounds h1
      have h1r : ((2452 + (k : ℝ)) * (((rowHi 50).getD k 0 : ℕ) : ℝ) -
          245 * (200000 - 9 * ((cHiList.getD k 0 : ℤ) : ℝ))) ≤ 3283000 := by
        exact_mod_cast hall.1
      have h2r : (245 * (200000 - 9 * ((cLoList.getD k 0 : ℤ) : ℝ)) -
          (2452 + (k : ℝ)) * (((rowLo 50).getD k 0 : ℕ) : ℝ)) ≤ 3283000 := by
        exact_mod_cast hall.2
      rw [abs_le]
      constructor <;> linarith
    · by_cases h2 : k ≤ 25
      · simp only [h1, h2, ↓reduceIte] at hall
        have hr : 25 - k ≤ 12 := by omega
        have hcb := cos_table_bounds hr
        have hcos : Real.cos (2 * Real.pi * (k : ℝ) / 50) =
            -Real.cos (2 * Real.pi * ((25 - k : ℕ) : ℝ) / 50) := by
          rw [Nat.cast_sub h2, Nat.cast_ofNat]
          have harg : 2 * Real.pi * (25 - (k : ℝ)) / 50 = Real.pi - 2 * Real.pi * (k : ℝ) / 50 := by
            ring
          rw [harg, Real.cos_pi_sub, neg_neg]
        rw [hcos]
        have h1r : ((2452 + (k : ℝ)) * (((rowHi 50).getD k 0 : ℕ) : ℝ) -
            245 * (200000 + 9 * ((cLoList.getD (25 - k) 0 : ℤ) : ℝ))) ≤ 3283000 := by
          exact_mod_cast hall.1
        have h2r : (245 * (200000 + 9 * ((cHiList.getD (25 - k) 0 : ℤ) : ℝ)) -
            (2452 + (k : ℝ)) * (((rowLo 50).getD k 0 : ℕ) : ℝ)) ≤ 3283000 := by
          exact_mod_cast hall.2
        rw [abs_le]
        constructor <;> linarith
      · by_cases h3 : k ≤ 37
        · simp only [h1, h2, h3, ↓reduceIte] at hall
          have hr : k - 25 ≤ 12 := by omega
          have hcb := cos_table_bounds hr
          have hcos : Real.cos (2 * Real.pi * (k : ℝ) / 50) =
              -Real.cos (2 * Real.pi * ((k - 25 : ℕ) : ℝ) / 50) := by
            rw [Nat.cast_sub (by omega : 25 ≤ k), Nat.cast_ofNat]
            have harg : 2 * Real.pi * ((k : ℝ) - 25) / 50 =
                2 * Real.pi * (k : ℝ) / 50 - Real.pi := by ring
            rw [harg, Real.cos_sub_pi, neg_neg]
          rw [hcos]
          have h1r : ((2452 + (k : ℝ)) * (((rowHi 50).getD k 0 : ℕ) : ℝ) -
              245 * (200000 + 9 * ((cLoList.getD (k - 25) 0 : ℤ) : ℝ))) ≤ 3283000 := by
            exact_mod_cast hall.1
          have h2r : (245 * (200000 + 9 * ((cHiList.getD (k - 25) 0 : ℤ) : ℝ)) -
              (2452 + (k : ℝ)) * (((rowLo 50).getD k 0 : ℕ) : ℝ)) ≤ 3283000 := by
            exact_mod_cast hall.2
          rw [abs_le]
          constructor <;> linarith
        · simp only [h1, h2, h3, ↓reduceIte] at hall
          have hr : 50 - k ≤ 12 := by omega
          have hcb := cos_table_bounds hr
          have hcos : Real.cos (2 * Real.pi * (k : ℝ) / 50) =
              Real.cos (2 * Real.pi * ((50 - k : ℕ) : ℝ) / 50) := by
            rw [Nat.cast_sub (by omega : k ≤ 50), Nat.cast_ofNat]
            have harg : 2 * Real.pi * (50 - (k : ℝ)) / 50 =
                2 * Real.pi - 2 * Real.pi * (k : ℝ) / 50 := by ring
            rw [harg, Real.cos_two_pi_sub]
          rw [hcos]
          have h1r : ((2452 + (k : ℝ)) * (((rowHi 50).getD k 0 : ℕ) : ℝ) -
              245 * (200000 - 9 * ((cHiList.getD (50 - k) 0 : ℤ) : ℝ))) ≤ 3283000 := by
            exact_mod_cast hall.1
          have h2r : (245 * (200000 - 9 * ((cLoList.getD (50 - k) 0 : ℤ) : ℝ)) -
              (2452 + (k : ℝ)) * (((rowLo 50).getD k 0 : ℕ) : ℝ)) ≤ 3283000 := by
            exact_mod_cast hall.2
          rw [abs_le]
          constructor <;> linarith
  have htri :
      |vSeq 50 k - gWave 50 k| ≤
        |vSeq 50 k - (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50))| +
          |gWave 50 k - (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50))| := by
    have : vSeq 50 k - gWave 50 k =
        (vSeq 50 k - (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50))) -
          (gWave 50 k - (1 - (9 / 20 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / 50))) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

lemma uniform_error_all_n :
    ∀ n : ℕ, 50 ≤ n → ∀ k : ℕ, k < n →
      |vSeq n k - gWave n k| ≤ 7 / 100 + 13 * (1 / 50 - 1 / (n : ℝ)) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = 50 + d := ⟨n - 50, by omega⟩
  clear hn
  induction d with
  | zero =>
    intro k hk
    simpa using base50_error hk
  | succ d ih =>
    intro k hk
    set m := 50 + (d + 1)
    have hm50 : 50 ≤ m := by omega
    have hm_sub : m - 1 = 50 + d := by omega
    have hE_nn : 0 ≤ 7 / 100 + 13 * (1 / 50 - 1 / ((50 + d : ℕ) : ℝ)) := by
      have : (50 : ℝ) ≤ ((50 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 50 ≤ 50 + d)
      have : 1 / ((50 + d : ℕ) : ℝ) ≤ 1 / 50 :=
        one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hstep := vSeq_step (by omega : 4 ≤ m) hk
    have hcontr := stepV_contraction (by omega : 40 ≤ m) hE_nn (by rw [hm_sub]; exact ih) k hk
    have hres := residual_bound hm50 hk
    have htele :
        1 / ((50 + d : ℕ) : ℝ) - 1 / ((m : ℕ) : ℝ) =
          1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hm_eq : ((50 + d : ℕ) : ℝ) = (m : ℝ) - 1 := by
        dsimp [m]; push_cast; ring
      rw [hm_eq]
      have hne0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne1 : (m : ℝ) - 1 ≠ 0 := by
        have : (50 : ℝ) ≤ m := by exact_mod_cast hm50
        linarith
      field_simp [hne0, hne1]
      ring
    rw [hstep]
    calc
      |stepV m (vSeq (m - 1)) k - gWave m k|
          = |(stepV m (vSeq (m - 1)) k - stepV m (gWave (m - 1)) k) +
              (stepV m (gWave (m - 1)) k - gWave m k)| := by ring_nf
      _ ≤ |stepV m (vSeq (m - 1)) k - stepV m (gWave (m - 1)) k| +
            |stepV m (gWave (m - 1)) k - gWave m k| := abs_add_le _ _
      _ ≤ (7 / 100 + 13 * (1 / 50 - 1 / ((50 + d : ℕ) : ℝ))) +
            13 / ((m : ℝ) * ((m : ℝ) - 1)) := add_le_add hcontr hres
      _ = 7 / 100 + 13 * (1 / 50 - 1 / ((m : ℕ) : ℝ)) := by
            have : 13 / ((m : ℝ) * ((m : ℝ) - 1)) =
                13 * (1 / ((50 + d : ℕ) : ℝ) - 1 / ((m : ℕ) : ℝ)) := by
              rw [htele]; ring
            linarith

lemma uniform_error_33 {n k : ℕ} (hn : 50 ≤ n) (hk : k < n) :
    |vSeq n k - gWave n k| ≤ 33 / 100 := by
  have h := uniform_error_all_n n hn k hk
  have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

end BaseCase50

section Contradiction

open OMA.S_mo_363032

lemma exists_best_fn : ∃ B : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → IsBest 1 n (B n) := by
  have hstep : ∀ n : ℕ, 1 ≤ n → ∃ b : ℕ, IsBest 1 n b := by
    intro n hn
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
    obtain ⟨b, hb, hmax⟩ := (Finset.Icc 1 n).exists_max_image (s 1 n) hne
    rw [Finset.mem_Icc] at hb
    exact ⟨b, hb.1, hb.2, fun k hk1 hkn ↦ hmax k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)⟩
  refine ⟨fun n ↦ if h : 1 ≤ n then Classical.choose (hstep n h) else 0, ?_⟩
  intro n hn
  simp only [hn, ↓reduceDIte]
  exact Classical.choose_spec (hstep n hn)

lemma exists_trough_index (L : ℝ) (N₁ : ℕ) (hN₁ : 100 ≤ N₁) :
    ∃ n : ℕ, N₁ ≤ n ∧ ∃ m : ℤ,
      0 ≤ harm n - (L + (m : ℝ) + 1 / 2) ∧ harm n - (L + (m : ℝ) + 1 / 2) ≤ 1 / (n : ℝ) := by
  obtain ⟨m : ℤ, hm⟩ : ∃ m : ℤ, harm N₁ < L + (m : ℝ) + 1 / 2 := by
    obtain ⟨k, hk⟩ := exists_int_gt (harm N₁ - L - 1 / 2)
    exact ⟨k, by linarith⟩
  have hdiv : Tendsto harm atTop atTop := by
    unfold harm
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hex : ∃ n : ℕ, L + (m : ℝ) + 1 / 2 ≤ harm n := by
    have hEv := hdiv.eventually (Filter.eventually_ge_atTop (L + (m : ℝ) + 1 / 2))
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨M, hM⟩ := hEv
    exact ⟨M, hM M (le_refl M)⟩
  let n := Nat.find hex
  have hn_ge : L + (m : ℝ) + 1 / 2 ≤ harm n := Nat.find_spec hex
  have hn_gt_N₁ : N₁ < n := by
    by_contra hle
    have hle' : n ≤ N₁ := Nat.le_of_not_lt hle
    have hmono : harm n ≤ harm N₁ := by
      unfold harm
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle')
        fun i _ _ ↦ by positivity
    linarith
  have hprev : harm (n - 1) < L + (m : ℝ) + 1 / 2 := by
    have hlt : n - 1 < n := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  have hstep : harm n - harm (n - 1) = 1 / (n : ℝ) := harm_sub_pred (by omega)
  refine ⟨n, by omega, m, by linarith, by linarith⟩

theorem refute_main : ¬ (type_of% @OMA.S_mo_363032.main) := by
  intro hmain
  obtain ⟨B, hB⟩ := exists_best_fn
  obtain ⟨L, hL⟩ := hmain.1 1 (by norm_num) (by norm_num) B hB
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N0, hN0⟩ := hL (1 / 20) (by norm_num)
  set N₁ := max N0 100
  obtain ⟨n, hnN₁, m, hm_lo, hm_hi⟩ := exists_trough_index L N₁ (le_max_right N0 100)
  have hn100 : 100 ≤ n := le_trans (le_max_right N0 100) hnN₁
  have hnN0 : N0 ≤ n := le_trans (le_max_left N0 100) hnN₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hBL : |(B n : ℝ) / (n : ℝ) - L| < 1 / 20 := by
    simpa [Real.dist_eq] using hN0 n hnN0
  have hBn_best := hB n (by omega)
  have hBn1 : 1 ≤ B n := hBn_best.1
  have hBnn : B n ≤ n := hBn_best.2.1
  set kb : ℕ := B n - 1
  have hkb_lt : kb < n := by omega
  have hkb_cast : (kb : ℝ) = (B n : ℝ) - 1 := by
    dsimp [kb]; rw [Nat.cast_sub hBn1]; norm_num
  have hcos_kb : Real.cos (2 * Real.pi * ((kb : ℝ) / (n : ℝ) - harm n)) ≤ -(4 / 5 : ℝ) := by
    set δ : ℝ := ((kb : ℝ) / (n : ℝ) - L) - (harm n - (L + (m : ℝ) + 1 / 2))
    have hδ_abs : |δ| ≤ 7 / 100 := by
      have h1 : |(kb : ℝ) / (n : ℝ) - L| ≤ 6 / 100 := by
        have hdiff : (kb : ℝ) / (n : ℝ) - L = ((B n : ℝ) / (n : ℝ) - L) - 1 / (n : ℝ) := by
          rw [hkb_cast]; ring
        rw [hdiff]
        have h1n : |1 / (n : ℝ)| ≤ 1 / 100 := by
          rw [abs_of_pos (by positivity)]
          have : (100 : ℝ) ≤ n := by exact_mod_cast hn100
          exact one_div_le_one_div_of_le (by norm_num) this
        calc
          |((B n : ℝ) / (n : ℝ) - L) - 1 / (n : ℝ)|
              ≤ |(B n : ℝ) / (n : ℝ) - L| + |1 / (n : ℝ)| := abs_sub _ _
          _ ≤ 1 / 20 + 1 / 100 := add_le_add hBL.le h1n
          _ = 6 / 100 := by norm_num
      have h2 : |harm n - (L + (m : ℝ) + 1 / 2)| ≤ 1 / 100 := by
        rw [abs_of_nonneg hm_lo]
        have : (100 : ℝ) ≤ n := by exact_mod_cast hn100
        exact hm_hi.trans (one_div_le_one_div_of_le (by norm_num) this)
      calc
        |δ| ≤ |(kb : ℝ) / (n : ℝ) - L| + |harm n - (L + (m : ℝ) + 1 / 2)| := abs_sub _ _
        _ ≤ 6 / 100 + 1 / 100 := add_le_add h1 h2
        _ = 7 / 100 := by norm_num
    have harg :
        2 * Real.pi * ((kb : ℝ) / (n : ℝ) - harm n) =
          (2 * Real.pi * δ - Real.pi) + (-m : ℤ) * (2 * Real.pi) := by
      dsimp [δ]
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi]
    have hcos_ge : 4 / 5 ≤ Real.cos (2 * Real.pi * δ) := by
      have h1 : 1 - (2 * Real.pi * |δ|) ^ 2 / 2 ≤ Real.cos (2 * Real.pi * |δ|) :=
        one_sub_sq_div_two_le_cos (by positivity)
      have heq : Real.cos (2 * Real.pi * |δ|) = Real.cos (2 * Real.pi * δ) := by
        rcases le_or_gt 0 δ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, Real.cos_neg]
      rw [heq] at h1
      have hpi := Real.pi_lt_d2
      have hprod : 2 * Real.pi * |δ| ≤ 45 / 100 := by
        calc
          2 * Real.pi * |δ| ≤ (2 * 3.15) * (7 / 100) :=
            mul_le_mul (by linarith) hδ_abs (abs_nonneg _) (by norm_num)
          _ ≤ 45 / 100 := by norm_num
      have hsq : (2 * Real.pi * |δ|) ^ 2 ≤ (45 / 100) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod 2
      linarith [show (45 / 100 : ℝ) ^ 2 / 2 ≤ 1 / 5 by norm_num]
    linarith
  set fr : ℝ := Int.fract (harm n)
  have hfr_nn : 0 ≤ fr := Int.fract_nonneg (harm n)
  have hfr_lt : fr < 1 := Int.fract_lt_one (harm n)
  set kstar : ℕ := Int.toNat ⌊(n : ℝ) * fr⌋
  have hkstar_lt : kstar < n := by
    have hfl_lt : ⌊(n : ℝ) * fr⌋ < (n : ℤ) := by
      rw [Int.floor_lt]
      have : (n : ℝ) * fr < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hfr_lt hn_pos
      simpa using this
    have hfl_nn : 0 ≤ ⌊(n : ℝ) * fr⌋ := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le hfr_nn)
    have hcast : (kstar : ℤ) = ⌊(n : ℝ) * fr⌋ := Int.toNat_of_nonneg hfl_nn
    omega
  have hkstar_cast : (kstar : ℝ) = (⌊(n : ℝ) * fr⌋ : ℝ) := by
    have hfl_nn : 0 ≤ ⌊(n : ℝ) * fr⌋ := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le hfr_nn)
    have hcast : (kstar : ℤ) = ⌊(n : ℝ) * fr⌋ := Int.toNat_of_nonneg hfl_nn
    exact_mod_cast hcast
  have hcos_kstar : (9 / 10 : ℝ) ≤ Real.cos (2 * Real.pi * ((kstar : ℝ) / (n : ℝ) - harm n)) := by
    set eps : ℝ := (kstar : ℝ) / (n : ℝ) - fr
    have heps_abs : |eps| ≤ 1 / 100 := by
      have hfl1 : (⌊(n : ℝ) * fr⌋ : ℝ) ≤ (n : ℝ) * fr := Int.floor_le _
      have hfl2 : (n : ℝ) * fr - 1 < (⌊(n : ℝ) * fr⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((n : ℝ) * fr)]
      have h1 : -(1 / (n : ℝ)) ≤ eps := by
        dsimp [eps]
        rw [hkstar_cast]
        have : -1 ≤ (⌊(n : ℝ) * fr⌋ : ℝ) - (n : ℝ) * fr := by linarith
        calc
          -(1 / (n : ℝ)) = (-1) / (n : ℝ) := by ring
          _ ≤ ((⌊(n : ℝ) * fr⌋ : ℝ) - (n : ℝ) * fr) / (n : ℝ) :=
                div_le_div_of_nonneg_right this hn_pos.le
          _ = (⌊(n : ℝ) * fr⌋ : ℝ) / (n : ℝ) - fr := by
                field_simp [ne_of_gt hn_pos]
      have h2 : eps ≤ 0 := by
        dsimp [eps]
        rw [hkstar_cast]
        have : (⌊(n : ℝ) * fr⌋ : ℝ) / (n : ℝ) ≤ fr := by
          rw [div_le_iff₀ hn_pos]; linarith
        linarith
      have h100 : 1 / (n : ℝ) ≤ 1 / 100 := by
        have : (100 : ℝ) ≤ n := by exact_mod_cast hn100
        exact one_div_le_one_div_of_le (by norm_num) this
      rw [abs_le]
      constructor <;> linarith
    have harg :
        2 * Real.pi * ((kstar : ℝ) / (n : ℝ) - harm n) =
          2 * Real.pi * eps + (-⌊harm n⌋ : ℤ) * (2 * Real.pi) := by
      dsimp [eps, fr]
      rw [Int.fract]
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
    have h1 : 1 - (2 * Real.pi * |eps|) ^ 2 / 2 ≤ Real.cos (2 * Real.pi * |eps|) :=
      one_sub_sq_div_two_le_cos (by positivity)
    have heq : Real.cos (2 * Real.pi * |eps|) = Real.cos (2 * Real.pi * eps) := by
      rcases le_or_gt 0 eps with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [heq] at h1
    have hpi := Real.pi_lt_d2
    have hprod : 2 * Real.pi * |eps| ≤ 1 / 10 := by
      calc
        2 * Real.pi * |eps| ≤ (2 * 3.15) * (1 / 100) :=
          mul_le_mul (by linarith) heps_abs (abs_nonneg _) (by norm_num)
        _ ≤ 1 / 10 := by norm_num
    have hsq : (2 * Real.pi * |eps|) ^ 2 ≤ (1 / 10) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    linarith [show (1 / 10 : ℝ) ^ 2 / 2 ≤ 1 / 10 by norm_num]
  have herr_kb := uniform_error_33 (by omega : 50 ≤ n) hkb_lt
  have herr_ks := uniform_error_33 (by omega : 50 ≤ n) hkstar_lt
  rw [abs_le] at herr_kb herr_ks
  have hv_kb : vSeq n kb ≤ 97 / 100 := by
    unfold gWave at herr_kb
    linarith
  have hv_ks : 107 / 100 ≤ vSeq n kstar := by
    unfold gWave at herr_ks
    linarith
  have hgam_kb : (n : ℝ) ≤ gam n kb := gam_ge_n (by omega) kb
  have hgam_ks : gam n kstar ≤ (102 / 100 : ℝ) * (n : ℝ) := by
    have hle := gam_le_n_add_two (by omega : 4 ≤ n) hkstar_lt
    have hn100' : (100 : ℝ) ≤ n := by exact_mod_cast hn100
    linarith
  have hw_kb : (n : ℝ) * w n kb ≤ 97 / 100 := by
    have h1 : (n : ℝ) * w n kb ≤ gam n kb * w n kb :=
      mul_le_mul_of_nonneg_right hgam_kb (w_nonneg n kb)
    unfold vSeq at hv_kb
    linarith
  have hw_ks : 107 / 102 ≤ (n : ℝ) * w n kstar := by
    have h1 : gam n kstar * w n kstar ≤ (102 / 100 : ℝ) * (n : ℝ) * w n kstar :=
      mul_le_mul_of_nonneg_right hgam_ks (w_nonneg n kstar)
    unfold vSeq at hv_ks
    linarith
  have hstrict : w n kb < w n kstar := by
    nlinarith
  have hle_best : s 1 n (kstar + 1) ≤ s 1 n (B n) :=
    hBn_best.2.2 (kstar + 1) (by omega) (by omega)
  have hB_eq : B n = kb + 1 := by omega
  rw [s_one_eq_w hkstar_lt, hB_eq, s_one_eq_w hkb_lt] at hle_best
  linarith

end Contradiction

end MO363032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363032.main) :=
  MO363032.refute_main
