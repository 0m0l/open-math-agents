import OMAStatements.S_oeis_a131394

/-!
# Two gap criteria for the reconstructed Rule 2 of A131394

This works with the reconstruction in the pinned statement. The OEIS author
flags the original verbal rule as defective. No uniqueness of reconstruction
is asserted here.

The positions and displacements are injective without any further assumptions.
Counting blocked targets bounds the position by 4*n+1. Both signs have
positive lower density by summing the distinct moves (sign_frequency).

A clear interval to the right of a rising departure certifies a whole
segment of positive displacements. For the other sign, a missing -k would force distinct
drops taking only k-1 possible values after sufficiently large record jumps.

The two hypotheses concern only the positions and remain open. They need not
hold at the same times.
-/

namespace OMA.R_oeis_a131394_R2

open OMA.S_oeis_a131394
open scoped Classical

/-- There are always upward candidates beyond both finite histories. -/
lemma up_exists (s : State) : ∃ h : ℕ, upOK s h := by
  obtain ⟨b, hb⟩ := s.positions.finite_toSet.bddAbove
  obtain ⟨c, hc⟩ := s.deltas.finite_toSet.bddAbove
  refine ⟨b + c.toNat + 1, by omega, ?_, ?_⟩
  · intro h
    have := hc h
    omega
  · intro h
    have := hb h
    omega

/-- Either choice of direction supplies a new position and a new displacement. -/
lemma fresh (s : State) : 0 < target s ∧ target s ∉ s.positions ∧
    (target s : ℤ) - s.current ∉ s.deltas := by
  unfold target
  split
  next h =>
    have hm := Finset.mem_filter.mp ((down s).max'_mem h)
    exact ⟨lt_trans Nat.zero_lt_one hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  next h =>
    obtain ⟨hpos, hd, hy⟩ := (show upOK s (sInf {r | upOK s r}) from
      Nat.sInf_mem (show {r | upOK s r}.Nonempty from up_exists s))
    refine ⟨?_, hy, ?_⟩
    · omega
    · simpa using hd

lemma positions (n : ℕ) : (trajectory n).positions = (Finset.range (n+1)).image a := by
  induction n with
  | zero => simp [a, trajectory]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    rfl

lemma deltas (n : ℕ) : (trajectory n).deltas = (Finset.range (n+1)).image d := by
  induction n with
  | zero => simp [d, trajectory]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    rfl

lemma mem_positions {x n : ℕ} :
    x ∈ (trajectory n).positions ↔ ∃ i ≤ n, a i = x := by
  simp [positions]

lemma mem_deltas {h : ℤ} {n : ℕ} :
    h ∈ (trajectory n).deltas ↔ ∃ i ≤ n, d i = h := by
  simp [deltas]

lemma displacement (n : ℕ) : d (n+1) = (a (n+1) : ℤ) - a n := rfl

lemma d_injective : Function.Injective d := by
  suffices h : ∀ i j : ℕ, i < j → d i ≠ d j by
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (h i j hlt hij)
    · exact he
    · exact False.elim (h j i hgt hij.symm)
  rintro i (_ | j) hij he
  · omega
  exact (fresh (trajectory j)).2.2 (mem_deltas.mpr ⟨i, by omega, he⟩)

lemma a_injective : Function.Injective a := by
  suffices h : ∀ i j : ℕ, i < j → a i ≠ a j by
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (h i j hlt hij)
    · exact he
    · exact False.elim (h j i hgt hij.symm)
  rintro i (_ | j) hij he
  · omega
  exact (fresh (trajectory j)).2.1 (mem_positions.mpr ⟨i, by omega, he⟩)

/-- At a rise, every smaller positive target is blocked by the position
history, the shifted displacement history, or the extra Rule 2 restriction
on consecutive drops. The first two sets both contain the current position. -/
lemma rise_bound (n : ℕ) (hr : a n < a (n+1)) :
    a (n+1) ≤ 2*n + 2 + (a n - (a n - (-d n).toNat)) := by
  let s := trajectory n
  let x := s.current
  let y := target s
  let B := (-s.delta).toNat
  let U := s.positions
  let V := s.deltas.image (fun b => ((x : ℤ) + b).toNat)
  have hxy : x < y := hr
  have hnone : ¬(down s).Nonempty := by
    intro hd
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ((down s).max'_mem hd)).1
    exact hxy.not_ge (by simpa [y, target, hd, x] using hlt.le)
  have cover : Finset.Ico 1 y ⊆ (U ∪ V) ∪ Finset.Ico (x-B) x := by
    intro u hu
    obtain ⟨hu1, huy⟩ := Finset.mem_Ico.mp hu
    by_contra hn
    simp only [Finset.mem_union, Finset.mem_Ico, not_or] at hn
    have hpos : u ∉ s.positions := hn.1.1
    have hdiff : (u : ℤ) - x ∉ s.deltas := by
      intro hd
      apply hn.1.2
      exact Finset.mem_image.mpr ⟨_, hd, by omega⟩
    have hx : x ∈ U := mem_positions.mpr ⟨n, le_rfl, rfl⟩
    have hone : 1 ∈ U := mem_positions.mpr ⟨0, Nat.zero_le _, rfl⟩
    have hu2 : 1 < u := lt_of_le_of_ne hu1 (by rintro rfl; exact hpos hone)
    rcases lt_trichotomy u x with hlt | he | hgt
    · apply hnone
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hu2, hpos, hdiff, ?_⟩⟩
      have := hn.2
      unfold B at this
      omega
    · exact hpos (he.symm ▸ hx)
    · have hOK : upOK s (u-x) := by
        refine ⟨by omega, ?_, ?_⟩
        · rwa [Nat.cast_sub hgt.le]
        · change x + (u-x) ∉ U
          rwa [Nat.add_sub_of_le hgt.le]
      have hle := Nat.sInf_le (show u-x ∈ {t | upOK s t} from hOK)
      have hye : y = x + sInf {t | upOK s t} := by simp [y, target, hnone, x]
      omega
  have hu : U.card ≤ n+1 := by
    unfold U s
    rw [positions]
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have hv : V.card ≤ n+1 := by
    apply Finset.card_image_le.trans
    unfold s
    rw [deltas]
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have hc : 0 < (U ∩ V).card := by
    apply Finset.card_pos.mpr
    refine ⟨x, Finset.mem_inter.mpr ⟨mem_positions.mpr ⟨n, le_rfl, rfl⟩, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨0, mem_deltas.mpr ⟨0, Nat.zero_le _, rfl⟩, by simp⟩
  have hsum := Finset.card_union_add_card_inter U V
  have hbound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico, Nat.card_Ico] at hbound
  change y ≤ 2*n + 2 + (x - (x - B))
  omega

/-- The position, including the entire last drop if there was one, is
linearly bounded. The penalty in the rise bound uses at most the smaller
of the current position and the last drop. -/
lemma linear_pair (n : ℕ) : a n + (-d n).toNat ≤ 4*n + 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [displacement]
    by_cases h : a n < a (n+1)
    · have := rise_bound n h
      omega
    · omega

lemma linear_bound (n : ℕ) : a n ≤ 4*n + 1 :=
  (Nat.le_add_right _ _).trans (linear_pair n)

open Finset

/-- A set of t distinct positive integers has sum at least t²/2. -/
lemma square_sum (S : Finset ℤ) (h : ∀ z ∈ S, 0 < z) :
    (S.card : ℤ)^2 ≤ 2 * ∑ z ∈ S, z := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert z S hlt ih =>
    have hz := h z (mem_insert_self _ _)
    have hs (i) (hi : i ∈ S) := h i (mem_insert_of_mem hi)
    have hsub : S ⊆ Ioo 0 z := fun i hi => mem_Ioo.mpr ⟨hs i hi, hlt i hi⟩
    have hh := card_le_card hsub
    rw [Int.card_Ioo] at hh
    have hh' : (S.card : ℤ) + 1 ≤ z := by omega
    have hz' : z ∉ S := fun hmem => (hlt z hmem).false
    rw [card_insert_of_notMem hz', sum_insert hz', Nat.cast_add, Nat.cast_one]
    nlinarith only [ih hs, hh']

lemma distinct_sum (S : Finset ℕ) (f : ℕ → ℤ) (hf : Function.Injective f)
    (h : ∀ i ∈ S, 0 < f i) : (S.card : ℤ)^2 ≤ 2 * ∑ i ∈ S, f i := by
  have hpos : ∀ z ∈ S.image f, 0 < z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact h i hi
  have hbound := square_sum (S.image f) hpos
  rwa [card_image_of_injective _ hf, sum_image hf.injOn] at hbound

lemma sign_count_algebra (n p m u v : ℤ) (hn : 0 < n) (hc : p+m=n)
    (hp : p^2 ≤ 2*u) (hm : m^2 ≤ -2*v) (hu : u ≤ p * (2*n)) (hv : -v ≤ m * (4*n))
    (hl : 0 ≤ u+v) (hh : u+v ≤ 4*n) : n ≤ 6*p ∧ n ≤ 10*m+8 := by
  have eq : n^2 = 2*n*p - p^2 + m^2 := by rw [← hc]; ring
  have eq' : n^2 = 2*n*m - m^2 + p^2 := by rw [← hc]; ring
  constructor
  · apply le_of_mul_le_mul_left _ hn
    nlinarith only [eq, sq_nonneg p, hm, hu, hl]
  · apply le_of_mul_le_mul_left _ hn
    nlinarith only [eq', sq_nonneg m, hp, hv, hh]

/-- Both signs have positive lower density among the displacements.
No hypotheses about the gaps in the trajectory are needed. -/
theorem sign_frequency (N : ℕ) :
    N ≤ 6 * ((range N).filter (fun i => 0 < d (i+1))).card ∧
    N ≤ 10 * ((range N).filter (fun i => d (i+1) < 0)).card + 8 := by
  by_cases hn : N = 0
  · simp [hn]
  let f := fun i => d (i+1)
  let P := (range N).filter (fun i => 0 < f i)
  let M := (range N).filter (fun i => f i < 0)
  have hf : Function.Injective f := fun _ _ h => Nat.succ.inj (d_injective h)
  have hg : Function.Injective (fun i => -f i) := fun _ _ h => hf (neg_injective h)
  have hm : (range N).filter (fun i => ¬0 < f i) = M := by
    ext i
    have h0 : f i ≠ 0 := fun h => Nat.succ_ne_zero i (d_injective (show d (i+1) = d 0 from h))
    simp only [M, mem_filter, not_lt, le_iff_lt_or_eq, h0, or_false]
  have hc : (P.card : ℤ) + M.card = N := by
    have ht := Finset.card_filter_add_card_filter_not (s := range N) (fun i => 0 < f i)
    rw [hm, card_range] at ht
    exact_mod_cast ht
  have hp := distinct_sum P f hf (fun _ hi => (mem_filter.mp hi).2)
  have hneg := distinct_sum M (fun i => -f i) hg (fun _ hi => neg_pos.mpr (mem_filter.mp hi).2)
  rw [sum_neg_distrib, mul_neg, ← neg_mul] at hneg
  have hu : ∑ i ∈ P, f i ≤ (P.card : ℤ) * (2*N) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi
    change 0 < d (i+1) at h
    change d (i+1) ≤ _
    rw [displacement] at h ⊢
    have := rise_bound i (by omega)
    omega
  have hv : -(∑ i ∈ M, f i) ≤ (M.card : ℤ) * (4*N) := by
    rw [← nsmul_eq_mul, ← sum_neg_distrib]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    have hlt := mem_range.mp (mem_filter.mp hi).1
    change -d (i+1) ≤ _
    rw [displacement]
    have := linear_bound i
    omega
  have ht : ∑ i ∈ P, f i + ∑ i ∈ M, f i = (a N : ℤ) - 1 := by
    have hs := sum_filter_add_sum_filter_not (range N) (fun i => 0 < f i) f
    rw [hm] at hs
    exact hs.trans (sum_range_sub (fun i => (a i : ℤ)) N)
  have ha : 1 ≤ a N := by
    cases N with
    | zero => exact le_rfl
    | succ i => exact (fresh (trajectory i)).1
  have := linear_bound N
  have bounds := sign_count_algebra N P.card M.card _ _ (by omega) hc hp hneg hu hv
    (by omega) (by omega)
  change N ≤ 6*P.card ∧ N ≤ 10*M.card + 8
  exact_mod_cast bounds

/-- A rise longer than k certifies that +k was used, unless the position
at that offset was already occupied. -/
lemma positive_or_blocked {k n : ℕ} (hk : 0 < k) (hr : a n + k < a (n+1)) :
    (∃ i ≤ n, d i = k) ∨ ∃ j ≤ n, a j = a n + k := by
  by_contra! h
  let s := trajectory n
  have hOK : upOK s k := by
    refine ⟨hk, ?_, ?_⟩
    · rw [mem_deltas]
      exact fun ⟨i, hi, he⟩ => h.1 i hi he
    · rw [mem_positions]
      exact fun ⟨i, hi, he⟩ => h.2 i hi he
  change s.current + k < target s at hr
  unfold target at hr
  split at hr
  next hd =>
    have := Finset.mem_range.mp (Finset.mem_filter.mp ((down s).max'_mem hd)).1
    omega
  next =>
    have := Nat.sInf_le (show k ∈ {t | upOK s t} from hOK)
    omega

/-- An unused negative displacement is eligible after a rise if its target
is fresh and above 1. The rule then takes a drop at least as close to zero. -/
lemma drop_after_rise {k n : ℕ} (hk : 0 < k) (hr : a n < a (n+1))
    (hhigh : 1 + k < a (n+1)) (hfree : ∀ i ≤ n, a i + k ≠ a (n+1))
    (hmiss : ¬∃ i ≤ n+1, d i = -(k : ℤ)) :
    -(k : ℤ) ≤ d (n+2) ∧ d (n+2) < 0 := by
  let s := trajectory (n+1)
  let y := a (n+1) - k
  have he : (y : ℤ) - s.current = -(k : ℤ) := by
    change ((a (n+1) - k : ℕ) : ℤ) - a (n+1) = _
    omega
  have hy : y ∈ down s := by
    have hpos : 0 < s.delta := by
      change 0 < d (n+1)
      rw [displacement]
      omega
    have hylt : y < s.current := by
      change a (n+1) - k < a (n+1)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, by unfold y; omega, ?_, ?_,
      fun h => False.elim (hpos.not_ge h.le)⟩
    · rw [mem_positions]
      rintro ⟨i, hi, hi'⟩
      by_cases hin : i = n+1
      · subst i
        unfold y at hi'
        omega
      · have := hfree i (by omega)
        unfold y at hi'
        omega
    · rw [he, mem_deltas]
      exact hmiss
  have hn : (down s).Nonempty := ⟨y, hy⟩
  have hle := Finset.le_max' (down s) y hy
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ((down s).max'_mem hn)).1
  change -(k : ℤ) ≤ (target s : ℤ) - s.current ∧ (target s : ℤ) - s.current < 0
  rw [target, dif_pos hn]
  omega

/-- Finite certificate for -k. The old positions need only miss the single
point at offset k below each arrival. If -k is still absent at time N, the
forced drops inject the chosen rises into the k-1 integers strictly between
-k and zero. -/
lemma negative_by {k N : ℕ} (hk : 0 < k) (T : Finset ℕ) (ht : k ≤ T.card)
    (h : ∀ n ∈ T, n + 2 ≤ N ∧ a n < a (n+1) ∧ 1 + k < a (n+1) ∧
      ∀ i ≤ n, a i + k ≠ a (n+1)) :
    ∃ i ≤ N, d i = -(k : ℤ) := by
  by_contra! hmiss
  let f := fun n => d (n+2)
  have hsub : T.image f ⊆ Finset.Ioo (-(k : ℤ)) 0 := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hnN, hr, hy, hfree⟩ := h n hn
    have hnot : ¬∃ i ≤ n+1, d i = -(k : ℤ) := by
      rintro ⟨i, hi, hi'⟩
      exact hmiss i (by omega) hi'
    obtain ⟨hle, hlt⟩ := drop_after_rise hk hr hy hfree hnot
    exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne hle (hmiss (n+2) hnN).symm, hlt⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.add_right_cancel (d_injective hij)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Int.card_Ioo] at hc
  omega

/-- Every width is cleared to the right of some departure on a rise. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n : ℕ, a n + k < a (n+1) ∧
    ∀ i ≤ n, a i ≤ a n ∨ a n + k < a i

/-- The increments of the running maximum are unbounded. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ i ≤ n, a i + k < a (n+1)

/-- A single clear departure certifies a whole positive initial segment. -/
lemma positive_by {k n : ℕ} (hr : a n + k < a (n+1))
    (hfree : ∀ i ≤ n, a i ≤ a n ∨ a n + k < a i) :
    ∀ m : ℕ, 0 < m → m ≤ k → ∃ i ≤ n, d i = m := by
  intro m hm hmk
  rcases positive_or_blocked hm (n := n) (by omega) with h | ⟨j, hj, he⟩
  · exact h
  · have := hfree j hj
    omega

lemma many_records (h : H2) (k m : ℕ) :
    ∃ T : Finset ℕ, T.card = m ∧ ∀ n ∈ T, ∀ i ≤ n, a i + k < a (n+1) := by
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨T, ht, hr⟩ := ih
    obtain ⟨n, hn⟩ := h (k + 4 * T.sup id + 5)
    have hf : n ∉ T := by
      intro hnT
      have hle : n ≤ T.sup id := Finset.le_sup (f := id) hnT
      have hhi := linear_bound (n+1)
      have := hn n le_rfl
      omega
    refine ⟨insert n T, by rw [Finset.card_insert_of_notMem hf, ht], ?_⟩
    intro j hj i hi
    rcases Finset.mem_insert.mp hj with rfl | old
    · have := hn i hi
      omega
    · exact hr j old i hi

lemma all_negative (h : H2) (k : ℕ) (hk : 0 < k) : ∃ i, d i = -(k : ℤ) := by
  obtain ⟨T, ht, hr⟩ := many_records h k k
  have ha : a 0 = 1 := rfl
  have hh : ∀ n ∈ T, n + 2 ≤ T.sup (fun j => j+2) ∧ a n < a (n+1) ∧
      1 + k < a (n+1) ∧ ∀ i ≤ n, a i + k ≠ a (n+1) := by
    intro n hn
    refine ⟨Finset.le_sup (f := fun j => j+2) hn, ?_, ?_, fun i hi => (hr n hn i hi).ne⟩
    · have := hr n hn n le_rfl
      omega
    · simpa only [ha] using hr n hn 0 (Nat.zero_le _)
  obtain ⟨i, _, hi⟩ := negative_by hk T ht.ge hh
  exact ⟨i, hi⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131394.main := by
  intro right records
  refine ⟨d_injective, ?_⟩
  intro b
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · obtain ⟨i, hi⟩ := all_negative records (-b).toNat (by omega)
    exact ⟨i, by omega⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨n, hr, hf⟩ := right b.toNat (by omega)
    obtain ⟨i, _, hi⟩ := positive_by hr hf b.toNat (by omega) le_rfl
    exact ⟨i, by omega⟩

end OMA.R_oeis_a131394_R2
