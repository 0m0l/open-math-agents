import OMAReductions.R_Erdos67_erdos_67_R2
import Mathlib

-- Step Erdos67.erdos_67.R2.H1: a sign sequence all of whose homogeneous sums are bounded by C has
-- C at least 2, and has a dilation limit g with g 1 = true, the same bounds, and finite-product
-- recurrence along sequences of arbitrarily divisible scales.

/-!
Part 1 (2 <= C). If C < 2, every homogeneous sum is -1, 0 or 1. A sum of an even number of signs is
even, so every sum of even length is 0. The sums with (d, m) = (1, 2), (2, 2), (1, 4), (3, 2),
(1, 6), (4, 2), (5, 2), (1, 8), (1, 10), (3, 4), (2, 4), (2, 6) then give f 12 = f 1 and
f 12 = - f 1 (the classical fact that no sign sequence of length 12 has discrepancy 1).

Part 2. On the multiplicative semigroup of natural numbers, the ultrafilters that contain every set
of positive multiples of n! form a nonempty closed subsemigroup, so one of them, U, is idempotent
(Ellis). Put g n = lim_U f (n m). Each finite piece of g is a piece of a dilate m -> f (n m), so g
has the bounds of f. Idempotence gives: for every x, g (x m) = g x for U-almost all m. Hence for
all X and D > 0 there is m > 0 with D | m and g (x m) = g x for all x <= X. If g 1 is false, g is
replaced by its negation. Both sequences b are then built by recursion: b j is such an m for
X = (N + j + 1) * (b 0 * ... * b (j - 1)) and D a multiple of (j + 1)! * 2 * b 0 * ... * b (j - 1);
the recurrence along finite products follows by induction on the largest index.
-/

namespace E67R2H1

open Filter

theorem disc12 (c : ℕ → ℤ)
    (h : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.range m, (2 * c ((k + 1) * d) - 1)| ≤ 1) : False := by
  have a1 := abs_le.1 (h 1 2 (by norm_num) (by norm_num))
  have a2 := abs_le.1 (h 2 2 (by norm_num) (by norm_num))
  have a3 := abs_le.1 (h 1 4 (by norm_num) (by norm_num))
  have a4 := abs_le.1 (h 3 2 (by norm_num) (by norm_num))
  have a5 := abs_le.1 (h 1 6 (by norm_num) (by norm_num))
  have a6 := abs_le.1 (h 4 2 (by norm_num) (by norm_num))
  have a7 := abs_le.1 (h 5 2 (by norm_num) (by norm_num))
  have a8 := abs_le.1 (h 1 8 (by norm_num) (by norm_num))
  have a9 := abs_le.1 (h 1 10 (by norm_num) (by norm_num))
  have a10 := abs_le.1 (h 3 4 (by norm_num) (by norm_num))
  have a11 := abs_le.1 (h 2 4 (by norm_num) (by norm_num))
  have a12 := abs_le.1 (h 2 6 (by norm_num) (by norm_num))
  norm_num [Finset.sum_range_succ] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem sum_Icc_one (u : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, u k = ∑ k ∈ Finset.range m, u (k + 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem two_le (f : ℕ → Bool) (C : ℝ)
    (hf : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1)| ≤ C) : 2 ≤ C := by
  by_contra hC
  rw [not_le] at hC
  refine disc12 (fun k => if f k then 1 else 0) fun d m hd hm => ?_
  show |∑ k ∈ Finset.range m, (2 * (if f ((k + 1) * d) then (1 : ℤ) else 0) - 1)| ≤ 1
  have h := lt_of_le_of_lt (hf d m hd hm) hC
  have hc : (∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1))
      = ((∑ k ∈ Finset.range m, (2 * (if f ((k + 1) * d) then (1 : ℤ) else 0) - 1) : ℤ) : ℝ) := by
    rw [← sum_Icc_one (fun k => 2 * (if f (k * d) then (1 : ℤ) else 0) - 1), Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> norm_num
  rw [hc, ← Int.cast_abs] at h
  have h2 : |∑ k ∈ Finset.range m, (2 * (if f ((k + 1) * d) then (1 : ℤ) else 0) - 1)| < 2 := by
    exact_mod_cast h
  omega

theorem idem : ∃ U : Ultrafilter ℕ,
    (∀ D : ℕ, 0 < D → ∀ᶠ m in (U : Filter ℕ), 0 < m ∧ D ∣ m) ∧
    ∀ p : ℕ → Prop, (∀ᶠ m in (U : Filter ℕ), ∀ᶠ m' in (U : Filter ℕ), p (m * m')) ↔
      ∀ᶠ m in (U : Filter ℕ), p m := by
  let _ : Semigroup (Ultrafilter ℕ) := Ultrafilter.semigroup
  let S : Set (Ultrafilter ℕ) :=
    ⋂ n : ℕ, { U | ∀ᶠ m in (U : Filter ℕ), 0 < m ∧ n.factorial ∣ m }
  have h := exists_idempotent_in_compact_subsemigroup (M := Ultrafilter ℕ) ?_ S ?_ ?_ ?_
  · obtain ⟨U, hU, hidem⟩ := h
    refine ⟨U, fun D hD => ?_, fun p => ?_⟩
    · filter_upwards [Set.mem_iInter.1 hU D] with m hm
      exact ⟨hm.1, (Nat.dvd_factorial hD le_rfl).trans hm.2⟩
    · have e : (∀ᶠ m in (U : Filter ℕ), ∀ᶠ m' in (U : Filter ℕ), p (m * m')) ↔
          ∀ᶠ m in ((U * U : Ultrafilter ℕ) : Filter ℕ), p m := Iff.rfl
      rw [e, hidem]
  · exact Ultrafilter.continuous_mul_left
  · apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n U hU
      filter_upwards [hU] with m hm
      exact ⟨hm.1, (Nat.factorial_dvd_factorial (Nat.le_succ n)).trans hm.2⟩
    · intro n
      exact ⟨pure n.factorial, mem_pure.mpr ⟨Nat.factorial_pos n, dvd_rfl⟩⟩
    · exact (ultrafilter_isClosed_basic _).isCompact
    · intro n
      apply ultrafilter_isClosed_basic
  · exact IsClosed.isCompact (isClosed_iInter fun i => ultrafilter_isClosed_basic _)
  · intro U hU V hV
    rw [Set.mem_iInter] at *
    intro n
    show ∀ᶠ m in (U : Filter ℕ), ∀ᶠ m' in (V : Filter ℕ), 0 < m * m' ∧ n.factorial ∣ m * m'
    filter_upwards [hU n] with m hm
    filter_upwards [hV n] with m' hm'
    exact ⟨Nat.mul_pos hm.1 hm'.1, Dvd.dvd.mul_left hm'.2 m⟩

theorem limit (f : ℕ → Bool) : ∃ g : ℕ → Bool,
    (∀ X : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ x ≤ X, f (x * t) = g x) ∧
    (∀ X D : ℕ, 0 < D → ∃ m : ℕ, 0 < m ∧ D ∣ m ∧ ∀ x ≤ X, g (x * m) = g x) := by
  classical
  obtain ⟨U, hdiv, hid⟩ := idem
  let g : ℕ → Bool := fun n => decide (∀ᶠ m in (U : Filter ℕ), f (n * m) = true)
  have h1 : ∀ x, ∀ᶠ m in (U : Filter ℕ), f (x * m) = g x := by
    intro x
    by_cases hx : ∀ᶠ m in (U : Filter ℕ), f (x * m) = true
    · have hg : g x = true := decide_eq_true hx
      filter_upwards [hx] with m hm
      rw [hm, hg]
    · have hg : g x = false := decide_eq_false hx
      filter_upwards [Ultrafilter.eventually_not.2 hx] with m hm
      rw [hg]
      exact Bool.eq_false_iff.2 hm
  have h2 : ∀ x, ∀ᶠ m in (U : Filter ℕ), g (x * m) = g x := by
    intro x
    have a := (hid fun k => f (x * k) = g x).2 (h1 x)
    filter_upwards [a] with m hm
    obtain ⟨m', h3, h4⟩ := (hm.and (h1 (x * m))).exists
    rw [← h4, mul_assoc, h3]
  have hall : ∀ q : ℕ → ℕ → Prop, (∀ x, ∀ᶠ m in (U : Filter ℕ), q x m) →
      ∀ X, ∀ᶠ m in (U : Filter ℕ), ∀ x ≤ X, q x m := by
    intro q hq X
    have h3 := (Filter.eventually_all_finset (Finset.range (X + 1)) (l := (U : Filter ℕ))
      (p := q)).2 fun x _ => hq x
    filter_upwards [h3] with m hm x hx
    exact hm x (Finset.mem_range.2 (by omega))
  refine ⟨g, fun X => ?_, fun X D hD => ?_⟩
  · obtain ⟨t, ht, hx⟩ := ((hdiv 1 one_pos).and (hall (fun x m => f (x * m) = g x) h1 X)).exists
    exact ⟨t, ht.1, hx⟩
  · obtain ⟨m, hm, hx⟩ := ((hdiv D hD).and (hall (fun x m => g (x * m) = g x) h2 X)).exists
    exact ⟨m, hm.1, hm.2, hx⟩

theorem seq (g : ℕ → Bool)
    (hK : ∀ X D : ℕ, 0 < D → ∃ m : ℕ, 0 < m ∧ D ∣ m ∧ ∀ x ≤ X, g (x * m) = g x)
    (D N : ℕ) (hD : 0 < D) :
    ∃ b : ℕ → ℕ,
      (∀ j, 0 < b j ∧ D * (j + 1).factorial * (2 * ∏ i ∈ Finset.range j, b i) ∣ b j) ∧
      ∀ (n : ℕ) (J : Finset ℕ), (∀ j ∈ J, n ≤ N + j + 1) → g (n * ∏ j ∈ J, b j) = g n := by
  have hK' : ∀ X D : ℕ, ∃ m : ℕ, 0 < D → (0 < m ∧ D ∣ m ∧ ∀ x ≤ X, g (x * m) = g x) := by
    intro X D
    by_cases h : 0 < D
    · obtain ⟨m, hm⟩ := hK X D h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose pick hpick using hK'
  let P : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 1
    (fun i p => p * pick ((N + i + 1) * p) (D * (i + 1).factorial * (2 * p))) j
  let b : ℕ → ℕ := fun j => pick ((N + j + 1) * P j) (D * (j + 1).factorial * (2 * P j))
  have hPs : ∀ j, P (j + 1) = P j * b j := fun j => rfl
  have hprod : ∀ j, ∏ i ∈ Finset.range j, b i = P j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Finset.prod_range_succ, ih, hPs]
  have hb : ∀ j, 0 < P j → (0 < b j ∧ D * (j + 1).factorial * (2 * P j) ∣ b j ∧
      ∀ x ≤ (N + j + 1) * P j, g (x * b j) = g x) := fun j hj =>
    hpick _ _ (Nat.mul_pos (Nat.mul_pos hD (Nat.factorial_pos _)) (Nat.mul_pos two_pos hj))
  have hPpos : ∀ j, 0 < P j := by
    intro j
    induction j with
    | zero => exact Nat.one_pos
    | succ j ih =>
      rw [hPs]
      exact Nat.mul_pos ih (hb j ih).1
  refine ⟨b, fun j => ⟨(hb j (hPpos j)).1, by rw [hprod]; exact (hb j (hPpos j)).2.1⟩, ?_⟩
  intro n J
  refine Finset.induction_on_max J ?_ ?_
  · intro _
    simp
  · intro a s hs ih hn
    have ha : a ∉ s := fun h => lt_irrefl a (hs a h)
    have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (hs x hx)
    have hle : ∏ j ∈ s, b j ≤ P a :=
      Nat.le_of_dvd (hPpos a) (by rw [← hprod a]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have e : n * ∏ j ∈ insert a s, b j = (n * ∏ j ∈ s, b j) * b a := by
      rw [Finset.prod_insert ha]
      ring
    rw [e, (hb a (hPpos a)).2.2 _ (Nat.mul_le_mul (hn a (Finset.mem_insert_self a s)) hle)]
    exact ih fun j hj => hn j (Finset.mem_insert_of_mem hj)

end E67R2H1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2.H1 := by
  intro f C hf
  refine ⟨E67R2H1.two_le f C hf, ?_⟩
  obtain ⟨g0, hlim, hK0⟩ := E67R2H1.limit f
  have hb0 : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if g0 (k * d) then (1 : ℝ) else -1)| ≤ C := by
    intro d m hd hm
    obtain ⟨t, ht, hx⟩ := hlim (m * d)
    have e : ∑ k ∈ Finset.Icc 1 m, (if g0 (k * d) then (1 : ℝ) else -1)
        = ∑ k ∈ Finset.Icc 1 m, (if f (k * (d * t)) then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← mul_assoc, hx (k * d) (Nat.mul_le_mul_right d (Finset.mem_Icc.1 hk).2)]
    rw [e]
    exact hf (d * t) m (Nat.mul_pos hd ht) hm
  obtain ⟨g, hg1, hb, hK⟩ : ∃ g : ℕ → Bool, g 1 = true ∧
      (∀ d m : ℕ, 0 < d → 0 < m →
        |∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)| ≤ C) ∧
      (∀ X D : ℕ, 0 < D → ∃ m : ℕ, 0 < m ∧ D ∣ m ∧ ∀ x ≤ X, g (x * m) = g x) := by
    by_cases h1 : g0 1 = true
    · exact ⟨g0, h1, hb0, hK0⟩
    · refine ⟨fun n => !g0 n, by simpa using h1, fun d m hd hm => ?_, fun X D hD => ?_⟩
      · have e : ∑ k ∈ Finset.Icc 1 m, (if (!g0 (k * d)) = true then (1 : ℝ) else -1)
            = -∑ k ∈ Finset.Icc 1 m, (if g0 (k * d) then (1 : ℝ) else -1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          cases g0 (k * d) <;> simp
        show |∑ k ∈ Finset.Icc 1 m, (if (!g0 (k * d)) = true then (1 : ℝ) else -1)| ≤ C
        rw [e, abs_neg]
        exact hb0 d m hd hm
      · obtain ⟨m, hm, hdm, hx⟩ := hK0 X D hD
        exact ⟨m, hm, hdm, fun x hxX => congrArg (fun t => !t) (hx x hxX)⟩
  refine ⟨g, hg1, hb, fun F D hD => ?_, ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := E67R2H1.seq g hK D (F.sup id) hD
    refine ⟨b, fun j => ⟨?_, ?_⟩, fun J _ n hn => hb2 n J fun j _ => ?_⟩
    · exact Nat.le_of_dvd (hb1 j).1
        ((dvd_mul_of_dvd_right (dvd_mul_right 2 _) _).trans (hb1 j).2)
    · exact (dvd_mul_of_dvd_left (dvd_mul_right D _) _).trans (hb1 j).2
    · have h3 : id n ≤ F.sup id := Finset.le_sup hn
      simp only [id] at h3
      omega
  · obtain ⟨b, hb1, hb2⟩ := E67R2H1.seq g hK 1 0 one_pos
    refine ⟨b, fun j => ⟨?_, ?_⟩, fun n J hJ => hb2 n J fun j hj => ?_⟩
    · exact Nat.le_of_dvd (hb1 j).1 ((dvd_mul_left _ _).trans (hb1 j).2)
    · exact (Dvd.dvd.mul_right (dvd_mul_left (j + 1).factorial 1) _).trans (hb1 j).2
    · have h3 := hJ j hj
      omega
