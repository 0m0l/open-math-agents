import OMAReductions.R_mo_136061_R1
import Mathlib

/-!
# A sparse two-mode criterion for a reflection axis

Credit: @TheBeems

The existing R1 child separates cutoffs. Here the two questions are
about pairs of active modes of a single extremizer, with no degree split.
H1 asks for one active frequency r that aligns separately with every
other one. The angle need not be the same for different partners.
H2 asks only about partners outside the multiples of such an r.
If all active frequencies are multiples of r, the second test is empty.

We prove that these tests suffice. An aligned multiple of r follows every
choice of the axis for r. For the remaining gluing step, divide the active
indices by their common gcd before taking an integer Bezout combination
of individual phases. This prevents cancellation of torsion modulo pi.
The two extremal tests remain analytic obligations.

Source: https://mathoverflow.net/questions/136061
Related degree-based approach: https://github.com/lefttosolve2/open-math-agents/pull/180459
-/

namespace OMA.R_mo_136061_R1_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    5 ≤ N → 0 < w → ∀ a b, feasible a b →
      (∀ A B, feasible A B → energy A B ≤ energy a b) →
      (∀ u v : ℕ → ℝ, u 0 = 0 → v 0 = 0 →
        feasible (a+u) (b+v) → feasible (a-u) (b-v) →
        ∀ j ∈ Finset.range (N+1), 2 ≤ j → u j = 0 ∧ v j = 0) →
      let s := (Finset.range (N + 1)).filter (fun j => 0 < j ∧ (a j ≠ 0 ∨ b j ≠ 0))
      let aligned := fun (j : ℕ) (t : ℝ) => b j * Real.cos (j * t) = a j * Real.sin (j * t)
      let pair := fun i j => ∃ t : ℝ, aligned i t ∧ aligned j t
      s.Nonempty → ∃ r ∈ s, ∀ j ∈ s, pair r j

def H2 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    5 ≤ N → 0 < w → ∀ a b, feasible a b →
      (∀ A B, feasible A B → energy A B ≤ energy a b) →
      (∀ u v : ℕ → ℝ, u 0 = 0 → v 0 = 0 →
        feasible (a+u) (b+v) → feasible (a-u) (b-v) →
        ∀ j ∈ Finset.range (N+1), 2 ≤ j → u j = 0 ∧ v j = 0) →
      let s := (Finset.range (N + 1)).filter (fun j => 0 < j ∧ (a j ≠ 0 ∨ b j ≠ 0))
      let aligned := fun (j : ℕ) (t : ℝ) => b j * Real.cos (j * t) = a j * Real.sin (j * t)
      let pair := fun i j => ∃ t : ℝ, aligned i t ∧ aligned j t
      ∀ r ∈ s, (∀ j ∈ s, pair r j) →
        ∀ i ∈ s, ∀ j ∈ s, ¬ r ∣ i → ¬ r ∣ j → pair i j

lemma line_test (a b x y : ℝ) (hn : a ≠ 0 ∨ b ≠ 0)
    (hx : b * Real.cos x = a * Real.sin x) :
    b * Real.cos y = a * Real.sin y ↔ ∃ k : ℤ, (k : ℝ) * Real.pi = y - x := by
  rw [← Real.sin_eq_zero_iff, Real.sin_sub]
  constructor
  · intro hy
    rcases hn with ha | hb
    · have hh : a * (Real.sin y * Real.cos x - Real.cos y * Real.sin x) = 0 := by
        linear_combination Real.cos y * hx - Real.cos x * hy
      exact (mul_eq_zero.mp hh).resolve_left ha
    · have hh : b * (Real.sin y * Real.cos x - Real.cos y * Real.sin x) = 0 := by
        linear_combination Real.sin y * hx - Real.sin x * hy
      exact (mul_eq_zero.mp hh).resolve_left hb
  · intro h
    rw [← sub_eq_zero]
    by_cases hc : Real.cos x = 0
    · have hs : Real.sin x ≠ 0 := by
        intro hz
        have q := Real.sin_sq_add_cos_sq x
        simp [hc, hz] at q
      have hh : Real.sin x * (b * Real.cos y - a * Real.sin y) = 0 := by
        linear_combination Real.sin y * hx - b * h
      exact (mul_eq_zero.mp hh).resolve_left hs
    · have hh : Real.cos x * (b * Real.cos y - a * Real.sin y) = 0 := by
        linear_combination Real.cos y * hx - a * h
      exact (mul_eq_zero.mp hh).resolve_left hc

lemma shared_multiple (a b : ℕ → ℝ) (r i : ℕ) (h : r ∣ i)
    (hr : a r ≠ 0 ∨ b r ≠ 0) (hi : a i ≠ 0 ∨ b i ≠ 0)
    (x y : ℝ)
    (hx : b r * Real.cos (r * x) = a r * Real.sin (r * x))
    (hy : b r * Real.cos (r * y) = a r * Real.sin (r * y))
    (hu : b i * Real.cos (i * x) = a i * Real.sin (i * x)) :
    b i * Real.cos (i * y) = a i * Real.sin (i * y) := by
  obtain ⟨k, hk⟩ := (line_test _ _ _ _ hr hx).mp hy
  apply (line_test _ _ _ _ hi hu).mpr
  obtain ⟨u, rfl⟩ := h
  refine ⟨(u : ℤ) * k, ?_⟩
  push_cast
  linear_combination (u : ℝ) * hk

set_option maxHeartbeats 1600000 in
lemma glue_phases (s : Finset ℕ) (a b : ℕ → ℝ)
    (hpos : ∀ j ∈ s, 0 < j) (hn : ∀ j ∈ s, a j ≠ 0 ∨ b j ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∃ t : ℝ,
      b i * Real.cos (i * t) = a i * Real.sin (i * t) ∧
      b j * Real.cos (j * t) = a j * Real.sin (j * t)) :
    ∃ t : ℝ, ∀ j ∈ s, b j * Real.cos (j * t) = a j * Real.sin (j * t) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨r, hr⟩ := hs
    have hex : ∀ j ∈ s, ∃ t : ℝ, b j * Real.cos (j * t) = a j * Real.sin (j * t) := by
      intro j hj
      obtain ⟨t, ht, _⟩ := hp j hj j hj
      exact ⟨t, ht⟩
    choose! u hu using hex
    let β := fun j : ℕ => (j : ℝ) * u j
    let d := s.gcd (fun i : ℕ => (i : ℤ))
    have hd : d ≠ 0 := Finset.gcd_ne_zero_iff.mpr
      ⟨r, hr, by exact_mod_cast (hpos r hr).ne'⟩
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    obtain ⟨w, hw, hw1⟩ := Finset.extract_gcd (s := s) (fun i : ℕ => (i : ℤ)) ⟨r, hr⟩
    have hwR (i : ℕ) (hi : i ∈ s) : (i : ℝ) = (d : ℝ) * (w i : ℝ) := by
      have he : (i : ℤ) = d * w i := hw i hi
      exact_mod_cast he
    obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul s w
    have hc1 : (∑ i ∈ s, (w i : ℝ) * (c i : ℝ)) = 1 := by
      have he : (∑ i ∈ s, w i * c i) = 1 := hc.symm.trans hw1
      exact_mod_cast he
    let θ := ∑ i ∈ s, (c i : ℝ) * β i
    refine ⟨θ / d, ?_⟩
    intro j hj
    apply (line_test _ _ _ _ (hn j hj) (hu j hj)).mpr
    have hz : ∀ i ∈ s, ∃ z : ℤ, (z : ℝ) * Real.pi =
        (w j : ℝ) * β i - (w i : ℝ) * β j := by
      intro i hi
      obtain ⟨t, hti, htj⟩ := hp i hi j hj
      obtain ⟨p, hp'⟩ := (line_test _ _ _ _ (hn i hi) (hu i hi)).mp hti
      obtain ⟨q, hq'⟩ := (line_test _ _ _ _ (hn j hj) (hu j hj)).mp htj
      change (p : ℝ) * Real.pi = (i : ℝ) * t - β i at hp'
      change (q : ℝ) * Real.pi = (j : ℝ) * t - β j at hq'
      rw [hwR i hi] at hp'
      rw [hwR j hj] at hq'
      refine ⟨w i * q - w j * p, ?_⟩
      push_cast
      linear_combination (w i : ℝ) * hq' - (w j : ℝ) * hp'
    choose! z hz' using hz
    refine ⟨∑ i ∈ s, c i * z i, ?_⟩
    change ((∑ i ∈ s, c i * z i : ℤ) : ℝ) * Real.pi = (j : ℝ) * (θ / d) - β j
    calc
      _ = ∑ i ∈ s, (c i : ℝ) * ((w j : ℝ) * β i - (w i : ℝ) * β j) := by
        rw [Int.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Int.cast_mul, mul_assoc, hz' i hi]
      _ = (w j : ℝ) * θ - (∑ i ∈ s, (w i : ℝ) * (c i : ℝ)) * β j := by
        dsimp only [θ]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [hc1, hwR j hj]
        field_simp
        <;> ring
  · exact ⟨0, fun j hj => (hs ⟨j, hj⟩).elim⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_136061_R1.H2 := by
  intro ha hb w N
  dsimp only
  intro hN hw a b hf hm he
  let s := (Finset.range (N + 1)).filter (fun j => 0 < j ∧ (a j ≠ 0 ∨ b j ≠ 0))
  let aligned := fun (j : ℕ) (t : ℝ) => b j * Real.cos (j * t) = a j * Real.sin (j * t)
  let pair := fun i j => ∃ t : ℝ, aligned i t ∧ aligned j t
  have hpos (i : ℕ) (hi : i ∈ s) : 0 < i := (Finset.mem_filter.mp hi).2.1
  have hn (i : ℕ) (hi : i ∈ s) : a i ≠ 0 ∨ b i ≠ 0 := (Finset.mem_filter.mp hi).2.2
  have hp : ∀ i ∈ s, ∀ j ∈ s, pair i j := by
    intro i hi j hj
    obtain ⟨r, hr, star⟩ := ha w N hN hw a b hf hm he ⟨i, hi⟩
    have star' : ∀ k ∈ s, pair r k := star
    obtain ⟨x, hx, hi'⟩ := star' i hi
    obtain ⟨y, hy, hj'⟩ := star' j hj
    by_cases hri : r ∣ i
    · exact ⟨y, shared_multiple a b r i hri (hn r hr) (hn i hi) x y hx hy hi', hj'⟩
    by_cases hrj : r ∣ j
    · exact ⟨x, hi', shared_multiple a b r j hrj (hn r hr) (hn j hj) y x hy hx hj'⟩
    exact hb w N hN hw a b hf hm he r hr star i hi j hj hri hrj
  obtain ⟨t, ht⟩ := glue_phases s a b hpos hn hp
  refine ⟨t, ?_⟩
  intro j hj
  by_cases hzero : j = 0
  · subst j
    simp [hf.2.1]
  by_cases hnz : a j ≠ 0 ∨ b j ≠ 0
  · exact ht j (Finset.mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hzero, hnz⟩)
  push Not at hnz
  simp [hnz.1, hnz.2]

end OMA.R_mo_136061_R1_H2_R2
