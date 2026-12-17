import OMAStatements.S_arxiv_1809_09461
import Mathlib

/-!
Write x_n for the critical orbit. If b = 2a is even, y_n = x_n + a satisfies y_0 = 0 and
y_(n+1) = y_n^2 + c with c = d + a - a^2; for c >= 1 or c <= -3 the sequence y is eventually
strictly increasing, so the orbit is infinite. If b is odd, x_(n+1) * 2^(2^(n+1)) is an odd
integer, which forces the x_(n+1) to be pairwise distinct. Conversely, for c in {0,-1,-2} the
orbit stays in an explicit finite set.
-/

open OMA.S_arxiv_1809_09461 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461.main := by
  intro b d
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℚ, x = fun n => Nat.iterate (quadratic b d) n (-(b:ℚ)/2) :=
    ⟨_, rfl⟩
  rw [← hx]
  have hx0 : x 0 = -(b:ℚ)/2 := by subst hx; rfl
  have hxs : ∀ n, x (n+1) = x n ^ 2 + b * x n + d := by
    intro n; subst hx; exact Function.iterate_succ_apply' (quadratic b d) n (-(b:ℚ)/2)
  have helper : ∀ (u : ℕ → ℚ) (k : ℚ) (m : ℕ),
      Function.Injective (fun n => u (n + m) + k) → ¬ (Set.range u).Finite := by
    intro u k m hu hfin
    have hinj : Function.Injective (fun n => u (n + m)) :=
      fun i j hij => hu (congrArg (· + k) hij)
    exact Set.infinite_range_of_injective hinj
      (hfin.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + m, rfl⟩))
  constructor
  · intro hfin
    rcases Int.even_or_odd b with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hb : (b:ℚ) = a + a := by exact_mod_cast ha
      obtain ⟨c, hcdef⟩ : ∃ c : ℤ, c = d + a - a^2 := ⟨_, rfl⟩
      have hcq : (c:ℚ) = d + a - a^2 := by exact_mod_cast hcdef
      refine ⟨a, c, ?_, fun y => ?_⟩
      · by_contra hne
        have hc : 1 ≤ c ∨ c ≤ -3 := by omega
        have hys : ∀ n, x (n+1) + a = (x n + a)^2 + c := by
          intro n; rw [hxs]; linear_combination (x n) * hb - hcq
        have hy0 : x 0 + a = 0 := by rw [hx0, hb]; ring
        rcases hc with hc | hc
        · have hc1 : (1:ℚ) ≤ c := by exact_mod_cast hc
          have hlt : ∀ n, x (n+1) + a < x (n+1+1) + a := by
            intro n; rw [hys (n+1)]; nlinarith [sq_nonneg (x (n+1) + a - 1/2)]
          exact helper x a 1 (strictMono_nat_of_lt_succ hlt).injective hfin
        · have hc3 : (c:ℚ) ≤ -3 := by exact_mod_cast hc
          have hbig : ∀ n, -(c:ℚ) ≤ x (n+1+1) + a := by
            intro n
            induction n with
            | zero =>
              rw [hys (0+1), hys 0, hy0]
              nlinarith [mul_nonneg (show (0:ℚ) ≤ -c by linarith) (show (0:ℚ) ≤ -c - 3 by linarith)]
            | succ n ih =>
              rw [hys (n+1+1)]
              nlinarith [mul_nonneg (show (0:ℚ) ≤ x (n+1+1) + a by linarith)
                (show (0:ℚ) ≤ x (n+1+1) + a - 3 by linarith)]
          have hinc : ∀ n, x (n+1+1) + a < x (n+1+1+1) + a := by
            intro n
            have hY := hbig n
            rw [hys (n+1+1)]
            nlinarith [mul_nonneg (show (0:ℚ) ≤ x (n+1+1) + a by linarith)
              (show (0:ℚ) ≤ x (n+1+1) + a - 3 by linarith)]
          exact helper x a 2 (strictMono_nat_of_lt_succ hinc).injective hfin
      · rw [show quadratic b d (y - a) = (y - a)^2 + b * (y - a) + d from rfl]
        linear_combination (y - a) * hb - hcq
    · have hb : (b:ℚ) = 2 * a + 1 := by exact_mod_cast ha
      exfalso
      have claim : ∀ n : ℕ, ∃ m : ℤ, Odd m ∧ x (n+1) * (2:ℚ)^(2^(n+1)) = m := by
        intro n
        induction n with
        | zero =>
          refine ⟨4 * d - b^2, ⟨2*d - 2*a^2 - 2*a - 1, by rw [ha]; ring⟩, ?_⟩
          rw [hxs, hx0, show (2:ℚ)^(2^(0+1)) = 4 by norm_num]
          push_cast
          ring
        | succ n ih =>
          obtain ⟨m, hm, hm'⟩ := ih
          have hP : Even ((2:ℤ)^(2^(n+1))) := Int.even_pow.2 ⟨even_two, by positivity⟩
          refine ⟨m * m + (b * m * (2:ℤ)^(2^(n+1)) + d * (2:ℤ)^(2^(n+1)) * (2:ℤ)^(2^(n+1))),
            (hm.mul hm).add_even ((hP.mul_left (b * m)).add (hP.mul_left (d * (2:ℤ)^(2^(n+1))))),
            ?_⟩
          rw [hxs, show (2:ℚ)^(2^(n+1+1)) = ((2:ℚ)^(2^(n+1)))^2 by
            rw [pow_succ (2:ℕ) (n+1), pow_mul]]
          push_cast
          linear_combination (x (n+1) * (2:ℚ)^(2^(n+1)) + m + b * (2:ℚ)^(2^(n+1))) * hm'
      choose M hMo hMe using claim
      have key : ∀ i j, i < j → x (i+1) ≠ x (j+1) := by
        intro i j hij heq
        obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt
          (pow_lt_pow_right₀ (by norm_num : (1:ℕ) < 2) (by omega : i + 1 < j + 1))
        have hpow : (2:ℚ)^(2^(j+1)) = 2^(2^(i+1)) * 2^(D+1) := by
          rw [hD, add_assoc, pow_add (2:ℚ) (2^(i+1)) (D+1)]
        have e : (M j : ℚ) = (M i : ℚ) * 2^(D+1) := by
          rw [← hMe j, ← hMe i, hpow, ← heq]; ring
        have hz : M j = M i * 2^(D+1) := by exact_mod_cast e
        have hev : Even (M j) := by
          rw [hz]; exact (Int.even_pow.2 ⟨even_two, by omega⟩).mul_left _
        exact (Int.not_even_iff_odd.2 (hMo j)) hev
      have hinj : Function.Injective (fun n => x (n + 1) + (0:ℚ)) := by
        intro i j hij
        simp only [add_zero] at hij
        rcases lt_trichotomy i j with h | h | h
        · exact absurd hij (key i j h)
        · exact h
        · exact absurd hij.symm (key j i h)
      exact helper x 0 1 hinj hfin
  · rintro ⟨a, c, hc, h⟩
    have h' : ∀ t : ℚ, t^2 + b*t + d = (t + a)^2 + c - a := by
      intro t
      have h1 := h (t + a)
      rw [add_sub_cancel_right] at h1
      have e : quadratic b d t = t^2 + b*t + d := rfl
      linear_combination h1 - e
    have hb : (b:ℚ) = 2 * a := by linear_combination h' 1 - h' 0
    have hstep : ∀ n, x (n+1) = (x n + a)^2 + c - a := fun n => by rw [hxs]; exact h' _
    have h0 : x 0 = -(a:ℚ) := by rw [hx0, hb]; ring
    have key : ∀ n, x n = -a ∨ x n = -1 - a ∨ x n = -2 - a ∨ x n = 2 - a := by
      rcases hc with hc | hc | hc
      · have hcq : (c:ℚ) = 0 := by exact_mod_cast hc
        have k : ∀ n, x n = -a := by
          intro n
          induction n with
          | zero => exact h0
          | succ n ih => rw [hstep, ih]; linear_combination hcq
        exact fun n => Or.inl (k n)
      · have hcq : (c:ℚ) = -1 := by exact_mod_cast hc
        have k : ∀ n, x n = -a ∨ x n = -1 - a := by
          intro n
          induction n with
          | zero => exact Or.inl h0
          | succ n ih =>
            rw [hstep]
            rcases ih with h | h <;> rw [h]
            · right; linear_combination hcq
            · left; linear_combination hcq
        intro n
        rcases k n with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hcq : (c:ℚ) = -2 := by exact_mod_cast hc
        have k : ∀ n, x n = -a ∨ x n = -2 - a ∨ x n = 2 - a := by
          intro n
          induction n with
          | zero => exact Or.inl h0
          | succ n ih =>
            rw [hstep]
            rcases ih with h | h | h <;> rw [h]
            · right; left; linear_combination hcq
            · right; right; linear_combination hcq
            · right; right; linear_combination hcq
        intro n
        rcases k n with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    apply Set.Finite.subset (Set.toFinite ({-(a:ℚ), -1 - (a:ℚ), -2 - (a:ℚ), 2 - (a:ℚ)} : Set ℚ))
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact key n
