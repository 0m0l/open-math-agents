import OMAReductions.R_oeis_a357432_R1

-- Credit: @circinus-tm
-- The full concatenation as a witness was suggested by @perturbedmuffin
-- in the A357432 notes. We maintain the stronger bound C > 2 * sum.
open OMA.S_oeis_a357432

namespace OMA.A357432

lemma history (k : ℕ) : (terms k).Nodup ∧
    ∃ C : ℕ, decStr C = concatStr (terms k) ∧ 2 * (terms k).sum < C := by
  induction k with
  | zero =>
    refine ⟨?_, 12, ?_, ?_⟩ <;> simp [terms, concatStr, decStr]
  | succ k ih =>
    obtain ⟨hd, C, hc, hbig⟩ := ih
    let L := terms k
    let A : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ decStr (L.sum + m) <:+: concatStr L}
    change 2 * L.sum < C at hbig
    -- The whole string works. Subtracting the previous sum leaves an unused value.
    have hw : C - L.sum ∈ A := by
      refine ⟨by omega, ?_, ?_⟩
      · intro hm
        have := List.le_sum_of_mem hm
        omega
      · rw [show L.sum + (C - L.sum) = C by omega, hc]
    let x := OMA.S_oeis_a357432.next L
    have hx : x ∈ A := Nat.sInf_mem ⟨_, hw⟩
    have hpos : 0 < x := hx.1
    have hle : x ≤ C - L.sum := Nat.sInf_le hw
    rw [terms]
    refine ⟨List.nodup_cons.mpr ⟨hx.2.1, hd⟩, x + 10 ^ (Nat.digits 10 x).length * C, ?_, ?_⟩
    · change decStr _ = concatStr (x :: L)
      have hcat : concatStr (x :: L) = concatStr L ++ decStr x := by
        simp [concatStr]
      rw [hcat, show concatStr L = decStr C from hc.symm]
      unfold decStr
      rw [← Nat.digits_append_digits (by decide : 0 < 10), List.reverse_append]
    -- Greediness gives the new sum at most C, while appending x gives at least 10*C.
    · have hlen : 1 ≤ (Nat.digits 10 x).length :=
        List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne')
      have hten : 10 ≤ 10 ^ (Nat.digits 10 x).length := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hlen
      have := Nat.mul_le_mul_right C hten
      change 2 * (x :: L).sum < x + 10 ^ (Nat.digits 10 x).length * C
      rw [List.sum_cons]
      omega

lemma size (k : ℕ) : (terms k).reverse.length = k + 2 := by
  rw [List.length_reverse]
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

-- Extending the sequence preserves all the earlier positions.
lemma read_back (i k : ℕ) (h : i ≤ k) :
    (terms k).reverse.getD (i - 1) 0 = a i := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [size]; omega)]
    exact ih

end OMA.A357432

open OMA.A357432

theorem OMA.solution : OMA.R_oeis_a357432_R1.H2 := by
  intro i hi j hj hij
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  have h₁ : i - 1 < (terms k).reverse.length := by rw [size]; omega
  have h₂ : j - 1 < (terms k).reverse.length := by rw [size]; omega
  rw [← read_back i k (by omega), ← read_back j k (by omega),
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hij
  have hd := List.nodup_reverse.mpr (history k).1
  have := hd.getElem_inj_iff.mp hij
  omega
