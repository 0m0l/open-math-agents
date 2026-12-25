import OMAReductions.R_oeis_a275299_R1

/-
Credit: @billylubanski
Separate the full shifted norm count from the boundary strip.
For each shift d = x - s², the complete form u² + 2w² admits the
usual norm-form methods without a lower cutoff on u. The loss at
the boundary is the sector u < d. The bijection below shows exactly
how the original count is recovered.
-/
namespace OMA.R_oeis_a275299_R1_H2_R1
open OMA.S_oeis_a275299

/-- A lower bound for the complete, unrestricted norm count. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n →
  let R : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | IsSquare ((t.1 : ℤ) - t.2.1) ∧
      2 * t.1^3 + t.2.1^2 + t.2.2.1^2 + 2 * t.2.2.2^2 = 2*n}
  4 ≤ R.ncard

/-- At most half of the solutions lie in the boundary strip. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  let R : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | IsSquare ((t.1 : ℤ) - t.2.1) ∧
      2 * t.1^3 + t.2.1^2 + t.2.2.1^2 + 2 * t.2.2.2^2 = 2*n}
  let B := {t ∈ R | t.2.2.1 < t.2.1}
  2 * B.ncard ≤ R.ncard

private theorem sqParity (v : ℕ) : v^2 % 2 = v % 2 := by
  rw [Nat.pow_mod]
  rcases (by omega : v%2 = 0 ∨ v%2 = 1) with h|h <;> rw [h]

theorem normCount (n : ℕ) :
  let R : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | IsSquare ((t.1 : ℤ) - t.2.1) ∧
      2 * t.1^3 + t.2.1^2 + t.2.2.1^2 + 2 * t.2.2.2^2 = 2*n}
  let B := {t ∈ R | t.2.2.1 < t.2.1}
  a n = (R \ B).ncard := by
  intro R B
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ :=
    fun t => (t.1, t.2.2.1 - t.2.1, t.2.1 + t.2.2.1, t.2.2.2)
  unfold a
  refine Set.BijOn.ncard_eq (f := f) ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y,z,w⟩ ⟨hy,hs,h⟩
    change y ≤ z at hy
    change IsSquare ((x : ℤ) + y - z) at hs
    change x^3 + y^2 + z^2 + w^2 = n at h
    refine ⟨⟨?_, ?_⟩, fun ht => ?_⟩
    · change IsSquare ((x : ℤ) - ((z-y : ℕ) : ℤ))
      rwa [show (x : ℤ) - ((z-y : ℕ) : ℤ) = x + y - z by omega]
    · change 2*x^3 + (z-y)^2 + (y+z)^2 + 2*w^2 = 2*n
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hy
      rw [Nat.add_sub_cancel_left, ← h]
      ring
    · have : y + z < z - y := ht.2
      omega
  · rintro ⟨x,y,z,w⟩ hx ⟨a,b,c,e⟩ ha eq
    have hy : y ≤ z := hx.1
    have hb : b ≤ c := ha.1
    simp only [f, Prod.mk.injEq] at eq ⊢
    omega
  · rintro ⟨x,d,u,w⟩ ⟨h,hn⟩
    have hdu : d ≤ u := le_of_not_gt (fun hl => hn ⟨h,hl⟩)
    obtain ⟨hs,he⟩ := h
    change IsSquare ((x : ℤ) - d) at hs
    change 2*x^3 + d^2 + u^2 + 2*w^2 = 2*n at he
    have hd := sqParity d
    have hu := sqParity u
    let y := (u-d)/2
    have heq : u = 2*y+d := by unfold y; omega
    refine ⟨(x,y,y+d,w), ⟨Nat.le_add_right y d, ?_, ?_⟩, ?_⟩
    · change IsSquare ((x : ℤ) + y - ((y+d : ℕ) : ℤ))
      rwa [show (x : ℤ) + y - ((y+d : ℕ) : ℤ) = x-d by omega]
    · change x^3 + y^2 + (y+d)^2 + w^2 = n
      rw [heq] at he
      nlinarith only [he]
    · change (x,y+d-y,y+(y+d),w) = (x,d,u,w)
      rw [Nat.add_sub_cancel_left, ← add_assoc, ← two_mul, ← heq]

theorem main : H1 → H2 → OMA.R_oeis_a275299_R1.H2 := by
  intro h1 h2 n hn
  specialize h1 n hn
  specialize h2 n hn
  let R : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | IsSquare ((t.1 : ℤ) - t.2.1) ∧
      2 * t.1^3 + t.2.1^2 + t.2.2.1^2 + 2 * t.2.2.2^2 = 2*n}
  let B := {t ∈ R | t.2.2.1 < t.2.1}
  change 4 ≤ R.ncard at h1
  change 2 * B.ncard ≤ R.ncard at h2
  have hf : R.Finite := Set.finite_of_ncard_pos (by omega)
  have hb : B ⊆ R := fun _ h => h.1
  have := Set.ncard_sdiff_add_ncard_of_subset hb hf
  rw [normCount]
  change 1 < (R \ B).ncard
  omega

end OMA.R_oeis_a275299_R1_H2_R1