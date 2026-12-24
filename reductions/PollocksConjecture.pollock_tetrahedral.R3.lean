import FormalConjectures.Wikipedia.PollocksConjecture
import Mathlib

-- Reduction PollocksConjecture.pollock_tetrahedral.R3
-- Credit: @TheBeems

/-!
Pair the four terms other than T(k) symmetrically about two centers.
Each pair contributes a fixed base and a weighted square. For adjacent
centers c and c+1, the coefficients r=c+1 and r+1 are coprime. For a
residual R one can thus find the two offsets separately as square roots
of R modulo r and of -R modulo r+1. Matching the quotient by r(r+1)
removes the remaining ambiguity.

H1 permits centers up to two apart on the bounded range. H2 uses only
adjacent centers above it. The cutoff comes from a finite search in which
38482 was the last miss for adjacent centers. Neither input is assumed
to be proved by the search.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R3

open PollocksConjecture

lemma six_tetra (n : ℕ) : 6 * tetrahedral n = n * (n + 1) * (n + 2) := by
  have hres (r : ℕ) (hr : r < 6) : (r * (r + 1) * (r + 2)) % 6 = 0 := by
    interval_cases r <;> decide
  have hn : Nat.ModEq 6 n (n % 6) := by
    change n % 6 = (n % 6) % 6
    simp only [Nat.mod_mod]
  have hprod := (hn.mul (hn.add_right 1)).mul (hn.add_right 2)
  change (n * (n + 1) * (n + 2)) % 6 =
    ((n % 6) * (n % 6 + 1) * (n % 6 + 2)) % 6 at hprod
  have hdiv : 6 ∣ n * (n + 1) * (n + 2) :=
    Nat.dvd_of_mod_eq_zero (hprod.trans (hres (n % 6) (Nat.mod_lt n (by decide))))
  simpa only [tetrahedral] using Nat.mul_div_cancel' hdiv

lemma mirror (c x : ℕ) (hx : x ≤ c) :
    tetrahedral (c - x) + tetrahedral (c + x) =
      2 * tetrahedral c + (c + 1) * x ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  have h : 6 * (tetrahedral t + tetrahedral (x + t + x)) =
      6 * (2 * tetrahedral (x + t) + (x + t + 1) * x ^ 2) := by
    rw [Nat.mul_add, Nat.mul_add 6 (2 * _), ← Nat.mul_assoc 6 2,
      Nat.mul_comm 6 2, Nat.mul_assoc 2 6]
    rw [six_tetra, six_tetra, six_tetra]
    ring
  omega

lemma adjacent (r R x y : ℕ)
    (hy : R % r = y ^ 2 % r)
    (hx : (R + x ^ 2) % (r + 1) = 0)
    (hq : R / (r * (r + 1)) = (r * x ^ 2 + (r + 1) * y ^ 2) / (r * (r + 1))) :
    R = r * x ^ 2 + (r + 1) * y ^ 2 := by
  have shift (d a b : ℕ) : a ≡ a + d * b [MOD d] :=
    Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl a)
  have hc : r.Coprime (r + 1) := by
    apply Nat.Coprime.symm
    apply Nat.coprime_of_mul_modEq_one 1
    rw [show (r + 1) * 1 = 1 + r * 1 by ring]
    exact (shift r 1 1).symm
  have h₁ : R ≡ r * x ^ 2 + (r + 1) * y ^ 2 [MOD r] := by
    rw [show r * x ^ 2 + (r + 1) * y ^ 2 =
      y ^ 2 + r * (x ^ 2 + y ^ 2) by ring]
    exact Nat.modEq_add_modulus_mul_iff.mpr hy
  have h₂ : R ≡ r * x ^ 2 + (r + 1) * y ^ 2 [MOD r + 1] := by
    have hz : R + x ^ 2 ≡ 0 [MOD r + 1] := by
      change (R + x ^ 2) % (r + 1) = 0 % (r + 1)
      rw [Nat.zero_mod]
      exact hx
    have ht := hz.add (Nat.ModEq.refl (r * x ^ 2))
    rw [zero_add, show R + x ^ 2 + r * x ^ 2 =
      R + (r + 1) * x ^ 2 by ring] at ht
    exact (shift (r + 1) R (x ^ 2)).trans
      (ht.trans (shift (r + 1) (r * x ^ 2) (y ^ 2)))
  have hr := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁, h₂⟩
  unfold Nat.ModEq at hr
  calc
    R = R % (r * (r + 1)) + r * (r + 1) * (R / (r * (r + 1))) :=
      (Nat.mod_add_div R _).symm
    _ = r * x ^ 2 + (r + 1) * y ^ 2 := by
      rw [hr, hq]
      exact Nat.mod_add_div _ _

lemma assemble (N k c d x y : ℕ) (hx : x ≤ c) (hy : y ≤ d)
    (he : N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral d +
      ((c + 1) * x ^ 2 + (d + 1) * y ^ 2)) :
    ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i) := by
  refine ⟨![k, c - x, c + x, d - y, d + y], ?_⟩
  calc
    N = tetrahedral k + (tetrahedral (c - x) + tetrahedral (c + x)) +
        (tetrahedral (d - y) + tetrahedral (d + y)) := by
      rw [he, mirror c x hx, mirror d y hy]
      ac_rfl
    _ = _ := by simp [Fin.sum_univ_succ, add_assoc]

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 38482 →
    ∃ k c d x y : ℕ, c ≤ d ∧ d ≤ c + 2 ∧ x ≤ c ∧ y ≤ d ∧
      N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral d +
        ((c + 1) * x ^ 2 + (d + 1) * y ^ 2)

def H2 : Prop :=
  ∀ N : ℕ, 38482 < N →
    ∃ k c R x y : ℕ, x ≤ c ∧ y ≤ c + 1 ∧
      N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral (c + 1) + R ∧
      R % (c + 1) = y ^ 2 % (c + 1) ∧
      (R + x ^ 2) % (c + 2) = 0 ∧
      R / ((c + 1) * (c + 2)) =
        ((c + 1) * x ^ 2 + (c + 2) * y ^ 2) / ((c + 1) * (c + 2))

theorem main : H1 → H2 → type_of% @PollocksConjecture.pollock_tetrahedral := by
  intro small large N
  rcases le_or_gt N 38482 with h | h
  · obtain ⟨k,c,d,x,y,_,_,hx,hy,he⟩ := small N h
    exact assemble N k c d x y hx hy he
  · obtain ⟨k,c,R,x,y,hx,hy,he,hr,hs,hq⟩ := large N h
    apply assemble N k c (c + 1) x y hx hy
    rw [adjacent (c + 1) R x y hr hs hq] at he
    exact he

end OMA.R_PollocksConjecture_pollock_tetrahedral_R3
