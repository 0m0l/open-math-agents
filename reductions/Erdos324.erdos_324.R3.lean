import FormalConjectures.ErdosProblems.«324»
import Mathlib

/-!
# A quintic reduction of Erdős Problem 324

Weak majorization and the residue table modulo 25 leave only nested pairs
whose inner pair has the larger sum and whose residues are compatible.
-/

namespace OMA.R_Erdos324_erdos_324_R3

-- Credit: @bigdegenenergy.
open scoped Polynomial

private lemma equalSum_strict {a b c e : ℝ} (hc : 0 ≤ c)
    (hca : c < a) (hab : a < b) (hbe : b < e) (hs : a + b = c + e) :
    a ^ 5 + b ^ 5 < c ^ 5 + e ^ 5 := by
  have hce := hca.trans (hab.trans hbe)
  have he : 0 ≤ e := hc.trans hce.le
  have hf := strictConvexOn_pow (n := 5) (by norm_num)
  have ha := hf.secant_strict_mono_aux1 hc he hca (hab.trans hbe)
  have hb := hf.secant_strict_mono_aux1 hc he (hca.trans hab) hbe
  change (e - c) * a ^ 5 < (e - a) * c ^ 5 + (a - c) * e ^ 5 at ha
  change (e - c) * b ^ 5 < (e - b) * c ^ 5 + (b - c) * e ^ 5 at hb
  rw [show e - a = b - c by linarith] at ha
  rw [show e - b = a - c by linarith] at hb
  have hcoeff : (b - c) + (a - c) = e - c := by linarith
  have hstrict : (e - c) * (a ^ 5 + b ^ 5) < (e - c) * (c ^ 5 + e ^ 5) := by
    calc
      _ = (e - c) * a ^ 5 + (e - c) * b ^ 5 := by ring
      _ < ((b - c) * c ^ 5 + (a - c) * e ^ 5) +
          ((a - c) * c ^ 5 + (b - c) * e ^ 5) := add_lt_add ha hb
      _ = ((b - c) + (a - c)) * (c ^ 5 + e ^ 5) := by ring
      _ = _ := by rw [hcoeff]
  by_contra h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt h) (sub_nonneg.mpr hce.le)))
    hstrict

private lemma majorization_strict {a b c d : ℕ} (hab : a < b) (hbd : b ≤ d)
    (hs : a + b ≤ c + d) (hne : (a, b) ≠ (c, d)) :
    a ^ 5 + b ^ 5 < c ^ 5 + d ^ 5 := by
  have hp : StrictMono (fun x : ℕ => x ^ 5) := Nat.pow_left_strictMono (by decide)
  by_cases hac : a ≤ c
  · rcases hac.lt_or_eq with hac' | hac'
    · exact add_lt_add_of_lt_of_le (hp hac') (hp.monotone hbd)
    · have hbd' : b < d := by
        apply lt_of_le_of_ne hbd
        intro heq
        exact hne (congrArg₂ Prod.mk hac' heq)
      exact add_lt_add_of_le_of_lt (hp.monotone hac) (hp hbd')
  · -- Move the outer maximum down to the point that gives equal pair sums.
    let e := b + (a - c)
    have hca : c < a := by omega
    have hbe : b < e := by dsimp [e]; omega
    have heq : a + b = c + e := by dsimp [e]; omega
    have hed : e ≤ d := by omega
    have hlt : (a : ℝ) ^ 5 + (b : ℝ) ^ 5 < (c : ℝ) ^ 5 + (e : ℝ) ^ 5 :=
      equalSum_strict (by positivity) (by exact_mod_cast hca) (by exact_mod_cast hab)
        (by exact_mod_cast hbe) (by exact_mod_cast heq)
    have hn : a ^ 5 + b ^ 5 < c ^ 5 + e ^ 5 := by exact_mod_cast hlt
    exact hn.trans_le (Nat.add_le_add_left (hp.monotone hed) _)

private lemma pow_mod_representative (n : ℕ) : n ^ 5 ≡ (n % 5) ^ 5 [MOD 25] := by
  calc
    n ^ 5 = (n % 5 + 5 * (n / 5)) ^ 5 := by rw [Nat.mod_add_div]
    _ ≡ (n % 5) ^ 5 [MOD 25] := by
      let r := n % 5
      let q := n / 5
      change (r + 5 * q) ^ 5 ≡ r ^ 5 [MOD 25]
      have hexpand : (r + 5 * q) ^ 5 =
          r ^ 5 + 25 * (r ^ 4 * q + 10 * r ^ 3 * q ^ 2 + 50 * r ^ 2 * q ^ 3 +
            125 * r * q ^ 4 + 125 * q ^ 5) := by ring
      rw [hexpand, Nat.add_modEq_left_iff]
      exact dvd_mul_right _ _

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1024 in
private lemma residue_table : ∀ a b c d : Fin 5,
    (a.val ^ 5 + b.val ^ 5) % 25 = (c.val ^ 5 + d.val ^ 5) % 25 →
    (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val) ∨
      ((a.val + b.val) % 5 = 0 ∧ (c.val + d.val) % 5 = 0) := by
  decide

private lemma collision_residues {a b c d : ℕ} (h : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a % 5 = c % 5 ∧ b % 5 = d % 5) ∨ (a % 5 = d % 5 ∧ b % 5 = c % 5) ∨
      ((a + b) % 5 = 0 ∧ (c + d) % 5 = 0) := by
  have hl := (pow_mod_representative a).add (pow_mod_representative b)
  have hr := (pow_mod_representative c).add (pow_mod_representative d)
  rw [h] at hl
  have hm := hl.symm.trans hr
  rw [Nat.add_mod a b 5, Nat.add_mod c d 5]
  exact residue_table ⟨a % 5, Nat.mod_lt _ (by decide)⟩ ⟨b % 5, Nat.mod_lt _ (by decide)⟩
    ⟨c % 5, Nat.mod_lt _ (by decide)⟩ ⟨d % 5, Nat.mod_lt _ (by decide)⟩ hm

/-- With the maxima ordered, weak majorization or incompatible residues exclude a collision. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, a < b → c < d → b ≤ d → (a, b) ≠ (c, d) →
    (a + b ≤ c + d ∨
      ¬ ((a % 5 = c % 5 ∧ b % 5 = d % 5) ∨
         (a % 5 = d % 5 ∧ b % 5 = c % 5) ∨
         ((a + b) % 5 = 0 ∧ (c + d) % 5 = 0))) →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

/-- The open remainder: the inner pair has the larger sum, and the residues permit equality. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, c < a → a < b → b < d → c + d < a + b →
    ((a % 5 = c % 5 ∧ b % 5 = d % 5) ∨
     (a % 5 = d % 5 ∧ b % 5 = c % 5) ∨
     ((a + b) % 5 = 0 ∧ (c + d) % 5 = 0)) →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

lemma h1_proved : H1 := by
  intro a b c d hab _ hbd hne hcases
  rcases hcases with hs | hr
  · exact (majorization_strict hab hbd hs hne).ne
  · exact fun h => hr (collision_residues h)

theorem main : H1 → H2 → type_of% @Erdos324.erdos_324 := by
  intro h1 h2
  have ordered : ∀ a b c d : ℕ, a < b → c < d → b ≤ d → (b = d → a ≤ c) →
      a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → (a, b) = (c, d) := by
    intro a b c d hab hcd hbd htie heq
    by_contra hne
    by_cases hs : a + b ≤ c + d
    · exact h1 a b c d hab hcd hbd hne (Or.inl hs) heq
    by_cases hr : (a % 5 = c % 5 ∧ b % 5 = d % 5) ∨
        (a % 5 = d % 5 ∧ b % 5 = c % 5) ∨ ((a + b) % 5 = 0 ∧ (c + d) % 5 = 0)
    · have hbd' : b < d := by
        apply lt_of_le_of_ne hbd
        intro he
        have := htie he
        omega
      exact h2 a b c d (by omega) hab hbd' (by omega) hr heq
    · exact h1 a b c d hab hcd hbd hne (Or.inr hr) heq
  refine ⟨(Polynomial.X : ℤ[X]) ^ 5, ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  have hz : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by
    simpa [Polynomial.eval_pow] using heq
  have hn : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by exact_mod_cast hz
  -- Orient by maximum first, then by minimum when the maxima tie.
  by_cases h : b < d ∨ (b = d ∧ a ≤ c)
  · exact ordered a b c d hab hcd (by omega) (by omega) hn
  · exact (ordered c d a b hcd hab (by omega) (by omega) hn.symm).symm

end OMA.R_Erdos324_erdos_324_R3
