import OMAReductions.R_Erdos324_erdos_324_R3
import Mathlib

/-! The majorization and residue exclusions for sums of two fifth powers. -/

-- Credit: @bigdegenenergy.

private lemma mixed_fifth {c t v : ℤ} (hc : 0 ≤ c) (ht : 0 < t) (hv : 0 < v) :
    (c + t)^5 + (c + v)^5 < c^5 + (c + t + v)^5 := by
  rw [← sub_pos]
  calc
    _ = t * v * (20*c^3 + 30*c^2*t + 30*c^2*v + 20*c*t^2 + 30*c*t*v +
        20*c*v^2 + 5*t^3 + 10*t^2*v + 10*t*v^2 + 5*v^3) := by ring
    _ > 0 := by positivity

private lemma majorization_fifth {a b c d : ℕ} (hab : a < b) (hbd : b ≤ d)
    (hs : a + b ≤ c + d) (hne : (a, b) ≠ (c, d)) :
    a^5 + b^5 < c^5 + d^5 := by
  by_cases hac : a ≤ c
  · rcases lt_or_eq_of_le hac with hac' | rfl
    · exact add_lt_add_of_lt_of_le (by gcongr) (by gcongr)
    · have hbd' : b < d := lt_of_le_of_ne hbd (fun h => hne (by rw [h]))
      exact add_lt_add_of_le_of_lt (le_refl _) (by gcongr)
  · have hca : c < a := lt_of_not_ge hac
    have hcb : c < b := hca.trans hab
    have ht : 0 < (a : ℤ) - c := sub_pos.mpr (by exact_mod_cast hca)
    have hv : 0 < (b : ℤ) - c := sub_pos.mpr (by exact_mod_cast hcb)
    have hs' : (a : ℤ) + b ≤ (c : ℤ) + d := by exact_mod_cast hs
    have hle : (c : ℤ) + ((a : ℤ) - c) + ((b : ℤ) - c) ≤ d := by linarith
    have hh := mixed_fifth (Int.natCast_nonneg c) ht hv
    have hle' : ((c : ℤ) + ((a : ℤ) - c) + ((b : ℤ) - c))^5 ≤ (d : ℤ)^5 := by
      gcongr
    have hlt := hh.trans_le (add_le_add (le_refl ((c : ℤ)^5)) hle')
    simp only [add_sub_cancel] at hlt
    exact_mod_cast hlt

private lemma fifth_mod (n : ℕ) : n^5 % 25 = (n % 5)^5 % 25 := by
  let r := n % 5
  let q := n / 5
  have hn : n = r + 5*q := (Nat.mod_add_div n 5).symm
  change n^5 % 25 = r^5 % 25
  rw [hn]
  have hex : (r + 5*q)^5 = r^5 + 25*(r^4*q + 10*r^3*q^2 +
      50*r^2*q^3 + 125*r*q^4 + 125*q^5) := by ring
  rw [hex, Nat.add_mod]
  simp

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1500000 in
private lemma fifth_table : ∀ a b c d : Fin 5,
    (a.val^5 + b.val^5) % 25 = (c.val^5 + d.val^5) % 25 →
    (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val) ∨
    ((a.val + b.val) % 5 = 0 ∧ (c.val + d.val) % 5 = 0) := by
  decide

private lemma fifth_residues {a b c d : ℕ} (h : a^5+b^5 = c^5+d^5) :
    (a % 5 = c % 5 ∧ b % 5 = d % 5) ∨ (a % 5 = d % 5 ∧ b % 5 = c % 5) ∨
    ((a+b) % 5 = 0 ∧ (c+d) % 5 = 0) := by
  have hm := congrArg (· % 25) h
  have reduce (x y : ℕ) : (x^5 + y^5) % 25 = ((x % 5)^5 + (y % 5)^5) % 25 := by
    rw [Nat.add_mod (x^5) (y^5), fifth_mod x, fifth_mod y, ← Nat.add_mod]
  rw [reduce a b, reduce c d] at hm
  have ht := fifth_table ⟨a % 5, Nat.mod_lt _ (by decide)⟩ ⟨b % 5, Nat.mod_lt _ (by decide)⟩
    ⟨c % 5, Nat.mod_lt _ (by decide)⟩ ⟨d % 5, Nat.mod_lt _ (by decide)⟩ hm
  rw [Nat.add_mod a b, Nat.add_mod c d]
  exact ht

theorem OMA.solution : OMA.R_Erdos324_erdos_324_R3.H1 := by
  intro a b c d hab _ hbd hne hs hc
  rcases hs with hs | hs
  · exact (majorization_fifth hab hbd hs hne).ne hc
  · exact hs (fifth_residues hc)
