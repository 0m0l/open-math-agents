import OMAStatements.S_oeis_a401314

/-!
An affine certificate gives strict descent on 224 of 256 classes modulo 256.
The 26 remaining even classes and six remaining odd classes are the two hypotheses.
-/

-- Credit: @loeforte
namespace OMA.R_oeis_a401314_R3

open OMA.S_oeis_a401314

private def value (s : ℕ × ℕ) (j : ℕ) := s.1 * j + s.2

-- When every input in the affine family has the same branch, advance the family.
private def affineStep (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (a,b) := s
  if a % 2 = 0 ∧ b % 2 = 1 then some (6*a,6*b+4)
  else if a % 4 = 0 ∧ b % 4 = 0 then some (3*a,3*b+2)
  else if a % 4 = 0 ∧ b % 4 = 2 then some (a/4,b/4)
  else none

private theorem affineStep_sound {s u : ℕ × ℕ} (h : affineStep s = some u) (j : ℕ) :
    step (value s j) = value u j := by
  obtain ⟨a,b⟩ := s
  simp only [affineStep] at h
  split at h
  · rename_i hodd
    obtain rfl := Option.some.inj h
    have hb : (a*j+b) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hodd.1, hodd.2]
      simp
    simp only [value, step, hb, ↓reduceIte]
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  · split at h
    · rename_i hfour
      obtain rfl := Option.some.inj h
      have hb : (a*j+b) % 4 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, hfour.1, hfour.2]
        simp
      have htwo : (a*j+b) % 2 ≠ 1 := by omega
      simp only [value, step, htwo, hb, ↓reduceIte]
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    · split at h
      · rename_i htwo
        obtain rfl := Option.some.inj h
        have ha : a = 4*(a/4) := by omega
        have hb : b = 4*(b/4)+2 := by omega
        have he : a*j+b = 4*(a/4*j+b/4)+2 := by
          calc
            a*j+b = (4*(a/4))*j+(4*(b/4)+2) := congrArg₂ (· + ·) (congrArg (· * j) ha) hb
            _ = _ := by simp only [Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]
        simp only [value, he, step]
        split
        · omega
        · split <;> omega
      · cases h

private def trace : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, s => some s
  | t+1, s => (affineStep s).bind (trace t)

private theorem trace_sound (t : ℕ) {s u : ℕ × ℕ} (h : trace t s = some u) (j : ℕ) :
    step^[t] (value s j) = value u j := by
  induction t generalizing s with
  | zero =>
    obtain rfl := Option.some.inj h
    rfl
  | succ t ih =>
    cases hn : affineStep s with
    | none => simp [trace, hn] at h
    | some v =>
      rw [Function.iterate_succ_apply, affineStep_sound hn]
      apply ih
      simpa [trace, hn] using h

private def evenResidues : List ℕ := [2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254]
private def oddResidues : List ℕ := [63, 127, 159, 191, 223, 255]

-- Number of steps to a smaller integer in each certified class. Zero marks an open class.
private def lengths : List ℕ := [
  2, 1, 0, 3, 2, 1, 9, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 0, 3, 2, 1, 5, 5, 2, 1, 11, 3, 2, 1, 0, 11,
  2, 1, 0, 3, 2, 1, 7, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 7, 3, 2, 1, 5, 5, 2, 1, 0, 3, 2, 1, 0, 0,
  2, 1, 10, 3, 2, 1, 11, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 9, 3, 2, 1, 5, 5, 2, 1, 9, 3, 2, 1, 0, 10,
  2, 1, 0, 3, 2, 1, 7, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 7, 3, 2, 1, 5, 5, 2, 1, 0, 3, 2, 1, 10, 0,
  2, 1, 9, 3, 2, 1, 9, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 11, 3, 2, 1, 5, 5, 2, 1, 0, 3, 2, 1, 0, 0,
  2, 1, 0, 3, 2, 1, 7, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 7, 3, 2, 1, 5, 5, 2, 1, 0, 3, 2, 1, 9, 0,
  2, 1, 0, 3, 2, 1, 0, 5, 2, 1, 11, 3, 2, 1, 6, 7,
  2, 1, 9, 3, 2, 1, 5, 5, 2, 1, 9, 3, 2, 1, 0, 0,
  2, 1, 0, 3, 2, 1, 7, 5, 2, 1, 0, 3, 2, 1, 6, 7,
  2, 1, 7, 3, 2, 1, 5, 5, 2, 1, 0, 3, 2, 1, 0, 0]

private def good (r : ℕ) (s : ℕ × ℕ) : Bool :=
  s.1 % 2 == 0 && s.2 % 2 == 0 && s.1 < 512 && s.2 ≤ 2*r && (r == 0 || s.2 < 2*r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem residue_certificate : ∀ r : Fin 256,
    r.val ∈ evenResidues ∨ r.val ∈ oddResidues ∨
    (trace (lengths.getD r.val 0) (512,2*r.val)).any (good r.val) = true := by
  decide +kernel

/-- Convergence for the even residue classes where the certificate finds no descent. -/
def H1 : Prop := ∀ n : ℕ, n % 256 ∈ evenResidues → ∃ t : ℕ, step^[t] (2*n) = 2

/-- Convergence for the odd residue classes where the certificate finds no descent. -/
def H2 : Prop := ∀ n : ℕ, n % 256 ∈ oddResidues → ∃ t : ℕ, step^[t] (2*n) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401314.main := by
  intro hEven hOdd n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨1, by decide⟩
    let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
    obtain he | ho | hd := residue_certificate r
    · exact hEven n he
    · exact hOdd n ho
    let j := n / 256
    let t := lengths.getD r.val 0
    have hn : n = 256*j+r.val := by dsimp [j,r]; omega
    change (trace t (512,2*r.val)).any (good r.val) = true at hd
    cases hs : trace t (512,2*r.val) with
    | none => simp [hs] at hd
    | some s =>
      obtain ⟨a,b⟩ := s
      have hgood : good r.val (a,b) = true := by simpa [hs] using hd
      simp [good, Bool.and_eq_true, Bool.or_eq_true] at hgood
      have ha : a = 2*(a/2) := by omega
      have hb : b = 2*(b/2) := by omega
      let m := (a/2)*j+b/2
      have hj : (a/2)*j ≤ 255*j := Nat.mul_le_mul_right j (by omega)
      have hm : m < n := by
        dsimp [m]
        by_cases hr : r.val = 0 <;> omega
      have hout : value (a,b) j = 2*m := by
        simp only [value, m, Nat.mul_add, ← Nat.mul_assoc]
        rw [← ha, ← hb]
      have hin : value (512,2*r.val) j = 2*n := by
        change 512*j+2*r.val=2*n
        omega
      have horbit := trace_sound t hs j
      rw [hin, hout] at horbit
      obtain ⟨k,hk⟩ := ih m hm
      exact ⟨k+t, by rw [Function.iterate_add_apply, horbit, hk]⟩

end OMA.R_oeis_a401314_R3
