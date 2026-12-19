import OMAStatements.S_oeis_a000254

-- First solve: @ivillar.
-- Factorial divisibility via the binomial coefficient, then arithmetic in Nat.ModEq.
open OMA.S_oeis_a000254 Nat

private theorem fac (n : ℕ) (hn : 2 ≤ n) (h4 : n ≠ 4) :
    (n - 1).factorial ≡ (if n.Prime then n-1 else 0) [MOD n] := by
  split_ifs with hp
  · let : Fact n.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.wilsons_lemma,
      Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
  · apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨x, ⟨y, rfl⟩, hx, hxy⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    have hy : 2 ≤ y := by
      by_contra! h
      have := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
      omega
    have hs : x + y ≤ x*y-1 := by
      have h : 3 ≤ x ∨ 3 ≤ y := by
        by_contra! h
        have ex : x = 2 := by omega
        have ey : y = 2 := by omega
        exact h4 (by simp [ex, ey])
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hx
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hy
      have e : (u+2)*(v+2) = u*v+2*u+2*v+4 := by ring
      omega
    exact (mul_dvd_mul (Nat.dvd_factorial (by omega) le_rfl)
      (Nat.dvd_factorial (by omega) le_rfl)).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add x y).trans (Nat.factorial_dvd_factorial hs))

private theorem step (n : ℕ) (hn : 0 < n) :
    a (n+1) = a n + n*(a n+(n-1).factorial) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a, Nat.factorial_succ, Nat.add_sub_cancel]
  ring

private theorem residue (n : ℕ) (hn : 2 ≤ n) (h4 : n ≠ 4) :
    a n ≡ (if n.Prime then n-1 else 0) [MOD n] := by
  refine (show a n ≡ (n-1).factorial [MOD n] from ?_).trans (fac n hn h4)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [a, Nat.add_sub_cancel]
  simp [Nat.ModEq]

private theorem other (n : ℕ) (hn : 3 ≤ n) :
    ((n.Prime → a (n+1)^2-a n^2 ≡ 4*n [MOD n^2]) ∧
      (¬n.Prime → (a (n+1)^2-a n^2)%n^2=0)) ∧
    ((n.Prime → (a (n+1)^3-a n^2)%n=n-2) ∧
      (¬n.Prime → (a (n+1)^3-a n^2)%n=0)) ∧
    ((n.Prime → (a n^2+a (n+1)^2)%n=2) ∧
      (¬n.Prime → (a n^2+a (n+1)^2)%n=0)) := by
  by_cases h4 : n=4
  · subst n
    decide
  let r := if n.Prime then n-1 else 0
  let F := (n-1).factorial
  have ha : a n ≡ r [MOD n] := residue n (by omega) h4
  have hf : F ≡ r [MOD n] := fac n (by omega) h4
  have he := step n (by omega)
  have hb : a (n+1) ≡ r [MOD n] := by
    rw [he]
    simpa [Nat.ModEq] using ha
  have hle : a n ≤ a (n+1) := by omega
  have hpos : 1 ≤ a (n+1) := by
    rw [a]
    have := Nat.factorial_pos n
    omega
  have hsq : a n^2 ≤ a (n+1)^2 := Nat.pow_le_pow_left hle _
  have hcube : a n^2 ≤ a (n+1)^3 := hsq.trans (Nat.pow_le_pow_right hpos (by decide))
  have hd : a (n+1)^2-a n^2 = n*((a n+F)*(a (n+1)+a n)) := by
    apply Nat.sub_eq_of_eq_add
    rw [he]
    ring
  have hco := (ha.add hf).mul (hb.add ha)
  have hr : r^2 ≤ r^3 := by
    by_cases hz : r=0
    · simp [hz]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have h3 := (hb.pow 3).sub hcube hr (ha.pow 2)
  have hsum := (ha.pow 2).add (hb.pow 2)
  by_cases hp : n.Prime
  · have hR : r = n-1 := if_pos hp
    have hr2 : r^2 ≡ 1 [MOD n] := by
      have e : r^2 = 1+n*(n-2) := by
        rw [hR]
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp only [show k+3-1=k+2 by omega, show k+3-2=k+1 by omega]
        ring
      simp [Nat.ModEq, e]
    have he1 : (r+r)*(r+r) ≡ 4 [MOD n] := by
      convert (Nat.ModEq.refl 4).mul hr2 using 1 <;> ring
    have he2 : r^3-r^2 ≡ n-2 [MOD n] := by
      have e : r^3-r^2 = r^2*(r-1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
      rw [e, show r-1=n-2 by omega]
      simpa using hr2.mul (Nat.ModEq.refl (n-2))
    have h2 := (hco.trans he1).mul_left' n
    rw [← hd, ← sq, mul_comm n 4] at h2
    simp only [hp, true_implies, not_true_eq_false, false_implies, and_true]
    exact ⟨h2, Eq.trans (h3.trans he2) (Nat.mod_eq_of_lt (by omega)),
      Eq.trans (hsum.trans (hr2.add hr2)) (Nat.mod_eq_of_lt (by omega))⟩
  · have hR : r = 0 := if_neg hp
    have h2 := hco.mul_left' n
    rw [← hd, ← sq, hR] at h2
    simp only [hp, false_implies, not_false_eq_true, true_implies, true_and]
    exact ⟨by simpa [Nat.ModEq] using h2, by simpa [Nat.ModEq, hR] using h3,
      by simpa [Nat.ModEq, hR] using hsum⟩


theorem OMA.solution : type_of% @OMA.S_oeis_a000254.main := by
  refine ⟨fun n hn h4 => ?_, fun n hn => (other n hn).1,
    fun n hn => (other n hn).2.1, fun n hn => (other n hn).2.2⟩
  have h := residue n hn h4
  constructor <;> intro hp <;> simpa [Nat.ModEq,hp,Nat.mod_eq_of_lt (show n-1<n by omega)] using h

