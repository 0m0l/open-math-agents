import OMAReductions.R_oeis_a236539_R1_H2_R3
-- Reduction oeis-a236539.R1.H2.R3.H1.R1 of step oeis-a236539.R1.H2.R3.H1
-- Credit: @DanielP-clario

/-! Eliminate five prime gaps in the difference-of-squares orientation using
Pisano periods, the dyadic index condition, and scaled quadratic residues.
For a prime gap k the index gcd is either 1 or k; each case uses an explicit
finite modular certificate. -/

namespace OMA.R_oeis_a236539_R1_H2_R3_H1_R1
open Nat

private theorem fib_shift_mod (M L : ℕ) (h0 : fib L % M = 0)
    (h1 : fib (L+1) % M = 1 % M) (n : ℕ) :
    fib (n+L) % M = fib n % M := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa [Nat.add_comm] using h1
  | more n ih0 ih1 =>
    have h : n+2+L = n+L+2 := by omega
    rw [h, fib_add_two, fib_add_two, Nat.add_mod, Nat.add_mod _ (fib (n+1))]
    rw [show n+L+1 = n+1+L by omega, ih0, ih1]

private theorem fib_reduce (M L : ℕ) (h0 : fib L % M = 0)
    (h1 : fib (L+1) % M = 1 % M) (n : ℕ) :
    fib n % M = fib (n%L) % M := by
  have hh (q r : ℕ) : fib (r+L*q) % M = fib r % M := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, fib_shift_mod M L h0 h1, ih]
  simpa only [Nat.mod_add_div] using hh (n/L) (n%L)

private theorem fib_period_cast (M L : ℕ) (h0 : fib L % M = 0)
    (h1 : fib (L+1) % M = 1 % M) (i k : ℕ) :
    (fib (i+k) : ZMod M) = (fib (i%L+k) : ZMod M) := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
  rw [fib_reduce M L h0 h1 (i+k), fib_reduce M L h0 h1 (i%L+k)]
  congr 2
  rw [Nat.add_mod i k L, Nat.add_mod (i%L) k L, Nat.mod_mod]

private theorem fib_mod4_index (i : ℕ) (h : fib i % 4 = 2) : i % 6 = 3 := by
  rw [fib_reduce 4 6 (by decide) (by decide)] at h
  have ht : ∀ r : Fin 6, fib r.val % 4 = 2 → r.val = 3 := by decide
  exact ht ⟨i%6,Nat.mod_lt _ (by decide)⟩ h

private theorem int_square_mod2 (x : ℤ) : x^2 % 2 = x%2 := by
  rw [pow_two, Int.mul_emod]
  have hl := Int.emod_nonneg x (by decide : (2:ℤ) ≠ 0)
  have hh := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
  interval_cases x%2 <;> decide

private theorem diff_leg_index {i g : ℕ} {m n : ℤ} (hg : fib g % 2 = 1)
    (hpar : m%2 ≠ n%2)
    (hi : (fib i : ℤ) = 2*(fib g : ℤ)*(m^2-n^2)) : i%6 = 3 := by
  have hm := int_square_mod2 m
  have hn := int_square_mod2 n
  have hd : (m^2-n^2)%2 = 1 := by
    rw [Int.sub_emod, hm, hn]
    omega
  have hgo : (fib g : ℤ)%2 = 1 := by exact_mod_cast hg
  let a := (fib g : ℤ)/2
  let b := (m^2-n^2)/2
  have ha : (fib g : ℤ) = 2*a+1 := by dsimp [a]; omega
  have hb : m^2-n^2 = 2*b+1 := by dsimp [b]; omega
  have hc : (fib i : ℤ) = 4*(2*a*b+a+b)+2 := by rw [hi,ha,hb]; ring
  have hv : (fib i : ℤ)%4 = 2 := by omega
  exact fib_mod4_index i (by exact_mod_cast hv)

private def ResidueCheck (M k d i : ℕ) : Prop :=
  (∃ x : Fin M, (2*(fib (i+k) : ZMod M)+(fib i : ZMod M)) =
      (4*(fib d : ZMod M))*(x.val : ZMod M)^2) ∧
  (∃ y : Fin M, (2*(fib (i+k) : ZMod M)-(fib i : ZMod M)) =
      (4*(fib d : ZMod M))*(y.val : ZMod M)^2)

private instance (M k d i : ℕ) : Decidable (ResidueCheck M k d i) := by unfold ResidueCheck; infer_instance

private theorem residue_needed (M L k d i : ℕ) [NeZero M]
    (h0 : fib L % M = 0) (h1 : fib (L+1) % M = 1 % M)
    (m n : ℤ) (hj : (fib (i+k) : ℤ) = (fib d : ℤ)*(m^2+n^2))
    (hi : (fib i : ℤ) = 2*(fib d : ℤ)*(m^2-n^2)) :
    ResidueCheck M k d (i%L) := by
  have hp : (2*(fib (i+k) : ℤ)+(fib i : ℤ)) = 4*(fib d : ℤ)*m^2 := by rw [hj,hi]; ring
  have hm : (2*(fib (i+k) : ℤ)-(fib i : ℤ)) = 4*(fib d : ℤ)*n^2 := by rw [hj,hi]; ring
  have hp' := congrArg (Int.castRingHom (ZMod M)) hp
  have hm' := congrArg (Int.castRingHom (ZMod M)) hm
  simp only [Int.coe_castRingHom] at hp' hm'
  push_cast at hp' hm'
  have hj' := fib_period_cast M L h0 h1 i k
  have hi' : (fib i : ZMod M) = (fib (i%L) : ZMod M) := by
    simpa only [Nat.add_zero] using fib_period_cast M L h0 h1 i 0
  rw [hj',hi'] at hp' hm'
  refine ⟨⟨⟨(m : ZMod M).val,ZMod.val_lt _⟩,?_⟩,
          ⟨⟨(n : ZMod M).val,ZMod.val_lt _⟩,?_⟩⟩
  · simpa only [ZMod.natCast_zmod_val] using hp'
  · simpa only [ZMod.natCast_zmod_val] using hm'

private theorem prime_gap_gcd (i k : ℕ) (hk : k.Prime) :
    i.gcd (i+k) = 1 ∨ i.gcd (i+k) = k := by
  rw [Nat.add_comm i k, Nat.gcd_add_self_right]
  exact (Nat.dvd_prime hk).mp (Nat.gcd_dvd_right i k)

private theorem check_gap_case (M L k d : ℕ) [NeZero M] (hL : 0 < L)
    (h6 : 6 ∣ L) (h4 : 4 ∣ L) (h0 : fib L % M = 0)
    (h1 : fib (L+1) % M = 1 % M) (hg : fib d %2 = 1)
    (P : ℕ → Prop) (hcheck : ∀ r : Fin L, r.val%6 = 3 → (r.val+k)%4 ≠ 0 → P r.val →
      ¬ ResidueCheck M k d r.val)
    (i : ℕ) (m n : ℤ)
    (hdy : ∀ s : ℕ, 2^(s+2) ∣ i+k → 2^(s+2) ∣ i)
    (hpar : m%2 ≠ n%2)
    (hj : (fib (i+k) : ℤ) = (fib d : ℤ)*(m^2+n^2))
    (hi : (fib i : ℤ) = 2*(fib d : ℤ)*(m^2-n^2))
    (hP : P (i%L)) : False := by
  have h6i := diff_leg_index hg hpar hi
  have hnot4 : (i+k)%4 ≠ 0 := by
    intro h
    have hh := hdy 0 (Nat.dvd_of_mod_eq_zero h)
    change 4 ∣ i at hh
    have he := Nat.mod_eq_zero_of_dvd hh
    omega
  have h6r : (i%L)%6 = 3 := by rwa [Nat.mod_mod_of_dvd _ h6]
  have h4r : (i%L+k)%4 ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h4, ← Nat.add_mod]
    exact hnot4
  exact hcheck ⟨i%L,Nat.mod_lt _ hL⟩ h6r h4r hP (residue_needed M L k d i h0 h1 m n hj hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_11_1 : ∀ r : Fin 48, r.val%6 = 3 → (r.val+11)%4 ≠ 0 → True → ¬ ResidueCheck 23 11 1 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_11_11 : ∀ r : Fin 132, r.val%6 = 3 → (r.val+11)%4 ≠ 0 → r.val % 11 = 0 → ¬ ResidueCheck 199 11 11 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_13_1 : ∀ r : Fin 24, r.val%6 = 3 → (r.val+13)%4 ≠ 0 → True → ¬ ResidueCheck 16 13 1 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_13_13 : ∀ r : Fin 156, r.val%6 = 3 → (r.val+13)%4 ≠ 0 → r.val % 13 = 0 → ¬ ResidueCheck 79 13 13 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_17_1 : ∀ r : Fin 48, r.val%6 = 3 → (r.val+17)%4 ≠ 0 → True → ¬ ResidueCheck 23 17 1 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_17_17 : ∀ r : Fin 408, r.val%6 = 3 → (r.val+17)%4 ≠ 0 → r.val % 17 = 0 → ¬ ResidueCheck 67 17 17 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_19_1 : ∀ r : Fin 228, r.val%6 = 3 → (r.val+19)%4 ≠ 0 → r.val % 19 ≠ 0 → ¬ ResidueCheck 37 19 1 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_19_19 : ∀ r : Fin 456, r.val%6 = 3 → (r.val+19)%4 ≠ 0 → r.val % 19 = 0 → ¬ ResidueCheck 16 19 19 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_23_1 : ∀ r : Fin 60, r.val%6 = 3 → (r.val+23)%4 ≠ 0 → True → ¬ ResidueCheck 5 23 1 r.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem table_23_23 : ∀ r : Fin 276, r.val%6 = 3 → (r.val+23)%4 ≠ 0 → r.val % 23 = 0 → ¬ ResidueCheck 139 23 23 r.val := by decide +kernel

private theorem exclude_gap_11 (i : ℕ) (m n : ℤ)
    (hdy : ∀ s : ℕ, 2^(s+2) ∣ i+11 → 2^(s+2) ∣ i)
    (hpar : m%2 ≠ n%2)
    (hj : (fib (i+11) : ℤ) = (fib (i.gcd (i+11)) : ℤ)*(m^2+n^2)) :
    (fib i : ℤ) ≠ 2*(fib (i.gcd (i+11)) : ℤ)*(m^2-n^2) := by
  intro hi
  rcases prime_gap_gcd i 11 (by decide) with h | h
  · rw [h] at hj hi
    exact check_gap_case 23 48 11 1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => True)
      table_11_1 i m n hdy hpar hj hi trivial
  · rw [h] at hj hi
    have hd : 11 ∣ i := by rw [← h]; exact Nat.gcd_dvd_left i (i+11)
    have hP : (i%132)%11 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 132)]
      exact Nat.mod_eq_zero_of_dvd hd
    exact check_gap_case 199 132 11 11 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => r % 11 = 0)
      table_11_11 i m n hdy hpar hj hi hP

private theorem exclude_gap_13 (i : ℕ) (m n : ℤ)
    (hdy : ∀ s : ℕ, 2^(s+2) ∣ i+13 → 2^(s+2) ∣ i)
    (hpar : m%2 ≠ n%2)
    (hj : (fib (i+13) : ℤ) = (fib (i.gcd (i+13)) : ℤ)*(m^2+n^2)) :
    (fib i : ℤ) ≠ 2*(fib (i.gcd (i+13)) : ℤ)*(m^2-n^2) := by
  intro hi
  rcases prime_gap_gcd i 13 (by decide) with h | h
  · rw [h] at hj hi
    exact check_gap_case 16 24 13 1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => True)
      table_13_1 i m n hdy hpar hj hi trivial
  · rw [h] at hj hi
    have hd : 13 ∣ i := by rw [← h]; exact Nat.gcd_dvd_left i (i+13)
    have hP : (i%156)%13 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 156)]
      exact Nat.mod_eq_zero_of_dvd hd
    exact check_gap_case 79 156 13 13 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => r % 13 = 0)
      table_13_13 i m n hdy hpar hj hi hP

private theorem exclude_gap_17 (i : ℕ) (m n : ℤ)
    (hdy : ∀ s : ℕ, 2^(s+2) ∣ i+17 → 2^(s+2) ∣ i)
    (hpar : m%2 ≠ n%2)
    (hj : (fib (i+17) : ℤ) = (fib (i.gcd (i+17)) : ℤ)*(m^2+n^2)) :
    (fib i : ℤ) ≠ 2*(fib (i.gcd (i+17)) : ℤ)*(m^2-n^2) := by
  intro hi
  rcases prime_gap_gcd i 17 (by decide) with h | h
  · rw [h] at hj hi
    exact check_gap_case 23 48 17 1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => True)
      table_17_1 i m n hdy hpar hj hi trivial
  · rw [h] at hj hi
    have hd : 17 ∣ i := by rw [← h]; exact Nat.gcd_dvd_left i (i+17)
    have hP : (i%408)%17 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 17 ∣ 408)]
      exact Nat.mod_eq_zero_of_dvd hd
    exact check_gap_case 67 408 17 17 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => r % 17 = 0)
      table_17_17 i m n hdy hpar hj hi hP

private theorem exclude_gap_19 (i : ℕ) (m n : ℤ)
    (hdy : ∀ s : ℕ, 2^(s+2) ∣ i+19 → 2^(s+2) ∣ i)
    (hpar : m%2 ≠ n%2)
    (hj : (fib (i+19) : ℤ) = (fib (i.gcd (i+19)) : ℤ)*(m^2+n^2)) :
    (fib i : ℤ) ≠ 2*(fib (i.gcd (i+19)) : ℤ)*(m^2-n^2) := by
  intro hi
  rcases prime_gap_gcd i 19 (by decide) with h | h
  · rw [h] at hj hi
    have hd : ¬ 19 ∣ i := by
      intro hd
      have hh : 19 ∣ i.gcd (i+19) := Nat.dvd_gcd hd (Nat.dvd_add hd (dvd_refl 19))
      rw [h] at hh
      omega
    have hP : (i%228)%19 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 19 ∣ 228)]
      exact fun he => hd (Nat.dvd_of_mod_eq_zero he)
    exact check_gap_case 37 228 19 1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => r % 19 ≠ 0)
      table_19_1 i m n hdy hpar hj hi hP
  · rw [h] at hj hi
    have hd : 19 ∣ i := by rw [← h]; exact Nat.gcd_dvd_left i (i+19)
    have hP : (i%456)%19 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 19 ∣ 456)]
      exact Nat.mod_eq_zero_of_dvd hd
    exact check_gap_case 16 456 19 19 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => r % 19 = 0)
      table_19_19 i m n hdy hpar hj hi hP

private theorem exclude_gap_23 (i : ℕ) (m n : ℤ)
    (hdy : ∀ s : ℕ, 2^(s+2) ∣ i+23 → 2^(s+2) ∣ i)
    (hpar : m%2 ≠ n%2)
    (hj : (fib (i+23) : ℤ) = (fib (i.gcd (i+23)) : ℤ)*(m^2+n^2)) :
    (fib i : ℤ) ≠ 2*(fib (i.gcd (i+23)) : ℤ)*(m^2-n^2) := by
  intro hi
  rcases prime_gap_gcd i 23 (by decide) with h | h
  · rw [h] at hj hi
    exact check_gap_case 5 60 23 1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => True)
      table_23_1 i m n hdy hpar hj hi trivial
  · rw [h] at hj hi
    have hd : 23 ∣ i := by rw [← h]; exact Nat.gcd_dvd_left i (i+23)
    have hP : (i%276)%23 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 23 ∣ 276)]
      exact Nat.mod_eq_zero_of_dvd hd
    exact check_gap_case 139 276 23 23 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (fun r => r % 23 = 0)
      table_23_23 i m n hdy hpar hj hi hP

/-- The remaining case with coprime indices. -/
def H1 : Prop := ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
  3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  m.gcd n = 1 → m % 2 ≠ n % 2 →
  j-i ≠ 11 → j-i ≠ 13 → j-i ≠ 17 → j-i ≠ 19 → j-i ≠ 23 →
  i.gcd j = 1 →
  (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
  (Nat.fib i : ℤ) ≠ 2 * Nat.fib (i.gcd j) * (m^2-n^2)

/-- The remaining case with noncoprime indices. -/
def H2 : Prop := ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
  3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  m.gcd n = 1 → m % 2 ≠ n % 2 →
  j-i ≠ 11 → j-i ≠ 13 → j-i ≠ 17 → j-i ≠ 19 → j-i ≠ 23 →
  1 < i.gcd j →
  (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
  (Nat.fib i : ℤ) ≠ 2 * Nat.fib (i.gcd j) * (m^2-n^2)

theorem main : H1 → H2 → OMA.R_oeis_a236539_R1_H2_R3.H1 := by
  intro h₁ h₂ i j m n hij hb hn hd hg hp hj
  by_cases hk11 : j-i = 11
  · have he : j = i+11 := by omega
    subst j
    exact exclude_gap_11 i m n hd hp hj
  by_cases hk13 : j-i = 13
  · have he : j = i+13 := by omega
    subst j
    exact exclude_gap_13 i m n hd hp hj
  by_cases hk17 : j-i = 17
  · have he : j = i+17 := by omega
    subst j
    exact exclude_gap_17 i m n hd hp hj
  by_cases hk19 : j-i = 19
  · have he : j = i+19 := by omega
    subst j
    exact exclude_gap_19 i m n hd hp hj
  by_cases hk23 : j-i = 23
  · have he : j = i+23 := by omega
    subst j
    exact exclude_gap_23 i m n hd hp hj
  have hpos : 0 < i.gcd j := Nat.gcd_pos_of_pos_right _ (by omega)
  by_cases h : i.gcd j = 1
  · exact h₁ i j m n hij hb hn hd hg hp hk11 hk13 hk17 hk19 hk23 h hj
  · exact h₂ i j m n hij hb hn hd hg hp hk11 hk13 hk17 hk19 hk23 (by omega) hj

end OMA.R_oeis_a236539_R1_H2_R3_H1_R1

