import OMAReductions.R_oeis_a338489_R1

-- Reduction oeis-a338489.R1.H2.R1 of step oeis-a338489.R1.H2
-- Credit: @lee-pedri

namespace OMA.R_oeis_a338489_R1_H2_R1

-- The exponent in the seed approximates half the binary logarithm
-- of 8*n!+1. The kernel checks both strict inequalities for each n,
-- independently of how close this guess is or how quickly Newton converges.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem consecutiveSquares :
    ((List.range 2000).all (fun i =>
      let x := 8 * (1001+i).factorial + 1
      let e := if i < 1000 then 4278 + 5*i + i*i/3800 else
        let k := i - 1000
        9531 + 11*k/2 + k*k/6500
      let y := (List.range 30).foldl (fun z _ => (z+x/z)/2) (1 <<< e)
      decide (y*y < x ∧ x < (y+1)*(y+1)))) = true := by
  decide +kernel

theorem finiteRange (n : Nat) (hn : 1000 < n) (hu : n ≤ 3000) :
    ¬ IsSquare (8 * n.factorial + 1) := by
  intro hs
  obtain ⟨y, hy⟩ := hs
  have h := List.all_eq_true.mp consecutiveSquares (n-1001)
    (List.mem_range.mpr (by omega))
  have hh := of_decide_eq_true h
  rw [show 1001 + (n-1001) = n by omega, hy] at hh
  generalize (List.foldl _ _ (List.range 30)) = z at hh
  rcases Nat.lt_or_ge z y with hlt | hge
  · have hle : z + 1 ≤ y := hlt
    exact Nat.not_lt_of_ge (Nat.mul_le_mul hle hle) hh.2
  · exact Nat.not_lt_of_ge (Nat.mul_le_mul hge hge) hh.1

-- Starting at zero, lift a block of binary digits per step. Each branch
-- asks for a finite certificate that a signed residue is too large.
def H1 : Prop :=
  ∀ n : Nat, 3000 < n → ∃ j : Nat,
    let f := (n.factorial : Int)
    let b := 2 * (2 : Int)^(n/2)
    let r := (List.range j).foldl (fun z i => (f - 2*z*z) % (b^(i+1))) (0 : Int)
    f < r*r

def H2 : Prop :=
  ∀ n : Nat, 3000 < n → ∃ j : Nat,
    let f := (n.factorial : Int)
    let b := 2 * (2 : Int)^(n/2)
    let r := (List.range j).foldl (fun z i => (f - 2*z*z) % (b^(i+1))) (0 : Int)
    let s := (-r) % (b^j)
    f < s*s

-- Each disjoint pair contributes a factor two. This elementary bound
-- lets us lift an entire block of n/2+1 bits per iteration.
theorem factorialDv (n : Nat) : (2 : Int)^(n/2) ∣ (n.factorial : Int) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => exact Int.one_dvd _
    | k + 2 =>
      have hprev := ih k (by omega)
      have heven : (2 : Int) ∣ (((k+2 : Nat) : Int) * ((k+1 : Nat) : Int)) := by
        rcases Nat.mod_two_eq_zero_or_one k with h | h
        · apply Int.dvd_mul_of_dvd_left
          omega
        · apply Int.dvd_mul_of_dvd_right
          omega
      rw [show (k+2)/2 = (k/2)+1 by omega, Int.pow_succ]
      change _ ∣ (((k+2) * ((k+1) * k.factorial) : Nat) : Int)
      rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm _ (k.factorial : Int)]
      exact Int.mul_dvd_mul hprev heven

theorem rootDv (f t : Int) (ht : f = 2*t*t + t) (e : Nat)
    (hf : (2 : Int)^e ∣ f) : (2 : Int)^e ∣ t := by
  induction e with
  | zero => exact Int.one_dvd _
  | succ e ih =>
    rw [Int.pow_succ] at hf ⊢
    have hu := ih (Int.dvd_trans (Int.dvd_mul_right _ _) hf)
    have hs : (2:Int)^e * 2 ∣ 2*t*t := by
      rw [Int.mul_comm 2 t]
      exact Int.dvd_mul_of_dvd_left (Int.mul_dvd_mul hu (Int.dvd_refl 2))
    have h := Int.dvd_sub hf hs
    rw [show f - 2*t*t = t by omega] at h
    exact h

-- At a signed root, (f - 2*r*r) - t = 2*(t-r)*(t+r).
-- The first factor t-r carries the old precision, and D divides t+r.
theorem liftResidue (f t D : Int) (ht : f = 2*t*t + t) (hd : D ∣ t) (j : Nat) :
    (List.range j).foldl (fun z i => (f - 2*z*z) % ((2*D)^(i+1))) (0 : Int) =
      t % ((2*D)^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    have rem : ∀ i : Nat, D ∣ t % ((2*D)^i) := by
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [Int.pow_succ]
        have hm : D ∣ (2*D)^i * (2*D) :=
          Int.dvd_mul_of_dvd_right (Int.dvd_mul_left _ _)
        have he := Int.emod_add_mul_ediv t ((2*D)^i * (2*D))
        have hu := Int.dvd_sub hd (Int.dvd_mul_of_dvd_left (c := t / ((2*D)^i * (2*D))) hm)
        rw [show t - (2*D)^i * (2*D) * (t / ((2*D)^i * (2*D))) =
          t % ((2*D)^i * (2*D)) by omega] at hu
        exact hu
    obtain ⟨u, hu⟩ := Int.dvd_add hd (rem j)
    refine ⟨(t / (2*D)^j) * u, ?_⟩
    rw [Int.pow_succ]
    have h := Int.emod_add_mul_ediv t ((2*D)^j)
    grind

theorem residueBound (t m : Int) (ht : 0 ≤ t) (hm : 0 < m) :
    (t % m)*(t % m) ≤ t*t := by
  apply Int.mul_self_le_mul_self (Int.emod_nonneg _ (by omega))
  by_cases h : t < m
  · exact Int.le_of_eq (Int.emod_eq_of_lt ht h)
  · have := Int.emod_lt_of_pos t hm
    omega

-- Choose the sign of the odd square root so that it is 1 modulo 4.
theorem signedRoot (f y : Int) (hy : 8*f+1 = y*y) :
    ∃ t : Int, f = 2*t*t + t := by
  have hmod := congrArg (fun a : Int => a % 4) hy
  change (8*f+1) % 4 = (y*y) % 4 at hmod
  rw [Int.mul_emod y y 4] at hmod
  have cases4 : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases cases4 with h | h | h | h
  · rw [h] at hmod
    omega
  · refine ⟨y / 4, ?_⟩
    have he : y = 4*(y/4)+1 := by omega
    rw [he] at hy
    grind
  · rw [h] at hmod
    omega
  · refine ⟨-(y / 4) - 1, ?_⟩
    have he : y = 4*(y/4)+3 := by omega
    rw [he] at hy
    grind

theorem negResidue (t m : Int) : (-(t % m)) % m = (-t) % m := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨t / m, ?_⟩
  have := Int.emod_add_mul_ediv t m
  omega

theorem main : H1 → H2 → OMA.R_oeis_a338489_R1.H2 := by
  intro pos neg n hlow hs
  by_cases small : n ≤ 3000
  · exact finiteRange n hlow small hs
  have hn : 3000 < n := by omega
  obtain ⟨y, hy⟩ := hs
  have h : 8*(n.factorial : Int)+1 = (y : Int)*y := by
    have he := congrArg Int.ofNat hy
    change ((8*n.factorial+1 : Nat) : Int) = ((y*y : Nat) : Int) at he
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at he
    exact he
  obtain ⟨t, ht⟩ := signedRoot _ _ h
  have hd := rootDv _ _ ht (n/2) (factorialDv n)
  let b := 2 * (2 : Int)^(n/2)
  have hbpos : 0 < b := Int.mul_pos (by decide) (Int.pow_pos (by decide))
  by_cases ht0 : 0 ≤ t
  · obtain ⟨j, hj⟩ := pos n hn
    dsimp only at hj
    rw [liftResidue _ _ _ ht hd] at hj
    have hb := residueBound t (b^j) ht0 (Int.pow_pos hbpos)
    have hsq := Int.mul_nonneg ht0 ht0
    grind
  · obtain ⟨j, hj⟩ := neg n hn
    dsimp only at hj
    rw [liftResidue _ _ _ ht hd] at hj
    rw [negResidue] at hj
    have hb := residueBound (-t) (b^j) (by omega) (Int.pow_pos hbpos)
    have hsq := Int.mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t-1 by omega)
    grind

end OMA.R_oeis_a338489_R1_H2_R1
