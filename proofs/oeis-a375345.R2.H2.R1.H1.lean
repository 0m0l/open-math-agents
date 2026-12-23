import OMAReductions.R_oeis_a375345_R2_H2_R1

-- Step oeis-a375345.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a375345.R2.H2.R1
-- Credit: @survexman

theorem OMA.solution : OMA.R_oeis_a375345_R2_H2_R1.H1 := by
  intro t r ho ht hc hr hm m s
  have hd : m ∣ t := Nat.minFac_dvd t
  have lt : m < t := (Nat.not_prime_iff_minFac_lt ht).mp hc
  obtain ⟨a, ha⟩ := Odd.of_dvd_nat ho hd
  have eq : t - 2*s = m := by obtain ⟨b,hb⟩ := ho; omega
  let k := r-s
  -- Subtracting twice the countdown turns the next jump into the first
  -- encounter with the least prime factor, from below.
  have key (i : ℕ) (hi : i ≤ k) :
      Nat.gcd (t-r+i) (r-i) = Nat.gcd t (t-2*(r-i)) := by
    rw [← Nat.gcd_add_self_left, show t-r+i+(r-i) = t by omega,
        Nat.gcd_self_sub_right (by omega), ho.coprime_two_left.gcd_mul_left_cancel_right]
  have run (i : ℕ) : i ≤ k →
      (List.range i).foldl (fun z j => z + Nat.gcd z (r-j)) (t-r) = t-r+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      change t-r+i + Nat.gcd (t-r+i) (r-i) = _
      rw [key i (by omega), Nat.gcd_eq_one_of_lt_minFac (by omega) (by omega), Nat.add_assoc]
  have cut : List.range r =
      (List.range k ++ [k]) ++ (List.range (s-1)).map (fun i => k+1+i) := by
    rw [← List.range_succ, ← List.range_add, show k+1+(s-1) = r by omega]
  rw [cut, List.foldl_append, List.foldl_append, run k le_rfl, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, key k le_rfl,
    show t-2*(r-k) = m by omega, Nat.gcd_eq_right hd]
  rw [show t-r+k = (t+m)/2 by omega]
  congr 1
  funext z i
  congr 2
  omega
