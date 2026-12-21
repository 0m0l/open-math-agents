import OMAReductions.R_oeis_a145231_R1

-- Reduction oeis-a145231.R1.H1.R1
-- Credit: @kimihiro64
-- Fixed Lucas certificate helper adapted from @i-kacba (A253176.R1).

namespace OMA.R_oeis_a145231_R1_H1_R1

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)





private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)



private def u (n : ℕ) : ℕ := ((fun x : ℕ => x^2 - 2)^[n]) 3

private theorem u_succ (n : ℕ) : u (n+1) = u n ^ 2 - 2 := by
  simp only [u, Function.iterate_succ_apply']

private theorem u_ge (n : ℕ) : 3 ≤ u n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [u_succ]
    have h := Nat.pow_le_pow_left ih 2
    omega

private def walk (q : ℕ) : ℕ → ℕ
  | 0 => 3 % q
  | k+1 => (walk q k ^ 2 + (q-2)) % q

private theorem u_mod (q n : ℕ) (hq : 2 ≤ q) : u n % q = walk q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [u_succ, walk]
    have hbig : 2 ≤ u n ^ 2 := by
      have h := Nat.pow_le_pow_left (u_ge n) 2
      omega
    have hsub : (u n ^ 2 - 2) + q = u n ^ 2 + (q-2) := by omega
    have hpow : u n ^ 2 % q = walk q n ^ 2 % q := by
      rw [Nat.pow_mod, ih]
    calc
      _ = ((u n ^ 2 - 2) + q) % q := by simp
      _ = (u n ^ 2 + (q-2)) % q := congrArg (fun x => x % q) hsub
      _ = _ := by rw [Nat.add_mod (u n ^ 2), Nat.add_mod (walk q n ^ 2), hpow]

private theorem periodFrom {q a d : ℕ} (he : walk q a = walk q (a+d)) (k : ℕ) :
    walk q (a+k) = walk q (a+d+k) := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    change (walk q (a+k)^2 + (q-2)) % q = (walk q (a+d+k)^2 + (q-2)) % q
    rw [ih]

private theorem cycleNonzero (q a d : ℕ) (hd : 0 < d)
    (he : walk q a = walk q (a+d))
    (hbase : ∀ i : Fin (a+d), walk q i.val ≠ 0) :
    ∀ n, walk q n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < a+d
    · exact hbase ⟨n, hn⟩
    · have heq : a+d+(n-(a+d)) = n := by omega
      rw [← heq, ← periodFrom he]
      exact ih _ (by omega)

set_option maxRecDepth 4096 in
private theorem cycle2 : ∀ n, walk 4 n ≠ 0 :=
  cycleNonzero 4 0 1 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle3 : ∀ n, walk 9 n ≠ 0 :=
  cycleNonzero 9 2 1 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle5 : ∀ n, walk 25 n ≠ 0 :=
  cycleNonzero 25 1 2 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle7 : ∀ n, walk 49 n ≠ 0 :=
  cycleNonzero 49 3 1 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle11 : ∀ n, walk 121 n ≠ 0 :=
  cycleNonzero 121 0 20 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle13 : ∀ n, walk 169 n ≠ 0 :=
  cycleNonzero 169 1 12 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle17 : ∀ n, walk 289 n ≠ 0 :=
  cycleNonzero 289 1 24 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle19 : ∀ n, walk 361 n ≠ 0 :=
  cycleNonzero 361 0 9 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle23 : ∀ n, walk 529 n ≠ 0 :=
  cycleNonzero 529 3 22 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle29 : ∀ n, walk 841 n ≠ 0 :=
  cycleNonzero 841 0 84 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle31 : ∀ n, walk 961 n ≠ 0 :=
  cycleNonzero 961 0 20 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle37 : ∀ n, walk 1369 n ≠ 0 :=
  cycleNonzero 1369 1 36 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle41 : ∀ n, walk 1681 n ≠ 0 :=
  cycleNonzero 1681 2 10 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle43 : ∀ n, walk 1849 n ≠ 0 :=
  cycleNonzero 1849 2 35 (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem cycle47 : ∀ n, walk 2209 n ≠ 0 :=
  cycleNonzero 2209 4 1 (by decide) (by decide) (by decide)


/-- No square of a prime through 47 divides any term of the Lucas-factor recurrence. -/
theorem smallSquares (n p : ℕ) (hp : p.Prime) (hb : p ≤ 47) : ¬ p^2 ∣ u n := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq : 2 ≤ p^2 := by nlinarith
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [u_mod _ _ hq] at hz
  interval_cases p <;> try norm_num at hp
  · exact cycle2 n hz
  · exact cycle3 n hz
  · exact cycle5 n hz
  · exact cycle7 n hz
  · exact cycle11 n hz
  · exact cycle13 n hz
  · exact cycle17 n hz
  · exact cycle19 n hz
  · exact cycle23 n hz
  · exact cycle29 n hz
  · exact cycle31 n hz
  · exact cycle37 n hz
  · exact cycle41 n hz
  · exact cycle43 n hz
  · exact cycle47 n hz

private theorem p186812208641 : Nat.Prime 186812208641 := by
  apply primePacked 186812208641 3 [2,2,2,2,2,2,2,2,2,5,67,773,1409]
    (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide
  · decide

private theorem baseChecked (n : ℕ) (hl : 1 ≤ n) (hh : n ≤ 3) :
    Squarefree (u (2*n-1)) := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · change Squarefree (7 : ℕ)
    exact (show Nat.Prime 7 by norm_num).squarefree
  · change Squarefree (2207 : ℕ)
    exact (show Nat.Prime 2207 by norm_num).squarefree
  · change Squarefree (127 * 186812208641 : ℕ)
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨(show Nat.Prime 127 by norm_num).squarefree, p186812208641.squarefree⟩

/-- Remaining prime-square exclusions at even inputs above the certified prefix. -/
def H1 : Prop := ∀ n p : ℕ, 4 ≤ n → n % 2 = 0 → p.Prime → 47 < p →
  ¬ p^2 ∣ u (2*n-1)

/-- Remaining prime-square exclusions at odd inputs above the certified prefix. -/
def H2 : Prop := ∀ n p : ℕ, 4 ≤ n → n % 2 = 1 → p.Prime → 47 < p →
  ¬ p^2 ∣ u (2*n-1)

theorem main : H1 → H2 → OMA.R_oeis_a145231_R1.H1 := by
  intro h1 h2 n hn
  change Squarefree (u (2*n-1))
  by_cases hs : n ≤ 3
  · exact baseChecked n hn hs
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp
    rw [← pow_two]
    rcases le_or_gt p 47 with hb | hb
    · exact smallSquares _ p hp hb
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · exact h1 n p (by omega) he hp hb
      · exact h2 n p (by omega) ho hp hb

end OMA.R_oeis_a145231_R1_H1_R1
