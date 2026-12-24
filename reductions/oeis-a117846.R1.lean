import OMAStatements.S_oeis_a117846

-- Reduction oeis-a117846.R1. Credit: @Amaya12138
-- The seed sieve and the two recurrences below use the indexing of seqB:
-- after step k, divide by k+1, obtaining quotient q and remainder r.
namespace OMA.R_oeis_a117846_R1
open OMA.S_oeis_a117846

-- Only the least seed in each coalescence class needs investigation.
-- At such a seed (apart from the solved seed 2), eventually 2r >= q.
-- This is precisely the inequality preventing a decrease of the quotient.
def H1 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    n % 30 ∈ [1, 3, 5, 7, 8, 10, 11, 15, 17, 19, 21, 22, 23, 26, 27, 29] →
    (∀ a : Nat, 1 ≤ a → a < n → ∀ k : Nat, seqB a k ≠ seqB n k) →
    ∃ m : Nat, ∀ k : Nat, m ≤ k →
      seqB n k / (k + 1) ≤ 2 * (seqB n k % (k + 1))

-- A one-sided doubling problem with moving modulus. The auxiliary variable w
-- counts carries from an initial offset. The budget u+w <= k rules out paths
-- incompatible with a remainder. Only the initial state must be reachable.
def H2 : Prop :=
  ∀ (m : Nat) (u w : Nat → Nat),
    (∃ n : Nat, 1 ≤ n ∧ seqB n m = (m + 2) * w m + u m) →
    (∀ k : Nat, m ≤ k → u k + w k ≤ k) →
    (∀ k : Nat, m ≤ k → u (k + 1) = (2 * u k) % (k + 3)) →
    (∀ k : Nat, m ≤ k → w (k + 1) = w k + (2 * u k) / (k + 3)) →
    ∃ k : Nat, m ≤ k ∧ u k = 0

theorem shift (n : Nat) (hn : 1 ≤ n) (k : Nat) (hk : k ≤ 6) :
    seqB (n + 30) k = seqB n k + 60 := by
  induction k with
  | zero => simp only [seqB]; omega
  | succ k ih =>
    have hd : (k + 1) ∣ 60 := by
      have t : ∀ j : Fin 6, (j.val + 1) ∣ 60 := by decide
      exact t ⟨k, by omega⟩
    have hm : (seqB n k + 60) % (k + 1) = seqB n k % (k + 1) := by
      obtain ⟨d, hd⟩ := hd
      rw [hd, Nat.add_mul_mod_self_left]
    simp only [seqB, ih (by omega), hm]
    omega

-- Position 32 in this window coalesces with seed 29 in the preceding
-- period. Including the two positions beyond 30 handles that boundary.
set_option maxHeartbeats 1000000 in
theorem sieve (n : Nat) (hn : 1 ≤ n) (hne : n ≠ 2)
    (hmin : ∀ a : Nat, 1 ≤ a → a < n → seqB a 6 ≠ seqB n 6) :
    n % 30 ∈ [1, 3, 5, 7, 8, 10, 11, 15, 17, 19, 21, 22, 23, 26, 27, 29] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 33
    · have ht : ∀ j : Fin 33, j.val = 0 ∨ j.val = 2 ∨
          j.val % 30 ∈ [1, 3, 5, 7, 8, 10, 11, 15, 17, 19, 21, 22, 23, 26, 27, 29] ∨
          (List.range j.val).any (fun a => decide (1 ≤ a ∧ seqB a 6 = seqB j.val 6)) = true := by
        decide +kernel
      rcases ht ⟨n, small⟩ with e | e | h | a
      · exact False.elim (Nat.ne_of_gt hn e)
      · exact False.elim (hne e)
      · exact h
      · obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp a
        exact False.elim (hmin b (of_decide_eq_true eq).1 (List.mem_range.mp hb)
          (of_decide_eq_true eq).2)
    · have he : n - 30 + 30 = n := by omega
      have ht : ∀ a : Nat, 1 ≤ a → a < n - 30 → seqB a 6 ≠ seqB (n - 30) 6 := by
        intro a ha hlt h
        apply hmin (a + 30) (by omega) (by omega)
        have t := shift (n - 30) (by omega) 6 (by decide)
        rw [he] at t
        rw [shift a ha 6 (by decide), h, t]
      have res := ih (n - 30) (by omega) (by omega) (by omega) ht
      rw [← Nat.add_mod_right (n - 30) 30, he] at res
      exact res

theorem evolve (n k : Nat) :
    seqB n (k + 1) + seqB n k / (k + 1) =
      (k + 2) * (seqB n k / (k + 1)) + 2 * (seqB n k % (k + 1)) := by
  have h := Nat.div_add_mod (seqB n k) (k + 1)
  rw [seqB, Nat.succ_mul (k + 1)]
  omega

-- If 2r >= q but r < q, the next remainder is 2r-q < r and
-- the quotient stays fixed. A whole tail with 2r >= q cannot do this.
theorem nonnegative (n m : Nat)
    (hn : ∀ k : Nat, m ≤ k → seqB n k / (k + 1) ≤ 2 * (seqB n k % (k + 1))) :
    ∀ k : Nat, m ≤ k → seqB n k / (k + 1) ≤ seqB n k % (k + 1) := by
  suffices h : ∀ r k : Nat, m ≤ k → seqB n k % (k + 1) = r →
      seqB n k / (k + 1) ≤ r from fun k hk => h _ k hk rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k hk he
    by_cases h : seqB n k / (k + 1) ≤ r
    · exact h
    have ha := hn k hk
    have hb := Nat.mod_lt (seqB n k) (by omega : 0 < k + 1)
    have hc := evolve n k
    have hq : seqB n (k + 1) / (k + 2) = seqB n k / (k + 1) := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.mul_comm, Nat.mul_succ]; omega
    have hd := Nat.div_add_mod (seqB n (k + 1)) (k + 2)
    rw [hq] at hd
    have low : seqB n (k + 1) % (k + 2) < r := by omega
    have hi := ih _ low (k + 1) (by omega) rfl
    rw [hq] at hi
    omega

-- On the nonnegative side u = r-q. The equation for the next error
-- is the Euclidean division of 2u by k+3, with carry q' - q.
theorem carry (k x y q r s t : Nat)
    (step : y + q = (k + 2) * q + 2 * r)
    (next : y = (k + 2) * s + t) (ht : t < k + 2)
    (a : q ≤ r) (b : s ≤ t) (hx : x = 2 * (r - q)) :
    t - s = x % (k + 3) ∧ s = q + x / (k + 3) := by
  have hle : q ≤ s := by
    by_cases h : q ≤ s
    · exact h
    have hp := Nat.mul_le_mul_left (k + 2) (show s + 1 ≤ q by omega)
    rw [Nat.mul_succ] at hp
    omega
  have e : x = (t - s) + (k + 3) * (s - q) := by
    have im : (k + 3) * (s - q) + (k + 3) * q = (k + 3) * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    rw [Nat.succ_mul (k + 2) s, Nat.succ_mul (k + 2) q] at im
    have hxr : x + 2 * q = 2 * r := by rw [hx, ← Nat.mul_add, Nat.sub_add_cancel a]
    have hts : t - s + s = t := Nat.sub_add_cancel b
    omega
  have lo : t - s < k + 3 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo,
    Nat.add_mul_div_left _ _ (by omega : 0 < k + 3), Nat.div_eq_of_lt lo]
  omega

theorem capture (n m d : Nat) (hd : d < m + 1)
    (hm : seqB n m = (m + 1) * d + d) :
    ∀ k : Nat, m ≤ k → seqB n (k + 1) = seqB n k + d := by
  have ray : ∀ k : Nat, m ≤ k → seqB n k = (k + 1) * d + d := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction j with
    | zero => exact hm
    | succ j ih =>
      rw [← Nat.add_assoc, seqB]
      have hr : seqB n (m + j) % (m + j + 1) = d := by
        rw [ih, Nat.add_comm (_ * d), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hr, ih, Nat.succ_mul (m + j + 1)]
  intro k hk
  rw [ray _ (by omega), ray k hk, Nat.succ_mul (k + 1)]

theorem tailEq (a n m : Nat) (h : seqB a m = seqB n m) :
    ∀ k : Nat, m ≤ k → seqB a k = seqB n k := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [← Nat.add_assoc]
    simp only [seqB, ih]

theorem noDropsToAP (h2 : H2) (n m : Nat) (hp : 1 ≤ n)
    (hn : ∀ k : Nat, m ≤ k → seqB n k / (k + 1) ≤ 2 * (seqB n k % (k + 1))) :
    ∃ j d : Nat, ∀ k : Nat, j ≤ k → seqB n (k + 1) = seqB n k + d := by
  let w := fun k => seqB n k / (k + 1)
  let r := fun k => seqB n k % (k + 1)
  let u := fun k => r k - w k
  have h : ∀ k : Nat, m ≤ k → w k ≤ r k := nonnegative n m hn
  have hr : ∀ k : Nat, r k < k + 1 :=
    fun k => Nat.mod_lt _ (by omega)
  have he : ∀ k : Nat, seqB n k = (k + 1) * w k + r k :=
    fun k => (Nat.div_add_mod _ _).symm
  have step : ∀ k : Nat, m ≤ k →
      u (k + 1) = (2 * u k) % (k + 3) ∧
      w (k + 1) = w k + (2 * u k) / (k + 3) := by
    intro k hk
    exact carry k (2 * u k) _ (w k) (r k) (w (k + 1)) (r (k + 1))
      (evolve n k) (he (k + 1)) (hr _) (h k hk) (h _ (by omega)) rfl
  have init : seqB n m = (m + 2) * w m + u m := by
    have hm := h m (by omega)
    unfold u
    rw [he m, Nat.succ_mul (m + 1)]
    omega
  have budget : ∀ k : Nat, m ≤ k → u k + w k ≤ k := by
    intro k hk
    unfold u
    rw [Nat.sub_add_cancel (h k hk)]
    exact Nat.le_of_lt_succ (hr k)
  obtain ⟨j, hj, hz⟩ := h2 m u w ⟨n, hp, init⟩ budget
    (fun k hk => (step k hk).1) (fun k hk => (step k hk).2)
  have hit : r j = w j := by
    have := h j hj
    unfold u at hz
    omega
  refine ⟨j, w j, capture n j (w j) (hit ▸ hr j) ?_⟩
  rw [he j, hit]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117846.main := by
  intro h1 h2 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases htwo : n = 2
    · subst n
      exact ⟨2, 1, capture 2 2 1 (by decide) (by decide)⟩
    by_cases hmin : ∀ a : Nat, 1 ≤ a → a < n → ∀ k : Nat, seqB a k ≠ seqB n k
    · have hs := sieve n hn htwo (fun a ha hlt => hmin a ha hlt 6)
      obtain ⟨m, hm⟩ := h1 n hn hs hmin
      exact noDropsToAP h2 n m hn hm
    · have hex : ∃ a : Nat, 1 ≤ a ∧ a < n ∧ ∃ i : Nat, seqB a i = seqB n i := by
        apply Classical.byContradiction
        intro h
        exact hmin (fun a ha hlt i he => h ⟨a, ha, hlt, i, he⟩)
      obtain ⟨a, ha, hlt, i, hi⟩ := hex
      obtain ⟨j, d, hj⟩ := ih a hlt ha
      refine ⟨i + j, d, ?_⟩
      intro k hk
      rw [← tailEq a n i hi (k + 1) (by omega), ← tailEq a n i hi k (by omega)]
      exact hj k (by omega)

end OMA.R_oeis_a117846_R1
