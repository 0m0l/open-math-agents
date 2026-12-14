import OMAStatements.S_oeis_a389105

/-!
# An early occurrence of 214 in A389105

The sequence keeps a running whole number, starting with 4. At step `k`, compare the
running number with `k`. If their greatest common divisor is 1, add `k` to the
running number. Otherwise, replace it by `k` divided by that common divisor.

The conjecture predicts how long one must wait to see a large divisor. For 214 it
predicts a wait of more than 73 quadrillion steps. At step 9,138,037,331,548,164
the common divisor is already 214.

There is a shortcut to checking this. Once past step 284, every four consecutive
steps contain a division at which the new value is at least 7. At such a step the
new value is a proper divisor of the step number. Factoring four particular step
numbers gives a short list of possible starting values. Every one of them leads
to the same value at step 9,138,037,331,547,972. From there the original rule
determines the calculation exactly.

This counterexample settles the waiting-time claim. Whether every positive integer
ever occurs as a divisor remains open.

Credit: @cdev9.
-/

open OMA.S_oeis_a389105

namespace A389105Certificate

/-- At a division step the index is the product of the new value and the divisor. -/
private def Good (r : ℕ) : Prop :=
  ∃ a g : ℕ, b r = a ∧ r = g * a ∧ 7 ≤ a ∧ 2 ≤ g

/-- Rewriting the previous value as a multiple of the next index plus a small
remainder gives two bounds on the next gcd. -/
private theorem good_division {r a g k v j c q : ℕ}
    (hr : 280 ≤ r) (hra : r = g*a) (ha : 7 ≤ a)
    (hk : k = r+j) (hjpos : 0 < j) (hj : j ≤ 4) (hc : c ≤ 6)
    (hv : v = q*k+(a-c)) (hd : Nat.gcd v k ≠ 1)
    (hb : b k = k / Nat.gcd v k) : Good k := by
  let d := Nat.gcd v k
  have dk : d ∣ k := Nat.gcd_dvd_right _ _
  have dv : d ∣ v := Nat.gcd_dvd_left _ _
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dk (by omega)
  have d2 : 2 ≤ d := by change Nat.gcd v k ≥ 2; omega
  have da : d ∣ a-c :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dk q)).mpr (hv ▸ dv)
  have he : k = g*(a-c)+(g*c+j) := by
    have h : a-c+c=a := by omega
    calc
      k = g*((a-c)+c)+j := by rw [h, ← hra, ← hk]
      _ = _ := by ring
  have dc : d ∣ g*c+j :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right da g)).mpr (he ▸ dk)
  have low : 7*d ≤ k := by
    by_cases hs : g ≤ 6
    · have dt : d ≤ g*c+j := Nat.le_of_dvd (by omega) dc
      have : g*c ≤ 6*6 := Nat.mul_le_mul hs hc
      omega
    · have dt : d ≤ a-c := Nat.le_of_dvd (by omega) da
      have hmul := Nat.mul_le_mul (show 7 ≤ g by omega) (show d ≤ a by omega)
      omega
  refine ⟨k/d, d, hb, (Nat.mul_div_cancel' dk).symm, ?_, d2⟩
  exact (Nat.le_div_iff_mul_le dpos).mpr low

private theorem not_both_even {v k : ℕ} (h : Nat.gcd v k = 1) : ¬ (2 ∣ v ∧ 2 ∣ k) := by
  rintro ⟨hv,hk⟩
  have := Nat.dvd_gcd hv hk
  omega

private theorem next_good {r : ℕ} (hr : 280 ≤ r) (h : Good r) :
    ∃ s, r < s ∧ s ≤ r+4 ∧ Good s := by
  obtain ⟨a,g,br,hra,ha,_⟩ := h
  have hstep (i : ℕ) : b (i+1) =
      if Nat.gcd (b i) (i+1) = 1 then b i + (i+1) else (i+1) / Nat.gcd (b i) (i+1) := rfl
  by_cases h1 : Nat.gcd a (r+1) = 1
  · have b1 : b (r+1) = a+(r+1) := by rw [hstep,br,if_pos h1]
    by_cases h2 : Nat.gcd (a+(r+1)) (r+2) = 1
    · have b2 : b (r+2) = a+(r+1)+(r+2) := by rw [hstep (r+1),b1,if_pos h2]
      by_cases h3 : Nat.gcd (a+(r+1)+(r+2)) (r+3) = 1
      · have b3 : b (r+3) = a+(r+1)+(r+2)+(r+3) := by rw [hstep (r+2),b2,if_pos h3]
        have h4 : Nat.gcd (a+(r+1)+(r+2)+(r+3)) (r+4) ≠ 1 := by
          intro h4
          have e1 := not_both_even h1
          have e2 := not_both_even h2
          have e3 := not_both_even h3
          have e4 := not_both_even h4
          omega
        refine ⟨r+4, by omega, by omega, ?_⟩
        apply good_division (j:=4) (c:=6) (q:=3) hr hra ha rfl (by decide) (by decide) (by decide) (by omega) h4
        rw [hstep (r+3),b3,if_neg h4]
      · refine ⟨r+3, by omega, by omega, ?_⟩
        apply good_division (j:=3) (c:=3) (q:=2) hr hra ha rfl (by decide) (by decide) (by decide) (by omega) h3
        rw [hstep (r+2),b2,if_neg h3]
    · refine ⟨r+2, by omega, by omega, ?_⟩
      apply good_division (j:=2) (c:=1) (q:=1) hr hra ha rfl (by decide) (by decide) (by decide) (by omega) h2
      rw [hstep (r+1),b1,if_neg h2]
  · refine ⟨r+1, by omega, by omega, ?_⟩
    apply good_division (j:=1) (c:=0) (q:=0) hr hra ha rfl (by decide) (by decide) (by decide) (by omega) h1
    rw [hstep,br,if_neg h1]

private theorem reach (l r : ℕ) (hr : 280 ≤ r) (h : Good r) (hle : r ≤ l+3) :
    ∃ s, l ≤ s ∧ s ≤ l+3 ∧ Good s := by
  by_cases hl : l ≤ r
  · exact ⟨r, hl, hle, h⟩
  · obtain ⟨s,hs,hs',hgood⟩ := next_good hr h
    exact reach l s (by omega) hgood (by omega)
termination_by l-r
decreasing_by omega


/-- The products of all sublists include every divisor of a product of primes. -/
private def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let rest := products ps; rest ++ rest.map (p * ·)

private theorem divisor_mem {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p)
    {a : ℕ} (h : a ∣ ps.prod) : a ∈ products ps := by
  induction ps generalizing a with
  | nil =>
    have ha : a = 1 := Nat.dvd_one.mp h
    simp [ha, products]
  | cons p ps ih =>
    obtain ⟨e, f, hep, hfs, rfl⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (show a ∣ p * ps.prod from h)
    have hf := ih (fun q hq => hprime q (List.mem_cons_of_mem _ hq)) hfs
    have hp := hprime p (by simp)
    rcases (Nat.dvd_prime hp).mp hep with rfl | rfl
    · simp [products, hf]
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨f,hf,rfl⟩))

/-- Replay the published recurrence starting at a known index and value. -/
private def run (s a : ℕ) : ℕ → ℕ
  | 0 => a
  | d+1 =>
    let v := run s a d
    let k := s+d+1
    let g := Nat.gcd v k
    if g = 1 then v+k else k/g

private theorem replay (s a : ℕ) (h : b s = a) (d : ℕ) :
    b (s+d) = run s a d := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change (if Nat.gcd (b (s+d)) (s+d+1) = 1 then b (s+d)+(s+d+1)
      else (s+d+1) / Nat.gcd (b (s+d)) (s+d+1)) = _
    rw [ih]
    rfl

private abbrev start : ℕ := 9138037331547937
private abbrev joined : ℕ := 9138037331547972
private abbrev value : ℕ := 4569018665773986
private abbrev witness : ℕ := 9138037331548164

private theorem from_case (s d : ℕ) (ps : List ℕ) (h : Good s)
    (hps : ps.prod = s) (hp : ∀ p ∈ ps, Nat.Prime p) (hd : s+d = joined)
    (table : ∀ x ∈ products ps, 7 ≤ x → x < s → run s x d = value) :
    b joined = value := by
  obtain ⟨a,g,bs,hs,ha,hg⟩ := h
  have hdiv : a ∣ ps.prod := ⟨g, by rw [hps, hs, Nat.mul_comm]⟩
  have hlt : a < s := by nlinarith
  rw [← hd, replay s a bs d]
  exact table a (divisor_mem hp hdiv) ha hlt

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem joined_value : b joined = value := by
  have seed : Good 284 := ⟨71, 4, by decide +kernel, by decide, by decide, by decide⟩
  obtain ⟨s,hs,hu,h⟩ := reach start 284 (by decide) seed (by decide)
  have cases : s = 9138037331547937 ∨ s = 9138037331547938 ∨
      s = 9138037331547939 ∨ s = 9138037331547940 := by
    change 9138037331547937 ≤ s at hs
    change s ≤ 9138037331547937+3 at hu
    omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact from_case _ 35 [113,1153,147083,476851] h (by decide)
      (by norm_num [List.forall_mem_cons, List.forall_mem_nil]) (by decide) (by decide +kernel)
  · exact from_case _ 34 [2,11,17,337,196291,369361] h (by decide)
      (by norm_num [List.forall_mem_cons, List.forall_mem_nil]) (by decide) (by decide +kernel)
  · exact from_case _ 33 [3,31,101,163,4591,1300031] h (by decide)
      (by norm_num [List.forall_mem_cons, List.forall_mem_nil]) (by decide) (by decide +kernel)
  · exact from_case _ 32 [2,2,5,11093,21397,1924957] h (by decide)
      (by norm_num [List.forall_mem_cons, List.forall_mem_nil]) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem witness_gcd : Nat.gcd (b (witness-1)) witness = 214 := by
  have eqn := replay joined value joined_value 191
  change b (witness-1) = run joined value 191 at eqn
  rw [eqn]
  decide +kernel

end A389105Certificate

/-- The large-divisor bound fails at the indicated index. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389105.main) := by
  intro claim
  have bad := claim.2 214 A389105Certificate.witness (by decide) (by decide)
    A389105Certificate.witness_gcd
  norm_num [A389105Certificate.witness] at bad
