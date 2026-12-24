import OMAReductions.R_oeis_a247225_R1

/-!
# A linear separation criterion for the parity conjecture in A247225

Credit: @MistyDay86

Write B(r) = 2r + floor(r/8) + 18. The first 59 terms are certified below.
On the infinite tail the three hypotheses concern growth, coverage of odd
composites through B(r) and coverage of primes through B(r)/2. Neither
coverage condition refers to the current coprimality constraints.

An odd prime chosen by the greedy rule would divide the term three places
back. Since the new term is unused, this must be a proper divisor. Thus
the smaller threshold suffices for primes without assuming the parity of
any earlier term. At r = 18 the odd composite 51 is still missing, so the
coverage hypothesis starts at r = 19.
-/
namespace OMA.R_oeis_a247225_R1_H2_R2

open OMA.S_oeis_a247225

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a247225.R1.lean#L19-L54 (via LTS Wiki)
-- Prefix lemmas by @RoaringRagnar.
private lemma terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

private lemma reverse_terms_succ (n : ℕ) :
    (terms (n+1)).reverse = (terms n).reverse ++ [next (terms n)] := by
  simp [terms]

private lemma reverse_terms_prefix {n m : ℕ} (h : n ≤ m) :
    (terms n).reverse <+: (terms m).reverse := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [reverse_terms_succ]
    exact ih.trans (List.prefix_append ..)

private lemma reverse_terms_getD {n m i : ℕ} (h : n ≤ m) (hi : i < n+4) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  obtain ⟨tail,he⟩ := reverse_terms_prefix h
  rw [← he, List.getD_append]
  simpa [terms_length] using hi

private lemma a_from_terms {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k+4) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · symm
    exact reverse_terms_getD h (by omega)
  · exact reverse_terms_getD h (by omega)

private lemma a_at_next (k : ℕ) : a (k+5) = next (terms k) := by
  rw [a_from_terms (k := k+1) (by omega) (by omega),reverse_terms_succ,
    List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a065026.R1.lean#L1001-L1003 (via LTS Wiki)
private lemma nat_sInf_eq_val {S : Set ℕ} {b : ℕ} (hb : b ∈ S) (hmin : ∀ m ∈ S, b ≤ m) :
    sInf S = b :=
  le_antisymm (Nat.sInf_le hb) (le_csInf ⟨b, hb⟩ hmin)

/-- A finite certificate checks both admissibility and minimality of one entry. -/
private lemma advance {k : ℕ} {l : List ℕ} (h : terms k = l) (x : ℕ)
    (hx : 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (l.getD 2 0) ∧
      Nat.gcd x (l.getD 0 0 * l.getD 1 0) = 1)
    (hm : ∀ i : Fin x, ¬ (0 < i.val ∧ i.val ∉ l ∧ 1 < Nat.gcd i.val (l.getD 2 0) ∧
      Nat.gcd i.val (l.getD 0 0 * l.getD 1 0) = 1)) :
    terms (k+1) = x :: l := by
  rw [terms, h]
  congr 1
  unfold next
  apply nat_sInf_eq_val hx
  intro m hmem
  exact le_of_not_gt fun hlt => hm ⟨m, hlt⟩ hmem

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private lemma first_entries : terms 55 =
    [44,29,75,38,203,125,36,161,95,24,253,175,18,23,77,40,69,133,34,45,19,32,65,57,28,85,39,14,17,33,26,119,15,22,91,27,20,13,63,10,143,49,12,121,35,6,11,7,16,55,21,8,25,9,4,5,3,2,1] := by
  have t0 : terms 0 = [5,3,2,1] := rfl
  have t1 := advance t0 4 (by decide +kernel) (by decide +kernel)
  have t2 := advance t1 9 (by decide +kernel) (by decide +kernel)
  have t3 := advance t2 25 (by decide +kernel) (by decide +kernel)
  have t4 := advance t3 8 (by decide +kernel) (by decide +kernel)
  have t5 := advance t4 21 (by decide +kernel) (by decide +kernel)
  have t6 := advance t5 55 (by decide +kernel) (by decide +kernel)
  have t7 := advance t6 16 (by decide +kernel) (by decide +kernel)
  have t8 := advance t7 7 (by decide +kernel) (by decide +kernel)
  have t9 := advance t8 11 (by decide +kernel) (by decide +kernel)
  have t10 := advance t9 6 (by decide +kernel) (by decide +kernel)
  have t11 := advance t10 35 (by decide +kernel) (by decide +kernel)
  have t12 := advance t11 121 (by decide +kernel) (by decide +kernel)
  have t13 := advance t12 12 (by decide +kernel) (by decide +kernel)
  have t14 := advance t13 49 (by decide +kernel) (by decide +kernel)
  have t15 := advance t14 143 (by decide +kernel) (by decide +kernel)
  have t16 := advance t15 10 (by decide +kernel) (by decide +kernel)
  have t17 := advance t16 63 (by decide +kernel) (by decide +kernel)
  have t18 := advance t17 13 (by decide +kernel) (by decide +kernel)
  have t19 := advance t18 20 (by decide +kernel) (by decide +kernel)
  have t20 := advance t19 27 (by decide +kernel) (by decide +kernel)
  have t21 := advance t20 91 (by decide +kernel) (by decide +kernel)
  have t22 := advance t21 22 (by decide +kernel) (by decide +kernel)
  have t23 := advance t22 15 (by decide +kernel) (by decide +kernel)
  have t24 := advance t23 119 (by decide +kernel) (by decide +kernel)
  have t25 := advance t24 26 (by decide +kernel) (by decide +kernel)
  have t26 := advance t25 33 (by decide +kernel) (by decide +kernel)
  have t27 := advance t26 17 (by decide +kernel) (by decide +kernel)
  have t28 := advance t27 14 (by decide +kernel) (by decide +kernel)
  have t29 := advance t28 39 (by decide +kernel) (by decide +kernel)
  have t30 := advance t29 85 (by decide +kernel) (by decide +kernel)
  have t31 := advance t30 28 (by decide +kernel) (by decide +kernel)
  have t32 := advance t31 57 (by decide +kernel) (by decide +kernel)
  have t33 := advance t32 65 (by decide +kernel) (by decide +kernel)
  have t34 := advance t33 32 (by decide +kernel) (by decide +kernel)
  have t35 := advance t34 19 (by decide +kernel) (by decide +kernel)
  have t36 := advance t35 45 (by decide +kernel) (by decide +kernel)
  have t37 := advance t36 34 (by decide +kernel) (by decide +kernel)
  have t38 := advance t37 133 (by decide +kernel) (by decide +kernel)
  have t39 := advance t38 69 (by decide +kernel) (by decide +kernel)
  have t40 := advance t39 40 (by decide +kernel) (by decide +kernel)
  have t41 := advance t40 77 (by decide +kernel) (by decide +kernel)
  have t42 := advance t41 23 (by decide +kernel) (by decide +kernel)
  have t43 := advance t42 18 (by decide +kernel) (by decide +kernel)
  have t44 := advance t43 175 (by decide +kernel) (by decide +kernel)
  have t45 := advance t44 253 (by decide +kernel) (by decide +kernel)
  have t46 := advance t45 24 (by decide +kernel) (by decide +kernel)
  have t47 := advance t46 95 (by decide +kernel) (by decide +kernel)
  have t48 := advance t47 161 (by decide +kernel) (by decide +kernel)
  have t49 := advance t48 36 (by decide +kernel) (by decide +kernel)
  have t50 := advance t49 125 (by decide +kernel) (by decide +kernel)
  have t51 := advance t50 203 (by decide +kernel) (by decide +kernel)
  have t52 := advance t51 38 (by decide +kernel) (by decide +kernel)
  have t53 := advance t52 75 (by decide +kernel) (by decide +kernel)
  have t54 := advance t53 29 (by decide +kernel) (by decide +kernel)
  exact advance t54 44 (by decide +kernel) (by decide +kernel)

private lemma initial (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 20) : Even (a (3*n-1)) := by
  rw [a_from_terms (k := 55) (by omega) (by omega), first_entries]
  interval_cases n <;> decide

/-- A linear envelope for the selected values, independent of parity. -/
def H1 : Prop :=
  ∀ r : ℕ, 18 ≤ r → 0 < a (3*r+5) ∧ a (3*r+5) ≤ 2*r + r/8 + 18

/-- All small odd composites have already occurred in the prefix. -/
def H2 : Prop :=
  ∀ r m : ℕ, 19 ≤ r → 1 < m → Odd m → ¬ m.Prime →
    m ≤ 2*r + r/8 + 18 → m ∈ terms (3*r)

/-- All primes through half the envelope have occurred as terms. -/
def H3 : Prop :=
  ∀ r p : ℕ, 19 ≤ r → p.Prime → 2*p ≤ 2*r + r/8 + 18 → p ∈ terms (3*r)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a247225_R1.H2 := by
  intro hbound hcover hpr n hn
  by_cases hu : n ≤ 20
  · exact initial n hn hu
  let r := n - 2
  have hr : 19 ≤ r := by omega
  rw [show 3*n-1 = 3*r+5 by omega, a_at_next]
  let l := terms (3*r)
  let x := next l
  change Even x
  by_contra he
  have hodd := Nat.not_even_iff_odd.mp he
  have hpos : x ≠ 0 := by
    intro h
    exact he (h.symm ▸ (show Even (0 : ℕ) from ⟨0,rfl⟩))
  let S := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
    Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1}
  have hs : S.Nonempty := by
    by_contra hempty
    apply hpos
    change sInf S = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hempty]
    simp
  have hx : x ∈ S := Nat.sInf_mem hs
  obtain ⟨hx0, hnew, hg, _⟩ := hx
  have hgt : 1 < x := lt_of_lt_of_le hg (Nat.gcd_le_left _ hx0)
  by_cases hp : x.Prime
  · have hd : Nat.gcd x (l.getD 2 0) = x :=
      (hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ _)).resolve_left (by omega)
    have dvd : x ∣ l.getD 2 0 := hd ▸ Nat.gcd_dvd_right x (l.getD 2 0)
    let k := 3 * (r-1)
    have hl : l = next (terms (k+2)) :: next (terms (k+1)) ::
        next (terms k) :: terms k := by
      change terms (3*r) = _
      rw [show 3*r = k+3 by omega]
      rfl
    have old : l.getD 2 0 ∈ l := by
      rw [hl]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    have hb := hbound (r-1) (by omega)
    rw [a_at_next] at hb
    have prev : l.getD 2 0 = next (terms (3*(r-1))) := by rw [hl]; rfl
    rw [← prev] at hb
    obtain ⟨d,hd'⟩ := dvd
    have ht : 2 ≤ d := by
      by_contra h
      have hle : d ≤ 1 := by omega
      interval_cases d
      · simp at hd'
        exact (Nat.ne_of_gt hb.1) hd'
      · rw [mul_one] at hd'
        exact hnew (hd' ▸ old)
    have hh : 2*x ≤ l.getD 2 0 := by
      rw [hd', mul_comm x d]
      exact Nat.mul_le_mul_right x ht
    have hm : 2*x ≤ 2*r + r/8 + 18 := by omega
    exact hnew (hpr r x hr hp hm)
  · have hb := (hbound r (by omega)).2
    rw [a_at_next] at hb
    exact hnew (hcover r x hr hgt hodd hp hb)

end OMA.R_oeis_a247225_R1_H2_R2
