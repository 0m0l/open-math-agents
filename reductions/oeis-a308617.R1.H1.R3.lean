import OMAReductions.R_oeis_a308617_R1

/-!
# Reduction oeis-a308617.R1.H1.R3 — the e=1 step below the seed bound `3*p`

`OMA.R_oeis_a308617_R1.H1` asks for at most two hits around every seed
`i | lcm(1..p)` with `p`-adic exponent one and label `p`.  This reduction
proves, with no sorry, the whole range `i < 3*p` (in particular the seeds
`i = p` and `i = 2*p`), and leaves as its only hypothesis the *strictly
weaker* statement `H1` about seeds `3*p <= i`:

* `three_hits_seed_ge`: three distinct hits force `3*p <= i` -- the two
  consecutive gaps between three distinct multiples of `p` put the first hit
  above `2*p`, and Bertrand applied to the first and the middle hit puts the
  last hit below twice the first;
* `h1_of_seed_lt_three_p`: consequently the step holds for every seed with
  `i < 3*p`;
* `H2` records that proved range, `H1` is the residual range `3*p <= i`, and
  `main` assembles the step from `H1` alone (`H2` is proved here).

Credit: the `cover`/`hits_ratio` argument is reused from the R1.H1.R2 work;
the `3*p` narrowing and the assembly are new here.
-/

namespace OMA.R_oeis_a308617_R1_H1_R3

open Nat Finset OMA.S_oeis_a308617

theorem mem_win {p i x : ℕ} (h : x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) :
    p ∣ x ∧ a088387 x = p ∧ ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime :=
  (mem_filter.mp h).2

/-- Any `t` between two window members lies in the prime-free interval of one of
them: the two intervals always cover `Icc x y`. -/
theorem cover {i x y t : ℕ} (h1 : x ≤ t) (h2 : t ≤ y) :
    (min i x ≤ t ∧ t ≤ max i x) ∨ (min i y ≤ t ∧ t ≤ max i y) := by
  rcases le_or_gt i x with h | h
  · exact Or.inr ⟨le_trans (min_le_left i y) (h.trans h1), le_trans h2 (le_max_right i y)⟩
  · rcases le_or_gt i y with h' | h'
    · rcases le_or_gt t i with ht | ht
      · exact Or.inl ⟨le_trans (min_le_right i x) h1, le_trans ht (le_max_left i x)⟩
      · exact Or.inr ⟨le_trans (min_le_left i y) (le_of_lt ht), le_trans h2 (le_max_right i y)⟩
    · exact Or.inl ⟨le_trans (min_le_right i x) h1,
        le_trans (le_trans h2 (le_of_lt h')) (le_max_left i x)⟩

/-- No prime lies in the hull of two hits. -/
theorem not_prime_between {i x y : ℕ}
    (fx : ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)
    (fy : ∀ t ∈ Icc (min i y) (max i y), ¬ t.Prime)
    {t : ℕ} (h1 : x ≤ t) (h2 : t ≤ y) : ¬ t.Prime := by
  rcases cover (i := i) (x := x) (y := y) h1 h2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact fx t (mem_Icc.mpr ⟨a, b⟩)
  · exact fy t (mem_Icc.mpr ⟨a, b⟩)

/-- Every hit is at least `2*p`: it is a multiple of `p`, and it cannot be `p`
itself because `p` is prime and lies in its own hull. -/
theorem win_ge_two_p {p i x : ℕ} (hp : p.Prime) (h : x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) : 2 * p ≤ x := by
  obtain ⟨hpdvd, hlab, hfree⟩ := mem_win h
  have hxp : x ≠ p := by
    intro hxp
    exact hfree x (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩) (hxp ▸ hp)
  obtain ⟨k, rfl⟩ := hpdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero, a088387] at hlab
    simp at hlab
    omega
  have hk1 : k ≠ 1 := by
    intro hk
    exact hxp (by rw [hk, Nat.mul_one])
  have hk2 : 2 ≤ k := by omega
  calc 2 * p = p * 2 := by ring
    _ ≤ p * k := Nat.mul_le_mul_left p hk2

/-- **Factor-two normal form** (Bertrand): two distinct hits of one window are
within a factor two of each other. -/
theorem win_ratio {p i x y : ℕ} (hp : p.Prime) (hx : x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) (hy : y ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)))
    (hxy : x < y) : y < 2 * x := by
  obtain ⟨-, -, fx⟩ := mem_win hx
  obtain ⟨-, -, fy⟩ := mem_win hy
  have hp2 : 2 ≤ p := hp.two_le
  have hx0 : x ≠ 0 := by
    obtain ⟨-, hlab, -⟩ := mem_win hx
    rintro rfl
    rw [a088387] at hlab
    simp at hlab
    omega
  by_contra hbad
  have h2 : 2 * x ≤ y := by omega
  obtain ⟨t, htprime, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul x hx0
  exact not_prime_between fx fy (le_of_lt hlt) (hle.trans h2) htprime

/-- Three hits, sorted.  Their two consecutive gaps are each at least `p`, and
Bertrand applied to the middle and to the first shows that the last one is less
than twice the first; hence the first is `> 2*p`. -/
private theorem sorted_three {p i a b c : ℕ} (hp : p.Prime) (hpi : p ∣ i)
    (ha : a ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) (hb : b ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) (hc : c ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)))
    (hab : a < b) (hbc : b < c) : 3 * p ≤ i := by
  by_contra hlt
  have hi3 : i < 3 * p := by omega
  obtain ⟨hpa, -, fa⟩ := mem_win ha
  obtain ⟨hpb, -, fb⟩ := mem_win hb
  obtain ⟨hpc, -, fc⟩ := mem_win hc
  have hp2 : 2 ≤ p := hp.two_le
  have ha2 : 2 * p ≤ a := win_ge_two_p hp ha
  have hb2 : 2 * p ≤ b := win_ge_two_p hp hb
  have hc_np : ¬ c.Prime := by
    intro hcp
    have hpc_eq : p = c := (Nat.prime_dvd_prime_iff_eq hp hcp).mp hpc
    have hc2 : 2 * p ≤ c := win_ge_two_p hp hc
    omega
  have gap_ab : a + p ≤ b := by
    have hd : p ∣ b - a := Nat.dvd_sub hpb hpa
    have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
    have := Nat.le_of_dvd hpos hd
    omega
  have gap_bc : b + p ≤ c := by
    have hd : p ∣ c - b := Nat.dvd_sub hpc hpb
    have hpos : 0 < c - b := Nat.sub_pos_of_lt hbc
    have := Nat.le_of_dvd hpos hd
    omega
  have hcb : c < 2 * b := by
    by_contra hge
    have hge' : 2 * b ≤ c := by omega
    obtain ⟨t, htprime, hbt, h2t⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega : b ≠ 0)
    exact not_prime_between fa fc (by omega) (by omega) htprime
  have hca : c < 2 * a := by
    by_contra hge
    have hge' : 2 * a ≤ c := by omega
    obtain ⟨t, htprime, hat, h2t⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega : a ≠ 0)
    exact not_prime_between fa fc (by omega) (by omega) htprime
  have ha_gt : 2 * p < a := by omega
  have ha3 : 3 * p ≤ a := by
    obtain ⟨k, rfl⟩ := hpa
    have hk : 3 ≤ k := by
      by_contra hk2
      have hk2' : k ≤ 2 := by omega
      have hle : p * k ≤ p * 2 := Nat.mul_le_mul_left p hk2'
      rw [mul_comm p 2] at hle
      omega
    calc 3 * p = p * 3 := by ring
      _ ≤ p * k := Nat.mul_le_mul_left p hk
  have hi2 : i ≤ 2 * p := by
    obtain ⟨k, rfl⟩ := hpi
    have hk : k < 3 := by
      rw [mul_comm 3 p] at hi3
      exact (Nat.mul_lt_mul_left hp.pos).mp hi3
    have hk2 : k ≤ 2 := by omega
    calc p * k ≤ p * 2 := Nat.mul_le_mul_left p hk2
      _ = 2 * p := by ring
  have hc2i : c ≤ 2 * i := (mem_Icc.mp (mem_filter.mp hc).1).2
  omega

/-- **Narrowing.** Three distinct hits force `3*p <= i`.  Equivalently, for
every seed with `i < 3*p` (in particular `i = p` and `i = 2*p`) the step holds
unconditionally. -/
theorem three_hits_seed_ge {p i x y z : ℕ} (hp : p.Prime) (hpi : p ∣ i)
    (hx : x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) (hy : y ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))) (hz : z ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 * p ≤ i := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact sorted_three hp hpi hx hy hz h1 h3
  · exact sorted_three hp hpi hx hz hy h2 h3
  · exact sorted_three hp hpi hz hx hy h2 h1
  · exact sorted_three hp hpi hz hx hy h2 h1
  · exact sorted_three hp hpi hy hx hz h1 h2
  · exact sorted_three hp hpi hz hy hx h3 h1
  · exact sorted_three hp hpi hy hz hx h3 h2
  · exact sorted_three hp hpi hz hy hx h3 h1

/-- The step for the seeds `i < 3*p` (the divisor form of `three_hits_seed_ge`). -/
theorem h1_of_seed_lt_three_p (p : ℕ) (hp : p.Prime) (i : ℕ)
    (hpi : p ∣ i) (hlt : i < 3 * p) : (((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))).card ≤ 2 := by
  by_contra h
  have h2 : 2 < (((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))).card := by omega
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h2
  exact absurd (three_hits_seed_ge hp hpi hx hy hz hxy hxz hyz) (by omega)

/-- The proved range: the step for every seed `i < 3*p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p → i < 3 * p → (((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))).card ≤ 2

/-- The residual range: the step for every seed `3*p <= i`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p → 3 * p ≤ i → (((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))).card ≤ 2

theorem h2 : H2 := by
  intro p hp _h8 i _hi hfac _hlab hlt
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [Nat.factorization_zero] at hfac
    exact Nat.one_ne_zero hfac.symm
  have hpi : p ∣ i := by
    have h := (hp.pow_dvd_iff_le_factorization hi0).mpr (by rw [hfac])
    simpa using h
  exact h1_of_seed_lt_three_p p hp i hpi hlt

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1.H1 := by
  intro h1 h2 p hp h8 i hi hfac hlab
  by_cases hlt : i < 3 * p
  · exact h2 p hp h8 i hi hfac hlab hlt
  · exact h1 p hp h8 i hi hfac hlab (by omega)

end OMA.R_oeis_a308617_R1_H1_R3
