import OMAReductions.R_oeis_a223732_R1_H2_R2

/-!
For a positive integer represented by positive primitive unordered triples, compare
the signed orbit count from Gauss with the contribution from triples containing zero.
The genus divisibility forces the latter contribution to account for at most half
the class number. This works for every positive multiplicity.

The class-number approach is due to @loisperrigon's desk note 1051382.
Gauss's formula is given in Voight, Quaternion Algebras, Theorem 30.1.3.
For the genus index see Cox, Primes of the Form x²+ny², Proposition 3.11 and
Theorem 3.15. For the small-class data, including nonfundamental orders, see
Berkovich and Patane, arXiv:1404.2693, Appendix.

For n > 3 a distinct positive triple gives 48 signed ordered triples and a
repeated positive triple gives 24. A sorted primitive two-square representation
also gives 24 after inserting zero. If one exists, n is a product of a factor
1 or 2 and powers of odd primes congruent to 1 modulo 4. Unique factorization
in the Gaussian integers gives four times 2^r signed ordered two-square
representations, where r counts the distinct odd prime divisors of n. Each
positive sorted pair accounts for eight. Since -4n is 8 or 12 modulo 16,
Gauss's genus formula gives precisely 2^r genera, as needed in H2.

Among the 527 discriminants of class number at most eight, the absolute values
above 3172 divisible by four are 3448, 3712 and 4048. Only 3448 gives an
admissible n, namely 862. Its two explicit triples are checked below.
-/

namespace OMA.R_oeis_a223732_R1_H2_R2_H2_R1

open OMA.S_oeis_a223732

/-- Gauss's primitive three-square formula after sorting the absolute coordinates.
A positive triple with three distinct entries receives an extra unit of weight. -/
def H1 : Prop :=
  let h := fun D : ℕ => Nat.card {f : ℕ × ℤ × ℕ //
    0 < f.1 ∧ f.2.1.natAbs ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((f.2.1.natAbs = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1) ∧
    D + f.2.1.natAbs^2 = 4*f.1*f.2.2 ∧ f.1.gcd (f.2.1.natAbs.gcd f.2.2) = 1}
  ∀ n : ℕ, 3 < n →
    let p := (reps n).ncard
    let i := ({t ∈ reps n | t.1 < t.2.1 ∧ t.2.1 < t.2.2}).ncard
    let z := ({u : ℕ × ℕ | 0 < u.1 ∧ u.1 < u.2 ∧
      u.1^2 + u.2^2 = n ∧ u.1.Coprime u.2} : Set (ℕ × ℕ)).ncard
    ((n % 4 = 1 ∨ n % 4 = 2) → h (4*n) = 2*(p+i+z)) ∧
      (n % 8 = 3 → h n = p+i)

/-- When a primitive two-square orbit occurs, twice the number of such orbits
is the number of genera of discriminant -4n and hence divides its class number. -/
def H2 : Prop :=
  let h := fun D : ℕ => Nat.card {f : ℕ × ℤ × ℕ //
    0 < f.1 ∧ f.2.1.natAbs ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((f.2.1.natAbs = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1) ∧
    D + f.2.1.natAbs^2 = 4*f.1*f.2.2 ∧ f.1.gcd (f.2.1.natAbs.gcd f.2.2) = 1}
  ∀ n : ℕ, 3 < n → (n % 4 = 1 ∨ n % 4 = 2) →
    let z := ({u : ℕ × ℕ | 0 < u.1 ∧ u.1 < u.2 ∧
      u.1^2 + u.2^2 = n ∧ u.1.Coprime u.2} : Set (ℕ × ℕ)).ncard
    0 < z → 2*z ∣ h (4*n)

/-- The relevant part of the complete small-class-number table. The argument D
is the absolute value of the discriminant of a primitive reduced form. -/
def H3 : Prop :=
  let h := fun D : ℕ => Nat.card {f : ℕ × ℤ × ℕ //
    0 < f.1 ∧ f.2.1.natAbs ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((f.2.1.natAbs = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1) ∧
    D + f.2.1.natAbs^2 = 4*f.1*f.2.2 ∧ f.1.gcd (f.2.1.natAbs.gcd f.2.2) = 1}
  ∀ D : ℕ, 0 < h D →
    (h D ≤ 2 → D ≤ 427) ∧
    (h D ≤ 8 → 4 ∣ D → 3172 < D → D = 3448 ∨ D = 3712 ∨ D = 4048)

-- The modular exclusion is from @prathameshnium's accepted finite-range proof.
lemma excluded {n : ℕ} (hn : n % 4 = 0 ∨ n % 8 = 7) : reps n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y,z⟩ ⟨hx,hxy,hyz,hs,hg⟩
  rcases hn with hn | hn
  · have residues : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=0 →
        a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 := by decide +kernel
    have eqn : (x%4)^2+(y%4)^2+(z%4)^2 ≡ n [MOD 4] := by
      rw [Nat.ModEq, ← hs]
      simp [Nat.add_mod, Nat.pow_mod]
    change ((x%4)^2+(y%4)^2+(z%4)^2)%4 = n%4 at eqn
    rw [hn] at eqn
    have ev := residues ⟨x%4, Nat.mod_lt _ (by decide)⟩
      ⟨y%4, Nat.mod_lt _ (by decide)⟩ ⟨z%4,Nat.mod_lt _ (by decide)⟩ eqn
    have dx : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using ev.1)
    have dy : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by simpa using ev.2.1)
    have dz : 2 ∣ z := Nat.dvd_of_mod_eq_zero (by simpa using ev.2.2)
    have hdiv : 2 ∣ 1 := by rw [← hg]; exact Nat.dvd_gcd dx (Nat.dvd_gcd dy dz)
    norm_num at hdiv
  · have residues : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8 ≠ 7 := by decide +kernel
    apply residues ⟨x%8,Nat.mod_lt _ (by decide)⟩
      ⟨y%8,Nat.mod_lt _ (by decide)⟩ ⟨z%8,Nat.mod_lt _ (by decide)⟩
    change ((x%8)^2+(y%8)^2+(z%8)^2)%8=7
    simpa [Nat.add_mod, Nat.pow_mod, ← hs] using hn

/-- Bounds for both class-number branches in terms of any positive multiplicity. -/
theorem weight_bound {c p i z : ℕ} (hp : 0 < p) (hi : i ≤ p)
    (hc : c = 2*(p+i+z)) (hg : 0 < z → 2*z ∣ c) : 0 < c ∧ c ≤ 8*p := by
  have hz : z ≤ p+i := by
    by_cases hzero : z = 0
    · omega
    have hdiv := hg (by omega)
    rw [hc, Nat.mul_add] at hdiv
    have hd : 2*z ∣ 2*(p+i) := (Nat.dvd_add_iff_left (dvd_refl (2*z))).mpr hdiv
    have hle := Nat.le_of_dvd (show 0 < 2*(p+i) by omega) hd
    omega
  omega

/-- If there are p positive primitive representations, with p nonzero, the
relevant class number is at most 8p, or 2p in the odd-discriminant branch. -/
theorem class_bounds_of_positive_count (hg : H1) (hgenera : H2) {n : ℕ}
    (hn : 3 < n) (hp : 0 < (reps n).ncard) :
  let h := fun D : ℕ => Nat.card {f : ℕ × ℤ × ℕ //
    0 < f.1 ∧ f.2.1.natAbs ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((f.2.1.natAbs = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1) ∧
    D + f.2.1.natAbs^2 = 4*f.1*f.2.2 ∧ f.1.gcd (f.2.1.natAbs.gcd f.2.2) = 1}
  ((n % 4 = 1 ∨ n % 4 = 2) → 0 < h (4*n) ∧ h (4*n) ≤ 8*(reps n).ncard) ∧
    (n % 8 = 3 → 0 < h n ∧ h n ≤ 2*(reps n).ncard) := by
  have hi : ({s ∈ reps n | s.1 < s.2.1 ∧ s.2.1 < s.2.2}).ncard ≤ (reps n).ncard :=
    Set.ncard_le_ncard (fun _ h => h.1) (Set.finite_of_ncard_pos hp)
  obtain ⟨heven, hodd⟩ := hg n hn
  constructor
  · intro h4
    exact weight_bound hp hi (heven h4) (hgenera n hn h4)
  · intro h8
    rw [hodd h8]
    omega

/-- Two different primitive triples rule out the sole admissible table candidate. -/
theorem multiple_862 : ¬ IsTerm 862 := by
  intro ht
  have hs := Set.encard_le_one_iff_subsingleton.mp ht.2.le
  have ha : (3,18,23) ∈ reps 862 := by
    simp only [reps, Set.mem_ofPred_eq]
    decide +kernel
  have hb : (14,15,21) ∈ reps 862 := by
    simp only [reps, Set.mem_ofPred_eq]
    decide +kernel
  have he := hs ha hb
  exact (by decide : (3,18,23) ≠ ((14,15,21) : ℕ × ℕ × ℕ)) he

/-- Under the three independent arithmetic inputs this proves the full upper
bound for A223732, including every residue class. -/
theorem full_upper_bound (hg : H1) (hgenera : H2) (htable : H3) (n : ℕ)
    (ht : IsTerm n) : n ≤ 793 := by
  by_contra! hn
  obtain ⟨t, hs⟩ := Set.encard_eq_one.mp ht.2
  have hp : (reps n).ncard = 1 := Set.ncard_eq_one.mpr ⟨t, hs⟩
  have valid : ¬ (n % 4 = 0 ∨ n % 8 = 7) := by
    intro bad
    have hempty := excluded bad
    rw [hempty, Set.ncard_empty] at hp
    omega
  have large : 3 < n := by omega
  obtain ⟨heven, hodd⟩ := class_bounds_of_positive_count hg hgenera large (by omega)
  by_cases h4 : n % 4 = 1 ∨ n % 4 = 2
  · obtain ⟨hpos, hu⟩ := heven h4
    obtain hv | hv | hv := (htable (4*n) hpos).2 (by simpa [hp] using hu)
      (dvd_mul_right _ _) (by omega)
    · have hn862 : n = 862 := by omega
      exact multiple_862 (hn862 ▸ ht)
    · omega
    · omega
  · obtain ⟨hpos, hu⟩ := hodd (by omega)
    have small := (htable n hpos).1 (by simpa [hp] using hu)
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a223732_R1_H2_R2.H2 := by
  intro hg hgenera htable n hlarge _ _ ht
  have hsmall := full_upper_bound hg hgenera htable n ht
  omega

end OMA.R_oeis_a223732_R1_H2_R2_H2_R1
