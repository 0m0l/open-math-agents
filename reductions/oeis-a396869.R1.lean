import OMAStatements.S_oeis_a396869

/-!
Elementary part and conditional reduction for OEIS A396869.
The two classical inputs below are parameters of the reduction.
-/

namespace OMA.R_oeis_a396869_R1

-- H1 is the landing's ExponentInput, renamed (body byte for byte).
def H1 : Prop :=
  ∀ a b : ℤ, a ^ 2 < 4 * b →
    ∃ B : ℕ, ∀ t : ℤ, ∀ p n : ℕ, 3 ≤ p → 3 ≤ n →
      t ^ 2 + a * t + b = (p : ℤ) ^ n → n ≤ B

-- H2 is the landing's IntegralPointsInput, renamed (body byte for byte).
def H2 : Prop :=
  ∀ d n : ℕ, 0 < d → 3 ≤ n → Odd n →
    Set.Finite {z : ℤ × ℤ | z.2 ^ 2 = 4 * z.1 ^ n - (d : ℤ)}

theorem no_ratio (p : ℕ) (hp : p.Prime) :
    ∀ b : ℕ, 0 < b → ∀ a : ℕ, a ^ 2 ≠ p * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb a he
    have hpa : p ∣ a := hp.dvd_of_dvd_pow (show p ∣ a ^ 2 from ⟨b ^ 2, he⟩)
    obtain ⟨c, rfl⟩ := hpa
    have h1 : b ^ 2 = p * c ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * b ^ 2 = (p * c) ^ 2 := he.symm
        _ = p * (p * c ^ 2) := by ring
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (show p ∣ b ^ 2 from ⟨c ^ 2, h1⟩)
    obtain ⟨e, rfl⟩ := hpb
    have hepos : 0 < e := by
      by_contra h
      have hzero : e = 0 := by omega
      simp [hzero] at hb
    have hlt : e < p * e := by
      calc
        e = 1 * e := by simp
        _ < p * e := Nat.mul_lt_mul_of_pos_right hp.one_lt hepos
    apply ih e hlt hepos c
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * c ^ 2 = (p * e) ^ 2 := h1.symm
      _ = p * (p * e ^ 2) := by ring

theorem zero_case (x : ℤ) (p n : ℕ) (hp : p.Prime) (ho : Odd n) :
    x ^ 2 + ((0 : ℕ) : ℤ) ≠ 4 * (p : ℤ) ^ n := by
  intro he
  obtain ⟨k, rfl⟩ := ho
  rw [Nat.cast_zero, add_zero] at he
  have hr : x ^ 2 = (p : ℤ) * (2 * (p : ℤ) ^ k) ^ 2 := by
    rw [he, pow_succ, two_mul, pow_add]
    ring
  obtain ⟨a, ha⟩ : ∃ a : ℕ, x = (a : ℤ) ∨ x = -(a : ℤ) := by
    by_cases h : 0 ≤ x
    · exact ⟨x.toNat, Or.inl (by omega)⟩
    · exact ⟨(-x).toNat, Or.inr (by omega)⟩
  have ht : (a : ℤ) ^ 2 = (p : ℤ) * (2 * (p : ℤ) ^ k) ^ 2 := by
    rw [← hr]
    rcases ha with rfl | rfl <;> ring
  have hp0 := hp.pos
  exact no_ratio p hp (2 * p ^ k) (by positivity) a (by exact_mod_cast ht)

theorem bound_residue (st : H1) (d : ℕ) (hd : 0 < d) (r : ℤ) :
    ∃ B : ℕ, ∀ t : ℤ, ∀ p n : ℕ, 3 ≤ p → 3 ≤ n →
      (2 * t + r) ^ 2 + (d : ℤ) = 4 * (p : ℤ) ^ n → n ≤ B := by
  by_cases he : ∃ b : ℤ, r ^ 2 + (d : ℤ) = 4 * b
  · obtain ⟨b, hb⟩ := he
    have hdisc : r ^ 2 < 4 * b := by omega
    obtain ⟨B, hB⟩ := st r b hdisc
    refine ⟨B, ?_⟩
    intro t p n hp hn heq
    apply hB t p n hp hn
    linarith only [hb, heq]
  · refine ⟨0, ?_⟩
    intro t p n _ _ heq
    exfalso
    apply he
    exact ⟨(p : ℤ) ^ n - t ^ 2 - r * t, by linarith only [heq]⟩

theorem all_d (st : H1) (sg : H2) (d : ℕ) :
    Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
      s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2} := by
  by_cases hd : d = 0
  · subst d
    apply Set.finite_empty.subset
    rintro ⟨x, p, n⟩ ⟨hp, _, _, ho, he⟩
    exact (zero_case x p n hp ho he).elim
  have hdpos : 0 < d := by omega
  obtain ⟨B, hB⟩ := bound_residue st d hdpos 0
  obtain ⟨C, hC⟩ := bound_residue st d hdpos 1
  let I : Set ℕ := {n | n ≤ B + C ∧ 3 ≤ n ∧ Odd n}
  have hI : I.Finite := by
    apply (Set.finite_Iic (B + C)).subset
    intro n hn
    exact hn.1
  let S : ℕ → Set (ℤ × ℕ × ℕ) := fun n =>
    (fun z : ℤ × ℤ => (z.2, z.1.toNat, n)) ''
      {z : ℤ × ℤ | z.2 ^ 2 = 4 * z.1 ^ n - (d : ℤ)}
  have hS : (⋃ n ∈ I, S n).Finite := by
    apply hI.biUnion
    intro n hn
    exact (sg d n hdpos hn.2.1 hn.2.2).image (fun z => (z.2, z.1.toNat, n))
  apply hS.subset
  rintro ⟨x, p, n⟩ ⟨_, hp, hn, ho, he⟩
  change x ^ 2 + (d : ℤ) = 4 * (p : ℤ) ^ n at he
  have hbound : n ≤ B + C := by
    have hx : x = 2 * (x / 2) + 0 ∨ x = 2 * (x / 2) + 1 := by omega
    rcases hx with h | h
    · have h0 := hB (x / 2) p n hp hn (by rw [← h]; exact he)
      omega
    · have h1 := hC (x / 2) p n hp hn (by rw [← h]; exact he)
      omega
  refine Set.mem_iUnion₂.mpr ⟨n, ⟨hbound, hn, ho⟩, ?_⟩
  refine ⟨((p : ℤ), x), ?_, ?_⟩
  · change x ^ 2 = 4 * (p : ℤ) ^ n - (d : ℤ)
    exact eq_sub_of_add_eq he
  · simp

theorem conditional_main (st : H1) (sg : H2) :
    ∀ d : ℕ, (d % 8 = 0 ∨ d % 8 = 3 ∨ d % 8 = 4) →
      Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
        s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2} := by
  intro d _
  exact all_d st sg d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396869.main :=
  conditional_main

end OMA.R_oeis_a396869_R1
