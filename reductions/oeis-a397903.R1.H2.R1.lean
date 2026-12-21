import OMAReductions.R_oeis_a397903_R1

/-!
# A397903 and verified prime gaps

Every even remainder from 32 to 1508 has two distinct admissible odd
prime summands. A prime within 1476 of a point 32 below the desired
sum leaves a remainder in that interval. Beyond 3016, this third
prime is larger than either summand.

The bounded prime-window hypothesis expresses the consequence of the
prime-gap computation of Oliveira e Silva, Herzog and Pardi, Table 8.
The kernel checks the transfer separately from that published computation.
The remaining two hypotheses separate the range up to the usual analytic
ternary Goldbach threshold from the range above it.
-/

namespace OMA.R_oeis_a397903_R1_H2_R1

open OMA.S_oeis_a397903 ParallelA397903 Finset

private theorem admissible {q : ℕ} (h : RecursivePrime q) (large : 2 < q) :
    (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q :=
  ⟨(decomposition_facts.1 q).mp h, large⟩

private theorem count_transfer (n : ℕ)
    (many : 12 * n < ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧
        p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧
        (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)).card) :
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = n ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q := by
  classical
  let R := Finset.range n
  let E : Finset ℕ := {11, 13, 23}
  let pairs (f g h : ℕ → ℕ × ℕ) := (R.image f ∪ R.image g) ∪ R.image h
  let equal := pairs (fun a => (a, a)) (fun a => (a, n - 2 * a)) (fun b => (n - 2 * b, b))
  let fixed (z : ℕ) := pairs (fun b => (z, b)) (fun a => (a, z)) (fun a => (a, n - z - a))
  let bad := equal ∪ E.biUnion fixed
  have pairCard (f g h : ℕ → ℕ × ℕ) : (pairs f g h).card ≤ 3 * n := by
    have F : (R.image f).card ≤ n := Finset.card_image_le.trans_eq (Finset.card_range n)
    have G : (R.image g).card ≤ n := Finset.card_image_le.trans_eq (Finset.card_range n)
    have H : (R.image h).card ≤ n := Finset.card_image_le.trans_eq (Finset.card_range n)
    have fst := Finset.card_union_le (R.image f) (R.image g)
    have snd := Finset.card_union_le (R.image f ∪ R.image g) (R.image h)
    change ((R.image f ∪ R.image g) ∪ R.image h).card ≤ 3 * n
    omega
  have fixedCap : (E.biUnion fixed).card ≤ 9 * n := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ z ∈ E, 3 * n := Finset.sum_le_sum fun z _ => pairCard _ _ _
      _ = 9 * n := by
        rw [Finset.sum_const, nsmul_eq_mul, show E.card = 3 by decide]
        omega
  have cap : bad.card ≤ 12 * n := by
    have h := Finset.card_union_le equal (E.biUnion fixed)
    have q : equal.card ≤ 3 * n := pairCard _ _ _
    change (equal ∪ E.biUnion fixed).card ≤ 12 * n
    omega
  let all := (R ×ˢ R).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧
    p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧
    (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)
  have one : ∃ t ∈ all, t ∉ bad := by
    by_contra! h
    exact (not_lt_of_ge ((Finset.card_le_card h).trans cap)) many
  obtain ⟨⟨a, b⟩, ht, absent⟩ := one
  obtain ⟨range, total, pa, la, pb, lb, pc, lc⟩ := Finset.mem_filter.mp ht
  obtain ⟨ar, br⟩ := Finset.mem_product.mp range
  let c := n - a - b
  have sum : a + b + c = n := by dsimp [c]; omega
  have avoidPair : (a, b) ∉ equal := fun e => absent (Finset.mem_union_left _ e)
  have avoidFixed (z : ℕ) (hz : z ∈ E) : (a, b) ∉ fixed z :=
    fun hit => absent (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨z, hz, hit⟩))
  have ab : a ≠ b := by
    rintro rfl
    apply avoidPair
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun a => (a, a)) ar))
  have ac : a ≠ c := by
    intro eq
    apply avoidPair
    have he : b = n - 2 * a := by omega
    rw [he]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => (a, n - 2 * a)) ar))
  have bc : b ≠ c := by
    intro eq
    apply avoidPair
    have he : a = n - 2 * b := by omega
    rw [he]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun b => (n - 2 * b, b)) br)
  have aok : a ∉ E := by
    intro ea
    exact avoidFixed a ea (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun b => (a, b)) br)))
  have bok : b ∉ E := by
    intro eb
    exact avoidFixed b eb (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => (a, b)) ar)))
  have cok : c ∉ E := by
    intro ec
    apply avoidFixed c ec
    have he : n - c - a = b := by omega
    have hit := Finset.mem_image_of_mem (fun a => (a, n - c - a)) ar
    rw [he] at hit
    exact Finset.mem_union_right _ hit
  have accepted (q : ℕ) (prime : q.Prime) (low : 2 < q) (out : q ∉ E) :
      (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q := by
    simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at out
    exact ⟨⟨prime, out.1, out.2.1, out.2.2⟩, low⟩
  let s : Finset ℕ := {a, b, c}
  refine ⟨s, ?_, ?_, ?_⟩
  · simp [s, ab, ac, bc]
  · rw [show s = insert a (insert b {c}) from rfl, Finset.sum_insert, Finset.sum_insert]
    · simpa only [Finset.sum_singleton, id_eq, ← add_assoc] using sum
    · simp [bc]
    · simp [ab, ac]
  · intro q hq
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ha | hb | hc
    · subst q
      exact accepted a pa la aok
    · subst q
      exact accepted b pb lb bok
    · subst q
      exact accepted c pc lc cok

/-- The small prime cases and the even remainders for the prime-window argument. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 23 < p → p < 3017 →
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = p ∧ ∀ q ∈ s, RecursivePrime q ∧ 2 < q) ∧
  (∀ e : ℕ, 32 ≤ e → e ≤ 1508 → e % 2 = 0 →
    ∃ a b : ℕ, 2 < a ∧ a < b ∧ a + b = e ∧ RecursivePrime a ∧ RecursivePrime b)

/-- An interval form of the published prime-gap bound. -/
def H2 : Prop :=
  ∀ x : ℕ, 2985 ≤ x → x ≤ 4 * 10 ^ 18 - 32 →
    ∃ q : ℕ, q.Prime ∧ q ≤ x ∧ x - q ≤ 1476

/-- The remaining finite interval. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 4 * 10 ^ 18 < p → p ≤ 10 ^ 27 → p % 3 = 2 →
    ∃ s : Finset ℕ, s.card = 3 ∧ s.sum id = p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

/-- An unweighted consequence of Helfgott, Ternary Goldbach, Section 7.4.
For odd n at least 10^27 his weighted count is at least 0.000422 n^2.
The weights have magnitude at most 2 (log n)^3, at most 432 sqrt n.
This already gives more than 12 n ordered representations. -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → 10 ^ 27 < n →
    12 * n < ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧
        p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧
        (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a397903_R1.H2 := by
  intro finite gap middle tail p hp hp23 hp3
  by_cases small : p < 3017
  · obtain ⟨s, card, sum, members⟩ := finite.1 p hp hp23 small
    exact ⟨s, card, sum, fun q hq => admissible (members q hq).1 (members q hq).2⟩
  by_cases bounded : p ≤ 4 * 10 ^ 18
  · obtain ⟨q, hq, order, close⟩ := gap (p - 32) (by omega) (by omega)
    have hqbig : 1508 < q := by omega
    have pamb : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have qamb : q % 2 = 1 := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
    obtain ⟨a, b, low, ab, sum, ha, hb⟩ := finite.2 (p - q) (by omega) (by omega) (by omega)
    have bq : b < q := by omega
    have aq : a < q := ab.trans bq
    have hqr : RecursivePrime q := (decomposition_facts.1 q).mpr
      ⟨hq, by omega, by omega, by omega⟩
    let s : Finset ℕ := {a, b, q}
    refine ⟨s, ?_, ?_, ?_⟩
    · simp [s, ab.ne, aq.ne, bq.ne]
    · rw [show s = insert a (insert b {q}) from rfl, Finset.sum_insert, Finset.sum_insert]
      · simp only [Finset.sum_singleton, id_eq]
        omega
      · simp [bq.ne]
      · simp [ab.ne, aq.ne]
    · intro t ht
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact admissible ha low
      · exact admissible hb (by omega)
      · exact admissible hqr (by omega)
  by_cases large : p ≤ 10 ^ 27
  · exact middle p hp (lt_of_not_ge bounded) large hp3
  · exact count_transfer p (tail p (hp.odd_of_ne_two (by omega)) (lt_of_not_ge large))

end OMA.R_oeis_a397903_R1_H2_R1
