import OMAReductions.R_oeis_a367750_R1

/-!
Surjectivity for A367750 follows from prime coverage and recurrence of the
least unused multiple rule for primes already seen. Each time the rule
outputs the least unused multiple of p, the next such minimum increases.
This argument requires neither injectivity nor the ordering of prime terms.
-/

namespace OMA.R_oeis_a367750_R1_H2_R2
open OMA.S_oeis_a367750

/-- Each prime eventually appears. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ i : ℕ, 1 ≤ i ∧ a i = p

/-- For each prime already seen, arbitrarily late outputs equal its
least unused multiple. The rule need not have selected p uniquely. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ i : ℕ, 1 ≤ i ∧ a i = p) →
    ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ next (terms n) = lnm (terms n) p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L12-L18 (via LTS Wiki)
lemma member_le_sum (l : List ℕ) {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · have hle := ih h; simp only [List.sum_cons]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L20-L27 (via LTS Wiki)
lemma least_novel_spec (l : List ℕ) {p : ℕ} (hp : 0 < p) :
    0 < lnm l p ∧ p ∣ lnm l p ∧ lnm l p ∉ l := by
  apply Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l})
  refine ⟨p * (l.sum + 1), by positivity, dvd_mul_right _ _, ?_⟩
  intro h
  have hm := member_le_sum l h
  have hlt := Nat.mul_le_mul_right (l.sum + 1) hp
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L29-L33 (via LTS Wiki)
lemma least_novel_prior (l : List ℕ) {p m : ℕ}
    (hm : 0 < m) (hd : p ∣ m) (hlt : m < lnm l p) : m ∈ l := by
  by_contra habs
  have hmin : lnm l p ≤ m := Nat.sInf_le (show m ∈ {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l} from ⟨hm, hd, habs⟩)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L45-L48 (via LTS Wiki)
lemma length_terms (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L50-L50 (via LTS Wiki)
lemma a_one : a 1 = 1 := by rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L52-L57 (via LTS Wiki)
lemma next_eq_a (k : ℕ) : a (k+3) = next (terms k) := by
  unfold a
  rw [show k+3-1=k+2 by omega, terms, terms, List.reverse_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [length_terms])]
  rw [List.getElem?_append_right (by simp [length_terms])]
  simp [length_terms]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L69-L89 (via LTS Wiki)
lemma mem_terms_iff {k x : ℕ} : x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+2 ∧ a j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have hh : x=2 ∨ x=1 := by simpa [terms] using h
      rcases hh with rfl | rfl
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨j,hj,hj',h⟩
      interval_cases j <;> subst x <;> decide
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← next_eq_a]
    constructor
    · rintro (rfl | ⟨j,hj,hk,h⟩)
      · exact ⟨k+3,by omega,by omega,rfl⟩
      · exact ⟨j,hj,by omega,h⟩
    · rintro ⟨j,hj,hk,h⟩
      by_cases he : j = k+3
      · subst j; exact Or.inl h.symm
      · exact Or.inr ⟨j,hj,by omega,h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a367750.R2.lean#L201-L203 (via LTS Wiki)
lemma mem_prior_terms {u v x : ℕ} (huv : u ≤ v) (h : x ∈ terms u) : x ∈ terms v := by
  obtain ⟨j,hj,hju,he⟩ := mem_terms_iff.mp h
  exact mem_terms_iff.mpr ⟨j,hj,by omega,he⟩

lemma minimum_unbounded {p : ℕ} (hp : p.Prime)
    (hits : ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ next (terms n) = lnm (terms n) p)
    (k : ℕ) : ∃ n : ℕ, k < lnm (terms n) p := by
  induction k with
  | zero => exact ⟨0, (least_novel_spec _ hp.pos).1⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hij, hit⟩ := hits i
    refine ⟨j + 1, ?_⟩
    obtain ⟨pos, div, fresh⟩ := least_novel_spec (terms (j + 1)) hp.pos
    have step : lnm (terms j) p < lnm (terms (j + 1)) p := by
      rcases lt_trichotomy (lnm (terms j) p) (lnm (terms (j + 1)) p) with h | h | h
      · exact h
      · exact (fresh (by rw [← h, terms, hit]; exact List.mem_cons_self)).elim
      · exact (fresh (List.mem_cons_of_mem _ (least_novel_prior _ pos div h))).elim
    have mono : lnm (terms i) p ≤ lnm (terms j) p := by
      obtain ⟨posj, divj, freshj⟩ := least_novel_spec (terms j) hp.pos
      exact le_of_not_gt fun h => freshj (mem_prior_terms hij (least_novel_prior _ posj divj h))
    omega

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1.H2 := by
  intro primes recur k hk
  by_cases h : k = 1
  · exact ⟨1, le_rfl, a_one.trans h.symm⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨n, hn⟩ := minimum_unbounded hp (recur p hp (primes p hp)) k
  obtain ⟨i, hi, _, he⟩ := mem_terms_iff.mp (least_novel_prior (terms n) hk hd hn)
  exact ⟨i, hi, he⟩

end OMA.R_oeis_a367750_R1_H2_R2
