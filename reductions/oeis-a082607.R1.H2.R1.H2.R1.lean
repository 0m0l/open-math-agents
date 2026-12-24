import OMAReductions.R_oeis_a082607_R1_H2_R1

/-!
A matching obstruction to quick returns after a drop in A082607.
Credit: @qtyan0721. This develops the finite-neighbor observation of
@RiverMint78 used by @shika198610 in #181102. At the first visit to x, each
earlier neighbor z has its own successor in (1,x]. A deficient set of rows
therefore prevents a large upward jump at x. A pair of rows whose only
possible successor is x suffices. We charge two kinds of return to the same
exceptional set, with no double counting across the two positions.
-/
namespace OMA.R_oeis_a082607_R1_H2_R1_H2_R1
open OMA.S_oeis_a082607

/-- A finite arithmetic question at each scale. Outside at most R exceptions,
some set F of cheap neighbors has fewer than |F| possible successors in (1,x].
There is no walk or ordering hypothesis here. -/
def H1 : Prop := ∃ L : ℕ, ∀ R : ℕ, L ≤ R → ∃ E : Finset ℕ, E.card ≤ R ∧
  ∀ x : ℕ, 0 < x → x ≤ 4*R^3 → (∃ v b : ℕ, x*v = b^2+1) → x ∉ E →
    ∃ F G : Finset ℕ, G.card < F.card ∧ ∀ z ∈ F,
      z ≠ x ∧ z ≤ 2*R*x ∧ (∃ t : ℕ, z*x = t^2+1) ∧
        ∀ d : ℕ, 1 < d → d ≤ x → (∃ t : ℕ, d*z = t^2+1) → d ∈ G

/-- A recurrence question. Each sufficiently large exposed center has many
high neighbors on the walk with a high term two or three steps later.
No restriction is imposed on the intervening choice, or on when the center
itself is visited. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∃ M : ℕ, ∀ y : ℕ, M ≤ y →
  InA008784 y → (∃ n u : ℕ, a n*y = u^2+1) →
    ∃ R : ℕ, R^2 ≤ y ∧ y ≤ 2*R^2 ∧ ∃ S : Finset ℕ, R < S.card ∧ ∀ i ∈ S,
      2*R^2 < a i ∧ (∃ s : ℕ, a i*y = s^2+1) ∧
        (4*R^3 < a (i+2) ∨ 8*R^4 < a (i+3))

theorem term_pos {a : ℕ → ℕ} (ha : IsA082607 a) (i : ℕ) : 0 < a i := by
  obtain ⟨t, ht⟩ := (ha.2 i).1.2
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at ht
  omega

/-- The deficiency test is unconditional. A large jump requires an injection
from every collection F of cheaper neighbors into its successor options G. -/
theorem row_bound {a : ℕ → ℕ} (ha : IsA082607 a) {n T : ℕ}
    (jump : T < a (n+1)) {F G : Finset ℕ}
    (rows : ∀ z ∈ F, z ≠ a n ∧ z ≤ T ∧ (∃ t : ℕ, z*a n = t^2+1) ∧
      ∀ d : ℕ, 1 < d → d ≤ a n → (∃ t : ℕ, d*z = t^2+1) → d ∈ G) :
    F.card ≤ G.card := by
  classical
  have inj := OMA.R_oeis_a082607_R1_H2_R1.injective_walk ha
  let idx := Function.invFun a
  have left : ∀ j, idx (a j) = j := Function.leftInverse_invFun inj
  let f := fun z => a (idx z + 1)
  have info : ∀ z ∈ F, f z ∈ G ∧ a (idx z) = z := by
    intro z hz
    obtain ⟨ne, small, edge, choices⟩ := rows z hz
    have old : ∃ j < n, a j = z := by
      by_contra! never
      have fresh : ∀ j ≤ n, a j ≠ z := by
        intro j hj
        rcases hj.eq_or_lt with rfl | lt
        · exact Ne.symm ne
        · exact never j lt
      exact (not_lt_of_ge ((ha.2 n).2 ⟨fresh, edge⟩)) (lt_of_le_of_lt small jump)
    obtain ⟨j, hj, rfl⟩ := old
    unfold f
    rw [left]
    refine ⟨choices _ ?_ ?_ (ha.2 j).1.2, rfl⟩
    · have hpos := term_pos ha (j+1)
      have hn := (ha.2 j).1.1 0 (Nat.zero_le j)
      rw [ha.1] at hn
      omega
    · apply (ha.2 j).2
      refine ⟨fun i hi h => ?_, ?_⟩
      · have := inj h
        omega
      · obtain ⟨s, hs⟩ := edge
        exact ⟨s, (Nat.mul_comm _ _).trans hs⟩
  apply Finset.card_le_card_of_injOn f (fun z hz => (info z hz).1)
  intro u hu v hv eq
  have h : idx u = idx v := Nat.succ.inj (inj eq)
  exact (info u hu).2.symm.trans ((congrArg a h).trans (info v hv).2)

/-- Count the union of the two types of return, uniformly over all times.
High-to-low crossings cannot be consecutive, so their charged slots are disjoint. -/
theorem return_bound {a : ℕ → ℕ} (ha : IsA082607 a) {R : ℕ} (E : Finset ℕ)
    (exc : ∀ n, a n ≤ 4*R^3 → 2*R*a n < a (n+1) → a n ∈ E)
    (S : Finset ℕ) (hits : ∀ i ∈ S, 2*R^2 < a i ∧ a (i+1) ≤ 2*R^2 ∧
      (4*R^3 < a (i+2) ∨ 8*R^4 < a (i+3))) :
    S.card ≤ E.card := by
  have inj := OMA.R_oeis_a082607_R1_H2_R1.injective_walk ha
  let slot := fun i => if 4*R^3 < a (i+2) then i+1 else i+2
  have sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+1 < j := by
    intro i hi j hj lt
    have hne : i+1 ≠ j := by
      rintro rfl
      exact (not_lt_of_ge (hits i hi).2.1) (hits _ hj).1
    omega
  apply Finset.card_le_card_of_injOn (fun i => a (slot i))
  · intro i hi
    obtain ⟨_, low, high⟩ := hits i hi
    change a (slot i) ∈ E
    unfold slot
    split
    next up =>
      apply exc
      · have h := term_pos ha (i+1)
        have hr : 1 ≤ R := by
          by_contra! hR
          rw [show R = 0 by omega] at low
          norm_num at low
          omega
        exact low.trans (by nlinarith [Nat.mul_le_mul_right (2*R^2) hr])
      · exact lt_of_le_of_lt ((Nat.mul_le_mul_left (2*R) low).trans (by
          exact le_of_eq (by ring))) up
    next no =>
      apply exc _ (le_of_not_gt no)
      exact lt_of_le_of_lt ((Nat.mul_le_mul_left (2*R) (le_of_not_gt no)).trans
        (le_of_eq (by ring))) (high.resolve_left no)
  · intro i hi j hj eq
    have he : slot i = slot j := inj eq
    have bounds : ∀ k, k+1 ≤ slot k ∧ slot k ≤ k+2 := by
      intro k
      unfold slot
      split <;> omega
    have bi := bounds i
    have bj := bounds j
    rcases lt_trichotomy i j with h | h | h
    · have := sep i hi j hj h
      omega
    · exact h
    · have := sep j hj i hi h
      omega

theorem finite_prefix (a : ℕ → ℕ) (T : ℕ) :
    ∃ N : ℕ, ∀ y : ℕ, y < T → (∃ n u : ℕ, a n*y = u^2+1) →
      ∃ n ≤ N, ∃ s : ℕ, a n*y = s^2+1 := by
  induction T with
  | zero => exact ⟨0, fun y hy => by omega⟩
  | succ T ih =>
    obtain ⟨N, hn⟩ := ih
    by_cases hit : ∃ n u : ℕ, a n*T = u^2+1
    · obtain ⟨k, u, hu⟩ := hit
      refine ⟨max N k, ?_⟩
      intro y hy h
      rcases (Nat.lt_succ_iff.mp hy).eq_or_lt with rfl | lt
      · exact ⟨k, le_max_right _ _, u, hu⟩
      · obtain ⟨n, hle, hs⟩ := hn y lt h
        exact ⟨n, hle.trans (le_max_left _ _), hs⟩
    · refine ⟨N, ?_⟩
      intro y hy h
      rcases (Nat.lt_succ_iff.mp hy).eq_or_lt with rfl | lt
      · exact (hit h).elim
      · exact hn y lt h

theorem main : H1 → H2 → OMA.R_oeis_a082607_R1_H2_R1.H2 := by
  intro arithmetic recurrence a ha
  obtain ⟨L, hL⟩ := arithmetic
  obtain ⟨M, hM⟩ := recurrence a ha
  obtain ⟨N, hn⟩ := finite_prefix a (M+2*L^2+1)
  refine ⟨N, ?_⟩
  intro y hy missing hit
  apply hn y _ hit
  by_contra! large
  obtain ⟨R, _, bound, S, many, visits⟩ := hM y (by omega) hy hit
  have hr : L ≤ R := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    omega
  obtain ⟨E, few, hall⟩ := hL R hr
  apply (not_lt_of_ge _ many)
  refine le_trans (return_bound ha (R := R) E ?_ S ?_) few
  · intro n small jump
    by_contra out
    obtain ⟨b, hb⟩ := (ha.2 n).1.2
    obtain ⟨F, G, less, rows⟩ :=
      hall (a n) (term_pos ha n) small ⟨a (n+1), b, (Nat.mul_comm _ _).trans hb⟩ out
    exact (not_lt_of_ge (row_bound ha jump rows)) less
  · intro i hi
    obtain ⟨high, s, after⟩ := visits i hi
    refine ⟨high, le_trans ?_ bound, after⟩
    apply (ha.2 i).2
    obtain ⟨t, ht⟩ := s
    exact ⟨fun j _ h => missing ⟨j, h⟩, t, (Nat.mul_comm _ _).trans ht⟩

end OMA.R_oeis_a082607_R1_H2_R1_H2_R1
