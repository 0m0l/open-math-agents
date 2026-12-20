import OMAStatements.S_oeis_a002620

/-!
A whole missing quarter-square interval forces a consecutive prime gap of
width `h` starting at a prime `p < h²`. Let `g` be the largest gap width
seen through `p`, and take its first occurrence. It suffices to check the
record gap itself and the finite string of later gaps before the next
record or the cutoff `g²`. The cell test is exact even if a record exceeds
the square-root bound. All records starting at or below 113 are discharged.
-/

namespace OMA.R_oeis_a002620_R3

open OMA.S_oeis_a002620

lemma quarter_product (n : ℕ) : a n = (n / 2) * ((n + 1) / 2) := by
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst n
    rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    unfold a
    ring_nf
    omega
  · subst n
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    unfold a
    ring_nf
    omega

lemma quarter_composite {n : ℕ} (hn : 4 ≤ n) : ¬(a n).Prime := by
  rw [quarter_product]
  exact Nat.not_prime_mul (by omega) (by omega)

lemma quarter_increment (n : ℕ) : a (n + 1) = a n + (n + 1) / 2 := by
  rw [quarter_product (n + 1), quarter_product n, show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
  ring

lemma gap_square {n p q : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (hpa : p ≤ a n)
    (haq : a (n + 1) ≤ q) : p < (q - p) ^ 2 := by
  have hp' : p < a n := lt_of_le_of_ne hpa (fun h => quarter_composite hn (h ▸ hp))
  have hwidth : (n + 1) / 2 ≤ q - p := by rw [quarter_increment] at haq; omega
  have hleft : a n ≤ ((n + 1) / 2) ^ 2 := by
    rw [quarter_product, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hp'.trans_le (hleft.trans (Nat.pow_le_pow_left hwidth 2))

lemma gap_cells {n p q : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (hq : q.Prime) (hpa : p ≤ a n)
    (haq : a (n + 1) ≤ q) : (4 * p).sqrt + 1 < (4 * q).sqrt := by
  have hp' : p < a n := lt_of_le_of_ne hpa (fun h => quarter_composite hn (h ▸ hp))
  have hq' : a (n + 1) < q := lt_of_le_of_ne haq (fun h => quarter_composite (by omega : 4 ≤ n + 1) (h ▸ hq))
  unfold a at hp' hq'
  have hl : (4 * p).sqrt < n := Nat.sqrt_lt'.2 (by omega)
  have hr : n + 1 ≤ (4 * q).sqrt := Nat.le_sqrt'.2 (by omega)
  omega

lemma small_quarter {n : ℕ} (hn : 2 < n) (h : n ≤ 29) :
    ∃ p : ℕ, p.Prime ∧ a n < p ∧ p < a (n + 1) := by
  have finite_check : ∀ i : Fin 30, 2 < i.val → ∃ k : Fin 10,
      (a i.val + k.val).Prime ∧ a i.val < a i.val + k.val ∧ a i.val + k.val < a (i.val + 1) := by
    decide +kernel
  obtain ⟨k, hk⟩ := finite_check ⟨n, by omega⟩ hn
  exact ⟨a n + k.val, hk⟩

lemma bracket_missing (ℓ u : ℕ) (hℓ : 2 ≤ ℓ) (_hlu : ℓ < u)
    (hmiss : ¬ ∃ p : ℕ, p.Prime ∧ ℓ < p ∧ p < u) :
    ∃ i : ℕ, Nat.nth Nat.Prime i ≤ ℓ ∧ u ≤ Nat.nth Nat.Prime (i + 1) := by
  have hnext := Nat.le_nth_count Nat.infinite_setOfPred_prime (ℓ + 1)
  cases he : Nat.count Nat.Prime (ℓ + 1) with
  | zero =>
    rw [he, Nat.nth_prime_zero_eq_two] at hnext
    omega
  | succ i =>
    have hi : i < Nat.count Nat.Prime (ℓ + 1) := by
      rw [he]
      exact Nat.lt_succ_self i
    refine ⟨i, Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hi), ?_⟩
    rw [he] at hnext
    exact le_of_not_gt fun h => hmiss ⟨_, Nat.prime_nth_prime _, hnext, h⟩

set_option maxRecDepth 2000 in
lemma early_gap_bound (j : ℕ) (h : Nat.nth Nat.Prime j ≤ 113) :
    Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j ≤ 14 := by
  have hsmall : ∀ n : Fin 114, ∃ t : Fin 15, 0 < t.val ∧ (n.val + t.val).Prime := by
    decide
  obtain ⟨t, ht, hp⟩ := hsmall ⟨Nat.nth Nat.Prime j, by omega⟩
  change (Nat.nth Nat.Prime j + t.val).Prime at hp
  by_contra! hbig
  have hlt : Nat.nth Nat.Prime j + t.val < Nat.nth Nat.Prime (j + 1) := by
    have := t.isLt
    omega
  have hle := Nat.le_nth_of_lt_nth_succ hlt hp
  omega

lemma first_record (d : ℕ → ℕ) (i : ℕ) :
    ∃ j ≤ i, d i ≤ d j ∧ (∀ k < j, d k < d j) ∧ (∀ k, j ≤ k → k ≤ i → d k ≤ d j) := by
  induction i with
  | zero =>
    exact ⟨0, le_rfl, le_rfl, by omega, by intro k _ hk; simp [Nat.eq_zero_of_le_zero hk]⟩
  | succ i ih =>
    obtain ⟨j, hji, _, hrecord, hmax⟩ := ih
    by_cases h : d (i + 1) ≤ d j
    · refine ⟨j, by omega, h, hrecord, ?_⟩
      intro k hjk hk
      obtain hk' | rfl := Nat.lt_or_eq_of_le hk
      · exact hmax k hjk (by omega)
      · exact h
    · refine ⟨i + 1, le_rfl, le_rfl, ?_, ?_⟩
      · intro k hk
        by_cases hkj : k < j
        · exact (hrecord k hkj).trans (by omega)
        · exact (hmax k (by omega) (by omega)).trans_lt (by omega)
      · intro k hk hk'
        rw [le_antisymm hk' hk]

/-- For primes beyond 2, a jump over a cell occurs exactly when the closed
prime gap contains a whole interval between two quarter-squares. -/
lemma cell_jump_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) :
    (4 * p).sqrt + 1 < (4 * q).sqrt ↔
      ∃ n : ℕ, 4 ≤ n ∧ p ≤ a n ∧ a (n + 1) ≤ q := by
  constructor
  · intro hjump
    let c := (4 * p).sqrt
    have hc : 3 ≤ c := Nat.le_sqrt'.2 (by omega)
    have hlo : 4 * p < (c + 1) ^ 2 :=
      Nat.sqrt_lt'.1 (show (4 * p).sqrt < c + 1 from Nat.lt_succ_self c)
    have hhi : (c + 1 + 1) ^ 2 ≤ 4 * q :=
      Nat.le_sqrt'.1 (show c + 1 + 1 ≤ (4 * q).sqrt from hjump)
    exact ⟨c + 1, by omega, by unfold a; omega, by unfold a; omega⟩
  · rintro ⟨n, hn, hl, hr⟩
    exact gap_cells hn hp hq hl hr

/-- At a strict record gap of width `g`, check the change of cell index only
when the starting prime is below `g²`. The early records are handled below. -/
def H1 : Prop :=
  let P := Nat.nth Nat.Prime
  let d := fun i => P (i + 1) - P i
  ∀ j, 113 < P j → P j < d j ^ 2 → (∀ k < j, d k < d j) →
    (4 * P (j + 1)).sqrt ≤ (4 * P j).sqrt + 1

/-- After each exceptional record, check subsequent gaps up to the next
record or the square of the record width, whichever comes first. An individual
gap of width `h` needs checking only if its starting prime is below `h²`. -/
def H2 : Prop :=
  let P := Nat.nth Nat.Prime
  let d := fun i => P (i + 1) - P i
  ∀ j, 113 < P j → (∀ k < j, d k < d j) →
    ∀ i, j < i → P i < d j ^ 2 → (∀ k, j ≤ k → k ≤ i → d k ≤ d j) →
      P i < d i ^ 2 → (4 * P (i + 1)).sqrt ≤ (4 * P i).sqrt + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002620.main := by
  intro hrecord hfollowing n hn
  by_cases hsmall : n ≤ 29
  · exact small_quarter hn hsmall
  by_contra hmiss
  let P := Nat.nth Nat.Prime
  let d := fun i => P (i + 1) - P i
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlo : 2 ≤ a n := by
    unfold a
    have : 30 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hlt : a n < a (n + 1) := by rw [quarter_increment]; omega
  obtain ⟨i, hleft, hright⟩ := bracket_missing (a n) (a (n + 1)) hlo hlt hmiss
  have hgap : P i < d i ^ 2 :=
    gap_square (by omega) (Nat.prime_nth_prime i) hleft hright
  obtain ⟨j, hji, hwidth, hfirst, hmax⟩ := first_record d i
  have hwindow : P i < d j ^ 2 := hgap.trans_le (Nat.pow_le_pow_left hwidth 2)
  have hlate : 113 < P j := by
    by_contra! hearly
    have h14 : d j ≤ 14 := early_gap_bound j hearly
    have h196 : P i < 196 := hwindow.trans_le (Nat.pow_le_pow_left h14 2)
    have h210 : P (i + 1) ≤ 210 := by
      change P (i + 1) - P i ≤ d j at hwidth
      omega
    change a (n + 1) ≤ P (i + 1) at hright
    unfold a at hright
    have : 31 ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hp3 : 3 ≤ P i := by
    have := hmono.monotone hji
    omega
  have hjump := (cell_jump_iff (Nat.prime_nth_prime i) (Nat.prime_nth_prime (i + 1)) hp3).2
    ⟨n, by omega, hleft, hright⟩
  rcases hji.lt_or_eq with hbefore | heq
  · exact hjump.not_ge (hfollowing j hlate hfirst i hbefore hwindow hmax hgap)
  · subst j
    exact hjump.not_ge (hrecord i hlate hgap hfirst)

end OMA.R_oeis_a002620_R3
