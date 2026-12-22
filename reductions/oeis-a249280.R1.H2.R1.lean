import OMAReductions.R_oeis_a249280_R1

/-!
# First sums for the zero-free branch of A249280

In a zero-free seed, each pair of opposed digits has 81 possible ordered
values, but only 17 possible sums. Work with the sums before carrying.
Nat.ofDigits evaluates these coefficients even when they exceed 9.

For seeds of length at most 2w + 1, bounded_first_sums gives the exact
image of the first step using at most w coefficients and an optional center.
Every allowed word is realized. The injectivity theorem proves that even
carrying cannot merge two distinct symmetric words. The zero-free starting
value 32517872623 first hits all ten digits after exactly 75 steps.

The two orbit tests separate the even and odd lengths. Their necessity uses
the finite survivor theorem of @connoranderson in the parent reduction.
-/

namespace OMA.R_oeis_a249280_R1_H2_R1
open OMA.S_oeis_a249280

-- The standard Mathlib zipWith identity evaluates the raw column sums.
lemma first_columns (n : ℕ) :
    revAdd n = Nat.ofDigits 10 ((Nat.digits 10 n).zipWith (· + ·) (Nat.digits 10 n).reverse) := by
  rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq List.length_reverse.symm,
    Nat.ofDigits_digits]
  rfl

lemma outer_columns (x y : ℕ) (xs : List ℕ) :
    (x :: (xs ++ [y])).zipWith (· + ·) (x :: (xs ++ [y])).reverse =
      (x + y) :: (xs.zipWith (· + ·) xs.reverse ++ [x + y]) := by
  rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons_append, List.zipWith_cons_cons, List.zipWith_append List.length_reverse.symm]
  simp [Nat.add_comm]

lemma split_columns (xs : List ℕ) :
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 9) →
    ∃ a c : List ℕ, (∀ s ∈ a, 2 ≤ s ∧ s ≤ 18) ∧
      (c = [] ∨ ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ c = [d + d]) ∧
      xs.zipWith (· + ·) xs.reverse = a ++ c ++ a.reverse := by
  refine List.bidirectionalRecOn xs ?_ ?_ ?_
  · intro _
    exact ⟨[], [], by simp, Or.inl rfl, rfl⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := hx x (by simp)
    exact ⟨[], [x + x], by simp, Or.inr ⟨x, lo, hi, rfl⟩, by simp⟩
  · intro x ys y ih h
    have hx := h x (by simp)
    have hy := h y (by simp)
    obtain ⟨a, c, ha, hc, he⟩ := ih (fun z hz => h z (by simp [hz]))
    refine ⟨(x + y) :: a, c, ?_, hc, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · exact ha s hs
    · rw [outer_columns, he]
      simp [List.append_assoc]

lemma realize_columns (a c : List ℕ) (ha : ∀ s ∈ a, 2 ≤ s ∧ s ≤ 18)
    (hc : c = [] ∨ ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ c = [d + d]) :
    ∃ xs : List ℕ, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 9) ∧
      xs.zipWith (· + ·) xs.reverse = a ++ c ++ a.reverse := by
  induction a with
  | nil =>
    rcases hc with rfl | ⟨d, hd, hd', rfl⟩
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[d], by simpa using And.intro hd hd', by simp⟩
  | cons s a ih =>
    obtain ⟨lo, hi⟩ := ha s (by simp)
    obtain ⟨xs, hx, he⟩ := ih (fun z hz => ha z (by simp [hz]))
    let x := s / 2
    let y := s - x
    have hxy : x + y = s := by dsimp [y, x]; omega
    refine ⟨x :: (xs ++ [y]), ?_, ?_⟩
    · intro z hz
      simp at hz
      rcases hz with rfl | hz | rfl
      · dsimp [x]; omega
      · exact hx z hz
      · dsimp [y, x]; omega
    · rw [outer_columns, hxy, he]
      simp [List.append_assoc]

lemma column_length (xs a c : List ℕ)
    (he : xs.zipWith (· + ·) xs.reverse = a ++ c ++ a.reverse) :
    xs.length = 2 * a.length + c.length := by
  have h := congrArg List.length he
  simp only [List.length_zipWith, List.length_reverse, min_self, List.length_append] at h
  omega

theorem bounded_first_sums (w s : ℕ) :
    (∃ n : ℕ, 0 < n ∧ n < 10 ^ (2 * w + 1) ∧ 0 ∉ Nat.digits 10 n ∧ revAdd n = s) ↔
    ∃ a c : List ℕ, a.length ≤ w ∧ (∀ x ∈ a, 2 ≤ x ∧ x ≤ 18) ∧
      (c = [] ∨ ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ c = [d + d]) ∧ a ++ c ≠ [] ∧
      Nat.ofDigits 10 (a ++ c ++ a.reverse) = s := by
  constructor
  · rintro ⟨n, hn, hw, hz, rfl⟩
    have hd (x : ℕ) (hx : x ∈ Nat.digits 10 n) : 1 ≤ x ∧ x ≤ 9 := by
      have hlt := Nat.digits_lt_base (by decide : 1 < 10) hx
      have hne : x ≠ 0 := by rintro rfl; exact hz hx
      omega
    obtain ⟨a, c, ha, hc, he⟩ := split_columns _ hd
    have hl := column_length _ _ _ he
    have bound := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hw
    refine ⟨a, c, by omega, ha, hc, ?_, ?_⟩
    · intro h
      have empty := congrArg List.length h
      simp only [List.length_append, List.length_nil] at empty
      exact ((Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn.ne')
        (List.eq_nil_of_length_eq_zero (by omega))
    · rw [first_columns, he]
  · rintro ⟨a, c, hw, ha, hc, hne, rfl⟩
    obtain ⟨xs, hx, he⟩ := realize_columns a c ha hc
    have hl := column_length _ _ _ he
    have hc' : c.length ≤ 1 := by
      rcases hc with rfl | ⟨d, _, _, rfl⟩ <;> simp
    have hpos : 0 < (a ++ c).length := List.length_pos_iff.mpr hne
    rw [List.length_append] at hpos
    have hd : Nat.digits 10 (Nat.ofDigits 10 xs) = xs :=
      Nat.digits_ofDigits 10 (by decide) xs (fun z hz => Nat.lt_succ_of_le (hx z hz).2)
        (fun h => Nat.ne_of_gt (hx _ (List.getLast_mem h)).1)
    refine ⟨Nat.ofDigits 10 xs, ?_, ?_, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero
      apply (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mp
      rw [hd]
      exact List.length_pos_iff.mp (by omega)
    · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp
      rw [hd]
      omega
    · rw [hd]
      intro hz
      exact Nat.lt_irrefl 0 (hx 0 hz).1
    · rw [first_columns, hd, he]

/-- Decimal carrying cannot change the width ambiguously when the outer
coefficients are at least 2 and all coefficients are at most 18. -/
lemma column_size (xs : List ℕ) (hx : ∀ x ∈ xs, 2 ≤ x ∧ x ≤ 18) :
    Nat.ofDigits 10 xs + 2 ≤ 2 * 10 ^ xs.length ∧
    2 * 10 ^ xs.length ≤ 10 * Nat.ofDigits 10 xs + 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo, hi⟩ := hx x (by simp)
    obtain ⟨upper, lower⟩ := ih (fun z hz => hx z (by simp [hz]))
    rw [List.length_cons, pow_succ, Nat.ofDigits_cons]
    omega

/-- Recover the outside coefficient from the units residue and the leading
place. The residue alone leaves two possibilities, ten units apart. -/
lemma strip_columns (x y : ℕ) (u v : List ℕ) (hl : u.length = v.length)
    (hu : ∀ z ∈ u, 2 ≤ z ∧ z ≤ 18) (hv : ∀ z ∈ v, 2 ≤ z ∧ z ≤ 18)
    (he : Nat.ofDigits 10 (x :: (u ++ [x])) = Nat.ofDigits 10 (y :: (v ++ [y]))) :
    x = y ∧ Nat.ofDigits 10 u = Nat.ofDigits 10 v := by
  have upperU := (column_size u hu).1
  have upperV := (column_size v hv).1
  rw [← hl] at upperV
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, mul_zero,
    add_zero, ← hl] at he
  have residue : x % 10 = y % 10 := by
    calc
      x % 10 = (x + 10 * (Nat.ofDigits 10 u + 10 ^ u.length * x)) % 10 :=
        (Nat.add_mul_mod_self_left _ _ _).symm
      _ = (y + 10 * (Nat.ofDigits 10 v + 10 ^ u.length * y)) % 10 :=
        congrArg (fun n : ℕ => n % 10) he
      _ = y % 10 := Nat.add_mul_mod_self_left _ _ _
  have hxy : x = y := by
    rcases lt_trichotomy x y with h | h | h
    · have bound := Nat.mul_le_mul_left (10 ^ u.length) (show x + 2 ≤ y by omega)
      rw [Nat.mul_add] at bound
      omega
    · exact h
    · have bound := Nat.mul_le_mul_left (10 ^ u.length) (show y + 2 ≤ x by omega)
      rw [Nat.mul_add] at bound
      omega
  subst y
  exact ⟨rfl, by omega⟩

/-- Uniqueness even across different widths. Distinct symmetric words over
2 through 18 cannot collide after carrying. -/
theorem symmetric_columns_injective (xs ys : List ℕ)
    (px : xs.Palindrome) (py : ys.Palindrome)
    (hx : ∀ z ∈ xs, 2 ≤ z ∧ z ≤ 18) (hy : ∀ z ∈ ys, 2 ≤ z ∧ z ≤ 18)
    (he : Nat.ofDigits 10 xs = Nat.ofDigits 10 ys) : xs = ys := by
  have hl : xs.length = ys.length := by
    obtain ⟨ux, lx⟩ := column_size xs hx
    obtain ⟨uy, ly⟩ := column_size ys hy
    rcases lt_trichotomy xs.length ys.length with h | h | h
    · have p := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.succ_le_of_lt h)
      rw [pow_succ] at p
      omega
    · exact h
    · have p := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.succ_le_of_lt h)
      rw [pow_succ] at p
      omega
  induction px generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | singleton x =>
    cases py with
    | nil => simp at hl
    | singleton y => simpa using he
    | cons_concat y p => simp at hl
  | @cons_concat x u pu ih =>
    cases py with
    | nil => simp at hl
    | singleton y => simp at hl
    | @cons_concat y v pv =>
      have hu : ∀ z ∈ u, 2 ≤ z ∧ z ≤ 18 := fun z hz => hx z (by simp [hz])
      have hv : ∀ z ∈ v, 2 ≤ z ∧ z ≤ 18 := fun z hz => hy z (by simp [hz])
      have len : u.length = v.length := by simpa using hl
      obtain ⟨rfl, hval⟩ := strip_columns x y u v len hu hv he
      rw [ih v pv hu hv hval len]

/-- The parent's 75-step example has zeros. The balanced seed below has
the same first sum, so the zero-free branch must also allow 75 steps. -/
theorem zero_free_delay_75 :
    0 ∉ Nat.digits 10 32517872623 ∧
    (∀ k : ℕ, k < 75 → ¬ IsPandigital (revAdd^[k] 32517872623)) ∧
    IsPandigital (revAdd^[75] 32517872623) := by
  have old : Nat.digits 10 10205893945 = [5,4,9,3,9,8,5,0,2,0,1] :=
    Nat.digits_ofDigits 10 (by decide) [5,4,9,3,9,8,5,0,2,0,1]
      (by decide) (by intro h; exact (by decide : (1 : ℕ) ≠ 0))
  have newDigits : Nat.digits 10 32517872623 = [3,2,6,2,7,8,7,1,5,2,3] :=
    Nat.digits_ofDigits 10 (by decide) [3,2,6,2,7,8,7,1,5,2,3]
      (by decide) (by intro h; exact (by decide : (3 : ℕ) ≠ 0))
  have hz : 0 ∉ Nat.digits 10 32517872623 := by rw [newDigits]; decide
  have eq : revAdd 32517872623 = revAdd 10205893945 := by
    rw [first_columns, first_columns 10205893945, newDigits, old]
    decide
  have same (k : ℕ) : revAdd^[k + 1] 32517872623 = revAdd^[k + 1] 10205893945 := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eq]
  refine ⟨hz, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero => exact fun hp => hz (hp 0 (by decide))
    | succ k =>
      rw [same k]
      exact Reverse249.first_hit_75.1 _ hk
  · change IsPandigital (revAdd^[74 + 1] 32517872623)
    rw [same 74]
    exact Reverse249.first_hit_75.2

/-- Even lengths. The half-word is nonempty and all coefficients are pair sums. -/
def H1 : Prop := ∃ T : ℕ, ∀ a : List ℕ, a ≠ [] → (∀ x ∈ a, 2 ≤ x ∧ x ≤ 18) →
  ∃ k ≤ T, IsPandigital (revAdd^[k] (Nat.ofDigits 10 (a ++ a.reverse)))

/-- Odd lengths. The center is twice a nonzero decimal digit. -/
def H2 : Prop := ∃ T : ℕ, ∀ a : List ℕ, (∀ x ∈ a, 2 ≤ x ∧ x ≤ 18) →
  ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
    ∃ k ≤ T, IsPandigital (revAdd^[k] (Nat.ofDigits 10 (a ++ [d + d] ++ a.reverse)))

theorem main : H1 → H2 → OMA.R_oeis_a249280_R1.H2 := by
  rintro ⟨A, evenHit⟩ ⟨B, oddHit⟩
  let T := max A B + 1
  let w : ℕ := 4 ^ T * 9 ^ (min T ((T + 3) / 2))
  refine ⟨T, ?_⟩
  intro n hn hz
  obtain ⟨a, c, _, ha, hc, hne, he⟩ :=
    (bounded_first_sums w (revAdd n.val)).mp ⟨n.val, hn, n.isLt, hz, rfl⟩
  have hit : ∃ k ≤ max A B, IsPandigital (revAdd^[k] (revAdd n.val)) := by
    rw [← he]
    rcases hc with rfl | ⟨d, lo, hi, rfl⟩
    · simp only [List.append_nil] at hne ⊢
      obtain ⟨k, hk, hp⟩ := evenHit a hne ha
      exact ⟨k, hk.trans (le_max_left A B), hp⟩
    · obtain ⟨k, hk, hp⟩ := oddHit a ha d lo hi
      exact ⟨k, hk.trans (le_max_right A B), hp⟩
  obtain ⟨k, hk, hp⟩ := hit
  refine ⟨⟨k + 1, by dsimp [T]; omega⟩, ?_⟩
  change ∀ d : Fin 10, d.val ∈ Nat.digits 10 (revAdd^[k + 1] n.val)
  rw [Function.iterate_succ_apply]
  exact fun d => hp d.val d.isLt

theorem both_tests_necessary (h : OMA.R_oeis_a249280_R1.H2) : H1 ∧ H2 := by
  obtain ⟨T, hT⟩ := h
  have allSeeds := (Reverse249.finite_survivor_test T
    (fun n => 0 ∉ Nat.digits 10 n) IsPandigital
    (fun _ _ sub hz h0 => hz (sub 0 h0))
    (fun _ _ sub hp d hd => sub d (hp d hd)) (fun _ hp => hp)).mpr
    (by
      intro n hn hz
      obtain ⟨k, hk⟩ := hT n hn hz
      exact ⟨k, fun d hd => hk ⟨d, hd⟩⟩)
  have hit (a c : List ℕ) (ha : ∀ x ∈ a, 2 ≤ x ∧ x ≤ 18)
      (hc : c = [] ∨ ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ c = [d + d]) (hne : a ++ c ≠ []) :
      ∃ k ≤ T, IsPandigital (revAdd^[k] (Nat.ofDigits 10 (a ++ c ++ a.reverse))) := by
    obtain ⟨n, hn, _, hz, he⟩ := (bounded_first_sums a.length _).mpr
      ⟨a, c, le_rfl, ha, hc, hne, rfl⟩
    obtain ⟨k, hk, hp⟩ := allSeeds n hn hz
    cases k with
    | zero => exact (hz (hp 0 (by decide))).elim
    | succ k =>
      rw [Function.iterate_succ_apply, he] at hp
      exact ⟨k, by omega, hp⟩
  constructor
  · refine ⟨T, ?_⟩
    intro a hne ha
    simpa using hit a [] ha (Or.inl rfl) (by simpa using hne)
  · exact ⟨T, fun a ha d hd hd' =>
      hit a [d + d] ha (Or.inr ⟨d, hd, hd', rfl⟩) (by simp)⟩

end OMA.R_oeis_a249280_R1_H2_R1
