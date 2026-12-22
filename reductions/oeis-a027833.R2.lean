import OMAStatements.S_oeis_a027833

-- Credit: @yuka30240

/-!
A conditional reduction of OEIS A027833. H1 concerns ordinary primes in a short
interval, with length measured by the number of primes. H2 is the common-slope
case of Dickson's conjecture. Both inputs are open.

The isolation argument follows the idea in Banks, Freiberg and Turnage-Butterbaugh,
"Consecutive primes in tuples", Section 2. The offsets are from desk note
1060081, with the enumeration approach also discussed in note 2392546.
-/
namespace OMA.R_oeis_a027833_R2

open OMA.S_oeis_a027833

/-- From each twin start one can reach a later one within the prime-count budget. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p + 2).Prime →
    ∃ r : ℕ, p < r ∧ r.Prime ∧ (r + 2).Prime ∧
      ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p + 1 : ℕ) ^ 2

/-- Admissible parallel linear forms take simultaneous prime values arbitrarily far out. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (A B : ℕ), 0 < A →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i ∈ s, ¬p ∣ A * n + B + i) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i ∈ s, (A * n + B + i).Prime

lemma linear_residue {p A : ℕ} (hp : p.Prime) (ha : ¬p ∣ A) (b y : ℕ) :
    ∃ t : ℕ, A * t + b ≡ y [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (A : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp ha
  refine ⟨(((y : ZMod p) - b) / A).val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_div_cancel₀ _ hn, sub_add_cancel]

/-- Restrict the progression once per unwanted offset. A fresh prime larger than
the diameter kills only that offset, preserving local admissibility. -/
lemma isolate (hd : H2) (s : Finset ℕ) (M : ℕ) (hs : ∀ i ∈ s, i ≤ M)
    (u : Finset ℕ) (hu : ∀ j ∈ u, j ≤ M ∧ j ∉ s)
    (A B : ℕ) (ha : 0 < A)
    (had : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i ∈ s, ¬p ∣ A * n + B + i)
    (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (∀ i ∈ s, (A * n + B + i).Prime) ∧
      ∀ j ∈ u, ¬(A * n + B + j).Prime := by
  induction u using Finset.induction_on generalizing A B N with
  | empty =>
    obtain ⟨n, hn, hp⟩ := hd s A B ha had N
    exact ⟨n, hn, hp, by simp⟩
  | @insert j u _ ih =>
    obtain ⟨hj, hjs⟩ := hu j (Finset.mem_insert_self _ _)
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (A + M + 1)
    obtain ⟨t, ht⟩ := linear_residue hqp (show ¬q ∣ A from fun h =>
      by have := Nat.le_of_dvd ha h; omega) (B + j) 0
    rw [← Nat.add_assoc] at ht
    have hnew : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i ∈ s,
        ¬p ∣ A * q * n + (A * t + B) + i := by
      intro p hp
      by_cases h : p = q
      · subst p
        refine ⟨0, ?_⟩
        intro i hi hdiv
        simp only [mul_zero, zero_add] at hdiv
        have he := ((Nat.modEq_zero_iff_dvd.mpr hdiv).trans ht.symm).add_left_cancel'
          (A * t + B)
        have := hs i hi
        exact hjs ((he.eq_of_lt_of_lt (by omega) (by omega)) ▸ hi)
      · obtain ⟨m, hm⟩ := had p hp
        obtain ⟨n, hn⟩ := linear_residue hp (show ¬p ∣ q from fun hdv =>
          h ((hqp.eq_one_or_self_of_dvd p hdv).resolve_left hp.ne_one)) t m
        refine ⟨n, ?_⟩
        intro i hi hdiv
        rw [mul_assoc, ← add_assoc, ← mul_add] at hdiv
        exact hm i hi (Nat.modEq_zero_iff_dvd.mp
          ((((hn.mul_left A).add_right B).add_right i).symm.trans
            (Nat.modEq_zero_iff_dvd.mpr hdiv)))
    obtain ⟨n, hn, good, bad⟩ := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
      (A*q) (A*t+B) (Nat.mul_pos ha hqp.pos) hnew (N+q+1)
    have he : A * (q * n + t) + B = A * q * n + (A * t + B) := by ring
    have hl := Nat.le_mul_of_pos_left n hqp.pos
    refine ⟨q * n + t, by omega, ?_⟩
    rw [he]
    refine ⟨good, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · intro hpr
      have hdv : q ∣ A * q * n + (A * t + B) + i := by
        rw [add_assoc]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (Nat.modEq_zero_iff_dvd.mp ht)
      have := (hpr.eq_one_or_self_of_dvd q hdv).resolve_left hqp.ne_one
      have := Nat.le_mul_of_pos_left n (Nat.mul_pos ha hqp.pos)
      omega
    · exact bad i hmem

lemma consecutive_count {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (ha : P a) (hab : a < b) (hn : ∀ x, a < x → x < b → ¬P x) :
    Nat.count P b = Nat.count P a + 1 := by
  rw [← Nat.count_succ_eq_succ_count ha]
  apply le_antisymm _ (Nat.count_monotone _ hab)
  by_contra! h
  obtain ⟨x, ⟨h₁, h₂⟩, hx⟩ := Nat.exists_of_count_lt_count h
  exact hn x h₁ h₂ hx

lemma twin_gap {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) -
      Nat.nth Nat.Prime (Nat.count Nat.Prime p) = 2 := by
  have h : Nat.count Nat.Prime (p+2) = Nat.count Nat.Prime p + 1 := by
    apply consecutive_count hp (by omega)
    intro x hx hx' hpr
    have : x = p+1 := by omega
    subst x
    have h₁ := hp.eq_two_or_odd
    have h₂ := hpr.eq_two_or_odd
    have h₃ := hp2.eq_two_or_odd
    have := hp.two_le
    omega
  rw [← h, Nat.nth_count hp2, Nat.nth_count hp]
  omega

lemma upper_bound (h : H1) (n : ℕ) :
    (a n : ℝ) < Real.log (Nat.nth Nat.Prime (twinIdx n) + 1 : ℕ) ^ 2 := by
  let P : ℕ → Prop := fun k => Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k = 2
  let k := twinIdx n
  let p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.prime_nth_prime k
  change ((twinIdx (n+1) - k : ℕ) : ℝ) < Real.log (p+1 : ℕ) ^ 2
  by_cases hz : twinIdx (n+1) = 0
  · rw [hz, Nat.zero_sub, Nat.cast_zero]
    have := hp.two_le
    exact pow_pos (Real.log_pos (by exact_mod_cast (show 1 < p+1 by omega))) _
  have hnext : P (Nat.nth P (n+1)) := Nat.nth_mem_of_ne_zero hz
  have hg : Nat.nth Nat.Prime (k+1) - p = 2 :=
    Nat.nth_mem_anti (Nat.le_succ n) hnext
  have hp2 : (p+2).Prime := by
    rw [show p+2 = Nat.nth Nat.Prime (k+1) by omega]
    exact Nat.prime_nth_prime _
  obtain ⟨r, hr, hrp, hr2, hbound⟩ := h p hp hp2
  have hk : Nat.count Nat.Prime p = k := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have hle : twinIdx (n+1) ≤ Nat.count Nat.Prime r := by
    by_contra! hc
    have hm : Nat.count Nat.Prime r ≤ k :=
      Nat.le_nth_of_lt_nth_succ (p := P) hc (twin_gap hrp hr2)
    have := Nat.count_strict_mono hp hr
    omega
  rw [hk] at hbound
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le_sub_right hle k)) hbound

lemma indexed_block {k d : ℕ} (hd : 0 < d)
    (h₀ : Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k = 2)
    (h₁ : Nat.nth Nat.Prime (k+d+1) - Nat.nth Nat.Prime (k+d) = 2)
    (hmid : ∀ j, k < j → j < k+d → Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j ≠ 2) :
    ∃ n, a n = d := by
  let P : ℕ → Prop := fun i => Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i = 2
  have he : Nat.count P (k+d) = Nat.count P k + 1 :=
    consecutive_count (P := P) h₀ (by omega) hmid
  refine ⟨Nat.count P k, ?_⟩
  change Nat.nth P (Nat.count P k + 1) - Nat.nth P (Nat.count P k) = d
  rw [← he, Nat.nth_count (show P (k+d) from h₁), Nat.nth_count (show P k from h₀)]
  omega

/-- More residue classes than offsets suffice at a large prime. -/
lemma large_modulus (s : Finset ℕ) {p : ℕ} (h : s.card < p) :
    ∃ n : ℕ, ∀ i ∈ s, ¬p ∣ n + i := by
  have hc : (s.image (fun i => i % p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le h
  obtain ⟨x, hx, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hlt := Finset.mem_range.mp hx
  refine ⟨p-x, ?_⟩
  intro i hi hdiv
  apply hmiss
  refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
  have he : p - x + i ≡ p - x + x [MOD p] := by
    rw [Nat.sub_add_cancel hlt.le]
    exact (Nat.modEq_zero_iff_dvd.mpr hdiv).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
  change i % p = x
  exact (show i % p = x % p from he.add_left_cancel' (p-x)).trans (Nat.mod_eq_of_lt hlt)

/-- For d = m+1 ≥ 2 use offsets 0,2,L,2L,...,mL,mL+2. Small primes
see only 0 and 2. A translate by -1 therefore avoids all zero residues. -/
lemma make_block (hd : H2) (m : ℕ) :
    ∃ b L : ℕ, 4 < L ∧
      ∀ x : ℕ, x ≤ m * L + 2 →
        ((b + x).Prime ↔ x = 2 ∨ x = m * L + 2 ∨ ∃ i ≤ m, i * L = x) := by
  let L := 6 * (m+3).factorial
  have hL : 4 < L := by
    have := Nat.factorial_pos (m+3)
    unfold L
    omega
  let s := insert 2 (insert (m*L+2) ((Finset.range (m+1)).image (fun i => i*L)))
  have hmem : ∀ x, x ∈ s ↔ x = 2 ∨ x = m * L + 2 ∨ ∃ i ≤ m, i * L = x := by
    intro x
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  have hs : ∀ x ∈ s, x ≤ m*L+2 := by
    intro x hx
    rcases (hmem x).mp hx with rfl | rfl | ⟨i, hi, rfl⟩
    · omega
    · omega
    · have := Nat.mul_le_mul_right L hi
      omega
  have hcard : s.card ≤ m+3 := by
    have hi := Finset.card_image_le (s := Finset.range (m+1)) (f := fun i => i*L)
    rw [Finset.card_range] at hi
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ hi
  have had : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i ∈ s, ¬p ∣ 1 * n + 0 + i := by
    simp only [one_mul, add_zero]
    intro p hp
    by_cases h : p ≤ m+3
    · have hpL : p ∣ L := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _
      refine ⟨p-1, ?_⟩
      intro i hi hdiv
      have hp2 := hp.two_le
      have h1 : ¬p ∣ 1 := by simpa using hp.ne_one
      rcases (hmem i).mp hi with rfl | rfl | ⟨k, _, rfl⟩
      · rw [show p-1+2 = p+1 by omega] at hdiv
        exact h1 ((Nat.dvd_add_right (dvd_refl p)).mp hdiv)
      · rw [show p-1+(m*L+2) = m*L+(p+1) by omega] at hdiv
        have h' := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpL m)).mp hdiv
        exact h1 ((Nat.dvd_add_right (dvd_refl p)).mp h')
      · have h' := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpL k)).mp hdiv
        have := Nat.le_of_dvd (by omega : 0 < p-1) h'
        omega
    · exact large_modulus s (by omega)
  let u := Finset.range (m*L+3) \ s
  have hu : ∀ j ∈ u, j ≤ m*L+2 ∧ j ∉ s := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_sdiff.mp hj
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁), hj₂⟩
  obtain ⟨b, _, good, bad⟩ := isolate hd s (m*L+2) hs u hu 1 0 (by decide) had 3
  simp only [one_mul, add_zero] at good bad
  refine ⟨b, L, hL, ?_⟩
  intro x hx
  rw [← hmem]
  exact ⟨fun h => by_contra fun h' =>
    bad x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), h'⟩) h, good x⟩

lemma range_bound (hd : H2) (d : ℕ) (hd' : 1 ≤ d) : ∃ n, a n = d := by
  obtain _ | m := d
  · omega
  by_cases hm : m = 0
  · subst m
    apply indexed_block (k := 1) (by decide)
    · rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
    · rw [Nat.nth_prime_three_eq_seven, Nat.nth_prime_two_eq_five]
    · intro j h₁ h₂
      omega
  obtain ⟨b, L, hL, hpat⟩ := make_block hd m
  have hmul : L ≤ m * L := Nat.le_mul_of_pos_left _ (by omega)
  have hb : b.Prime := by
    simpa only [add_zero] using (hpat 0 (by omega)).mpr
      (Or.inr (Or.inr ⟨0, by omega, zero_mul _⟩))
  have hb2 : (b+2).Prime := (hpat 2 (by omega)).mpr (Or.inl rfl)
  have hend : (b + m*L).Prime := (hpat (m*L) (by omega)).mpr
    (Or.inr (Or.inr ⟨m, le_rfl, rfl⟩))
  have hend2 : (b + m*L + 2).Prime := by
    rw [add_assoc]
    exact (hpat _ le_rfl).mpr (Or.inr (Or.inl rfl))
  let k := Nat.count Nat.Prime b
  let f := fun i : ℕ => if i = 0 then 2 else i*L
  have hf : ∀ i ≤ m, (b + f i).Prime := by
    intro i hi
    by_cases h : i = 0
    · simpa [f, h] using hb2
    · have := Nat.mul_le_mul_right L hi
      rw [show f i = i*L from if_neg h]
      exact (hpat _ (by omega)).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have hstep : ∀ i < m, f i + 2 < f (i+1) := by
    intro i hi
    simp only [f, Nat.succ_ne_zero, if_false, Nat.succ_mul]
    split <;> omega
  have hcount : ∀ i ≤ m, Nat.count Nat.Prime (b + f i) = k + 1 + i := by
    intro i hi
    induction i with
    | zero =>
      change Nat.count Nat.Prime (b+2) = Nat.count Nat.Prime b + 1
      apply consecutive_count hb (by omega)
      intro x hx hx' hp
      have he : x = b+1 := by omega
      subst x
      rcases (hpat 1 (by omega)).mp hp with h | h | ⟨t, _, ht⟩
      · omega
      · omega
      · by_cases ht0 : t = 0
        · simp [ht0] at ht
        · have := Nat.le_mul_of_pos_left L (by omega : 0 < t)
          omega
    | succ i ih =>
      rw [← Nat.add_assoc, ← ih (by omega)]
      have hgap := hstep i hi
      apply consecutive_count (hf i (by omega)) (by omega)
      intro x hx hx' hp
      have hu : f (i+1) = (i+1)*L := if_neg (Nat.succ_ne_zero _)
      have hlow : i*L ≤ f i := by
        by_cases hz : i = 0 <;> simp [f, hz]
      have hmin : 2 ≤ f i := by
        by_cases hz : i = 0
        · simp [f, hz]
        · have := Nat.le_mul_of_pos_left L (by omega : 0 < i)
          omega
      have hmax := Nat.mul_le_mul_right L hi
      have hxl : b ≤ x := by omega
      rw [← Nat.add_sub_of_le hxl] at hp
      rcases (hpat (x-b) (by omega)).mp hp with h | h | ⟨t, _, ht⟩
      · omega
      · omega
      · by_cases hti : t ≤ i
        · have := Nat.mul_le_mul_right L hti
          omega
        · have := Nat.mul_le_mul_right L (show i+1 ≤ t by omega)
          omega
  have he := hcount m le_rfl
  rw [show f m = m*L from if_neg hm, show k+1+m = k+m.succ by omega] at he
  apply indexed_block (k := k) (by omega) (twin_gap hb hb2)
  · rw [← he]
    exact twin_gap hend hend2
  intro j hj hj'
  let i := j - (k+1)
  have hi : i < m := by unfold i; omega
  have h₁ := hcount i hi.le
  have h₂ := hcount (i+1) hi
  rw [show k+1+i = j by unfold i; omega] at h₁
  rw [show k+1+(i+1) = j+1 by unfold i; omega] at h₂
  rw [← h₂, ← h₁, Nat.nth_count (hf (i+1) hi), Nat.nth_count (hf i hi.le)]
  have := hstep i hi
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027833.main := by
  intro h₁ h₂
  exact ⟨upper_bound h₁, range_bound h₂⟩

end OMA.R_oeis_a027833_R2
