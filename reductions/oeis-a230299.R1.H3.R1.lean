import OMAReductions.R_oeis_a230299_R1

-- Reduction oeis-a230299.R1.H3.R1 of step oeis-a230299.R1.H3
-- Credit: @cngilliland

/-!
Use the shifted maps x ↦ x + s(x) + c, where s is decimal digit sum.
For each positive c consider the minimum number of targets needed to
catch every admissible entry into one decimal block. The depth of the
block is free, but all hits must occur inside it. The entry set grows
with the depth.

The minimum is nondecreasing in c by first passage and translation
(transport), and is at most (c + 48)/8 by counting residues (cheap).
Thus an unbounded minimum has arbitrarily high plateaus of length at
least eight. A bounded minimum is eventually constant. The two open
steps test for saving a single target in these two regimes.
-/

namespace OMA.R_oeis_a230299_R1_H3_R1

open OMA.S_oeis_a230299

lemma split_sum (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.sum_cons]

lemma lead_one {k x : ℕ} (hx : x < 10^k) :
    (Nat.digits 10 (10^k + x)).sum = 1 + (Nat.digits 10 x).sum := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have : x = 0 := by omega
    subst x
    decide
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    rw [split_sum (10^k * 10 + x), split_sum x,
      show (10^k * 10 + x) / 10 = 10^k + x / 10 by omega,
      ih (by omega)]
    omega

lemma power_residue (k : ℕ) : 10^k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

lemma room (n : ℕ) : 100*(n+1) + 9*(n+5) + 10 < 10^(n+5) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ + 5 = (n+5)+1 by omega, pow_succ]
    omega

/-- A saving of one target across seven shifts, required only for large budgets. -/
def H1 : Prop :=
  let river (c x : ℕ) : ℕ := digitAdd x + c
  let Cover (c k : ℕ) (S : Finset ℕ) : Prop :=
    c + 9*k + 10 < 10^k ∧
    ∀ x : ℕ, x < c + 9*k → 9 ∣ x + c →
      ∃ j : ℕ, (river c)^[j] x ∈ S ∧ (river c)^[j] x < 10^k
  let fits (c r : ℕ) : Prop := ∃ k S, Cover c k S ∧ S.card ≤ r
  ∃ B : ℕ, ∀ c ≥ 1, ∀ r ≥ B, fits (c+7) (r+1) → fits c r

/-- At each fixed budget, a one-target saving across a single shift
is possible cofinally, whenever the larger budget is available. -/
def H2 : Prop :=
  let river (c x : ℕ) : ℕ := digitAdd x + c
  let Cover (c k : ℕ) (S : Finset ℕ) : Prop :=
    c + 9*k + 10 < 10^k ∧
    ∀ x : ℕ, x < c + 9*k → 9 ∣ x + c →
      ∃ j : ℕ, (river c)^[j] x ∈ S ∧ (river c)^[j] x < 10^k
  let fits (c r : ℕ) : Prop := ∃ k S, Cover c k S ∧ S.card ≤ r
  ∀ r : ℕ, 1 ≤ r → ∀ C : ℕ, ∃ c ≥ C, fits (c+1) (r+1) → fits c r

theorem main : H1 → H2 → OMA.R_oeis_a230299_R1.H3 := by
  let river (c x : ℕ) : ℕ := digitAdd x + c
  let Cover (c k : ℕ) (S : Finset ℕ) : Prop :=
    c + 9*k + 10 < 10^k ∧
    ∀ x : ℕ, x < c + 9*k → 9 ∣ x + c →
      ∃ j : ℕ, (river c)^[j] x ∈ S ∧ (river c)^[j] x < 10^k
  let fits (c r : ℕ) : Prop := ∃ k S, Cover c k S ∧ S.card ≤ r

  have shift_iter (c k j x : ℕ) (h : (river (c+1))^[j] x < 10^k) :
      (river c)^[j] (10^k + x) = 10^k + (river (c+1))^[j] x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at h
      have h' : (river (c+1))^[j] x < 10^k := by
        unfold river digitAdd at h ⊢
        omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih h']
      generalize (river (c+1))^[j] x = u at h' ⊢
      simp only [river, digitAdd, lead_one h']
      omega

  have entry {c k x : ℕ} (hc : 0 < c) (hx : x < 10^k) (hd : 9 ∣ x + c) :
      ∃ i z : ℕ, (river c)^[i] x = 10^k + z ∧ z < c + 9*k ∧ 9 ∣ z + (c+1) := by
    revert x
    apply Nat.strong_decreasing_induction
    · exact ⟨10^k, fun m hm h _ => by omega⟩
    · intro n ih hn hd
      have hs : n < river c n := by unfold river digitAdd; omega
      have hm : 9 ∣ river c n + c := by
        have h := Nat.modEq_nine_digits_sum n
        unfold Nat.ModEq at h
        unfold river digitAdd
        omega
      by_cases hb : river c n < 10^k
      · obtain ⟨i,z,hi,hz,h9⟩ := ih _ hs hb hm
        exact ⟨i+1,z,by rw [Function.iterate_succ_apply]; exact hi,hz,h9⟩
      · have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn
        have hs' := OMA.R_oeis_a230299_R1.digit_sum_bound (Nat.digits 10 n)
          (fun _ h => Nat.digits_lt_base (by decide) h)
        have h9 := power_residue k
        refine ⟨1,river c n - 10^k,?_,?_,?_⟩
        · rw [Function.iterate_one]; omega
        · unfold river digitAdd; omega
        · omega

  have transport {c k L : ℕ} {S : Finset ℕ} (hc : 0 < c) (h : Cover (c+1) k S)
      (hl : k < L) (hu : c + 9*L ≤ 10^k) :
      Cover c L (S.image (10^k + ·)) := by
    have hb : 10^k * 10 ≤ 10^L := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hl
    have ht := h.1
    refine ⟨by omega, ?_⟩
    intro x hx hd
    obtain ⟨i,z,hi,hz,h9⟩ := entry hc (lt_of_lt_of_le hx hu) hd
    obtain ⟨j,hj,hb'⟩ := h.2 z (by omega) h9
    refine ⟨j+i,?_⟩
    rw [Function.iterate_add_apply, hi, shift_iter c k j z hb']
    exact ⟨Finset.mem_image.mpr ⟨_,hj,rfl⟩,by omega⟩

  have descend {r c : ℕ} (hc : 0 < c) (d : ℕ) (h : fits (c+d) r) :
      ∃ k S, d ≤ k ∧ Cover c k S ∧ S.card ≤ r := by
    induction d generalizing c with
    | zero =>
      obtain ⟨k,S,hs,hr⟩ := h
      exact ⟨k,S,Nat.zero_le k,hs,hr⟩
    | succ d ih =>
      obtain ⟨k,S,hk,hs,hr⟩ := ih (c := c+1) (by omega) (by rwa [show c+1+d = c+d.succ by omega])
      have ht := hs.1
      exact ⟨k+1,_,by omega,transport hc hs (Nat.lt_succ_self k) (by omega),
        Finset.card_image_le.trans hr⟩

  have cheap (c : ℕ) : ∃ r, fits c r ∧ 8*r ≤ c + 48 := by
    let k := c/100 + 5
    let r := c/9 + k + 1
    have hx : c + 9*k + 10 < 10^k := by
      have h := room (c/100)
      unfold k
      omega
    refine ⟨r,⟨k,(Finset.range r).image (fun i => 9*(i+(c+8)/9)-c),⟨hx,?_⟩,
      Finset.card_image_le.trans (Finset.card_range r).le⟩,by unfold r k; omega⟩
    rintro x hl ⟨i,hi⟩
    refine ⟨0,?_,by simpa using (show x < 10^k by omega)⟩
    exact Finset.mem_image.mpr ⟨i-(c+8)/9,Finset.mem_range.mpr (by unfold r; omega),by
      simp only [Function.iterate_zero_apply]; omega⟩

  have window {k : ℕ} {S : Finset ℕ} (h : Cover 1 k S) (hr : S.card ≤ 1) :
      ∃ y : ℕ, ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), 9 ∣ x → ∃ j : ℕ, digitAdd^[j] x = y := by
    have hu : ∃ y : ℕ, ∀ z ∈ S, z = y := by
      by_cases he : S.Nonempty
      · obtain ⟨y,hy⟩ := he
        exact ⟨y,fun _ hz => Finset.card_le_one.mp hr _ hz _ hy⟩
      · exact ⟨0,fun z hz => (he ⟨z,hz⟩).elim⟩
    obtain ⟨y,hy⟩ := hu
    refine ⟨10^k + y,?_⟩
    intro x hx hd
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hx
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le ha
    have hm := power_residue k
    obtain ⟨j,hj,ht⟩ := h.2 z (by omega) (by omega)
    have he : river 0 = digitAdd := by funext x; simp [river]
    refine ⟨j,?_⟩
    rw [← he, shift_iter 0 k j z ht, hy _ hj]

  rintro ⟨B,hB⟩ h₂
  have bound : ∀ c ≥ 1, fits c (B+1) := by
    intro c hc
    by_contra bad
    have obstruction (j : ℕ) : ¬ fits (c + 7*j) (B+1+j) := by
      induction j with
      | zero => simpa using bad
      | succ j ih =>
        intro h
        apply ih
        apply hB _ (by omega) _ (by omega)
        rwa [show c + 7*j + 7 = c + 7*j.succ by omega]
    obtain ⟨r,⟨k,S,hs,hr⟩,hu⟩ := cheap (c + 7*(c+48))
    exact obstruction (c+48) ⟨k,S,hs,by omega⟩
  have lower (b : ℕ) (hb : ∀ c ≥ 1, fits c (b+1)) : ∀ c ≥ 1, fits c 1 := by
    induction b with
    | zero => exact hb
    | succ b ih =>
      apply ih
      intro c hc
      obtain ⟨d,hd,hd'⟩ := h₂ (b+1) (by omega) c
      obtain ⟨k,S,_,hs,hr⟩ := descend hc (d-c) (r := b+1)
        (by rw [Nat.add_sub_of_le hd]; exact hd' (hb _ (by omega)))
      exact ⟨k,S,hs,hr⟩
  intro K
  obtain ⟨k,S,hk,hs,hr⟩ := descend (c := 1) (by decide) K (lower B bound _ (by omega))
  exact ⟨k,hk,window hs hr⟩

end OMA.R_oeis_a230299_R1_H3_R1
