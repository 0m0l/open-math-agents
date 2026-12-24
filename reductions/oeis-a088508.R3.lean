import OMAStatements.S_oeis_a088508

-- Reduction oeis-a088508.R3 of A088508: Smallest m such that n divides floor(Pi*10^m), Pi=3.14...
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a088508_R3

-- A set with minimal difference-set cardinality is a coset. In prime order,
-- two distinct elements already force this coset to contain zero.
private lemma zero_mem {p : ℕ} [Fact p.Prime] (S : Set (ZMod p))
    (h : (Set.image2 (· - ·) S S).ncard ≤ S.ncard)
    {a b : ZMod p} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : 0 ∈ S := by
  have eq : (fun x => x - a) '' S = Set.image2 (· - ·) S S := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,a,ha,rfl⟩
    · rw [Set.ncard_image_of_injective _ (show Function.Injective (fun x : ZMod p => x - a) by
        intro x y he; change x - a = y - a at he; linear_combination he)]
      exact h
  have step (x : ZMod p) (hx : x ∈ S) : x + (a - b) ∈ S := by
    have hh : x - b ∈ (fun y => y - a) '' S := eq.symm ▸
      (show x - b ∈ Set.image2 (· - ·) S S from ⟨x,hx,b,hb,rfl⟩)
    obtain ⟨y,hy,he⟩ := hh
    rwa [show x + (a - b) = y by linear_combination -he]
  have iter (k : ℕ) : a + k * (a - b) ∈ S := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ ih
  have hz := iter (-a / (a - b)).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (sub_ne_zero.mpr hne), add_neg_cancel] at hz

private lemma prev {m b : ℕ} (he : ⌊Real.pi * 10 ^ m⌋₊ = b * 10) :
    ∃ j : ℕ, ⌊Real.pi * 10 ^ j⌋₊ = b := by
  cases m with
  | zero =>
    have h : ⌊Real.pi * 10 ^ 0⌋₊ = 3 := by
      rw [pow_zero,mul_one]
      exact Nat.floor_eq_iff (by positivity) |>.mpr
        ⟨by norm_num; linarith [Real.pi_gt_three], by norm_num; linarith [Real.pi_lt_four]⟩
    omega
  | succ m =>
    refine ⟨m, ?_⟩
    have e := Nat.floor_div_natCast (Real.pi * 10 ^ (m+1)) 10
    rw [he, Nat.mul_div_cancel _ (by decide : 0 < 10), pow_succ, ← mul_assoc] at e
    norm_num at e
    exact e

-- The smooth moduli amount to long zero blocks with a 3-adic constraint.
def H1 : Prop := ∀ k : ℕ, ∃ m : ℕ, 30 ^ k ∣ ⌊Real.pi * 10 ^ m⌋₊

-- For primes not dividing 30, test only the cardinality of a difference set.
-- The elements of S are the quotients of prefixes divisible by d, modulo p.
def H2 : Prop := ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ 30 →
  let S : Set (ZMod p) := {x | ∃ m b : ℕ, ⌊Real.pi * 10 ^ m⌋₊ = d * b ∧ (b : ZMod p) = x}
  (Set.image2 (· - ·) S S).ncard ≤ S.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088508.main := by
  intro hs hd
  have aux : ∀ n : ℕ, 0 < n → ∀ k : ℕ, ∃ m : ℕ, n * 30 ^ k ∣ ⌊Real.pi * 10 ^ m⌋₊ := by
    apply induction_on_primes
    · intro h; omega
    · intro _ k; simpa using hs k
    intro p n hp ih hn k
    have hnp : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
    obtain ⟨m,b,hb⟩ := ih hnp (k+1)
    rw [pow_succ, ← mul_assoc] at hb
    by_cases hp30 : p ∣ 30
    · refine ⟨m, ?_⟩
      rw [hb, mul_assoc p, mul_comm p]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hp30) _
    let d := n * 30 ^ k
    let c := 3 * b
    have hm : ⌊Real.pi * 10 ^ m⌋₊ = d * c * 10 := by rw [hb]; unfold d c; ring
    obtain ⟨j,hj⟩ := prev hm
    have : Fact p.Prime := ⟨hp⟩
    let S : Set (ZMod p) := {x | ∃ i t : ℕ, ⌊Real.pi * 10 ^ i⌋₊ = d * t ∧ (t : ZMod p) = x}
    have hc : (c : ZMod p) ∈ S := ⟨j,c,hj,rfl⟩
    have h10 : (↑c * 10 : ZMod p) ∈ S :=
      ⟨m,c*10,by rw [hm, mul_assoc],by push_cast; rfl⟩
    have hz : (0 : ZMod p) ∈ S := by
      by_cases h : (c : ZMod p) = 0
      · rwa [← h]
      apply zero_mem S (hd d p (by unfold d; positivity) hp hp30) hc h10
      intro he
      have he9 : (c : ZMod p) * 9 = 0 := by linear_combination -he
      have h9 := (mul_eq_zero.mp he9).resolve_left h
      have hp9 := (ZMod.natCast_eq_zero_iff 9 p).mp (by norm_num; exact h9)
      have hp3 := hp.dvd_mul.mp (show p ∣ 3 * 3 from hp9)
      exact hp30 ((hp3.elim id id).trans (by decide))
    obtain ⟨i,t,hi,ht⟩ := hz
    refine ⟨i, ?_⟩
    rw [hi, mul_assoc p, mul_comm p]
    exact mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff t p).mp ht)
  intro n hn
  simpa using aux n hn 0

end OMA.R_oeis_a088508_R3 
