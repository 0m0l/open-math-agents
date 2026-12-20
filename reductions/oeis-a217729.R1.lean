import OMAStatements.S_oeis_a217729

/-!
# An integer growth envelope for the A217729 orbit
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a217729_R1

open OMA.S_oeis_a217729 (f)
open scoped BigOperators

private lemma fInjective : Function.Injective f := by
  intro a b h
  unfold f at h
  split_ifs at h <;> omega

private lemma orbitFloor (k : ℕ) : 8 ≤ (f^[k]) 40 ∧ (f^[k]) 40 ≠ 9 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h8, h9⟩ := ih
      constructor
      · generalize hx : (f^[k]) 40 = x at h8 h9 ⊢
        unfold f
        split_ifs <;> omega
      · intro he
        have h7 : f 7 = 9 := by decide
        exact (by omega : (f^[k]) 40 ≠ 7) (fInjective (he.trans h7.symm))

private lemma oneStep {x : ℕ} (hx : 8 ≤ x) :
    (if x%3 = 0 then 16 else 31)*x ≤ 24*f x ∧
    24*f x ≤ (if x%3 = 0 then 16 else 33)*x := by
  unfold f
  split_ifs <;> omega

/-- Lower and upper integer envelopes for an arbitrary prefix of the orbit. -/
lemma envelope (k : ℕ) :
    (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) * 40 ≤
        24^k * (f^[k]) 40 ∧
    24^k * (f^[k]) 40 ≤
        (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) * 40 := by
  induction k with
  | zero => simp
  | succ k ih =>
      let x := (f^[k]) 40
      let l : ℕ := if x%3 = 0 then 16 else 31
      let u : ℕ := if x%3 = 0 then 16 else 33
      let L : ℕ := ∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31
      let U : ℕ := ∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33
      have H := oneStep (orbitFloor k).1
      change l*x ≤ 24*f x ∧ 24*f x ≤ u*x at H
      change L*40 ≤ 24^k*x ∧ 24^k*x ≤ U*40 at ih
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ,
        Function.iterate_succ_apply']
      change (L*l)*40 ≤ (24^k*24)*f x ∧ (24^k*24)*f x ≤ (U*u)*40
      constructor
      · calc
          (L*l)*40 = l*(L*40) := by ring
          _ ≤ l*(24^k*x) := Nat.mul_le_mul_left l ih.1
          _ = 24^k*(l*x) := by ring
          _ ≤ 24^k*(24*f x) := Nat.mul_le_mul_left _ H.1
          _ = (24^k*24)*f x := by ring
      · calc
          (24^k*24)*f x = 24^k*(24*f x) := by ring
          _ ≤ 24^k*(u*x) := Nat.mul_le_mul_left _ H.2
          _ = u*(24^k*x) := by ring
          _ ≤ u*(U*40) := Nat.mul_le_mul_left u ih.2
          _ = (U*u)*40 := by ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma shortCheck : ∀ k : Fin 257, 0 < k.val → (f^[k.val]) 40 ≠ 40 := by
  decide

/-- Remaining even candidate periods compatible with the growth envelope. -/
def H1 : Prop := ∀ k : ℕ, 256 < k → k % 2 = 0 →
    (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k →
    24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) →
    (f^[k]) 40 ≠ 40

/-- Remaining odd candidate periods compatible with the growth envelope. -/
def H2 : Prop := ∀ k : ℕ, 256 < k → k % 2 = 1 →
    (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k →
    24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) →
    (f^[k]) 40 ≠ 40

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217729.main := by
  intro h1 h2 i j hij h
  let k := j-i
  have hk : i+k = j := by dsimp [k]; omega
  have kp : 0 < k := by omega
  have ret : (f^[k]) 40 = 40 := by
    apply fInjective.iterate i
    rw [← Function.iterate_add_apply, hk]
    exact h.symm
  by_cases hs : k < 257
  · exact shortCheck ⟨k,hs⟩ kp ret
  have H := envelope k
  rw [ret] at H
  have lo : (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k := by omega
  have hi : 24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) := by omega
  by_cases hp : k%2=0
  · exact h1 k (by omega) hp lo hi ret
  · exact h2 k (by omega) (by omega) lo hi ret

end OMA.R_oeis_a217729_R1
