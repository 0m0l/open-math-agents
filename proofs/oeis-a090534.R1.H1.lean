import OMAReductions.R_oeis_a090534_R1

-- Step oeis-a090534.R1.H1
-- Credit: @Cameron-Lyons
-- The digit transitions were also described by @perturbedmuffin in note 537387.

namespace PrimeWindows090534

open Finset

/-- Work with the little-endian digits until the last step. -/
private def Good (k x : ℕ) : Prop :=
  (Nat.digits 10 x).length = k ∧
  ∀ i : ℕ, i+1 < k →
    (10 * (Nat.digits 10 x).getD (i+1) 0 + (Nat.digits 10 x).getD i 0).Prime

private lemma push {k x d : ℕ} (hk : 0 < k) (hx : Good k x) (hd : d < 10)
    (hp : (10 * (x%10) + d).Prime) : Good (k+1) (10*x + d) := by
  have hx0 : 0 < x := by
    obtain ⟨h, _⟩ := hx
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.digits_zero, List.length_nil] at h
    omega
  have h : Nat.digits 10 (10*x + d) = d :: Nat.digits 10 x := by
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 10*x + d),
      show (10*x + d)%10 = d by omega, show (10*x + d)/10 = x by omega]
  unfold Good
  rw [h, List.length_cons, hx.1]
  refine ⟨rfl, ?_⟩
  rintro (_ | i) hi
  · have he : (Nat.digits 10 x).getD 0 0 = x % 10 := by
      rw [Nat.digits_def' (by decide : 1 < 10) hx0]
      rfl
    change (10 * (Nat.digits 10 x).getD 0 0 + d).Prime
    rwa [he]
  · exact hx.2 i (by omega)

/-- Keep the units digit in {1,3,7}. For 1 and 7 use the same fourteen
three-digit suffixes. For 3 replace the suffixes beginning with 3 or 9. -/
private def choices (d : ℕ) : Finset ℕ :=
  if d = 3 then {111,113,117,131,137,171,173,197,711,713,717,731,737,797}
  else {111,113,117,131,137,171,173,197,311,313,317,371,373,971}

private def State (u : ℕ) := u = 1 ∨ u = 3 ∨ u = 7

private lemma choices_spec {d : ℕ} (hd : State d) :
    (choices d).card = 14 ∧ ∀ w ∈ choices d, w < 1000 ∧
    (10 * d + w / 100).Prime ∧ (10 * (w / 100) + w / 10 % 10).Prime ∧
    (10 * (w / 10 % 10) + w % 10).Prime ∧ (w % 10 = 1 ∨ w % 10 = 3 ∨ w % 10 = 7) := by
  rcases hd with rfl | rfl | rfl <;> decide +kernel

private lemma extend {k x w : ℕ} (hk : 0 < k) (hx : Good k x)
    (hs : State (x % 10)) (hw : w ∈ choices (x % 10)) :
    Good (k+3) (1000*x + w) ∧ State ((1000*x + w) % 10) := by
  obtain ⟨hb, ha, hp, hq, ht⟩ := (choices_spec hs).2 w hw
  have h1 := push hk hx (by omega : w / 100 < 10) ha
  have h2 := push (by omega) h1 (Nat.mod_lt (w/10) (by decide : 0 < 10))
    (by rwa [show (10*x + w/100)%10 = w/100 by omega])
  have h3 := push (by omega) h2 (Nat.mod_lt w (by decide : 0 < 10))
    (by rwa [show (10*(10*x + w/100) + w/10%10)%10 = w/10%10 by omega])
  rw [show 10*(10*(10*x + w/100) + w/10%10) + w%10 = 1000*x + w by omega] at h3
  exact ⟨h3, by rwa [show (1000*x + w)%10 = w%10 by omega]⟩


/-- Distinct initial strings give disjoint families by division by 1000. -/
private lemma family (r : ℕ) :
    ∃ S : Finset ℕ, S.card = 14^r ∧
      ∀ x ∈ S, Good (3*(r+1)) x ∧ State (x % 10) := by
  induction r with
  | zero =>
    refine ⟨{111}, by simp, ?_⟩
    intro x hx
    obtain rfl : x = 111 := mem_singleton.mp hx
    refine ⟨⟨by decide, fun i hi => ?_⟩, Or.inl (by decide)⟩
    have : i ≤ 1 := by omega
    interval_cases i <;> decide
  | succ r ih =>
    obtain ⟨S, hc, hs⟩ := ih
    let F := fun x => (choices (x % 10)).image (fun w => 1000*x+w)
    have hdiv (x : ℕ) (hx : x ∈ S) (v : ℕ) (hv : v ∈ F x) : v/1000 = x := by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have := ((choices_spec (hs x hx).2).2 w hw).1
      omega
    have disj : (S : Set ℕ).PairwiseDisjoint F := by
      apply Finset.pairwiseDisjoint_iff.mpr
      rintro x hx y hy ⟨v, hv⟩
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      exact (hdiv x hx v h1).symm.trans (hdiv y hy v h2)
    have hcard (x) (hx : x ∈ S) : (F x).card = 14 := by
      dsimp only [F]
      rw [card_image_of_injective _ (fun u v => Nat.add_left_cancel)]
      exact (choices_spec (hs x hx).2).1
    refine ⟨S.biUnion F, ?_, ?_⟩
    · rw [card_biUnion disj, sum_congr rfl hcard, sum_const, smul_eq_mul, hc, pow_succ]
    · intro v hv
      obtain ⟨x, hx, hv⟩ := mem_biUnion.mp hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      rw [show 3*(r.succ+1) = 3*(r+1)+3 by omega]
      exact extend (by omega) (hs x hx).1 (hs x hx).2 hw

/-- An explicit starting point, after which the exponential gain dominates
the cubic factor. -/
private lemma growth (r : ℕ) (hr : 64 ≤ r) :
    (r+2)^2 * (10^(r+2) * (12 * (r+2))) < 14^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hc : (r+1+2)^3 * 10 ≤ (r+2)^3 * 14 := by
      have hh := Nat.mul_le_mul_right ((r+2)^2) hr
      nlinarith [sq_nonneg (r+2), Nat.le_self_pow (by decide : 2 ≠ 0) (r+2)]
    rw [pow_succ 14, show r.succ+2 = r+2+1 by omega, pow_succ 10]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 14))
    calc
      _ = (r+1+2)^3 * 10 * (10^(r+2)*12) := by ring
      _ ≤ (r+2)^3 * 14 * (10^(r+2)*12) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring


/-- Finish with 111. This gives residue 3 modulo 4 without imposing any
additional restrictions on the previous blocks. -/
theorem lower_bound (r : ℕ) :
    ∃ A : Finset ℕ, A.card = 14^r ∧ ∀ x ∈ A,
      x < 10^(3*(r+2)) ∧ x%4 = 3 ∧ (Nat.digits 10 x).reverse.length = 3*(r+2) ∧
      ∀ i : ℕ, i+1 < 3*(r+2) →
        (10 * (Nat.digits 10 x).reverse.getD i 0 +
          (Nat.digits 10 x).reverse.getD (i+1) 0).Prime := by
  obtain ⟨S, hc, hs⟩ := family r
  refine ⟨S.image (fun x => 1000*x+111), ?_, ?_⟩
  · rw [card_image_of_injective _ (by intro x y h; dsimp only at h; omega)]
    exact hc
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨h, hs⟩ := hs x hx
    have hw : 111 ∈ choices (x%10) := by unfold choices; split <;> decide
    obtain ⟨hlen, hwin⟩ := (extend (by omega) h hs hw).1
    have he : (Nat.digits 10 (1000*x+111)).length = 3*(r+2) := by omega
    refine ⟨?_, by omega, by rw [List.length_reverse, he], ?_⟩
    · exact (Nat.lt_base_pow_length_digits (m := 1000*x+111)
        (by decide : 1 < 10)).trans_eq (congrArg (10 ^ ·) he)
    · intro i hi
      rw [List.getD_reverse _ (by omega), List.getD_reverse _ (by omega), he,
        show 3*(r+2)-1-i = 3*(r+2)-1-(i+1)+1 by omega]
      exact hwin _ (by omega)

end PrimeWindows090534

theorem OMA.solution : OMA.R_oeis_a090534_R1.H1 := by
  refine ⟨66, fun m hm => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r+2 := ⟨m-2, by omega⟩
  obtain ⟨A, hc, ha⟩ := PrimeWindows090534.lower_bound r
  exact ⟨A, ha, by rw [hc]; exact PrimeWindows090534.growth _ (by omega)⟩

