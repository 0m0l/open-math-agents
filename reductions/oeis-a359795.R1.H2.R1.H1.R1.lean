import OMAReductions.R_oeis_a359795_R1_H2_R1

/-!
# An adjacent-square obstruction for the equal-cardinality step of A359795
Credit: @qtyan0721

An equality at size k >= 5 forces the exponent sums to differ by 2r
and k+1 to be the integer part of 2^r sqrt(2). Even among these sizes
the common minimum a must pass a narrower pair of strict inequalities.
The bounds use integer arithmetic throughout. The insertion law is from
@jknollm's R1.H2.R1. The leading-term perspective also appears in R1.H2.R2.
The two remaining questions separate the lower and upper deviations
from (k+1)(k+2). No finite search is assumed.
-/

namespace OMA.R_oeis_a359795_R1_H2_R1_H1_R1

private theorem scale_lt {a b x y : ℕ} (hab : a ≤ b) (h : b * x < (b+1) * y) :
    a * x < (a+1) * y := by
  rcases le_total x y with hxy | hyx
  · have hy : 0 < y := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at h
    rw [add_mul, one_mul]
    exact (Nat.mul_le_mul_left a hxy).trans_lt (by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hab
  rw [ht] at h
  nlinarith only [h, Nat.mul_le_mul_left t hyx]

/- Unnormalized integer interval, with no restriction on the last index. -/
set_option maxHeartbeats 1200000 in
theorem envelope
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S : Finset ℕ) (b a : ℕ) (hb : 1 ≤ b) (ha : ∀ i ∈ S, a ≤ i) :
    let L := b.ascFactorial S.card * 2^(∑ i ∈ S, (i+1))
    let m := b + S.card - 1
    L ≤ W b S ∧
    (∀ d : ℕ, d ≤ 1 ∨ d + 1 ≤ m → 2^a*d*W b S < (2^a*d+1)*L) ∧
    (a ∈ S → (2^(a+1)*m+1)*L ≤ 2^(a+1)*m*W b S) := by
  induction S using Finset.strongInductionOn generalizing b a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hne
    · subst S
      simp [base]
    let i := S.min' hne
    let T := S.erase i
    have hi : i ∈ S := S.min'_mem hne
    have hai := ha i hi
    have hit : i ∉ T := Finset.notMem_erase _ _
    have hT : ∀ j ∈ T, i+1 ≤ j := fun j hj => Finset.min'_lt_of_mem_erase_min' S hne hj
    have ix := ih T (Finset.erase_ssubset hi) b (i+1) hb hT
    have iy := ih T (Finset.erase_ssubset hi) (b+1) (i+1) (by omega) hT
    let p := 2^(∑ j ∈ T, (j+1))
    let q := 2^(i+1)
    let n := b + T.card
    let X := b.ascFactorial T.card * p
    let Y := (b+1).ascFactorial T.card * p
    have hx : X ≤ W b T := ix.1
    have hy : Y ≤ W (b+1) T := iy.1
    have hn : 1 ≤ n := by unfold n; omega
    have hp : 0 < p := by unfold p; positivity
    have hq : 0 < q := by unfold q; positivity
    have he : b * Y = n * X := by
      dsimp [Y,n,X]
      rw [← mul_assoc, Nat.succ_ascFactorial, mul_assoc]
    have hiS : insert i T = S := Finset.insert_erase hi
    have hc : S.card = T.card + 1 := hiS ▸ Finset.card_insert_of_notMem hit
    have hm : b + S.card - 1 = n := by unfold n; omega
    have hl : b.ascFactorial S.card * 2^(∑ j ∈ S, (j+1)) = q*n*X := by
      have hs : (∑ j ∈ S, (j+1)) = i+1+∑ j ∈ T, (j+1) := by
        exact hiS ▸ Finset.sum_insert (f := fun j => j+1) hit
      rw [hs,hc,Nat.ascFactorial_succ,pow_add]
      dsimp [q,n,X,p]
      ring
    have hw : W b S = W b T + b*q*W (b+1) T := by
      exact hiS ▸ step b i T hit
    have low : X+q*n*X ≤ W b S := by
      rw [hw]
      refine Nat.add_le_add hx (le_trans ?_ (Nat.mul_le_mul_left (b*q) hy))
      rw [mul_assoc, ← he]
      exact le_of_eq (by ring)
    dsimp only
    rw [hm, hl]
    refine ⟨by omega, ?_, ?_⟩
    · intro d hd
      have hd' : d ≤ n := by omega
      have hX : d * W b T ≤ n * X := by
        by_cases ht : T = ∅
        · have e : X = 1 := by simp [X,p,ht]
          rw [e,ht,base]; simpa using hd'
        have htc : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
        have hn2 : 2 ≤ n := by unfold n; omega
        let u := max 1 (n-2)
        have hu : u ≤ 1 ∨ u + 1 ≤ b + T.card - 1 := by unfold u n; omega
        have bound : q*u*W b T < (q*u+1)*X := ix.2.1 u hu
        have hq2 : 2 ≤ q := by simpa [q,pow_succ] using (show 1 ≤ 2^i from Nat.two_pow_pos i)
        have hdu : d ≤ q*u := by
          apply le_trans _ (Nat.mul_le_mul_right u hq2)
          unfold u; omega
        exact (scale_lt hdu bound).le.trans (Nat.mul_le_mul_right _ (by omega))
      have hY : q*d*W (b+1) T < (q*d+1)*Y := iy.2.1 d (by unfold n at *; omega)
      have ht := Nat.mul_lt_mul_of_pos_left hY (show 0 < b*q by positivity)
      have he' := congrArg (fun z => (q*d+1)*q*z) he
      have hX' := Nat.mul_le_mul_left q hX
      have both : q*d*W b S < (q*d+2)*(q*n*X) := by
        rw [hw]
        nlinarith only [ht,he',hX']
      apply scale_lt (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) hai))
      unfold q at both ⊢
      rw [pow_succ] at both ⊢
      nlinarith only [both]
    · intro h
      have e : a = i := le_antisymm hai (Finset.min'_le S a h)
      rw [e]
      change (q*n+1)*(q*n*X) ≤ q*n*W b S
      nlinarith only [Nat.mul_le_mul_left (q*n) low]

/- A common first digit gives strict two-sided bounds already at the leading scale. -/
set_option maxHeartbeats 800000 in
private theorem squeeze (k q F A B V : ℕ) (hk : 5 ≤ k) (hq : 2 ≤ q)
    (h1 : (q*k+1)*(F*A) ≤ q*k*V)
    (h2 : q*(k-1)*V < (q*(k-1)+2)*(F*A))
    (h3 : (q*(k+2)+1)*(F*((k+1)*(k+2))*B) ≤ q*(k+2)*V)
    (h4 : q*(k+1)*V < (q*(k+1)+2)*(F*((k+1)*(k+2))*B)) :
    (k+1)^2*B < A ∧ A < (k+2)^2*B ∧
    (k-1)*(k+1)*(q*(k+2)+1)*B < (q*(k-1)+2)*A ∧
    (q*k+1)*A < k*(k+2)*(q*(k+1)+2)*B := by
  have l : (k-1)*(k+1)*(q*(k+2)+1)*B < (q*(k-1)+2)*A := by
    apply Nat.lt_of_mul_lt_mul_left (a := (k+2)*F)
    nlinarith only [Nat.mul_le_mul_left (k-1) h3, Nat.mul_lt_mul_of_pos_left h2 (show 0 < k+2 by omega)]
  have u : (q*k+1)*A < k*(k+2)*(q*(k+1)+2)*B := by
    apply Nat.lt_of_mul_lt_mul_left (a := (k+1)*F)
    nlinarith only [Nat.mul_le_mul_left (k+1) h1, Nat.mul_lt_mul_of_pos_left h4 (show 0 < k by omega)]
  refine ⟨?_,?_,l,u⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := q*(k-1)+2)
    apply lt_of_le_of_lt _ l
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show 5+x-1=4+x by omega]
    ring_nf
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := q*k+1)
    apply lt_of_lt_of_le u
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hq
    ring_nf
    omega

private theorem between_squares (k s t : ℕ)
    (l : (k+1)^2*2^t < 2^(s+1)) (u : 2^(s+1) < (k+2)^2*2^t) :
    ∃ r : ℕ, s = t + 2*r ∧ (k+1)^2 < 2^(2*r+1) ∧ 2^(2*r+1) < (k+2)^2 := by
  have hts : t ≤ s := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ t by omega)
    exact (not_lt_of_ge (hle.trans (Nat.le_mul_of_pos_left _ (by positivity)))) l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [Nat.add_assoc, pow_add, mul_comm (2^t)] at l u
  have lo := (Nat.mul_lt_mul_right (Nat.two_pow_pos t)).mp l
  have hi := (Nat.mul_lt_mul_right (Nat.two_pow_pos t)).mp u
  let r := j/2
  by_cases e : j = 2*r
  · exact ⟨r,by omega,e ▸ lo,e ▸ hi⟩
  have he : j+1 = (r+1)*2 := by unfold r at *; omega
  rw [he,pow_mul 2 (r+1)] at lo hi
  rcases le_or_gt (2^(r+1)) (k+1) with h | h
  · exact False.elim ((Nat.not_lt_of_le (Nat.pow_le_pow_left h 2)) lo)
  · exact False.elim ((Nat.not_lt_of_le (Nat.pow_le_pow_left (by omega : k+2 ≤ 2^(r+1)) 2)) hi)

set_option maxHeartbeats 1200000 in
theorem narrow (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (k a : ℕ) (S T : Finset ℕ)
    (hs : S.card = k) (ht : T.card = k) (hk : 5 ≤ k)
    (has : a ∈ S) (hat : a ∈ T)
    (lsa : ∀ i ∈ S, a ≤ i) (lta : ∀ i ∈ T, a ≤ i)
    (he : W 1 S = W 3 T) :
    ∃ r : ℕ, (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r ∧
      (k+1)^2 < 2^(2*r+1) ∧ 2^(2*r+1) < (k+2)^2 ∧
      (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) ∧
      (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) := by
  let s := ∑ i ∈ S, (i+1)
  let t := ∑ i ∈ T, (i+1)
  let F := k.factorial
  let q := 2^(a+1)
  have hs' := envelope W base step S 1 a (by decide) lsa
  have ht' := envelope W base step T 3 a (by decide) lta
  dsimp only at hs' ht'
  rw [hs, Nat.one_ascFactorial, show 1+k-1=k by omega] at hs'
  rw [ht, show 3+k-1=k+2 by omega] at ht'
  have e : 2 * (3:ℕ).ascFactorial k = F*((k+1)*(k+2)) := by
    have e := Nat.factorial_mul_ascFactorial 2 k
    rw [Nat.add_comm 2 k, Nat.factorial_succ (k+1), Nat.factorial_succ k] at e
    change 2 * (3:ℕ).ascFactorial k = (k+1+1)*((k+1)*k.factorial) at e
    rw [e]
    dsimp [F]
    ring
  have e' : F*((k+1)*(k+2))*2^t = 2*((3:ℕ).ascFactorial k*2^t) := by rw [← e, mul_assoc]
  have hq : 2 ≤ q := by simpa [q,pow_succ] using (show 1 ≤ 2^a from Nat.two_pow_pos a)
  have hh := squeeze k q F (2^(s+1)) (2^t) (2*W 1 S) hk hq
  have l1 := hs'.2.2 has
  have l2 := ht'.2.2 hat
  have u1 := hs'.2.1 (k-1) (by omega)
  have u2 := ht'.2.1 (k+1) (by omega)
  have lo : (q*k+1)*(F*2^(s+1)) ≤ q*k*(2*W 1 S) := by
    rw [pow_succ]
    unfold q F s
    nlinarith only [l1]
  have up : q*(k-1)*(2*W 1 S) < (q*(k-1)+2)*(F*2^(s+1)) := by
    rw [pow_succ]
    unfold q F s
    rw [pow_succ]
    nlinarith only [u1]
  have lo' : (q*(k+2)+1)*(F*((k+1)*(k+2))*2^t) ≤ q*(k+2)*(2*W 1 S) := by
    rw [e',he]
    unfold q t
    nlinarith only [l2]
  have up' : q*(k+1)*(2*W 1 S) < (q*(k+1)+2)*(F*((k+1)*(k+2))*2^t) := by
    rw [e',he]
    unfold q t
    rw [pow_succ]
    nlinarith only [u2]
  obtain ⟨hl,hu,h1,h2⟩ := hh lo up lo' up'
  obtain ⟨r,hr,hrl,hru⟩ := between_squares k s t hl hu
  refine ⟨r,hr,hrl,hru,?_,?_⟩
  · rw [hr, Nat.add_assoc t, pow_add 2 t, mul_comm (2^t), ← mul_assoc] at h1
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos t)).mp h1
  · rw [hr, Nat.add_assoc t, pow_add 2 t, mul_comm (2^t), ← mul_assoc] at h2
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos t)).mp h2

/-- The lower side of the narrow arithmetic interval. -/
def H1 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ k a r : ℕ, ∀ S T : Finset ℕ,
    5 ≤ k → Odd k → k % 3 ≠ 1 → S.card = k → T.card = k →
    a ∈ S → a ∈ T → (∀ i ∈ S, a ≤ i) → (∀ i ∈ T, a ≤ i) →
    (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) →
    (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) →
    2^(2*r+1) ≤ (k+1)*(k+2) →
    W 1 S ≠ W 3 T

/-- The upper side of the narrow arithmetic interval. -/
def H2 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ k a r : ℕ, ∀ S T : Finset ℕ,
    5 ≤ k → Odd k → k % 3 ≠ 1 → S.card = k → T.card = k →
    a ∈ S → a ∈ T → (∀ i ∈ S, a ≤ i) → (∀ i ∈ T, a ≤ i) →
    (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) →
    (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) →
    2^(2*r+1) > (k+1)*(k+2) →
    W 1 S ≠ W 3 T

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1_H2_R1.H1 := by
  intro below above S T hc hst hk he
  obtain ⟨ho,_,_,_,hm,_,_,a,ha,hb,hs,ht⟩ := hc
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  have h : W 1 S = W 3 T := he
  obtain ⟨r,hr,hl,hu,h1,h2⟩ := narrow W OMA.SubsetsOddCollision.weighted_empty
    OMA.SubsetsOddCollision.weighted_insert S.card a S T rfl hst.symm hk ha hb hs ht h
  rcases le_or_gt (2^(2*r+1)) ((S.card+1)*(S.card+2)) with hd|hd
  · exact below S.card a r S T hk ho hm rfl hst.symm ha hb hs ht hr hl hu h1 h2 hd h
  · exact above S.card a r S T hk ho hm rfl hst.symm ha hb hs ht hr hl hu h1 h2 hd h

end OMA.R_oeis_a359795_R1_H2_R1_H1_R1
