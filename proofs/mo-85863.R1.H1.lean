import OMAReductions.R_mo_85863_R1

noncomputable section

open Finset Polynomial
open OMA.S_mo_85863 OMA.R_mo_85863_R1

private def qTail (s m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (s-i))

private theorem qTail_zero {s m : ℕ} (h : s < m) : qTail s m = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
  simp

private theorem qTail_shift (s m : ℕ) : qTail (s+1) (m+1) = (1-X^(s+1)) * qTail s m := by
  unfold qTail
  rw [Finset.prod_range_succ']
  simp [Nat.succ_sub_succ_eq_sub, mul_comm]

private def qMoment (a s m : ℕ) : ℤ[X] := X^((a-m)*(s-m)) * qbinom a m * qTail s m

private theorem moment_shift (a s m : ℕ) :
    qMoment (a+1) (s+1) (m+1) =
      X^(s+1) * qMoment a (s+1) (m+1) + (1-X^(s+1)) * qMoment a s m := by
  by_cases hs : m ≤ s
  · by_cases ha : m < a
    · have hpow : (a-m)*(s-m)+(m+1) = (s+1)+(a-(m+1))*((s+1)-(m+1)) := by
        rw [show a-m = a-(m+1)+1 by omega, show s+1-(m+1)=s-m by omega, add_mul, one_mul]
        omega
      simp only [qMoment, Nat.succ_sub_succ_eq_sub, qbinom]
      rw [mul_add, add_mul, ← mul_assoc (X^_) (X^_), ← pow_add, hpow, pow_add]
      rw [show s + 1 - (m+1) = s-m by omega]
      rw [qTail_shift]
      ring
    · have hq : qbinom a (m+1) = 0 := qzero (by omega)
      simp only [qMoment, Nat.succ_sub_succ_eq_sub, qbinom, hq, mul_zero, add_zero, zero_add]
      rw [qTail_shift]
      ring
  · rw [qMoment, qTail_zero (by omega : s+1 < m+1), mul_zero]
    rw [qMoment, qTail_zero (by omega : s+1 < m+1), mul_zero, mul_zero]
    rw [qMoment, qTail_zero (by omega : s < m), mul_zero, mul_zero, add_zero]

private theorem qNewton (a s : ℕ) : (∑ m ∈ range (a+1), qMoment a s m) = 1 := by
  induction a generalizing s with
  | zero => simp [qMoment, qbinom, qTail]
  | succ a ih =>
    cases s with
    | zero =>
      rw [sum_range_succ']
      have hz : (∑ m ∈ range (a+1), qMoment (a+1) 0 (m+1)) = 0 :=
        sum_eq_zero fun m _ => by rw [qMoment, qTail_zero (Nat.zero_lt_succ _), mul_zero]
      simp [hz, qMoment, qbinom, qTail]
    | succ s =>
      rw [sum_range_succ']
      simp_rw [moment_shift]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih s]
      have hm0 : qMoment (a+1) (s+1) 0 = X^(s+1) * qMoment a (s+1) 0 := by
        simp [qMoment, qbinom, qTail, add_mul, pow_add, mul_comm]
      have hz : qMoment a (s+1) (a+1) = 0 := by
        rw [qMoment, qzero (Nat.lt_succ_self _), mul_zero, zero_mul]
      rw [sum_range_succ, hz, add_zero, hm0]
      have hi := sum_range_succ' (f := qMoment a (s+1)) a
      have he : (∑ m ∈ range a, qMoment a (s+1) (m+1)) + qMoment a (s+1) 0 = 1 := hi.symm.trans (ih (s+1))
      calc
        _ = X^(s+1) * ((∑ m ∈ range a, qMoment a (s+1) (m+1)) + qMoment a (s+1) 0) + (1-X^(s+1)) := by ring
        _ = 1 := by rw [he]; ring
private def vTerm (A B a c : ℕ) : ℤ[X] := X^(a*(A-c)) * qbinom B a * qbinom A c

private theorem vTerm_step (A B a c : ℕ) :
    vTerm (A+1) B a (c+1) = vTerm A B a c + X^(a+c+1) * vTerm A B a (c+1) := by
  by_cases hc : c+1 ≤ A
  · have ee : a*(A-c)+(c+1) = (a+c+1)+a*(A-(c+1)) := by
      rw [show A-c=A-(c+1)+1 by omega, mul_add, mul_one]
      omega
    simp only [vTerm, Nat.succ_sub_succ_eq_sub, qbinom]
    have he : (X : ℤ[X])^(a*(A-c))*X^(c+1) = X^(a+c+1)*X^(a*(A-(c+1))) := by
      rw [← pow_add, ← pow_add, ee]
    linear_combination qbinom B a * qbinom A (c+1) * he
  · simp [vTerm, qbinom, qzero (show A < c+1 by omega), Nat.succ_sub_succ_eq_sub]

private theorem vTerm_end (A B a : ℕ) : vTerm (A+1) B a 0 = X^a * vTerm A B a 0 := by
  simp [vTerm, qbinom, mul_add, pow_add]
  ring

private def vand (A B j : ℕ) : ℤ[X] := ∑ a ∈ range (j+1), vTerm A B a (j-a)

private theorem vand_eq (A B j : ℕ) : vand A B j = qbinom (A+B) j := by
  induction A generalizing j with
  | zero =>
    rw [vand,sum_range_succ]
    have hh : (∑ a ∈ range j, vTerm 0 B a (j-a)) = 0 := by
      apply sum_eq_zero
      intro a ha
      simp [vTerm, qzero (show 0 < j-a by have := mem_range.mp ha; omega)]
    rw [hh]
    simp [vTerm,qbinom]
  | succ A ih =>
    cases j with
    | zero => simp [vand,vTerm,qbinom]
    | succ j =>
      rw [show A+1+B=(A+B)+1 by omega,qbinom,← ih j,← ih (j+1)]
      unfold vand
      rw [sum_range_succ (n:=j+1),sum_range_succ (n:=j+1) (f:=fun a => vTerm A B a (j+1-a))]
      have hs : (∑ a ∈ range (j+1), vTerm (A+1) B a (j+1-a)) =
          ∑ a ∈ range (j+1), (vTerm A B a (j-a) + X^(j+1)*vTerm A B a (j+1-a)) := by
        apply sum_congr rfl
        intro a ha
        have ha' := mem_range.mp ha
        have h₁ : j+1-a=(j-a)+1 := by omega
        have h₂ : a+(j-a)+1=j+1 := by omega
        rw [h₁,vTerm_step,h₂]
      rw [hs,sum_add_distrib,← mul_sum, Nat.sub_self, vTerm_end]
      ring

private theorem qTail_mul (n k : ℕ) (h : k ≤ n) : qTail n k * qPoch (n-k) = qPoch n := by
  induction k generalizing n with
  | zero => simp [qTail]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [qTail_shift, Nat.succ_sub_succ_eq_sub, mul_assoc, ih n (by omega), poch_end]
      ring

private theorem qFactor {n k : ℕ} (h : k ≤ n) :
    qbinom n k * (qPoch k * qPoch (n-k)) = qPoch n := by
  rw [← mul_assoc, q_cancel]
  exact qTail_mul n k h

private theorem qFlag {B a m : ℕ} (hm : m ≤ a) :
    qbinom B a * qbinom a m = qbinom B m * qbinom (B-m) (a-m) := by
  by_cases ha : a ≤ B
  · let Q := qPoch m * qPoch (a-m) * qPoch (B-a)
    have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero (poch_ne _) (poch_ne _)) (poch_ne _)
    apply mul_right_cancel₀ hQ
    have hb : (B-m)-(a-m)=B-a := by omega
    have hma : m ≤ B := hm.trans ha
    calc
      _ = qbinom B a * (qbinom a m * (qPoch m * qPoch (a-m))) * qPoch (B-a) := by unfold Q; ring
      _ = qPoch B := by rw [qFactor hm, mul_assoc, qFactor ha]
      _ = qbinom B m * (qPoch m * qPoch (B-m)) := (qFactor hma).symm
      _ = qbinom B m * (qPoch m * (qbinom (B-m) (a-m) * (qPoch (a-m) * qPoch (B-a)))) := by
        rw [← hb,qFactor (by omega : a-m ≤ B-m)]
      _ = _ := by unfold Q; ring
  · rw [qzero (by omega : B < a), zero_mul]
    by_cases h : m ≤ B
    · rw [qzero (by omega : B-m < a-m), mul_zero]
    · rw [qzero (by omega : B < m), zero_mul]
private def innerL (j k s m : ℕ) : ℤ[X] :=
  X^(m^2+k*m) * qbinom ((j+k+s)+(k+s)-m) (j-m) *
    qbinom (k+s) m * qbinom s m * qPoch m

private def innerR (j k s a : ℕ) : ℤ[X] :=
  X^(a^2+k*a) * qbinom (k+s) a * qbinom (j+k+s) (j-a)

private theorem newton_pad {a j s : ℕ} (h : a ≤ j) :
    (∑ m ∈ range (j+1), qMoment a s m) = 1 := by
  rw [← qNewton a s]
  symm
  apply sum_subset (range_mono (by omega))
  intro m _ hn
  have hma : a < m := by simpa [mem_range] using hn
  simp [qMoment,qzero hma]

private theorem innerColumn (j k s m : ℕ) (hm : m ≤ j) :
    (∑ a ∈ range (j+1), innerR j k s a * qMoment a s m) = innerL j k s m := by
  let F (a : ℕ) := innerR j k s a * qMoment a s m
  change (∑ a ∈ range (j+1), F a) = _
  have hz : (∑ a ∈ range m, F a) = 0 := by
    apply sum_eq_zero
    intro a ha
    simp [F,qMoment,qzero (mem_range.mp ha)]
  rw [← sum_range_add_sum_Ico F (by omega : m ≤ j+1), hz, zero_add, sum_Ico_eq_sum_range,
    show j+1-m=j-m+1 by omega]
  let W : ℤ[X] := X^(m^2+k*m) * qbinom (k+s) m * qTail s m
  have hs : (∑ b ∈ range (j-m+1), F (m+b)) = W * vand (j+k+s) (k+s-m) (j-m) := by
    unfold vand
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    have hb' : b ≤ j-m := by have := mem_range.mp hb; omega
    have ha : m+b ≤ j := by omega
    by_cases hsm : m ≤ s
    swap
    · have htail := qTail_zero (by omega : s < m)
      simp [F,qMoment,W,htail]
    have ee : (m+b)^2+k*(m+b)+((m+b)-m)*(s-m) =
        m^2+k*m+b*((j+k+s)-(j-m-b)) := by
      have ham : j+k+s-(j-m-b)=k+(s-m)+2*m+b := by omega
      rw [ham, Nat.add_sub_cancel_left]
      ring
    unfold F innerR qMoment W vTerm
    have hflag := qFlag (B:=k+s) (a:=m+b) (m:=m) (by omega)
    have he : (X : ℤ[X])^((m+b)^2+k*(m+b))*X^(((m+b)-m)*(s-m)) =
         X^(m^2+k*m)*X^(b*((j+k+s)-(j-m-b))) := by
      rw [← pow_add, ← pow_add, ee]
    rw [show j-(m+b)=j-m-b by omega, show m+b-m=b by omega] at *
    linear_combination
      (X^(b*(s-m)) * qbinom (j+k+s) (j-m-b) * qTail s m * X^((m+b)^2+k*(m+b))) * hflag +
      (qbinom (k+s) m * qbinom (k+s-m) b * qbinom (j+k+s) (j-m-b) * qTail s m) * he
  rw [hs,vand_eq]
  by_cases h : m ≤ k+s
  · have H : (j+k+s)+(k+s-m)=(j+k+s)+(k+s)-m := by omega
    rw [H]
    unfold W innerL
    have hq : qTail s m = qbinom s m * qPoch m := (q_cancel s m).symm
    rw [hq]
    ring
  · have hz' : qbinom (k+s) m = 0 := qzero (by omega)
    simp [W,innerL,hz']

private theorem innerEq (j k s : ℕ) :
    (∑ m ∈ range (j+1), innerL j k s m) = ∑ a ∈ range (j+1), innerR j k s a := by
  calc
    _ = ∑ m ∈ range (j+1), ∑ a ∈ range (j+1), innerR j k s a * qMoment a s m :=
      sum_congr rfl fun m hm => (innerColumn j k s m (by have := mem_range.mp hm; omega)).symm
    _ = ∑ a ∈ range (j+1), ∑ m ∈ range (j+1), innerR j k s a * qMoment a s m := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [← mul_sum, newton_pad (by have := mem_range.mp ha; omega), mul_one]

theorem OMA.solution : OMA.R_mo_85863_R1.H1 := by
  intro n k
  unfold U
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := by have := mem_range.mp hj; omega
  simp only [add_zero]
  congr 1
  have hs : k+(n-j)=n+k-j := by omega
  have hn : j+k+(n-j)=n+k := by omega
  have ht (m : ℕ) : n+k+(n+k-j)-m=2*n+2*k-j-m := by omega
  simpa only [innerL,innerR,hs,hn,ht, mul_comm k] using innerEq j k (n-j)
