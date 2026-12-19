import OMAReductions.R_oeis_a074482_R1

/-! Binary quotient increments give arbitrarily large stable rows of each positive
slope. The remaining conjecture reduces to recurrence of a positive quotient
and coalescence of rows sharing such a quotient. -/
namespace OMA.R_oeis_a074482_R1_H2_R1

open OMA.S_oeis_a074482
open scoped BigOperators

/-- A set of binary places containing the units place has odd total weight. -/
theorem odd_weight {A : Finset ℕ} (hzero : 0 ∈ A) :
    Odd (∑ r ∈ A, (2 : ℕ)^r) := by
  have heven : 2 ∣ ∑ r ∈ A.erase 0, (2 : ℕ)^r := by
    apply Finset.dvd_sum
    intro r hr
    exact dvd_pow_self 2 (Finset.mem_erase.mp hr).1
  obtain ⟨k,hk⟩ := heven
  have h := Finset.sum_erase_add A (fun r : ℕ => (2:ℕ)^r) hzero
  rw [hk, pow_zero] at h
  exact ⟨k, by omega⟩

/-- Every soluble congruence of this form with odd modulus recurs arbitrarily late. -/
theorem late_exponent {D W s : ℕ} (hodd : Odd D) (hs : D ∣ 2^s + W)
    (bound : ℕ) : ∃ e : ℕ, bound ≤ e ∧ D ∣ 2^e + W := by
  have hD : 0 < D := by obtain ⟨k,h⟩ := hodd; omega
  have hφ : 0 < D.totient := Nat.totient_pos.mpr hD
  let e := s + D.totient*bound
  have hperiod := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hodd)
  have he : 2^e ≡ 2^s [MOD D] := by
    dsimp [e]
    rw [pow_add, pow_mul]
    simpa only [one_pow,mul_one] using (hperiod.pow bound).mul_left (2^s)
  refine ⟨e, ?_, Nat.modEq_zero_iff_dvd.mp
    ((he.add_right W).trans (Nat.modEq_zero_iff_dvd.mpr hs))⟩
  have hmul : 1*bound ≤ D.totient*bound := Nat.mul_le_mul_right bound hφ
  dsimp [e]
  omega

/-- Insert a place beyond the current support, retaining the congruence. -/
theorem insert_above {A : Finset ℕ} (hzero : 0 ∈ A) {s : ℕ}
    (hs : (∑ r ∈ A, (2:ℕ)^r) ∣ 2^s + ∑ r ∈ A, r*2^r) :
    ∃ L e : ℕ, A.sup id < L ∧
      (∑ r ∈ insert L A, (2:ℕ)^r) ∣ 2^e + ∑ r ∈ insert L A, r*2^r := by
  let D := ∑ r ∈ A, (2:ℕ)^r
  let W := ∑ r ∈ A, r*2^r
  have hodd : Odd D := odd_weight hzero
  have hD : 0 < D := by obtain ⟨k,h⟩ := hodd; omega
  obtain ⟨e,hbound,he⟩ := late_exponent (D:=D) (W:=W) hodd hs (D*(A.sup id+1))
  obtain ⟨L,hL⟩ := he
  have hpow : e < 2^e := Nat.lt_two_pow_self
  have hlt : A.sup id < L := by
    by_contra! hle
    have hsmall := Nat.mul_le_mul_left D (show L ≤ A.sup id+1 by omega)
    omega
  have hnot : L ∉ A := fun hm => (Nat.not_le_of_lt hlt) (Finset.le_sup (f:=id) hm)
  refine ⟨L,e,hlt,?_⟩
  rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
  change (2^L+D) ∣ 2^e+(L*2^L+W)
  exact ⟨L, by nlinarith only [hL]⟩

/-- Every positive number of binary places occurs, with arbitrarily late exponents. -/
theorem all_sizes (k bound : ℕ) :
    ∃ (A : Finset ℕ) (e : ℕ), 0 ∈ A ∧ A.card = k+1 ∧ bound ≤ e ∧
      (∑ r ∈ A, (2:ℕ)^r) ∣ 2^e + ∑ r ∈ A, r*2^r := by
  induction k with
  | zero =>
    exact ⟨{0},bound,by simp,by simp,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨A,s,hzero,hcard,_,hs⟩ := ih
    obtain ⟨L,e,hL,he⟩ := insert_above hzero hs
    have hnot : L ∉ A := fun hm => (Nat.not_le_of_lt hL) (Finset.le_sup (f:=id) hm)
    have hzero' : 0 ∈ insert L A := Finset.mem_insert_of_mem hzero
    obtain ⟨e',hbound,he'⟩ := late_exponent (odd_weight hzero') he bound
    exact ⟨insert L A,e',hzero',by simp [hnot,hcard],hbound,he'⟩

/-- Remove the leading place from the weight, first moment, and number of places. -/
theorem split_max {A : Finset ℕ} {L : ℕ} (hmem : L ∈ A) (hmax : ∀ r ∈ A, r ≤ L) :
    let T := A.filter (fun r => r < L)
    (∑ r ∈ A, (2:ℕ)^r) = 2^L + (∑ r ∈ T, (2:ℕ)^r) ∧
    (∑ r ∈ A, r*2^r) = L*2^L + (∑ r ∈ T, r*2^r) ∧
    A.card = 1 + T.card := by
  let T := A.filter (fun r => r < L)
  have hnot : L ∉ T := by simp [T]
  have hset : insert L T = A := by
    ext r
    change r ∈ insert L (A.filter (fun i => i < L)) ↔ r ∈ A
    rw [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hr,_⟩)
      · exact hmem
      · exact hr
    · intro hr
      rcases (hmax r hr).lt_or_eq with h | h
      · exact Or.inr ⟨hr,h⟩
      · exact Or.inl h
  have hsum (f : ℕ → ℕ) : A.sum f = f L + T.sum f := by
    calc A.sum f = (insert L T).sum f := congrArg (fun S : Finset ℕ => S.sum f) hset.symm
         _ = _ := by rw [Finset.sum_insert hnot]
  refine ⟨hsum (fun r => (2:ℕ)^r), hsum (fun r => r*2^r), ?_⟩
  calc A.card = (insert L T).card := congrArg Finset.card hset.symm
       _ = 1 + T.card := by rw [Finset.card_insert_of_notMem hnot, Nat.add_comm]

private theorem ray_start_step (n k : ℕ) (hk : 0 < k) :
    b n (k+1) = b n k + b n k % (k+n) := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem ray_start_doubling (n h : ℕ) (hsmall : 2^h < n+h+1) :
    b n (h+2) = 2^(h+1) := by
  induction h with
  | zero =>
    have h1 : b n 1 = 1 := rfl
    have hs : 1 < 1+n := by simpa [Nat.add_comm] using hsmall
    rw [ray_start_step n 1 (by decide), h1, Nat.mod_eq_of_lt hs] <;> decide
  | succ h ih =>
    have hpos : 0 < 2^h := by positivity
    have hs : 2^h < n+h+1 := by rw [pow_succ] at hsmall; omega
    have hmod : 2^(h+1) < h+2+n := by omega
    rw [ray_start_step n (h+2) (by omega), ih hs, Nat.mod_eq_of_lt hmod, pow_succ (2:ℕ) (h+1)] <;> omega

/-- Pure arithmetic shooting data. The inequality guarantees a full doubling
prefix before the first prescribed quotient. -/
theorem ray_start_profile {L D W s : ℕ} (hlo : 2^L ≤ D) (hhi : D < 2*2^L)
    (hodd : Odd D) (hs : D ∣ 2^s+W) (B K : ℕ) :
    ∃ n h : ℕ, B ≤ n ∧ K < h+2+n ∧ 2^h < n+h+1 ∧
      2^L*2^(h+1)+W = D*(h+2+n+L+1) := by
  obtain ⟨e,hbig,he⟩ :=
    late_exponent hodd hs (L+1+D*(L+3)+B+K+4)
  let h := e-(L+1)
  have hindex : e=L+(h+1) := by dsimp [h]; omega
  have hlarge : D*(L+3)+B+K+4 ≤ h := by omega
  obtain ⟨T,hT⟩ := he
  have eqT : 2^L*2^(h+1)+W = D*T := by
    calc
      2^L*2^(h+1)+W = 2^e+W := by rw [← pow_add, ← hindex]
      _ = D*T := hT
  have hd : 0 < D := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^L) hlo
  have hlinear : 2*h ≤ (2:ℕ)^h := by
    obtain ⟨r,hr⟩ : ∃ r, h = r+1 := ⟨h-1,by omega⟩
    have hpow : r < 2^r := Nat.lt_two_pow_self
    rw [hr,pow_succ]
    omega
  have grow : D*(L+3) ≤ 2^h := by omega
  have coeff := Nat.mul_le_mul_right (2^h) (show D+1 ≤ 2*2^L by omega)
  have bound : D*(2^h+(L+3)) ≤ D*T := by
    rw [pow_succ] at eqT
    nlinarith only [grow,coeff,eqT,Nat.zero_le W]
  have hTlarge := Nat.le_of_mul_le_mul_left bound hd
  let n := T-(h+L+3)
  have hsum : (h+1)+1+n+L+1 = T := by dsimp [n]; omega
  have hn : B ≤ n := by dsimp [n]; omega
  have hk : K < (h+1)+1+n := by dsimp [n]; omega
  have hsmall : 2^h < n+h+1 := by dsimp [n]; omega
  refine ⟨n,h,hn,hk,hsmall,?_⟩
  rw [hsum]
  exact eqT

private lemma ray_sum_step (A : Finset ℕ) (f : ℕ → ℕ) (l : ℕ) :
    (∑ r ∈ A.filter (· < l+1), f r) =
      (∑ r ∈ A.filter (· < l), f r) + (if l ∈ A then 1 else 0) * f l := by
  by_cases hl : l ∈ A
  · have he : A.filter (· < l+1) = insert l (A.filter (· < l)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hr, hlt⟩
        by_cases e : r = l
        · exact Or.inl e
        · exact Or.inr ⟨hr, by omega⟩
      · rintro (rfl | ⟨hr,hlt⟩)
        · exact ⟨hl, by omega⟩
        · exact ⟨hr, by omega⟩
    rw [he, Finset.sum_insert (by simp)]
    simp [hl, Nat.add_comm]
  · have he : A.filter (· < l+1) = A.filter (· < l) := by
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, hlt⟩
        have hne : r ≠ l := fun e => hl (e ▸ hr)
        exact ⟨hr, by omega⟩
      · rintro ⟨hr, hlt⟩
        exact ⟨hr, by omega⟩
    rw [he]
    simp [hl]

private lemma ray_bit_sum_lt (A : Finset ℕ) (l : ℕ) :
    (∑ r ∈ A.filter (· < l), 2^r) < 2^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ray_sum_step, pow_succ]
    split <;> simp_all <;> omega

private lemma ray_weight_le (A : Finset ℕ) (l : ℕ) :
    (∑ r ∈ A.filter (· < l), r*2^r) ≤ l*(∑ r ∈ A.filter (· < l), 2^r) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r hr => Nat.mul_le_mul_right _ (Finset.mem_filter.mp hr).2.le

private lemma ray_interval {S P W t l q v : ℕ}
    (hS : 0 < S) (hP : P < S) (hW : W ≤ l*P)
    (hbound : S*(q+l+2) < t)
    (he : S*v+W = q*S*(t+1)+P*(t+l+1)) :
    q*t ≤ v ∧ v < (q+1)*t := by
  constructor
  · by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_left bad hS
    nlinarith only [h, he, hW, Nat.zero_le (q*S), Nat.zero_le (P*t), Nat.zero_le P]
  · by_contra! bad
    have h := Nat.mul_le_mul_left S bad
    have hpt := Nat.mul_le_mul_right t (show P+1 ≤ S by omega)
    have hpl := Nat.mul_le_mul_right (l+1) hP.le
    nlinarith only [h, he, hpt, hpl, hbound, Nat.zero_le W, Nat.zero_le S]

set_option maxHeartbeats 1200000 in
theorem ray_shoot (A : Finset ℕ) (l n k q : ℕ) (hk : 0 < k)
    (hbound : 2^l*(q+l+2) < k+n)
    (he : 2^l*b n k + (∑ r ∈ A.filter (· < l), r*2^r) =
      q*2^l*(k+n+1) + (∑ r ∈ A.filter (· < l), 2^r)*(k+n+l+1)) :
    b n (k+l) = (q+(A.filter (· < l)).card)*(k+l+n+1) := by
  induction l generalizing k q with
  | zero => simpa using he
  | succ l ih =>
    let z : ℕ := if l ∈ A then 1 else 0
    have hz : z ≤ 1 := by dsimp [z]; split <;> decide
    have hp := ray_bit_sum_lt A (l+1)
    have hw := ray_weight_le A (l+1)
    obtain ⟨hv0,hv1⟩ := ray_interval (S := 2^(l+1)) (by positivity) hp hw hbound he
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hv0
    have hrlt : r < k+n := by nlinarith only [hr,hv1]
    have step : b n (k+1) = b n k + b n k % (k+n) := by
      cases k with
      | zero => omega
      | succ k => rfl
    have hnext : b n (k+1) + q*(k+n) = b n k + b n k := by
      rw [step, hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
      omega
    have sp := ray_sum_step A (fun r => 2^r) l
    have sw := ray_sum_step A (fun r => r*2^r) l
    have sc := ray_sum_step A (fun _ => 1) l
    change (∑ r ∈ A.filter (· < l+1), 2^r) =
      (∑ r ∈ A.filter (· < l), 2^r)+z*2^l at sp
    change (∑ r ∈ A.filter (· < l+1), r*2^r) =
      (∑ r ∈ A.filter (· < l), r*2^r)+z*(l*2^l) at sw
    have hcard : (A.filter (· < l+1)).card = (A.filter (· < l)).card + z := by
      simpa [z] using sc
    have hscaled := congrArg (fun v : ℕ => 2^l*v) hnext
    have he' : 2^l*b n (k+1) + (∑ r ∈ A.filter (· < l), r*2^r) =
        (q+z)*2^l*(k+1+n+1)+(∑ r ∈ A.filter (· < l), 2^r)*(k+1+n+l+1) := by
      rw [sp, sw, pow_succ] at he
      nlinarith only [he,hscaled]
    have hb' : 2^l*((q+z)+l+2) < k+1+n := by
      have hh := Nat.mul_le_mul_left (2^l) hz
      rw [pow_succ] at hbound
      nlinarith only [hbound, hh, Nat.zero_le (2^l*q), Nat.zero_le (2^l*l), Nat.zero_le (2^l)]
    have result := ih (k := k+1) (q := q+z) (by omega) hb' he'
    rw [show k+(l+1) = k+1+l by omega, hcard,
      show q+((A.filter (· < l)).card + z) = (q+z)+(A.filter (· < l)).card by omega]
    exact result

/-- The binary places encode the rises in the quotient; their number is the final slope. -/
theorem all_positive_rays (Q B : ℕ) (hQ : 0 < Q) :
    ∃ n ≥ B, ∃ k : ℕ, Q < k+1+n ∧ b n (k+1) = Q*(k+1+n)+Q := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, Q=a+1 := ⟨Q-1,by omega⟩
  obtain ⟨A,s,hzero,hcard,_,hs⟩ := all_sizes a 0
  let L := A.max' ⟨0,hzero⟩
  have hmem : L ∈ A := A.max'_mem _
  have hmax (i : ℕ) (hi : i ∈ A) : i ≤ L := A.le_max' i hi
  obtain ⟨hd,hw,hc⟩ := split_max hmem hmax
  let P := ∑ r ∈ A.filter (· < L), (2:ℕ)^r
  let W := ∑ r ∈ A.filter (· < L), r*2^r
  let D := ∑ r ∈ A, (2:ℕ)^r
  let V := ∑ r ∈ A, r*2^r
  change D = 2^L+P at hd
  change V = L*2^L+W at hw
  have hp : P < 2^L := ray_bit_sum_lt A L
  have hodd : Odd D := odd_weight hzero
  have hsol : D ∣ 2^s+V := hs
  obtain ⟨n,h,hn,ht,hdbl,he⟩ := ray_start_profile
    (by omega : 2^L ≤ D) (by omega : D < 2*2^L) hodd hsol B (2^L*(1+L+2)+Q)
  have hv := ray_start_doubling n h hdbl
  have hstart : 2^L*b n (h+2)+W =
      1*2^L*(h+2+n+1)+P*(h+2+n+L+1) := by
    rw [hv]
    rw [hd,hw] at he
    nlinarith only [he]
  have hit := ray_shoot A L n (h+2) 1 (by omega) (by omega) hstart
  have qid : 1+(A.filter (· < L)).card = Q := by omega
  rw [qid] at hit
  refine ⟨n,hn,h+1+L,by omega,?_⟩
  rw [show h+1+L+1 = h+2+L by omega, hit]
  ring

/-- Each positive eventual increment occurs on rows beyond any prescribed bound. -/
theorem all_positive_increments (Q B : ℕ) (hQ : 0 < Q) :
    ∃ n ≥ B, ∃ N : ℕ, ∀ k ≥ N, b n (k+1) = b n k + Q := by
  obtain ⟨n,hn,j,hq,h⟩ := all_positive_rays Q B hQ
  have ray := OMA.R_oeis_a074482_R1.stable n j Q hq h
  refine ⟨n,hn,j+1,?_⟩
  intro k hk
  let d := k-(j+1)
  have e : k = j+d+1 := by dsimp [d]; omega
  have h0 := ray d
  have h1 := ray (d+1)
  rw [show j+(d+1)+1 = (j+d+1)+1 by omega] at h1
  rw [e,h1,h0]
  ring

private theorem joint_tail {n m i j : ℕ} (ht : i+n=j+m)
    (hv : b n (i+1)=b m (j+1)) (d : ℕ) : b n (i+d+1)=b m (j+d+1) := by
  induction d with
  | zero => simpa using hv
  | succ d ih =>
    change b n ((i+d)+2) = b m ((j+d)+2)
    rw [OMA.R_oeis_a074482_R1.b_succ, OMA.R_oeis_a074482_R1.b_succ, ih,
      show i+d+1+n=j+d+1+m by omega]

/-- Each row returns arbitrarily late to some positive integer quotient. -/
def H1 : Prop := ∀ n : ℕ, 16 ≤ n → ∃ Q : ℕ, 0 < Q ∧
    ∀ K : ℕ, ∃ i ≥ K, b n (i+1)/(i+1+n)=Q

/-- Rows with a common recurrent positive quotient coalesce at the same denominator. -/
def H2 : Prop := ∀ n m Q : ℕ, 16 ≤ n → 16 ≤ m → 0 < Q →
    (∀ K : ℕ, ∃ i ≥ K, b n (i+1)/(i+1+n)=Q) →
    (∀ K : ℕ, ∃ j ≥ K, b m (j+1)/(j+1+m)=Q) →
    ∃ i j : ℕ, i+n=j+m ∧ b n (i+1)=b m (j+1)

theorem main : H1 → H2 → OMA.R_oeis_a074482_R1.H2 := by
  intro recurrent coalesce n hn
  obtain ⟨Q,hQ,hrec⟩ := recurrent n hn
  obtain ⟨m,hm,k,hq,hv⟩ := all_positive_rays Q 16 hQ
  have ray := OMA.R_oeis_a074482_R1.stable m k Q hq hv
  have quot (d : ℕ) : b m (k+d+1)/(k+d+1+m)=Q := by
    rw [ray d]
    have ht : 0 < k+d+1+m := by omega
    apply Nat.le_antisymm
    · have hlt : (Q*(k+d+1+m)+Q)/(k+d+1+m) < Q+1 := by
        apply (Nat.div_lt_iff_lt_mul ht).mpr
        rw [Nat.add_mul, one_mul]
        omega
      omega
    · exact (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have rr (K : ℕ) : ∃ j ≥ K, b m (j+1)/(j+1+m)=Q := ⟨k+K,by omega,quot K⟩
  obtain ⟨i,j,ht,he⟩ := coalesce n m Q hn hm hQ hrec rr
  refine ⟨i+k,?_⟩
  rw [joint_tail ht he k, show i+k+1+n = j+k+1+m by omega,
      show j+k = k+j by omega, quot j, ray j, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

end OMA.R_oeis_a074482_R1_H2_R1
