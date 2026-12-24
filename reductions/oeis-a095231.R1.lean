import OMAStatements.S_oeis_a095231

/-!
# A095231: decimal competitors for a greedy concatenation

The OEIS conjecture asserts that each positive suffix occurs infinitely often.
For a preceding concatenation C and a k-digit-place multiplier D, the suffix
condition is n | C*D + k-1. At sufficiently large indices, two valid suffixes
have exactly equal normalized values (k-1)/D. If a shorter suffix competes
with k, the largest competitor is (k-1)/10+1, using integer division, and
testing it requires only checking the final decimal digit of (C*D+k-1)/n.

Every k is locally admissible at arbitrarily large indices, including the
congruence at the previous index. At n = 10^(r+1), the actual new term is
either 1 or n+1. In the former case the preceding term is at least 10^r.

Source: https://oeis.org/A095231. The registered statement is due to
@Dugongue and credits an earlier draft. The desk note by @nijv checks
local admissibility for k up to 200 and observes the decimal scaling obstruction.
-/

namespace ParallelA095231

open OMA.S_oeis_a095231

theorem decimal_facts :
    let places (k : ℕ) := (Nat.digits 10 k).length
    let scale (k : ℕ) := 10 ^ places k
    let residueWeight (c k : ℕ) := c * scale k + (k - 1)
    let move (c n : ℕ) := sInf {k : ℕ | 1 ≤ k ∧ concatNat c k % n = 1}
    let sameKey (j k : ℕ) := scale j * (k-1) = scale k * (j-1)
    let earlier (k : ℕ) : Finset ℕ :=
      (Finset.Ico 1 k).filter (fun j => decide (scale j * (k-1) = scale k * (j-1)))
    let predecessor (k : ℕ) := (k-1)/10+1
    let hasCompetitor (k : ℕ) : Prop :=
      1 < k ∧ 10 ∣ k-1 ∧ places (predecessor k)+1 = places k
    let weightAt (n k : ℕ) := residueWeight (state (n-1)).2 k
    (∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, ∃ n > B, ∃ C : ℕ, C % (n-1) = 1 ∧ move C n = k) ∧
    (∀ r : ℕ, 10^r ≤ a (10^(r+1)-1) ∨ a (10^(r+1)) = 10^(r+1)+1) ∧
    (∀ n k : ℕ, 1 < n → 1 ≤ k → scale k*k ≤ n → (a n = k ↔ n ∣ weightAt n k ∧ (hasCompetitor k → ¬ 10 ∣ weightAt n k / n))) := by
  intro places scale residueWeight move sameKey earlier predecessor hasCompetitor weightAt
  have lt_scale (k : ℕ) : k < scale k := Nat.lt_base_pow_length_digits (by decide)
  have scale_mono {j k : ℕ} (h : j ≤ k) : scale j ≤ scale k :=
    Nat.pow_le_pow_right (by decide) (Nat.le_length_digits_le 10 j k h)

  have places_of_bounds {t k : ℕ} (hl : 10^t ≤ k) (hu : k < 10^(t+1)) :
      places k = t+1 := by
    have h₁ := (Nat.lt_digits_length_iff (by decide : 1 < 10) k).mpr hl
    have h₂ := (Nat.digits_length_le_iff (by decide : 1 < 10) k).mpr hu
    dsimp only [places]
    omega

  have candidate_iff {c k n : ℕ} (hn : 1 < n) (hk : 1 ≤ k) :
      concatNat c k % n = 1 ↔ n ∣ residueWeight c k := by
    have h : 1 ≤ concatNat c k := by unfold concatNat; omega
    have he : concatNat c k - 1 = residueWeight c k := by unfold concatNat; dsimp only [residueWeight, scale, places]; omega
    rw [← he, ← Nat.modEq_iff_dvd' h]
    change concatNat c k % n = 1 ↔ 1 % n = concatNat c k % n
    rw [Nat.mod_eq_of_lt hn]
    exact eq_comm

  have exists_move (c n : ℕ) (hn : 1 < n) :
      ∃ k : ℕ, 1 ≤ k ∧ concatNat c k % n = 1 := by
    let d := places n
    let A := 10^d
    let F := c*10^(d+1)+A
    let k := A + (n - F%n) + 1
    have HA : n < A := lt_scale n
    have Hk : A ≤ k := by dsimp [k]; omega
    have HU : k < 10^(d+1) := by rw [pow_succ]; change k < A*10; dsimp [k]; omega
    have hk : 1 ≤ k := by dsimp [k]; omega
    refine ⟨k,hk,(candidate_iff hn hk).mpr ?_⟩
    have hs : scale k = 10^(d+1) := by dsimp only [scale]; rw [places_of_bounds Hk HU]
    dsimp only [residueWeight]; rw [hs]
    refine ⟨F/n+1, ?_⟩
    have hdiv := Nat.mod_add_div F n
    have hmod := Nat.mod_lt F (by omega : 0 < n)
    rw [Nat.mul_add, Nat.mul_one]
    dsimp [k]
    change _ = n*(F/n)+n
    dsimp [F] at hdiv hmod ⊢
    omega

  have greedy_iff {c n k : ℕ} (hn : 1 < n) :
      move c n = k ↔
        1 ≤ k ∧ n ∣ residueWeight c k ∧ ∀ j, 1 ≤ j → j < k → ¬ n ∣ residueWeight c j := by
    classical
    let S := {m : ℕ | 1 ≤ m ∧ concatNat c m % n = 1}
    have hs : S.Nonempty := exists_move c n hn
    have hmin : move c n ∈ S := Nat.sInf_mem hs
    constructor
    · rintro rfl
      exact ⟨hmin.1, (candidate_iff hn hmin.1).mp hmin.2, fun j hj hlt hd =>
        hlt.not_ge (Nat.sInf_le (show j ∈ S from ⟨hj,(candidate_iff hn hj).mpr hd⟩))⟩
    · rintro ⟨hk,h,hm⟩
      apply le_antisymm (Nat.sInf_le (show k ∈ S from ⟨hk,(candidate_iff hn hk).mpr h⟩))
      by_contra! hlt
      exact hm (move c n) hmin.1 hlt ((candidate_iff hn hmin.1).mp hmin.2)

  have actual_move (n : ℕ) (hn : 1 < n) : a n = move (state (n-1)).2 n := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n-2,by omega⟩
    rfl

  have actual_positive {n : ℕ} (hn : 0 < n) : 1 ≤ a n := by
    by_cases one : n = 1
    · subst n; decide
    · have two : 1 < n := by omega
      rw [actual_move n two]
      exact ((greedy_iff two).mp rfl).1

  have state_suffix {n : ℕ} (hn : 1 < n) : (state n).2 = concatNat (state (n-1)).2 (a n) := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n-2,by omega⟩
    rfl

  have collision {c n j k : ℕ} (hjk : j < k) (hN : scale k * k ≤ n)
      (hj : n ∣ residueWeight c j) (hk : n ∣ residueWeight c k) :
      scale j * (k-1) = scale k * (j-1) := by
    have hzeroj := Nat.modEq_zero_iff_dvd.mpr hj
    have hzerok := Nat.modEq_zero_iff_dvd.mpr hk
    have h := (hzerok.mul_left (scale j)).trans (hzeroj.mul_left (scale k)).symm
    have he : (c*scale k*scale j + scale j*(k-1)) ≡
        (c*scale k*scale j + scale k*(j-1)) [MOD n] := by
      simpa [residueWeight, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using h
    have eq := Nat.ModEq.add_left_cancel' _ he
    have hs := scale_mono hjk.le
    have hp : 0 < scale k := by dsimp only [scale]; positivity
    apply eq.eq_of_lt_of_lt
    · calc
        _ ≤ scale k * (k-1) := Nat.mul_le_mul_right _ hs
        _ < scale k * k := Nat.mul_lt_mul_of_pos_left (by omega) hp
        _ ≤ n := hN
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) hp) hN

  have factor_of_key {j k : ℕ} (hle : j ≤ k) (key : sameKey j k) :
      k-1 = 10^(places k-places j)*(j-1) := by
    have hl : places j ≤ places k := Nat.le_length_digits_le 10 j k hle
    have hs : scale k = scale j * 10^(places k-places j) := by
      dsimp only [scale]
      rw [← pow_add]
      congr 1
      omega
    dsimp only [sameKey] at key
    rw [hs, mul_assoc] at key
    exact Nat.eq_of_mul_eq_mul_left (by dsimp only [scale]; positivity) key

  have weight_of_key (c : ℕ) {j k : ℕ} (hle : j ≤ k) (key : sameKey j k) :
      residueWeight c k = 10^(places k-places j) * residueWeight c j := by
    have hl : places j ≤ places k := Nat.le_length_digits_le 10 j k hle
    have hs : scale k = scale j * 10^(places k-places j) := by
      dsimp only [scale]
      rw [← pow_add]
      congr 1
      omega
    simp only [residueWeight,hs,factor_of_key hle key,mul_add]
    ring

  have trans_key {a b k : ℕ} (ha : sameKey a k) (hb : sameKey b k) :
      sameKey a b := by
    dsimp only [sameKey] at *
    apply Nat.eq_of_mul_eq_mul_left (show 0 < scale k by dsimp only [scale]; positivity)
    calc
      _ = scale a * (scale k * (b-1)) := by ring
      _ = scale b * (scale k * (a-1)) := by rw [← hb, ← ha]; ring
      _ = _ := by ring

  have key_forces_zero {j k : ℕ} (hj : 1 ≤ j) (hlt : j < k) (key : sameKey j k) :
      10 ∣ k-1 := by
    have hl : places j < places k := by
      have le : places j ≤ places k := Nat.le_length_digits_le 10 j k hlt.le
      apply lt_of_le_of_ne le
      intro eq
      have fact := factor_of_key hlt.le key
      rw [eq, Nat.sub_self, pow_zero, one_mul] at fact
      omega
    have dig : 1 ≤ places k - places j := by omega
    exact (dvd_pow_self 10 (by omega : places k-places j ≠ 0)).trans
      (by rw [factor_of_key hlt.le key]; exact dvd_mul_right _ _)

  have earlier_mem {j k : ℕ} : j ∈ earlier k ↔ 1 ≤ j ∧ j < k ∧ sameKey j k := by
    simp [earlier, sameKey, and_assoc]

  have one_competitor {c n k : ℕ} (hn : 1 < n) (hk : 1 ≤ k) (large : scale k*k ≤ n) :
      move c n = k ↔ n ∣ residueWeight c k ∧
        ∀ h : (earlier k).Nonempty, ¬ n ∣ residueWeight c ((earlier k).max' h) := by
    rw [greedy_iff hn]
    constructor
    · rintro ⟨_,nak,avoid⟩
      exact ⟨nak,fun h => by
        obtain ⟨hj,hlt,_⟩ := earlier_mem.mp ((earlier k).max'_mem h)
        exact avoid _ hj hlt⟩
    · rintro ⟨nak,avoid⟩
      refine ⟨hk,nak,?_⟩
      intro j hj hlt naj
      have mem : j ∈ earlier k := earlier_mem.mpr ⟨hj,hlt,collision hlt large naj nak⟩
      let h : (earlier k).Nonempty := ⟨j,mem⟩
      let m := (earlier k).max' h
      have keym := (earlier_mem.mp ((earlier k).max'_mem h)).2.2
      have jm : j ≤ m := (earlier k).le_max' j mem
      apply avoid h
      change n ∣ residueWeight c m
      rw [weight_of_key _ jm (trans_key (earlier_mem.mp mem).2.2 keym)]
      exact dvd_mul_of_dvd_right naj _

  have no_competitor {c n k : ℕ} (hn : 1 < n) (hk : 1 ≤ k) (large : scale k*k ≤ n)
      (last : ¬ 10 ∣ k-1) : move c n = k ↔ n ∣ residueWeight c k := by
    rw [one_competitor hn hk large]
    simp only [and_iff_left_iff_imp]
    intro _ h
    obtain ⟨j,hj⟩ := h
    obtain ⟨p,q,r⟩ := earlier_mem.mp hj
    exact (last (key_forces_zero p q r)).elim

  have congr_weight {n c C : ℕ} (hc : C ≡ c [MOD n]) (m : ℕ) :
      n ∣ residueWeight C m ↔ n ∣ residueWeight c m := by
    have h := (hc.mul_right (scale m)).add_right (m-1)
    exact ⟨fun H => Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr H)),
      fun H => Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr H))⟩

  have locally_attainable (k : ℕ) (hk : 1 ≤ k) (B : ℕ) :
      ∃ n > B, ∃ C : ℕ, C % (n-1) = 1 ∧ move C n = k := by
    let c := B+3
    let n := residueWeight c k
    let C := c+n*(n-c)
    have hs : 1 ≤ scale k := Nat.succ_le_of_lt (by dsimp only [scale]; positivity)
    have hn : c ≤ n := by
      dsimp [n,residueWeight]
      have := Nat.mul_le_mul_left c hs
      omega
    have hn' : 2 < n := by dsimp [c] at hn; omega
    have hC : C ≡ c [MOD n] := by simp [C,Nat.ModEq, Nat.add_mod]
    refine ⟨n, by dsimp [c] at hn; omega, C, ?_, (greedy_iff (by omega)).mpr ?_⟩
    · have hn0 : n = n-1+1 := by omega
      have sub : c + (n-c) = n := by omega
      have he : C = (n-1)*(n-c+1)+1 := by
        dsimp [C]
        nlinarith [congrArg (fun x : ℕ => x*(n-c)) hn0]
      rw [he,Nat.add_mod]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n-1)]
    · refine ⟨hk,(congr_weight hC k).mpr (dvd_refl _),?_⟩
      intro j hj hjk hdiv
      have hd := (congr_weight hC j).mp hdiv
      have low : 0 < residueWeight c j := by
        dsimp [residueWeight, c, scale]; positivity
      have high : residueWeight c j < n := by
        have upper := Nat.mul_le_mul_left c (scale_mono hjk.le)
        dsimp [residueWeight,n]
        omega
      exact high.not_ge (Nat.le_of_dvd low hd)

  have scale_dvd_power {r k : ℕ} (h : k < 10^r) : scale k ∣ 10^r :=
    pow_dvd_pow 10 ((Nat.digits_length_le_iff (by decide) k).mpr h)

  have positivePower (r : ℕ) : 1 < 10^(r+1) := by
    rw [pow_succ]
    have : 0 < (10:ℕ)^r := by positivity
    omega

  have decimal_power_move (c r : ℕ) :
      move c (10^(r+1)) = 1 ∨ move c (10^(r+1)) = 10^(r+1)+1 := by
    let n := 10^(r+1)
    let m := move c n
    have hn : 1 < n := positivePower r
    have sNext : scale (n+1) = 10*n := by
      have lower : 10^(r+1) ≤ n+1 := by dsimp [n]; omega
      have upper : n+1 < 10^(r+1+1) := by rw [pow_succ]; change n+1 < n*10; omega
      dsimp only [scale]
      rw [places_of_bounds lower upper,pow_succ]
      exact Nat.mul_comm _ _
    have eligible : n ∣ residueWeight c (n+1) := by
      dsimp only [residueWeight]
      rw [sNext]
      simp
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hm := (greedy_iff (c:=c) (k:=m) hn).mp rfl
    have ub : m ≤ n+1 := by
      by_contra! h
      exact hm.2.2 _ (by omega) h eligible
    by_cases lt : m < n
    · left
      have hscaled : scale m ∣ residueWeight c m := (scale_dvd_power lt).trans hm.2.1
      have hdiv : scale m ∣ m-1 := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hscaled
      have small := lt_scale m
      have zero := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
      change m = 1
      omega
    · have neq : m ≠ n := by
        intro he
        have sc : scale n = n * 10 := by
          have upper : n < 10^(r+1+1) := by rw [pow_succ]; change n < n*10; omega
          dsimp only [scale]
          rw [places_of_bounds (le_refl n) upper,pow_succ]
        have hd := hm.2.1
        rw [he] at hd
        dsimp only [residueWeight] at hd
        rw [sc] at hd
        have dd : n ∣ n-1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) c)).mp hd
        have := Nat.le_of_dvd (by omega : 0 < n-1) dd
        omega
      right
      change m = n+1
      omega

  have large_suffix_of_power_dvd {t c r : ℕ} (ht : 0 < t)
      (hd : 10^r ∣ concatNat c t) : 10^r ≤ t := by
    by_contra! small
    have hdiv : scale t ∣ concatNat c t := (scale_dvd_power small).trans hd
    have hd' : scale t ∣ t := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdiv
    exact (lt_scale t).not_ge (Nat.le_of_dvd ht hd')

  have power_index_alternative (r : ℕ) :
      10^r ≤ a (10^(r+1)-1) ∨ a (10^(r+1)) = 10^(r+1)+1 := by
    let n := 10^(r+1)
    have hbig : 2 < n := by
      dsimp [n]; rw [pow_succ]
      have : 0 < (10:ℕ)^r := by positivity
      omega
    have hn : 1 < n := by omega
    rcases decimal_power_move (state (n-1)).2 r with one | large
    · left
      have hd := ((greedy_iff hn).mp one).2.1
      have scaleOne : scale 1 = 10 := by decide
      simp only [residueWeight,scaleOne,Nat.sub_self,Nat.add_zero] at hd
      change 10^(r+1) ∣ (state (n-1)).2 * 10 at hd
      rw [pow_succ,mul_dvd_mul_iff_right (by decide : (10:ℕ) ≠ 0)] at hd
      rw [state_suffix (by omega : 1<n-1)] at hd
      exact large_suffix_of_power_dvd (actual_positive (by omega)) hd
    · right
      exact (actual_move n hn).trans large

  have quotient_test {k j c n : ℕ} (hn : 0 < n) (hjk : j ≤ k) (key : sameKey j k)
      (hd : n ∣ residueWeight c k) :
      n ∣ residueWeight c j ↔ 10^(places k-places j) ∣ residueWeight c k / n := by
    let P := 10^(places k-places j)
    have hp : P ≠ 0 := by dsimp [P]; positivity
    have hk := weight_of_key c hjk key
    change residueWeight c k = P * residueWeight c j at hk
    calc
      _ ↔ P*n ∣ P*residueWeight c j := (mul_dvd_mul_iff_left hp).symm
      _ ↔ n*P ∣ residueWeight c k := by rw [← hk,Nat.mul_comm P n]
      _ ↔ n*P ∣ n*(residueWeight c k / n) := by rw [Nat.mul_div_cancel' hd]
      _ ↔ P ∣ residueWeight c k / n := mul_dvd_mul_iff_left hn.ne'

  have actual_quotient_test {n k : ℕ} (hn : 1 < n) (hk : 1 ≤ k) (large : scale k*k ≤ n)
      (he : (earlier k).Nonempty) :
      let c := (state (n-1)).2
      let m := (earlier k).max' he
      a n = k ↔ n ∣ residueWeight c k ∧
        ¬ 10^(places k-places m) ∣ residueWeight c k / n := by
    dsimp only
    rw [actual_move n hn,one_competitor hn hk large]
    have hi := earlier_mem.mp ((earlier k).max'_mem he)
    constructor
    · rintro ⟨hd,avoid⟩
      exact ⟨hd, fun dq => avoid he ((quotient_test (by omega) hi.2.1.le hi.2.2 hd).mpr dq)⟩
    · rintro ⟨hd,avoid⟩
      exact ⟨hd, fun _ h => avoid ((quotient_test (by omega) hi.2.1.le hi.2.2 hd).mp h)⟩

  have digit_gap {j k : ℕ} (hj : 1 ≤ j) (hlt : j < k) (key : sameKey j k) :
      places j < places k := by
    have le : places j ≤ places k := Nat.le_length_digits_le 10 j k hlt.le
    apply lt_of_le_of_ne le
    intro eq
    have fact := factor_of_key hlt.le key
    rw [eq, Nat.sub_self, pow_zero, one_mul] at fact
    omega

  have next_fraction {j k : ℕ} (hj : 1 ≤ j) (hlt : j < k) (key : sameKey j k) :
      places (predecessor k) + 1 = places k ∧
        k-1 = 10*(predecessor k - 1) ∧ predecessor k ∈ earlier k ∧ j ≤ predecessor k := by
    let d := places j
    let t := places k - d - 1
    have gap := digit_gap hj hlt key
    have g : places k = d+t+1 := by dsimp [t,d]; omega
    have fact := factor_of_key hlt.le key
    have dif : places k - places j = t+1 := by dsimp [t,d]; omega
    rw [dif,pow_succ] at fact
    let w := 10^t*(j-1)
    have kw : k-1 = w*10 := by dsimp [w]; rw [fact]; ring
    have predw : predecessor k = w+1 := by simp [predecessor,kw]
    have wpos : 0 < w := by omega
    have tpos : 0 < (10:ℕ)^t := by positivity
    have dpos : 0 < d := (Nat.lt_digits_length_iff (by decide : 1<10) j).mpr (by simpa using hj)
    have high : w+1 < 10^(d+t) := by
      rw [pow_add]
      have upper := Nat.mul_lt_mul_of_pos_right (lt_scale j) tpos
      have positive : 1 ≤ 10^t := tpos
      have small : w+1 ≤ j*10^t := by
        dsimp [w]
        have hj' : j-1+1 = j := by omega
        nlinarith [congrArg (fun x : ℕ => x*10^t) hj']
      exact lt_of_le_of_lt small upper
    have lenk : d+t < places k := by omega
    have lower : 10^(d+t) ≤ k := (Nat.lt_digits_length_iff (by decide) k).mp lenk
    have de : d+t-1+1 = d+t := by omega
    have lower' : 10^(d+t-1) ≤ w+1 := by
      have hp : (10:ℕ)^(d+t) = 10^(d+t-1)*10 := by conv_lhs => rw [← de]; rw [pow_succ]
      rw [hp] at lower
      omega
    have pLen : places (predecessor k) = d+t := by
      rw [predw,←de]
      apply places_of_bounds lower'
      simpa only [de] using high
    have pk : k-1 = 10*(predecessor k-1) := by rw [predw]; simp [kw,Nat.mul_comm]
    have sck : scale k = scale (predecessor k)*10 := by
      dsimp only [scale]; rw [pLen,g,pow_succ]
    have mem : predecessor k ∈ earlier k := by
      apply earlier_mem.mpr
      refine ⟨by dsimp [predecessor]; omega, by omega, ?_⟩
      dsimp only [sameKey]
      rw [pk,sck]
      ring
    refine ⟨by omega,pk,mem,?_⟩
    rw [predw]
    dsimp [w]
    have := Nat.mul_le_mul_right (j-1) (show 1 ≤ 10^t from tpos)
    simp only [one_mul] at this
    omega

  have max_is_decimal_predecessor {k : ℕ} (he : (earlier k).Nonempty) :
      (earlier k).max' he = predecessor k ∧ places (predecessor k)+1 = places k := by
    obtain ⟨hj,hlt,key⟩ := earlier_mem.mp ((earlier k).max'_mem he)
    obtain ⟨len,_,mem,le⟩ := next_fraction hj hlt key
    exact ⟨le_antisymm le ((earlier k).le_max' _ mem),len⟩

  have one_decimal_factor {n k : ℕ} (hn : 1 < n) (hk : 1 ≤ k) (large : scale k*k ≤ n)
      (he : (earlier k).Nonempty) :
      let W := residueWeight (state (n-1)).2 k
      a n = k ↔ n ∣ W ∧ ¬ 10 ∣ W / n := by
    dsimp only
    have h := actual_quotient_test hn hk large he
    dsimp only at h
    obtain ⟨eq,hlen⟩ := max_is_decimal_predecessor he
    rw [eq, ← hlen, Nat.add_sub_cancel_left, pow_one] at h
    exact h

  have competitor_iff (k : ℕ) : hasCompetitor k ↔ (earlier k).Nonempty := by
    constructor
    · rintro ⟨hk,hd,hl⟩
      have recover : k-1 = 10*(predecessor k-1) := by
        dsimp only [predecessor]
        simp [Nat.mul_div_cancel' hd]
      have pm : 0 < predecessor k := by dsimp [predecessor]; omega
      have sc : scale k = scale (predecessor k)*10 := by dsimp only [scale]; rw [←hl,pow_succ]
      exact ⟨predecessor k,earlier_mem.mpr ⟨by omega,by omega,by
        dsimp only [sameKey]
        rw [recover,sc]
        ring⟩⟩
    · intro he
      obtain ⟨j,hj⟩ := he
      obtain ⟨pos,lt,key⟩ := earlier_mem.mp hj
      exact ⟨by omega,key_forces_zero pos lt key,(next_fraction pos lt key).1⟩

  have eventual_rule {n k : ℕ} (hn : 1 < n) (hk : 1 ≤ k) (large : scale k*k ≤ n) :
      a n = k ↔ n ∣ weightAt n k ∧ (hasCompetitor k → ¬ 10 ∣ weightAt n k / n) := by
    classical
    by_cases h : hasCompetitor k
    · simpa [h,weightAt] using (one_decimal_factor hn hk large ((competitor_iff k).mp h))
    · have hem : ¬ (earlier k).Nonempty := fun e => h ((competitor_iff k).mpr e)
      rw [actual_move n hn,one_competitor hn hk large]
      simp [weightAt,h,hem]
  exact ⟨locally_attainable, power_index_alternative, fun n k hn hk hl => @eventual_rule n k hn hk hl⟩

theorem local_admissibility :
    ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, ∃ n > B, ∃ C : ℕ, C % (n-1) = 1 ∧ (sInf {suffix : ℕ | 1 ≤ suffix ∧ concatNat C suffix % n = 1}) = k :=
  decimal_facts.1

theorem power_alternative :
    ∀ r : ℕ, 10^r ≤ a (10^(r+1)-1) ∨ a (10^(r+1)) = 10^(r+1)+1 :=
  decimal_facts.2.1

theorem large_index_rule :
    ∀ n k : ℕ, 1 < n → 1 ≤ k → (10 ^ (Nat.digits 10 k).length)*k ≤ n → (a n = k ↔ n ∣ (((state (n-1)).2 * (10 ^ (Nat.digits 10 k).length) + (k - 1))) ∧ ((1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 (((k-1)/10+1))).length + 1 = (Nat.digits 10 k).length) → ¬ 10 ∣ (((state (n-1)).2 * (10 ^ (Nat.digits 10 k).length) + (k - 1))) / n)) :=
  decimal_facts.2.2

end ParallelA095231

namespace OMA.R_oeis_a095231_R1
open ParallelA095231 OMA.S_oeis_a095231

/-- For values with no shorter decimal competitor, only a single prefix congruence remains. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k →
  ¬ (1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 ((k-1)/10+1)).length + 1 = (Nat.digits 10 k).length) →
  ∀ B : ℕ, ∃ n > B, n ∣ (state (n-1)).2 * 10^(Nat.digits 10 k).length + (k-1)

/-- If a shorter suffix competes, the quotient must avoid a trailing zero. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k →
  (1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 ((k-1)/10+1)).length + 1 = (Nat.digits 10 k).length) →
  ∀ B : ℕ, ∃ n > B,
    let W := (state (n-1)).2 * 10^(Nat.digits 10 k).length + (k-1)
    n ∣ W ∧ ¬ 10 ∣ W / n

theorem necessary (h : type_of% @OMA.S_oeis_a095231.main) : H1 ∧ H2 := by
  have aux (k : ℕ) (hk : 1 ≤ k) (B : ℕ) : ∃ n > B, n ∣ (((state (n-1)).2 * (10 ^ (Nat.digits 10 k).length) + (k - 1))) ∧
      ((1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 (((k-1)/10+1))).length + 1 = (Nat.digits 10 k).length) → ¬ 10 ∣ (((state (n-1)).2 * (10 ^ (Nat.digits 10 k).length) + (k - 1))) / n) := by
    obtain ⟨n,hmem,hn⟩ := (h k hk).exists_gt (max B ((10 ^ (Nat.digits 10 k).length)*k+2))
    obtain ⟨_,hit⟩ := hmem
    have hbig := (le_max_right B ((10 ^ (Nat.digits 10 k).length)*k+2)).trans_lt hn
    exact ⟨n,(le_max_left B _).trans_lt hn,(large_index_rule n k (by omega) hk (by omega)).mp hit⟩
  constructor
  · intro k hk _ B
    obtain ⟨n,hn,hd,_⟩ := aux k hk B
    exact ⟨n,hn,hd⟩
  · intro k hk comp B
    obtain ⟨n,hn,hd,avoid⟩ := aux k hk B
    exact ⟨n,hn,hd,avoid comp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095231.main := by
  classical
  intro simple double k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  let M := max B ((10 ^ (Nat.digits 10 k).length)*k+2)
  have aux : ∃ n > M, n ∣ (((state (n-1)).2 * (10 ^ (Nat.digits 10 k).length) + (k - 1))) ∧
      ((1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 (((k-1)/10+1))).length + 1 = (Nat.digits 10 k).length) → ¬ 10 ∣ (((state (n-1)).2 * (10 ^ (Nat.digits 10 k).length) + (k - 1))) / n) := by
    by_cases h : (1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 (((k-1)/10+1))).length + 1 = (Nat.digits 10 k).length)
    · obtain ⟨n,hn,hd,hq⟩ := double k hk h M
      exact ⟨n,hn,hd,fun _ => hq⟩
    · obtain ⟨n,hn,hd⟩ := simple k hk h M
      exact ⟨n,hn,hd,fun e => (h e).elim⟩
  obtain ⟨n,hn,good⟩ := aux
  have hbig := (le_max_right B ((10 ^ (Nat.digits 10 k).length)*k+2)).trans_lt hn
  exact ⟨n,⟨by omega,(large_index_rule n k (by omega) hk (by omega)).mpr good⟩,(le_max_left B _).trans_lt hn⟩

end OMA.R_oeis_a095231_R1
