import OMAReductions.R_oeis_a250070_R1_H1_R1

-- Reduction oeis-a250070.R1.H1.R1.H2.R1.
-- Credit: @kimihiro64

open OMA.S_oeis_a250070
open scoped BigOperators

namespace OMA.R_oeis_a250070_R1_H1_R1_H2_R1

private def pulse (d B k : ℕ) : ℤ := if d ≤ k ∧ k < B * d then 1 else 0

private theorem even_iff_divisor {a u l : ℕ} (hu : Odd u) (hl : 0 < l) :
    ((2 * (l : ℤ)) ∣ ((2 ^ a * u : ℕ) : ℤ) - l) ↔
      ∃ d ∈ u.divisors, l = 2 ^ a * d := by
  have hu0 : 0 < u := by obtain ⟨q, hq⟩ := hu; omega
  have hv : 0 < (2 : ℕ)^a := by positivity
  constructor
  · rintro ⟨z, hz⟩
    have he : (((2 ^ a * u : ℕ) : ℤ)) = l * (2*z+1) := by linarith only [hz, show (2*(l:ℤ))*z = l*(2*z+1)-l by ring]
    have hop : 0 < l*(2*z+1) := he ▸ (by exact_mod_cast Nat.mul_pos hv hu0)
    have hz0 : 0 ≤ z := by
      have := pos_of_mul_pos_right hop (by exact_mod_cast (le_of_lt hl) : 0 ≤ (l:ℤ))
      omega
    lift z to ℕ using hz0
    have hn : 2^a*u = l*(2*z+1) := by exact_mod_cast he
    have hodd : Odd (2*z+1) := ⟨z, rfl⟩
    have cp : (2^a).Coprime (2*z+1) := (Nat.coprime_two_left.mpr hodd).pow_left a
    have hdiv : 2^a ∣ l*(2*z+1) := ⟨u, hn.symm⟩
    obtain ⟨d, hld⟩ := cp.dvd_of_dvd_mul_right hdiv
    refine ⟨d, Nat.mem_divisors.mpr ⟨⟨2*z+1, ?_⟩, hu0.ne'⟩, hld⟩
    apply Nat.eq_of_mul_eq_mul_left hv
    rw [hn, hld, Nat.mul_assoc]
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨w, hw⟩ := (Nat.mem_divisors.mp hd).1
    have hwodd : Odd w := by
      by_contra h
      have hwEven : Even w := (Nat.not_odd_iff_even.mp h)
      exact (Nat.not_even_iff_odd.mpr hu) (hw ▸ hwEven.mul_left d)
    obtain ⟨q, hq⟩ := hwodd
    refine ⟨(q : ℤ), ?_⟩
    rw [hw, hq]
    push_cast
    ring

private theorem sum_point {D : Finset ℕ} {C i : ℕ} (hC : 0 < C) :
    (∑ d ∈ D, (if C*d=i then (1:ℤ) else 0)) =
       if ∃ d ∈ D, C*d=i then 1 else 0 := by
  split_ifs with he
  · obtain ⟨d, hd, hdi⟩ := he
    rw [Finset.sum_eq_single_of_mem d hd]
    · simp [hdi]
    · intro q _ hq
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun hh => hq (Nat.eq_of_mul_eq_mul_left hC (hh.trans hdi.symm))
  · apply Finset.sum_eq_zero
    intro d hd
    exact if_neg (fun hh => he ⟨d, hd, hh⟩)

private theorem step_sum {a u i : ℕ} (hu : Odd u) (hi : 0 < i) :
    (-1:ℤ)^(i+1)*t (2^a*u) i =
      ∑ d ∈ u.divisors, ((if d=i then (1:ℤ) else 0) -
        (if 2^(a+1)*d=i then 1 else 0)) := by
  rw [Finset.sum_sub_distrib]
  have hh := @sum_point u.divisors 1 i (by decide)
  simp only [one_mul] at hh
  rw [hh, sum_point (by positivity : 0 < (2:ℕ)^(a+1))]
  have hu0 : 0 < u := by obtain ⟨q,hq⟩ := hu; omega
  rcases Nat.even_or_odd i with he|ho
  · obtain ⟨l,hl⟩ := he
    have heq : i=2*l := by omega
    have hmod : i%2=0 := by omega
    have hs : (-1:ℤ)^(i+1) = -1 := by rw [heq,pow_succ,pow_mul]; norm_num
    have hev : Even i := ⟨l,hl⟩
    have hno : ¬ ∃ d ∈ u.divisors, d=i := by
      rintro ⟨d, hd, rfl⟩
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) (Nat.mem_divisors.mp hd).1))
    have hdi : i/2=l := by omega
    have hc : (((i:ℤ) ∣ ((2^a*u:ℕ):ℤ) - ((i/2:ℕ):ℤ))) ↔
        ∃ d ∈ u.divisors, 2^(a+1)*d=i := by
      rw [hdi,heq,Nat.cast_mul,Nat.cast_ofNat]
      refine (even_iff_divisor hu (by omega)).trans ⟨?_,?_⟩
      · rintro ⟨d,hd,hld⟩
        exact ⟨d,hd,by rw [pow_succ',Nat.mul_assoc,← hld]⟩
      · rintro ⟨d,hd,hld⟩
        rw [pow_succ',Nat.mul_assoc] at hld
        exact ⟨d,hd,(Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)) hld).symm⟩
    simp only [hs, t, hmod, zero_ne_one, if_false, hc, hno, zero_sub, neg_one_mul]
  · have hm : i%2=1 := Nat.odd_iff.mp ho
    have hs : (-1:ℤ)^(i+1)=1 := by
      obtain ⟨l,hl⟩ := ho
      rw [show i+1=2*(l+1) by omega,pow_mul]; norm_num
    have hd : (((i:ℤ) ∣ ((2^a*u:ℕ):ℤ))) ↔ ∃ d ∈ u.divisors, d=i := by
      rw [Int.natCast_dvd_natCast, (ho.coprime_two_right.pow_right a).dvd_mul_left]
      simp [Nat.mem_divisors, hu0.ne']
    have hno : ¬ ∃ d ∈ u.divisors, 2^(a+1)*d=i := by
      rintro ⟨d, _, h⟩
      rw [pow_succ', Nat.mul_assoc] at h
      omega
    simp only [t, hm, if_true, hs, one_mul, hd, hno, if_false, sub_zero]

private theorem pulse_step {B d k : ℕ} (hd : 0 < d) (hb : 2 ≤ B) :
    pulse d B (k+1) = pulse d B k +
      ((if d=k+1 then (1:ℤ) else 0) - (if B*d=k+1 then 1 else 0)) := by
  have hh : d < B*d := by nlinarith
  unfold pulse
  split <;> split <;> split <;> split <;> omega

private theorem width_eq {a u : ℕ} (hu : Odd u) (k : ℕ) :
    width (2^a*u) k = ∑ d ∈ u.divisors, pulse d (2^(a+1)) k := by
  have hu0 : 0 < u := by obtain ⟨q, hq⟩ := hu; omega
  have B2 : 2 ≤ (2:ℕ)^(a+1) := by
    have hv : 0 < (2:ℕ)^a := by positivity
    rw [pow_succ']; omega
  induction k with
  | zero =>
    simp only [width, Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1), Finset.sum_empty]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have hd' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu0
    exact if_neg (by omega)
  | succ k ih =>
    have hs : insert (k+1) (Finset.Icc 1 k) = Finset.Icc 1 (k+1) :=
      Finset.insert_Icc_right_eq_Icc_succ (a:=1) (b:=k) (by change 1 ≤ k+1; omega)
    unfold width at *
    rw [← hs, Finset.sum_insert (by simp), ih, step_sum hu (by omega), add_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    exact (pulse_step (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu0) B2).symm


private theorem covered_power {B p : ℕ} (hp : p ≤ B) (_hB : 0 < B)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, k < B*p^m → ∃ i ≤ m, p^i ≤ k ∧ k < B*p^i := by
  intro m
  induction m with
  | zero =>
    intro h
    exact ⟨0, le_rfl, by simpa, h⟩
  | succ m ih =>
    intro h
    by_cases hs : p^(m+1) ≤ k
    · exact ⟨m+1, le_rfl, hs, h⟩
    · have hh : p^(m+1) ≤ B*p^m := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp
      obtain ⟨i, hi, hil, hih⟩ := ih (lt_of_lt_of_le (by omega) hh)
      exact ⟨i, by omega, hil, hih⟩

private theorem power_width_le_one {B p m k : ℕ} (hp : p.Prime) (hB : B ≤ p) :
    ∑ d ∈ (p^m).divisors, pulse d B k ≤ 1 := by
  classical
  by_cases hs : ∃ d ∈ (p^m).divisors, d ≤ k ∧ k < B*d
  · obtain ⟨d, hd, hc⟩ := hs
    have hu : ∀ q ∈ (p^m).divisors, q ≠ d → pulse q B k = 0 := by
      intro q hq hqd
      apply if_neg
      intro hqc
      obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
      obtain ⟨j, hj, hqj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hq).1
      have hij : i ≠ j := by intro e; apply hqd; rw [hqj,hdi,e]
      rcases lt_or_gt_of_ne hij with hlt|hlt
      · have hstep : B*d ≤ q := by
          rw [hdi,hqj]
          calc B*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hB
               _ = p^(i+1) := (pow_succ' p i).symm
               _ ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      · have hstep : B*q ≤ d := by
          rw [hdi,hqj]
          calc B*p^j ≤ p*p^j := Nat.mul_le_mul_right _ hB
               _ = p^(j+1) := (pow_succ' p j).symm
               _ ≤ p^i := Nat.pow_le_pow_right hp.pos (by omega)
        omega
    rw [Finset.sum_eq_single_of_mem d hd hu]
    simp [pulse,hc]
  · rw [Finset.sum_eq_zero (fun d hd => show pulse d B k = 0 from if_neg (fun h => hs ⟨d,hd,h⟩))]
    decide

private theorem max_one_at_one : HasMaxWidth 1 1 := by
  have hlen : rowLen 1 = 1 := by decide +kernel
  have hw : width 1 1 = 1 := by
    simp [width, t]
  rw [HasMaxWidth,hlen]
  refine ⟨⟨1,by simp, hw⟩,?_⟩
  intro k hk
  have he : k=1 := by simpa using hk
  simp [he,hw]

private theorem prime_power_case {n a p m : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hu : Odd (p^m)) (hbig : 2^(a+1) < p^m)
    (ht : IsTerm n (2^a*p^m)) : SinglePart (2^a*p^m) := by
  let B := (2:ℕ)^(a+1)
  let N := (2:ℕ)^a*p^m
  have hB : 0 < B := by dsimp [B]; positivity
  have hbN : B*p^m = 2*N := by dsimp [B,N]; rw [pow_succ']; ring
  by_cases hple : p ≤ B
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    let k := min i (2*rowLen N-i)
    have hk1 : 1 ≤ k := by dsimp [k]; change i ≤ 2*rowLen N-1 at hi2; omega
    have hkr : k ≤ rowLen N := by dsimp [k]; omega
    have hkB : k < B*p^m := by
      rw [hbN]
      have hrow := (WidthUnimodal.row_iff N k).mp hkr
      nlinarith
    obtain ⟨j,hjm,hjk,hkj⟩ := covered_power hple hB k hk1 m hkB
    have hd : p^j ∈ (p^m).divisors := Nat.mem_divisors.mpr
      ⟨(Nat.dvd_prime_pow hp).mpr ⟨j,hjm,rfl⟩, pow_ne_zero _ hp.ne_zero⟩
    have hlo := Finset.single_le_sum (f := fun d => pulse d B k)
      (fun d _ => show 0 ≤ pulse d B k by unfold pulse; split <;> decide) hd
    rw [show pulse (p^j) B k = 1 from if_pos ⟨hjk,hkj⟩] at hlo
    change width N k ≠ 0
    rw [width_eq hu k]
    exact ne_of_gt (lt_of_lt_of_le (by decide : (0:ℤ)<1) hlo)
  · obtain ⟨k, _, hw⟩ := ht.1.2.1
    have hb := power_width_le_one (m:=m) (k:=k) hp (show B ≤ p by omega)
    rw [width_eq hu k] at hw
    change (∑ d ∈ (p^m).divisors, pulse d B k) = n at hw
    have he : n = 1 := by omega
    subst n
    have hN : N ≤ 1 := ht.2 ⟨by decide, max_one_at_one⟩
    exfalso
    have hv : 0 < (2:ℕ)^a := by positivity
    have huN : p^m ≤ N := by dsimp [N]; nlinarith
    change B < p^m at hbig
    omega

private theorem smooth_case {a u : ℕ} (hu : Odd u)
    (hsmall : ∀ p, p.Prime → p ∣ u → p ≤ 2^(a+1)) : SinglePart (2^a*u) := by
  let B := (2:ℕ)^(a+1)
  let N := (2:ℕ)^a*u
  have hu0 : 0 < u := by obtain ⟨w,hw⟩ := hu; omega
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  let k := min i (2*rowLen N-i)
  have hk1 : 1 ≤ k := by dsimp [k]; change i ≤ 2*rowLen N-1 at hi2; omega
  have hkr : k ≤ rowLen N := by dsimp [k]; omega
  have hkB : k < B*u := by
    rw [show B*u = 2*N by dsimp [B,N]; rw [pow_succ']; ring]
    have hrow := (WidthUnimodal.row_iff N k).mp hkr
    nlinarith
  let ds := u.divisors.filter (· ≤ k)
  have hne : ds.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd u,hu0.ne'⟩, hk1⟩⟩
  let d := ds.max' hne
  obtain ⟨hd, hdk⟩ := Finset.mem_filter.mp (Finset.max'_mem ds hne)
  have hduk := (Nat.mem_divisors.mp hd).1
  have hbound : k < B*d := by
    by_contra! hc
    obtain ⟨w,hw⟩ := hduk
    have hd0 := Nat.pos_of_dvd_of_pos (show d ∣ u from ⟨w,hw⟩) hu0
    have hw1 : w ≠ 1 := by
      intro he
      simp only [he, mul_one] at hw
      change u = d at hw
      rw [← hw] at hc
      omega
    obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd hw1
    obtain ⟨q,hq⟩ := hpw
    have hpd : d*p ∣ u := ⟨q, by rw [hw,hq,Nat.mul_assoc]⟩
    have hpu : p ∣ u := dvd_trans (dvd_mul_left p d) hpd
    have hdp : d*p ≤ k := (show d*p ≤ B*d by
      calc d*p ≤ d*B := Nat.mul_le_mul_left _ (hsmall p hp hpu)
           _ = _ := Nat.mul_comm _ _).trans hc
    have hmem : d*p ∈ ds := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpd,hu0.ne'⟩,hdp⟩
    have hmax : d*p ≤ d := Finset.le_max' ds _ hmem
    have hp2 := hp.two_le
    nlinarith
  have hlo := Finset.single_le_sum (f := fun x => pulse x B k)
    (fun x _ => show 0 ≤ pulse x B k by unfold pulse; split <;> decide) hd
  rw [show pulse d B k = 1 from if_pos ⟨hdk,hbound⟩] at hlo
  change width N k ≠ 0
  rw [width_eq hu k]
  exact ne_of_gt (lt_of_lt_of_le (by decide : (0:ℤ)<1) hlo)

/-- Odd indices with an odd part that is neither a prime power nor in the parent's other case. -/
def H1 : Prop := ∀ n u : ℕ, 1 ≤ n → Odd u → 2 < u →
    (∀ m p q : ℕ, 1 ≤ m → p.Prime → q.Prime → p < q → u ≠ p^m*q) →
    (∀ p e : ℕ, p.Prime → u ≠ p^e) →
    IsTerm n u → SinglePart u

/-- Even indices with a prime factor above the cutoff and neither previously handled shape. -/
def H2 : Prop := ∀ n a u : ℕ, 1 ≤ n → 0 < a → Odd u → 2^(a+1) < u →
    (∀ m p q : ℕ, 1 ≤ m → p.Prime → q.Prime → p < q → u ≠ p^m*q) →
    (∀ p e : ℕ, p.Prime → u ≠ p^e) →
    (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 2^(a+1) < p) →
    IsTerm n (2^a*u) → SinglePart (2^a*u)

theorem main : H1 → H2 → OMA.R_oeis_a250070_R1_H1_R1.H2 := by
  intro hOdd hEven n a u hn hu hbig hshape ht
  by_cases h : ∃ p e : ℕ, p.Prime ∧ u = p^e
  · obtain ⟨p,e,hp,rfl⟩ := h
    exact prime_power_case hn hp hu hbig ht
  · have hpow : ∀ p e : ℕ, p.Prime → u ≠ p^e := fun p e hp he => h ⟨p,e,hp,he⟩
    by_cases ha : a = 0
    · subst a
      simp only [pow_zero,one_mul,zero_add,pow_one] at hbig ht ⊢
      exact hOdd n u hn hu hbig hshape hpow ht
    · by_cases hlarge : ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 2^(a+1) < p
      · exact hEven n a u hn (Nat.pos_of_ne_zero ha) hu hbig hshape hpow hlarge ht
      · exact smooth_case hu (fun p hp hd => le_of_not_gt (fun hlt => hlarge ⟨p,hp,hd,hlt⟩))

end OMA.R_oeis_a250070_R1_H1_R1_H2_R1

