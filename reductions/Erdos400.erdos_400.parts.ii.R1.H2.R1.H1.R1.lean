import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1

-- Reduction Erdos400.erdos_400.parts.ii.R1.H2.R1.H1.R1 of step Erdos400.erdos_400.parts.ii.R1.H2.R1.H1
-- Credit: @connoranderson

/-! # Local factorial optimization and cutoff means

The least possible valuation of a product of factorials at one prime
can be attained simultaneously at every power of that prime.
-/

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H1_R1

open Finset Filter
open Nat
open scoped Topology Classical

lemma split_coeff (p k D : ℕ) (hp : 1 ≤ p) (hl : k ≤ D) (hu : D ≤ k*p) :
    ∃ d : Fin k → ℕ, (∀ i, 1 ≤ d i ∧ d i ≤ p) ∧ ∑ i, d i = D := by
  induction k generalizing D with
  | zero =>
    simp only [zero_mul] at hu
    exact ⟨fun _ => 1,fun _ => ⟨le_rfl,hp⟩,by simp [show D = 0 by omega]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hu
    let x := min p (D-k)
    have hx : 1 ≤ x ∧ x ≤ p := by unfold x; omega
    have hkp : k ≤ k*p := Nat.le_mul_of_pos_right _ hp
    obtain ⟨f,hf,hs⟩ := ih (D-x) (by unfold x; omega) (by unfold x; omega)
    let d : Fin (k+1) → ℕ := Fin.cons x f
    refine ⟨d,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [d] using hx
      · simpa [d] using hf j
    · rw [Fin.sum_univ_succ]
      simp only [d,Fin.cons_zero,Fin.cons_succ,hs]
      unfold x
      omega

lemma floor_lower {k q : ℕ} (a : Fin (k+1) → ℕ) (hq : 0 < q) :
    ((∑ i, a i) + k) / q - k ≤ ∑ i, a i / q := by
  have h (x : ℕ) : x + 1 ≤ x / q * q + q := by
    have h' := Nat.lt_mul_div_succ x hq
    rw [mul_add,mul_one,mul_comm q] at h'
    omega
  have hs := sum_le_sum (s := univ) (fun i _ => h (a i))
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_one] at hs
  suffices ((∑ i, a i) + k) / q < ((∑ i, a i / q) + (k+1)) by omega
  rw [Nat.div_lt_iff_lt_mul hq,add_mul]
  omega

lemma exact_low {k q : ℕ} (a : Fin (k+1) → ℕ) (hq : 0 < q)
    (h : ∀ i : Fin k, q ∣ a i.succ + 1) :
    ((∑ i, a i) + k) / q - k = ∑ i, a i / q := by
  refine le_antisymm (floor_lower a hq) ?_
  suffices (∑ i, a i / q) + k ≤ ((∑ i, a i) + k) / q by omega
  rw [Nat.le_div_iff_mul_le hq,Fin.sum_univ_succ,Fin.sum_univ_succ,
    add_assoc,add_mul,add_mul,sum_mul,add_assoc (a 0)]
  apply Nat.add_le_add (Nat.div_mul_le_self _ _)
  have he (i : Fin k) : a i.succ / q * q + q ≤ a i.succ + 1 := by
    obtain ⟨d,hd⟩ := h i
    have hu : a i.succ / q < d := (Nat.div_lt_iff_lt_mul hq).mpr
      (by rw [mul_comm,← hd]; omega)
    have hl := Nat.mul_le_mul_right q hu
    rw [Nat.succ_mul] at hl
    rw [hd,mul_comm q]
    exact hl
  have hs := sum_le_sum (s := univ) (fun i _ => he i)
  simpa [sum_add_distrib] using hs

/-- One composition minimizes all floor sums in a divisibility chain of prime powers. -/
theorem compatible_floors (p k S : ℕ) (hp : 1 < p) (hk : 0 < k) :
    ∃ a : Fin (k+1) → ℕ, (∑ i, a i) = S ∧
      ∀ j : ℕ, (∑ i, a i / p^j) = (S+k) / p^j - k := by
  let T := S+k
  let m := Nat.log p (T/k)
  let q := p^m
  have hp0 : 0 < p := by omega
  have hq : 0 < q := pow_pos hp0 _
  have h₀ : 1 ≤ T/k := (Nat.le_div_iff_mul_le hk).mpr (by unfold T; simp)
  have hl : k ≤ T/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp (Nat.pow_log_le_self p (by omega : T/k ≠ 0))
  have hu : T/q < k*p := by
    have h₁ : T/k < p^(m+1) := Nat.lt_pow_succ_log_self hp _
    rw [pow_succ,Nat.div_lt_iff_lt_mul hk] at h₁
    rw [Nat.div_lt_iff_lt_mul hq]
    unfold q
    rwa [show k*p*p^m = p^m*p*k by ring]
  obtain ⟨d,hd,hds⟩ := split_coeff p k (T/q) hp.le hl hu.le
  let a : Fin (k+1) → ℕ := Fin.cons (T%q) (fun i => d i * q - 1)
  have ha (i : Fin k) : a i.succ + 1 = d i * q := by
    simp only [a,Fin.cons_succ]
    exact Nat.sub_add_cancel (Nat.mul_pos (hd i).1 hq)
  have hsum : (∑ i, a i) = S := by
    have h : (∑ i : Fin k, (a i.succ + 1)) = T/q*q := by
      simp_rw [ha]
      rw [← sum_mul,hds]
    rw [sum_add_distrib,sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    have ht : T%q + T/q*q = S+k := by rw [mul_comm (T/q) q]; exact Nat.mod_add_div T q
    rw [Fin.sum_univ_succ,show a 0 = T%q by simp [a]]
    omega
  refine ⟨a,hsum,fun j => ?_⟩
  by_cases hj : j ≤ m
  · rw [← hsum]
    exact (exact_low a (pow_pos hp0 _) (fun i => by
      rw [ha]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hj) _)).symm
  have hgt : p*q ≤ p^j := by
    unfold q
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right hp0 (by omega)
  have hb (i : Fin (k+1)) : a i < p^j := by
    refine Fin.cases ?_ (fun u => ?_) i
    · have h : q ≤ p*q := Nat.le_mul_of_pos_left _ hp0
      rw [show a 0 = T%q by simp [a]]
      exact (Nat.mod_lt T hq).trans_le (h.trans hgt)
    · have hh := (Nat.mul_le_mul_right q (hd u).2).trans hgt
      have := ha u
      omega
  have hz : (∑ i, a i / p^j) = 0 :=
    sum_eq_zero (fun i _ => Nat.div_eq_of_lt (hb i))
  have hlow := floor_lower a (show 0 < p^j from pow_pos hp0 _)
  rw [hsum,hz] at hlow
  omega

lemma value_sum {p S : ℕ} (hp : Nat.Prime p) {k : ℕ}
    (a : Fin k → ℕ) (hs : ∑ i, a i = S) :
    (∏ i, (a i)!).factorization p =
      ∑ j ∈ Ico 1 (Nat.log p S + 1), ∑ i, a i / p^j := by
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (a i)),
    Finsupp.finsetSum_apply, sum_comm (s := Ico 1 (Nat.log p S + 1))]
  apply sum_congr rfl
  intro i _
  have hle : a i ≤ S := hs ▸ single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right hle))

theorem local_min {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) (S : ℕ) :
    IsLeast {(∏ i, (a i)!).factorization p | (a : Fin (k+1) → ℕ) (_ : ∑ i, a i = S)}
      (∑ j ∈ Ico 1 (Nat.log p S + 1), ((S+k) / p^j - k)) := by
  constructor
  · obtain ⟨a,hs,h⟩ := compatible_floors p k S hp.one_lt hk
    exact ⟨a,hs,by rw [value_sum hp a hs]; simp_rw [h]⟩
  · rintro _ ⟨a,hs,rfl⟩
    rw [value_sum hp a hs]
    refine sum_le_sum (fun j _ => ?_)
    exact hs ▸ floor_lower a (show 0 < p^j from pow_pos hp.pos _)

/-- The excess factorial is paid for by at most k carries per nonzero level. -/
theorem carry_budget {p k n : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (a : Fin (k+1) → ℕ)
    (h : (∏ i, (a i)!).factorization p ≤ (n !).factorization p) :
    (((∑ i, a i) - n)!).factorization p ≤ k * Nat.log p (∑ i, a i) := by
  let S := ∑ i, a i
  by_cases hle : S ≤ n
  · rw [Nat.sub_eq_zero_of_le hle]
    simp
  have hs : n ≤ S := le_of_not_ge hle
  let I := Ico 1 (Nat.log p S + 1)
  have hval : (S !).factorization p ≤ (n !).factorization p + k * Nat.log p S := by
    have hl := (local_min hp hk S).2 ⟨a,rfl,rfl⟩
    have hi : #I = Nat.log p S := by simp [I]
    rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
    calc
      _ ≤ ∑ j ∈ I, (((S+k) / p^j - k) + k) := by
        apply sum_le_sum
        intro j _
        have hh : S / p^j ≤ (S+k) / p^j := Nat.div_le_div_right (by omega)
        omega
      _ = (∑ j ∈ I, ((S+k) / p^j - k)) + k * Nat.log p S := by
        rw [sum_add_distrib,sum_const,hi,smul_eq_mul,mul_comm]
      _ ≤ _ := Nat.add_le_add_right (hl.trans h) _
  have hd : n ! * (S-n)! ∣ S ! := by
    simpa [Nat.add_sub_of_le hs] using Nat.factorial_mul_factorial_dvd_factorial_add n (S-n)
  have hl := (Nat.factorization_le_iff_dvd (by positivity) (Nat.factorial_ne_zero S)).mpr hd
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hl
  have he : (n !).factorization p + ((S-n)!).factorization p ≤ (S !).factorization p := hl p
  exact Nat.le_of_add_le_add_left (he.trans hval)

lemma crude_binary {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n)
    (a : Fin (k+1) → ℕ) (ha : ∀ i, a i ≤ n)
    (h : (∏ i, (a i)!).factorization 2 ≤ (n !).factorization 2) :
    (∑ i, a i) - n ≤ (2*k*(k+2)+1) * Nat.log 2 n := by
  let S := ∑ i, a i
  let e := S-n
  have hl : e / 2 ≤ (e !).factorization 2 := by
    by_cases he : 2 ≤ e
    · rw [Nat.factorization_factorial Nat.prime_two (Nat.lt_succ_self _)]
      have ht : 1 ∈ Ico 1 (Nat.log 2 e + 1) := mem_Ico.mpr
        ⟨le_rfl,Nat.lt_succ_of_le (Nat.log_pos (by decide) he)⟩
      simpa using single_le_sum (f := fun j => e / 2^j) (fun _ _ => Nat.zero_le _) ht
    · rw [Nat.div_eq_of_lt (by omega : e < 2)]
      exact Nat.zero_le _
  have hle : S ≤ (k+1)*n := by
    have hh := sum_le_sum (s := univ) (fun i _ => ha i)
    simpa [S] using hh
  have hlog : Nat.log 2 S ≤ (k+2) * Nat.log 2 n := by
    have h1 : k+1 ≤ 2^(k+1) := (Nat.lt_two_pow_self).le
    have h2 : n < 2^(Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hs : S < 2^(k+1 + (Nat.log 2 n + 1)) := by
      rw [pow_add]
      exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by omega))
    have h3 := Nat.log_lt_of_lt_pow' (by omega) hs
    have h4 : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
    nlinarith
  have h5 : e / 2 ≤ k * ((k+2)*Nat.log 2 n) :=
    (hl.trans (carry_budget Nat.prime_two hk a h)).trans (Nat.mul_le_mul_left _ hlog)
  have h6 : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  change e ≤ _
  rw [add_mul,one_mul, mul_assoc (2*k),mul_assoc 2 k]
  omega

lemma normalized_cap {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n)
    (a : Fin (k+1) → ℕ) (ha : ∀ i, a i ≤ n)
    (h : (∏ i, (a i)!).factorization 2 ≤ (n !).factorization 2) :
    (((∑ i, a i) - n : ℕ) : ℝ) / Real.log n ≤
      ((2*k*(k+2)+1 : ℕ) : ℝ) / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have he : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  rw [div_le_div_iff₀ hl h2]
  have hb := crude_binary hk hn a ha h
  calc
    _ ≤ (((2*k*(k+2)+1 : ℕ) : ℝ) * (Nat.log 2 n : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hb) h2.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity)

lemma components {k n : ℕ} (hn : 0 < n) (a : Fin k → ℕ) (ha : (∏ i, (a i)!) ∣ n !) :
    ∀ i, a i ≤ n := by
  intro i
  have h := (dvd_prod_of_mem (fun i => (a i)!) (mem_univ i)).trans ha
  exact le_of_not_gt (fun hc =>
    ((Nat.factorial_lt hn).mpr hc).not_ge (Nat.le_of_dvd (Nat.factorial_pos n) h))

lemma bound_sum {k n : ℕ} (a : Fin k → ℕ) (ha : ∀ i, a i ≤ n) :
    (∑ i, a i) - n ≤ k*n := by
  apply le_trans (Nat.sub_le _ _)
  simpa using sum_le_sum (s := univ) (fun i _ => ha i)

lemma witness_le {k n : ℕ} (hn : 0 < n) (a : Fin k → ℕ) (h : (∏ i, (a i)!) ∣ n !) :
    (∑ i, a i) - n ≤ Erdos400.g k n := by
  unfold Erdos400.g
  refine le_csSup ?_ ?_
  swap
  · exact ⟨a,h,rfl⟩
  refine ⟨k*n,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact bound_sum b (components hn b hb)

lemma digit_cost {p : ℕ} (hp : Nat.Prime p) (x : ℕ) :
    (p-1) * (x !).factorization p + (Nat.digits p x).sum = x := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp,sub_one_mul_padicValNat_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le _ _)

theorem digit_test {k p n : ℕ} (hp : Nat.Prime p) (a : Fin k → ℕ) :
    (∏ i, (a i)!).factorization p ≤ (n !).factorization p ↔
      (∑ i, a i) + (Nat.digits p n).sum ≤ n + ∑ i, (Nat.digits p (a i)).sum := by
  have h := sum_congr (show (univ : Finset (Fin k)) = univ from rfl) (fun i _ => digit_cost hp (a i))
  rw [sum_add_distrib,← mul_sum] at h
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (a i)),Finsupp.finsetSum_apply]
  have hs : (p-1) * (∑ i, (a i)!.factorization p) + (∑ i, (Nat.digits p (a i)).sum) = ∑ i, a i := h
  clear h
  have hpos : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have h' := digit_cost hp n
  constructor
  · intro he
    have := Nat.mul_le_mul_left (p-1) he
    omega
  · intro he
    apply Nat.le_of_mul_le_mul_left _ hpos
    omega

/-- A sufficient one-prime test with unrestricted parts. -/
theorem local_witness {p k m n t : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (hn : k * p^m ≤ n)
    (ht : t+k + (Nat.digits p n).sum ≤
      (p-1)*(k*m) + (Nat.digits p (n+t+k)).sum) :
    ∃ a : Fin (k+1) → ℕ, (∑ i, a i) = n+t ∧
      (∏ i, (a i)!).factorization p ≤ (n !).factorization p := by
  let S := n+t
  let I := Ico 1 (Nat.log p S + 1)
  let J := Ico 1 (m+1)
  have pm : 0 < p^m := pow_pos hp.pos _
  have ple : p^m ≤ S := le_trans (Nat.le_mul_of_pos_left _ hk)
    (hn.trans (Nat.le_add_right _ _))
  have hle : m ≤ Nat.log p S :=
    (Nat.le_log_iff_pow_le hp.one_lt (by omega : S ≠ 0)).mpr ple
  have hj : J ⊆ I := fun j h => mem_Ico.mpr
    ⟨(mem_Ico.mp h).1,lt_of_lt_of_le (mem_Ico.mp h).2 (Nat.succ_le_succ hle)⟩
  let W (j : ℕ) := (S+k)/p^j
  have hwin : ∑ j ∈ I, min (W j) k ≥ k*m := by
    have hs : ∑ j ∈ J, min (W j) k = k*m := by
      calc
        _ = ∑ _ ∈ J, k := by
          apply sum_congr rfl
          intro j hj'
          apply min_eq_right
          apply (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
          have h' := Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ (mem_Ico.mp hj').2)
          exact (Nat.mul_le_mul_left _ h').trans (hn.trans (by unfold S; omega))
        _ = _ := by simp [J,mul_comm]
    rw [← hs]
    exact sum_le_sum_of_subset hj
  have hbase : (∑ j ∈ I, W j) ≤ ((S+k)!).factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
    exact sum_le_sum_of_subset (fun j h => mem_Ico.mpr
      ⟨(mem_Ico.mp h).1,lt_of_lt_of_le (mem_Ico.mp h).2
        (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right _ _)))⟩)
  have hdecomp : (∑ j ∈ I, (W j - k)) + (∑ j ∈ I, min (W j) k) = ∑ j ∈ I, W j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by omega)
  have hv : ((S+k)!).factorization p ≤ (n !).factorization p + k*m := by
    have h₁ := digit_cost hp n
    have h₂ := digit_cost hp (S+k)
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
    rw [mul_add]
    unfold S at h₂
    unfold S
    omega
  obtain ⟨a,ha,he⟩ := (local_min hp hk S).1
  refine ⟨a,ha,?_⟩
  change (∏ i, (a i)!).factorization p = ∑ j ∈ I, (W j - k) at he
  omega

-- Credit: @jonas-klesen
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09e511ef1db1810095bcf4af9bb2fc72224aef40/proofs/Erdos400.erdos_400.variants.upper_bound.lean
lemma digit_sum_le_log (m n : ℕ) (hmn : m ≤ n) : (Nat.digits 2 m).sum ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length • 1 :=
      List.sum_le_card_nsmul _ _ (fun d hd => by
        have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
        omega)
    rw [Nat.length_digits 2 m (by norm_num) (by omega), smul_eq_mul, mul_one] at h1
    have h2 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hmn
    omega

/-- Explicit leading coefficient for any tuple passing the binary test.
The last logarithm is of order log log n at fixed k. -/
theorem binary_upper {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n)
    (a : Fin (k+1) → ℕ) (ha : ∀ i, a i ≤ n)
    (h : (∏ i, (a i)!).factorization 2 ≤ (n !).factorization 2) :
    (∑ i, a i) - n ≤ k * Nat.log 2 n + k*(k+1) +
      Nat.log 2 ((2*k*(k+2)+1) * Nat.log 2 n) + 1 := by
  let S := ∑ i, a i
  have hle : S ≤ (k+1)*n := by
    simpa [S] using sum_le_sum (s := univ) (fun i _ => ha i)
  have hpow : S < 2^(k+1 + (Nat.log 2 n + 1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_le_of_lt
      (show k+1 ≤ 2^(k+1) from Nat.lt_two_pow_self.le)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by positivity))
  have hlog : Nat.log 2 S ≤ Nat.log 2 n + (k+1) := by
    have := Nat.log_lt_of_lt_pow' (by omega) hpow
    omega
  have hc := (carry_budget Nat.prime_two hk a h).trans (Nat.mul_le_mul_left k hlog)
  rw [mul_add] at hc
  have hd := digit_sum_le_log _ _ (crude_binary hk hn a ha h)
  have hcost := digit_cost Nat.prime_two (S-n)
  rw [show 2 - 1 = (1 : ℕ) by decide,one_mul] at hcost
  unfold S at *
  omega

theorem cutoff_bounds {k n P : ℕ} (hk : 0 < k) (hn : 2 ≤ n) (hP : 2 ≤ P) :
    let M := sSup {((∑ i, a i) - n) | (a : Fin (k+1) → ℕ)
      (_ : ∀ i, a i ≤ n)
      (_ : ∀ p ≤ P, Nat.Prime p → (∑ i, a i) + (Nat.digits p n).sum ≤
        n + ∑ i, (Nat.digits p (a i)).sum)}
    Erdos400.g (k+1) n ≤ M ∧
    ∃ a : Fin (k+1) → ℕ, (∀ i, a i ≤ n) ∧ M = (∑ i, a i) - n ∧
      (∀ p ≤ P, Nat.Prime p → (∏ i, (a i)!).factorization p ≤ (n !).factorization p) ∧
      (M : ℝ) / Real.log n ≤ ((2*k*(k+2)+1 : ℕ) : ℝ) / Real.log 2 := by
  let T : Set ℕ := {((∑ i, a i) - n) | (a : Fin (k+1) → ℕ)
      (_ : ∀ i, a i ≤ n)
      (_ : ∀ p ≤ P, Nat.Prime p → (∑ i, a i) + (Nat.digits p n).sum ≤
        n + ∑ i, (Nat.digits p (a i)).sum)}
  have ht : BddAbove T := by
    refine ⟨(k+1)*n,?_⟩
    rintro _ ⟨b,hb,_,rfl⟩
    exact bound_sum b hb
  have push (a : Fin (k+1) → ℕ) (h : (∏ i, (a i)!) ∣ n !) : (∑ i, a i) - n ∈ T := by
    refine ⟨a,components (by omega) a h,fun p _ hp => (digit_test hp a).mp ?_,rfl⟩
    exact (Nat.factorization_le_iff_dvd
      (prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a i))
      (Nat.factorial_ne_zero n)).mpr h p
  have ht' : T.Nonempty := ⟨_,push (fun _ => 0) (by simp)⟩
  obtain ⟨a,ha,he,hm⟩ := Nat.sSup_mem ht' ht
  have hv (p : ℕ) (hle : p ≤ P) (hp : Nat.Prime p) :=
    (digit_test (n := n) hp a).mpr (he p hle hp)
  constructor
  · unfold Erdos400.g
    apply csSup_le'
    rintro _ ⟨u,hu,rfl⟩
    exact le_csSup ht (push u hu)
  · refine ⟨a,ha,hm.symm,hv,?_⟩
    change ((sSup T : ℕ) : ℝ) / Real.log n ≤ _
    rw [← hm]
    exact normalized_cap hk hn a ha (hv 2 hP Nat.prime_two)

lemma compare_means (U V : ℕ → ℝ) {δ C : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C)
    {x : ℕ} (hx : 2 ≤ x) (E : Finset ℕ) (he : (#E : ℝ) ≤ δ*x)
    (hh : ∀ i ∈ Icc 2 x, V i ≤ U i ∧ U i - V i ≤ C ∧ (i ∉ E → U i - V i ≤ δ)) :
    |(∑ i ∈ Icc 2 x, U i) / x - (∑ i ∈ Icc 2 x, V i) / x| ≤ δ*(1+C) := by
  let S := Icc 2 x
  have hx' : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs : (#S : ℝ) ≤ x := by
    have h : #S ≤ x := by simp [S]
    exact_mod_cast h
  have hf : (#(S.filter (· ∈ E)) : ℝ) ≤ δ*x := by
    have h : S.filter (· ∈ E) ⊆ E := fun i hi => (mem_filter.mp hi).2
    exact le_trans (by exact_mod_cast card_le_card h) he
  rw [← sub_div,← sum_sub_distrib,abs_of_nonneg
    (div_nonneg (sum_nonneg fun i hi => sub_nonneg.mpr (hh i hi).1) hx'.le),div_le_iff₀ hx']
  calc
    _ ≤ ∑ i ∈ S, (δ + if i ∈ E then C else 0) := by
      refine sum_le_sum fun i hi => ?_
      by_cases h : i ∈ E
      · rw [if_pos h]; linarith [(hh i hi).2.1]
      · rw [if_neg h,add_zero]; exact (hh i hi).2.2 h
    _ = #S * δ + #(S.filter (· ∈ E)) * C := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ (x : ℝ)*δ + (δ*x)*C :=
      add_le_add (mul_le_mul_of_nonneg_right hs hδ.le) (mul_le_mul_of_nonneg_right hf hc)
    _ = _ := by ring

lemma close_to_constants (u : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ᶠ n in atTop, |u n - c| ≤ ε) :
    ∃ c : ℝ, Tendsto u atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨c,hc⟩ := h (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_le.mp (hN m hm)).1,(abs_le.mp (hN m hm)).2,
    (abs_le.mp (hN n hn)).1,(abs_le.mp (hN n hn)).2]

/-- Convergence for an unbounded sequence of fixed finite sets of bases.
No factorials or varying cutoffs occur in the mean. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ L : ℕ, ∃ P ≥ L,
    let M (n : ℕ) := sSup {((∑ i, a i) - n) | (a : Fin (k+1) → ℕ)
      (_ : ∀ i, a i ≤ n)
      (_ : ∀ p ≤ P, Nat.Prime p → (∑ i, a i) + (Nat.digits p n).sum ≤
        n + ∑ i, (Nat.digits p (a i)).sum)}
    ∃ c : ℝ, Tendsto (fun x : ℕ =>
      (∑ n ∈ Icc 2 x, (M n : ℝ) / Real.log (n : ℝ)) / (x : ℝ)) atTop (𝓝 c)

/-- Large-prime repair. Outside a set of small relative size, any tuple
passing a fixed initial set of prime tests admits a fully feasible
replacement at a small loss of total size. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → ∃ L : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, (#E : ℝ) ≤ δ*x ∧
      ∀ n ∈ Icc 2 x, n ∉ E → ∀ a : Fin (k+1) → ℕ, (∀ i, a i ≤ n) →
      (∀ p ≤ L, Nat.Prime p →
        (∏ i, (a i)!).factorization p ≤ (n !).factorization p) →
      ∃ b : Fin (k+1) → ℕ, (∏ i, (b i)!) ∣ n ! ∧
        (((∑ i, a i) - (∑ i, b i) : ℕ) : ℝ) ≤ δ * Real.log n

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1.H1 := by
  intro one two t ht
  obtain ⟨k,rfl⟩ : ∃ k, t = k+1 := ⟨t-1,by omega⟩
  have hk : 0 < k := by omega
  let C : ℝ := ((2*k*(k+2)+1 : ℕ) : ℝ) / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ C := by unfold C; positivity
  let V (n : ℕ) := (Erdos400.g (k+1) n : ℝ) / Real.log n
  apply close_to_constants
  intro ε hε
  let δ := ε/2 / (1+C)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL⟩ := two k hk δ hd
  obtain ⟨P,hP,hlim⟩ := one k hk (L+2)
  let M (n : ℕ) := sSup {((∑ i, a i) - n) | (a : Fin (k+1) → ℕ)
      (_ : ∀ i, a i ≤ n)
      (_ : ∀ p ≤ P, Nat.Prime p → (∑ i, a i) + (Nat.digits p n).sum ≤
        n + ∑ i, (Nat.digits p (a i)).sum)}
  let U (n : ℕ) := (M n : ℝ) / Real.log n
  obtain ⟨c,hc'⟩ : ∃ c : ℝ, Tendsto (fun x : ℕ =>
      (∑ n ∈ Icc 2 x, U n) / (x : ℝ)) atTop (𝓝 c) := hlim
  refine ⟨c,?_⟩
  filter_upwards [hL,Metric.tendsto_nhds.mp hc' (ε/2) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with x hrepair hclose hx
  obtain ⟨E,hE,hgood⟩ := hrepair
  have point (n : ℕ) (hi : n ∈ Icc 2 x) :
      V n ≤ U n ∧ U n - V n ≤ C ∧ (n ∉ E → U n - V n ≤ δ) := by
    have hn := (mem_Icc.mp hi).1
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    obtain ⟨hle,a,ha,hm,hv,hcap⟩ := cutoff_bounds hk hn (P := P) (by omega)
    have hm' : M n = (∑ i, a i) - n := hm
    have hv0 : 0 ≤ V n := by unfold V; positivity
    have hu : U n ≤ C := hcap
    refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hlog.le,
      (sub_le_self _ hv0).trans hu,?_⟩
    intro hex
    obtain ⟨b,hb,hloss⟩ := hgood n hi hex a ha (fun p h => hv p (by omega))
    have hb' := witness_le (by omega : 0 < n) b hb
    have hi' : M n ≤ Erdos400.g (k+1) n + ((∑ i, a i) - (∑ i, b i)) := by omega
    have hreal : (M n : ℝ) ≤ (Erdos400.g (k+1) n : ℝ) +
        (((∑ i, a i) - (∑ i, b i) : ℕ) : ℝ) := by exact_mod_cast hi'
    unfold U V
    rw [← sub_div,div_le_iff₀ hlog]
    linarith
  have hgap := compare_means U V hd hc hx E hE point
  rw [show δ*(1+C) = ε/2 from div_mul_cancel₀ _ (by positivity)] at hgap
  rw [Real.dist_eq] at hclose
  change |(∑ n ∈ Icc 2 x, V n) / (x : ℝ) - c| ≤ ε
  rw [abs_le]
  constructor <;> linarith [(abs_lt.mp hclose).1,(abs_lt.mp hclose).2,
    (abs_le.mp hgap).1,(abs_le.mp hgap).2]

end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H1_R1
