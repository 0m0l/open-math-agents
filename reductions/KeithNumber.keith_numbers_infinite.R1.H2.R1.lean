import OMAReductions.R_KeithNumber_keith_numbers_infinite_R1

-- Reduction KeithNumber.keith_numbers_infinite.R1.H2.R1 of step KeithNumber.keith_numbers_infinite.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_KeithNumber_keith_numbers_infinite_R1_H2_R1


/- At a single step per length, test the recurrence by a backwards coefficient
row. Orthogonality is exact since neither operand reaches the modulus.
H1 and H2 are sufficient conditions. Only the implication is proved here. -/
open Finset KeithNumber
lemma add_row (w v : List ℕ) (c : ℕ) (h : w.length = v.length) :
    (List.zipWith (· * ·) (w.map (· + c)) v).sum =
      (List.zipWith (· * ·) w v).sum + c*v.sum := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons a w ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp at h
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih v h]
      ring

lemma backstep (w v : List ℕ) (h : w.length = v.length) (hv : v ≠ []) :
    let T := fun w : List ℕ =>
      let c := w.getLast?.getD 0
      c :: w.dropLast.map (· + c)
    (List.zipWith (· * ·) (T w) v).sum =
      (List.zipWith (· * ·) w (keithWindowStep v)).sum := by
  induction w using List.reverseRecOn with
  | nil => cases v <;> simp_all
  | append_singleton w a _ =>
    cases v with
    | nil => contradiction
    | cons b v =>
      simp at h
      simp [keithWindowStep,List.zipWith_append h,add_row w v a h]
      ring

lemma forward (v : List ℕ) (k j : ℕ) (h : v.length = k) (hk : 0 < k) :
    let T := fun w : List ℕ =>
      let c := w.getLast?.getD 0
      c :: w.dropLast.map (· + c)
    let w := T^[j] (List.replicate k 1)
    w.length = k ∧ (List.zipWith (· * ·) w v).sum =
      ((keithWindowStep^[j]) v).sum := by
  intro T
  induction j generalizing v with
  | zero =>
    simp only [Function.iterate_zero_apply,List.length_replicate,true_and]
    subst k
    clear hk
    induction v with
    | nil => rfl
    | cons a v ih => simp [List.replicate_succ,ih]
  | succ j ih =>
    have hv : v ≠ [] := by rintro rfl; simp at h; omega
    obtain ⟨len,eq⟩ := ih (keithWindowStep v) ((keithWindowStep_length hv).trans h)
    rw [Function.iterate_succ_apply' T, Function.iterate_succ_apply keithWindowStep]
    constructor
    · simp only [T,List.length_cons,List.length_map,List.length_dropLast,len]
      omega
    · exact (backstep _ v (len.trans h.symm) hv).trans eq

lemma growth (v : List ℕ) (j : ℕ) :
    (keithWindowStep^[j] v).sum ≤ 2^j * v.sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_right_comm]
    generalize keithWindowStep^[j] v = w at *
    cases w with
    | nil => simp [keithWindowStep]
    | cons a w => simp [keithWindowStep] at *; omega

lemma orthogonal {P : ℕ} (hp : 0 < P) (F : ℕ → ℕ) (s : Finset ℕ)
    (bound : ∀ n ∈ s, F n < P ∧ n < P) :
    let z := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
    (∑ r ∈ range P, ∑ n ∈ s, (((z ^ F n)/(z ^ n))^r).re) =
      ((s.filter fun n => F n = n).card : ℝ) * P := by
  intro z
  have prim : IsPrimitiveRoot z P := Complex.isPrimitiveRoot_exp P hp.ne'
  have zn : z ≠ 0 := Complex.exp_ne_zero _
  rw [sum_comm]
  trans ∑ n ∈ s, if F n = n then (P:ℝ) else 0
  · apply sum_congr rfl
    intro n hn
    rw [← Complex.re_sum]
    split_ifs with h
    · simp [h,div_self (pow_ne_zero n zn)]
    · have bad : (z ^ F n)/(z ^ n) ≠ 1 := fun he =>
        h (prim.pow_inj (bound n hn).1 (bound n hn).2
          ((div_eq_one_iff_eq (pow_ne_zero n zn)).mp he))
      have hz : ((z ^ F n)/(z ^ n))^P = 1 := by
        rw [div_pow,← pow_mul,← pow_mul,mul_comm (F n),mul_comm n,
          pow_mul,pow_mul,prim.pow_eq_one,one_pow,one_pow,div_one]
      have hh := geom_sum_mul ((z ^ F n)/(z ^ n)) P
      rw [hz,sub_self] at hh
      have he := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr bad)
      rw [he,Complex.zero_re]
  rw [← sum_filter,sum_const,nsmul_eq_mul]

lemma stop_bound (k : ℕ) (hk : 2 ≤ k) :
    2^(Nat.log 2 ((10^k-1)/(9*k)))*(9*k) < 10^k := by
  have p : 9*k < 10^k := by
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k h ih => rw [pow_succ]; omega
  have h : 1 ≤ (10^k-1)/(9*k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have := (Nat.le_div_iff_mul_le (by omega : 0 < 9*k)).mp
    (Nat.pow_log_le_self 2 (by omega : (10^k-1)/(9*k) ≠ 0))
  omega

lemma hit (k : ℕ) (hk : 2 ≤ k) :
    let P := 10^k
    let j := Nat.log 2 ((P-1)/(9*k))
    let T := fun w : List ℕ =>
      let c := w.getLast?.getD 0
      c :: w.dropLast.map (· + c)
    let w := T^[j] (List.replicate k 1)
    let F := fun n => (List.zipWith (· * ·) w (Nat.digits 10 n).reverse).sum
    let z := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
    let A := fun r : ℕ => ∑ n ∈ Ico (10^(k-1)) P, (((z ^ F n)/(z ^ n))^r).re
    0 < (∑ r ∈ range P, A r) →
      ∃ n, 10^(k-1) ≤ n ∧ n < P ∧ IsKeithNumber n := by
  intro P j T w F z A h
  have lo : 10 ≤ 10^(k-1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k-1 by omega)
  have evalF (n : ℕ) (hn : n ∈ Ico (10^(k-1)) P) :
      F n = (keithWindowStep^[j] (Nat.digits 10 n).reverse).sum ∧ F n < P := by
    obtain ⟨l,u⟩ := mem_Ico.mp hn
    have len : (Nat.digits 10 n).reverse.length = k := by
      rw [List.length_reverse]
      have upper := (Nat.digits_length_le_iff (k:=k) (by decide : 1 < 10) n).mpr u
      have lower := (Nat.digits_length_le_iff (k:=k-1) (by decide : 1 < 10) n).not.mpr
        (not_lt.mpr l)
      omega
    have eq : F n = _ := (forward _ k j len (by omega)).2
    refine ⟨eq,?_⟩
    rw [eq]
    have bd : (Nat.digits 10 n).reverse.sum ≤ 9*k := by
      have hh := (Nat.digits 10 n).reverse.sum_le_card_nsmul 9 (fun x hx =>
        Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hx)))
      simpa [len, Nat.mul_comm] using hh
    exact (growth _ _).trans_lt
      ((Nat.mul_le_mul_left _ bd).trans_lt (stop_bound k hk))
  have he := orthogonal (by unfold P; positivity : 0 < P) F (Ico (10^(k-1)) P)
    (fun n hn => ⟨(evalF n hn).2,(mem_Ico.mp hn).2⟩)
  change 0 < ∑ r ∈ range P, ∑ n ∈ Ico (10^(k-1)) P, (((z ^ F n)/(z ^ n))^r).re at h
  rw [he] at h
  have ne : 0 < ((Ico (10^(k-1)) P).filter fun n => F n = n).card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at h
    simp at h
  obtain ⟨n,hn⟩ := card_pos.mp ne
  obtain ⟨mem,eq⟩ := mem_filter.mp hn
  obtain ⟨l,u⟩ := mem_Ico.mp mem
  refine ⟨n,l,u,by decide,lo.trans l,j+1,by omega,?_⟩
  rw [Function.iterate_succ_apply']
  simp [keithWindowStep,← (evalF n mem).1,eq]

lemma count_from_large (h : ∀ K : ℕ, ∃ n, K ≤ n ∧ IsKeithNumber n) :
    ∀ m : ℕ, ∃ N : ℕ, m ≤ (({n : ℕ | IsKeithNumber n}) ∩ Set.Iio N).ncard := by
  intro m
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨n,l,g⟩ := h N
    let S := {n : ℕ | IsKeithNumber n}
    have out : n ∉ S ∩ Set.Iio N := fun h => (not_lt.mpr l) h.2
    have sub : insert n (S ∩ Set.Iio N) ⊆ S ∩ Set.Iio (n+1) := by
      rintro x (rfl | ⟨hx,hx'⟩)
      · exact ⟨g,Nat.lt_succ_self x⟩
      exact ⟨hx,lt_of_lt_of_le hx' (l.trans (Nat.le_succ _))⟩
    have inc := Set.ncard_le_ncard sub ((Set.finite_Iio _).inter_of_right _)
    rw [Set.ncard_insert_of_notMem out ((Set.finite_Iio _).inter_of_right _)] at inc
    exact ⟨n+1,(Nat.succ_le_succ hN).trans inc⟩

/-- The low frequencies, including the constant term. -/
def H1 : Prop := ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
    let P := 10^k
    let j := Nat.log 2 ((P-1)/(9*k))
    let T := fun w : List ℕ =>
      let c := w.getLast?.getD 0
      c :: w.dropLast.map (· + c)
    let w := T^[j] (List.replicate k 1)
    let F := fun n => (List.zipWith (· * ·) w (Nat.digits 10 n).reverse).sum
    let z := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
    let A := fun r : ℕ => ∑ n ∈ Ico (10^(k-1)) P, (((z ^ F n)/(z ^ n))^r).re
    3/4 ≤ (∑ r ∈ range P with r ≤ Nat.log 2 k, A r) / (P : ℝ)

/-- Only a one-sided signed estimate on arbitrarily late blocks.
An absolute bound or an estimate for every length is not required. -/
def H2 : Prop := ∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧
    -(K : ℝ)/2 < ∑ k ∈ Ico K (2*K), (
    let P := 10^k
    let j := Nat.log 2 ((P-1)/(9*k))
    let T := fun w : List ℕ =>
      let c := w.getLast?.getD 0
      c :: w.dropLast.map (· + c)
    let w := T^[j] (List.replicate k 1)
    let F := fun n => (List.zipWith (· * ·) w (Nat.digits 10 n).reverse).sum
    let z := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
    let A := fun r : ℕ => ∑ n ∈ Ico (10^(k-1)) P, (((z ^ F n)/(z ^ n))^r).re
    (∑ r ∈ range P with ¬ r ≤ Nat.log 2 k, A r) / (P : ℝ))

theorem main : H1 → H2 → OMA.R_KeithNumber_keith_numbers_infinite_R1.H2 := by
  rintro ⟨L,low⟩ high
  apply count_from_large
  intro M
  obtain ⟨K,hK,big⟩ := high (M+L+2)
  by_contra bad
  apply not_le.mpr big
  trans ∑ _k ∈ Ico K (2*K), (-(3:ℝ)/4)
  · apply sum_le_sum
    intro k hk
    have l := (mem_Ico.mp hk).1
    have h : 2 ≤ k := by omega
    let P := 10^k
    let j := Nat.log 2 ((P-1)/(9*k))
    let T := fun w : List ℕ =>
      let c := w.getLast?.getD 0
      c :: w.dropLast.map (· + c)
    let w := T^[j] (List.replicate k 1)
    let F := fun n => (List.zipWith (· * ·) w (Nat.digits 10 n).reverse).sum
    let z := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
    let A := fun r : ℕ => ∑ n ∈ Ico (10^(k-1)) P, (((z ^ F n)/(z ^ n))^r).re
    have neg : (∑ r ∈ range P, A r) ≤ 0 := by
      by_contra! pos
      obtain ⟨n,hn,_,g⟩ := hit k h pos
      have mh : M ≤ 10^(k-1) :=
        (show M ≤ k-1 by omega).trans
          (Nat.lt_pow_self (by decide : 1 < 10)).le
      exact bad ⟨n,mh.trans hn,g⟩
    have lo : 3/4 ≤ (∑ r ∈ range P with r ≤ Nat.log 2 k, A r) / (P : ℝ) :=
      low k (by omega)
    change (∑ r ∈ range P with ¬ r ≤ Nat.log 2 k, A r) / (P : ℝ) ≤ _
    have tot := div_nonpos_of_nonpos_of_nonneg neg (Nat.cast_nonneg (α:=ℝ) P)
    rw [← sum_filter_add_sum_filter_not (range P) (fun r => r ≤ Nat.log 2 k) A,
      add_div] at tot
    linarith
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*K-K=K by omega]
  linarith [Nat.cast_nonneg (α:=ℝ) K]

end OMA.R_KeithNumber_keith_numbers_infinite_R1_H2_R1
