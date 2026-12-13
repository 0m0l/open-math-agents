import OMAStatements.S_oeis_a348264
open Set
open scoped Pointwise
namespace D7Unitary348264

def U (n : ℕ) : Finset ℕ := n.divisors.filter fun d => Nat.Coprime d (n / d)
def phi (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)
def T (n : ℕ) : ℕ := ∑ v ∈ (U n).image phi, v

lemma phi_mul_prime (m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (hc : m.Coprime q) :
    phi (m * q) = phi m * (q - 1) := by
  classical
  have hnd : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hc.symm
  have hnot : q ∉ m.primeFactors := fun h => hnd (Nat.dvd_of_mem_primeFactors h)
  have hdis : Disjoint m.primeFactors ({q} : Finset ℕ) := by
    simpa only [hq.primeFactors] using hc.disjoint_primeFactors
  have hfac : (m * q).factorization q = 1 := by
    rw [Nat.factorization_mul hm hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, hq.factorization]
    simp
  unfold phi
  rw [Nat.primeFactors_mul hm hq.ne_zero, hq.primeFactors, Finset.prod_union hdis,
    Finset.prod_singleton, hfac, pow_one]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpq : p ≠ q := by intro h; subst p; exact hnot hp
  rw [Nat.factorization_mul hm hq.ne_zero, Finsupp.add_apply, hq.factorization]
  simp [hpq, Ne.symm hpq]

lemma U_mul_prime (m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (hc : m.Coprime q) :
    U (m * q) = U m ∪ (U m).image (fun d => d * q) := by
  classical
  have hbase (d : ℕ) (hd : d ∈ m.divisors) :
      (d ∈ U (m * q) ↔ d ∈ U m) ∧ (d * q ∈ U (m * q) ↔ d ∈ U m) := by
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hdq : d.Coprime q := hc.coprime_dvd_left hdm
    have hco : (m / d).Coprime q := hc.coprime_dvd_left (Nat.div_dvd_of_dvd hdm)
    have hlo : d ∈ (m * q).divisors := Nat.mem_divisors.mpr
      ⟨dvd_trans hdm (dvd_mul_right m q), mul_ne_zero hm hq.ne_zero⟩
    have hhi : d * q ∈ (m * q).divisors := by
      apply Nat.mem_divisors.mpr
      obtain ⟨k, hk⟩ := hdm
      refine ⟨⟨k, ?_⟩, mul_ne_zero hm hq.ne_zero⟩
      rw [hk]
      ring
    have hdivlo : m * q / d = m / d * q := by
      rw [mul_comm m q, Nat.mul_div_assoc q hdm, mul_comm q (m / d)]
    have hdivhi : m * q / (d * q) = m / d := by
      exact Nat.mul_div_mul_right m d hq.pos
    constructor
    · simp only [U, Finset.mem_filter, hlo, hd, true_and, hdivlo,
        Nat.coprime_mul_iff_right]
      exact ⟨And.left, fun h => ⟨h, hdq⟩⟩
    · simp only [U, Finset.mem_filter, hhi, hd, true_and, hdivhi,
        Nat.coprime_mul_iff_left]
      exact ⟨And.left, fun h => ⟨h, hco.symm⟩⟩
  ext x
  constructor
  · intro hx
    have hxd := (Finset.mem_filter.mp hx).1
    rw [Nat.divisors_mul m q, hq.divisors] at hxd
    obtain ⟨d, hd, b, hb, rfl⟩ := Finset.mem_mul.mp hxd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · have hu : d ∈ U (m * q) := by simpa only [mul_one] using hx
      apply Finset.mem_union.mpr
      exact Or.inl (by simpa only [mul_one] using ((hbase d hd).1.mp hu))
    · apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨d, (hbase d hd).2.mp hx, rfl⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hbase x (Finset.mem_filter.mp hx).1).1.mpr hx
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact (hbase d (Finset.mem_filter.mp hd).1).2.mpr hd


abbrev V (n : ℕ) : Finset ℕ := (U n).image phi

lemma V_mul_prime (m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (hc : m.Coprime q) :
    V (m * q) = V m ∪ (V m).image (fun v => v * (q - 1)) := by
  classical
  change (U (m * q)).image phi = _
  rw [U_mul_prime m q hm hq hc, Finset.image_union, Finset.image_image]
  congr 1
  rw [Finset.image_image]
  apply Finset.image_congr
  intro d hd
  have hdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  exact phi_mul_prime d q (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
    hq (hc.coprime_dvd_left hdiv)

lemma T_mul_prime (m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (hc : m.Coprime q)
    (hv : ∀ v ∈ V m, 0 < v ∧ v < q - 1) : T (m * q) = T m * q := by
  classical
  have hpos : 0 < q - 1 := by have := hq.two_le; omega
  have hdis : Disjoint (V m) ((V m).image fun v => v * (q - 1)) := by
    apply Finset.disjoint_left.mpr
    intro v hvm hvi
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hvi
    have hwpos := (hv w hw).1
    have hge : q - 1 ≤ v := by
      calc
        q - 1 = 1 * (q - 1) := by simp
        _ ≤ w * (q - 1) := mul_le_mul_of_nonneg_right (by omega : 1 ≤ w) (Nat.zero_le _)
        _ = v := hwv
    have := (hv v hvm).2
    omega
  have hinj : Set.InjOn (fun v : ℕ => v * (q - 1)) (V m : Set ℕ) := by
    intro a ha b hb hab
    exact (Nat.mul_left_inj hpos.ne').mp hab
  change (∑ v ∈ V (m * q), v) = _
  rw [V_mul_prime m q hm hq hc, Finset.sum_union hdis, Finset.sum_image hinj,
    ← Finset.sum_mul]
  change T m + T m * (q - 1) = T m * q
  calc
    T m + T m * (q - 1) = T m * ((q - 1) + 1) := by ring
    _ = T m * q := by rw [Nat.sub_add_cancel (by have := hq.two_le; omega)]

set_option maxRecDepth 4096 in
lemma V84 : V 84 = {1, 2, 3, 6, 12, 18, 36} := by decide +kernel
set_option maxRecDepth 4096 in
lemma V78 : V 78 = {1, 2, 12, 24} := by decide +kernel
set_option maxRecDepth 4096 in
lemma V39 : V 39 = {1, 2, 12, 24} := by decide +kernel

lemma T84 : T 84 = 78 := by change (∑ v ∈ V 84, v) = _; rw [V84]; decide
lemma T78 : T 78 = 39 := by change (∑ v ∈ V 78, v) = _; rw [V78]; decide
lemma T39 : T 39 = 39 := by change (∑ v ∈ V 39, v) = _; rw [V39]; decide

lemma coprime_base (q m : ℕ) (hq : q.Prime) (hqm : m < q) (hm : 0 < m) : m.Coprime q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd hm hd
  omega

lemma family (q : ℕ) (hq : q.Prime) (hbig : 100 < q) :
    T (84 * q) = 78 * q ∧ T (78 * q) = 39 * q ∧ T (39 * q) = 39 * q := by
  have b84 : ∀ v ∈ V 84, 0 < v ∧ v < q - 1 := by
    intro v hv
    rw [V84] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have b78 : ∀ v ∈ V 78, 0 < v ∧ v < q - 1 := by
    intro v hv
    rw [V78] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have b39 : ∀ v ∈ V 39, 0 < v ∧ v < q - 1 := by
    intro v hv
    rw [V39] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have a := T_mul_prime 84 q (by decide) hq (coprime_base q 84 hq (by omega) (by decide)) b84
  have b := T_mul_prime 78 q (by decide) hq (coprime_base q 78 hq (by omega) (by decide)) b78
  have c := T_mul_prime 39 q (by decide) hq (coprime_base q 39 hq (by omega) (by decide)) b39
  simpa only [T84, T78, T39] using And.intro a (And.intro b c)

noncomputable def C (n : ℕ) : ℕ := sInf {k | T (T^[k] n) = T^[k] n}

def D (k : ℕ) : ℤ := if k % 4 = 0 then 1 else if k % 4 = 1 then -1 else 0
def P (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), D k

lemma count_two (q : ℕ) (hq : q.Prime) (hbig : 100 < q) : C (84 * q) = 2 := by
  obtain ⟨a, b, c⟩ := family q hq hbig
  have hm : 2 ∈ {k : ℕ | T (T^[k] (84 * q)) = T^[k] (84 * q)} := by
    change T (T (T (84 * q))) = T (T (84 * q))
    rw [a, b, c]
  change sInf {k : ℕ | T (T^[k] (84 * q)) = T^[k] (84 * q)} = 2
  apply (csInf_eq_iff ⟨2, hm⟩ 2).mpr
  refine ⟨hm, ?_⟩
  intro k hk
  by_contra hlt
  have : k < 2 := by omega
  interval_cases k
  · change T (84 * q) = 84 * q at hk
    rw [a] at hk
    omega
  · change T (T (84 * q)) = T (84 * q) at hk
    rw [a, b] at hk
    omega

lemma P_formula (m : ℕ) : P m = if m % 4 = 0 then 1 else 0 := by
  induction m with
  | zero => norm_num [P, D]
  | succ m ih =>
    unfold P
    rw [Finset.sum_range_succ]
    change P m + D (m + 1) = _
    rw [ih]
    simp only [D]
    split_ifs <;> omega

lemma P_le_one (m : ℕ) : P m ≤ 1 := by rw [P_formula]; split_ifs <;> norm_num

theorem fails : ¬ (∃ c d : ℕ, ∀ n : ℕ, (C (n + c) : ℤ) = P (n + d)) := by
  rintro ⟨c, d, h⟩
  obtain ⟨q, hqbound, hq⟩ := Nat.exists_infinite_primes (max (c + 1) 102)
  have hbig : 100 < q := by omega
  have hN : c ≤ 84 * q := by omega
  have he := h (84 * q - c)
  rw [Nat.sub_add_cancel hN, count_two q hq hbig] at he
  have hb := P_le_one (84 * q - c + d)
  norm_num at he
  omega

end D7Unitary348264

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348264.main) := D7Unitary348264.fails
