import OMAStatements.S_oeis_a329343

/-!
# Why the primorial digit spread sets its records one at a time

In ordinary decimal notation the place values are 1, 10, 100, and so on.
Here the places are 1, 2, 6, 30, 210, and so on. Each new place multiplies
the previous one by the next prime. First replace every prime factor of n by
the product of all primes up to it. The sequence measures how far apart
the first and last occupied places in the resulting number are.

Replace one prime factor of n by the preceding prime, or remove it if it is 2.
This gives a smaller input. Its inflated value divides the old one, so its
lowest occupied place cannot move up. Dividing by that one prime can cost
at most one place at the top when the old spread exceeds one. Consequently
the first input to reach a new height cannot have skipped any smaller height.
Powers of two have unbounded spread, so every height is reached.
-/

open OMA.S_oeis_a329343
noncomputable section
namespace PrimorialRecords

/-! ## The largest and smallest occupied places -/

abbrev primeAt := Nat.nth Nat.Prime

theorem pr (i : ℕ) : (primeAt i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
theorem pm : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem place_succ (i : ℕ) : placeValue (i+1) = placeValue i * primeAt i := Finset.prod_range_succ _ _
theorem place_zero : placeValue 0 = 1 := by simp [placeValue]

theorem place_growth (i : ℕ) : 2^i ≤ placeValue i := by
  induction i with
  | zero => simp [place_zero]
  | succ i h => rw [pow_succ, place_succ]; exact Nat.mul_le_mul h (pr i).two_le

theorem place_pos (i : ℕ) : 0 < placeValue i := (Nat.pow_pos (by decide : 0<2)).trans_le (place_growth i)
theorem place_strict : StrictMono placeValue := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [place_succ]
  simpa using (Nat.mul_lt_mul_of_pos_left (pr i).one_lt (place_pos i))

theorem place_dvd {i j : ℕ} (h : i ≤ j) : placeValue i ∣ placeValue j := by
  exact Finset.prod_dvd_prod_of_subset _ _ primeAt (Finset.range_mono h)

theorem range_digit {i m : ℕ} (h : placeValue i ≤ m) : i ∈ Finset.range (Nat.log 2 m+1) :=
  Finset.mem_range.mpr (by have := Nat.le_log_of_pow_le (by decide : 1 < 2) ((place_growth i).trans h); omega)

theorem high_digit {t m : ℕ} (h : placeValue t ≤ m) : ∃ i ∈ support m, t ≤ i := by
  classical
  let A := (Finset.range (Nat.log 2 m+1)).filter (fun i => placeValue i ≤ m)
  have mem {i : ℕ} (hi : placeValue i ≤ m) : i ∈ A := Finset.mem_filter.mpr ⟨range_digit hi,hi⟩
  obtain ⟨i,hi,hm⟩ := A.exists_max_image id ⟨t,mem h⟩
  have hp := (Finset.mem_filter.mp hi).2
  have hu : m < placeValue (i+1) := by
    by_contra! hc
    have ha : i+1 ≤ i := hm (i+1) (mem hc)
    omega
  rw [place_succ] at hu
  have hd : m / placeValue i < primeAt i := (Nat.div_lt_iff_lt_mul (place_pos i)).mpr (by simpa [mul_comm] using hu)
  have he : 0 < m / placeValue i := Nat.div_pos hp (place_pos i)
  refine ⟨i,Finset.mem_filter.mpr ⟨range_digit hp,?_⟩,hm t (mem h)⟩
  simpa [Nat.mod_eq_of_lt hd] using he.ne'

theorem low_digit {m : ℕ} (hm : 0 < m) (j : ℕ) (hn : ¬ placeValue (j+1) ∣ m) :
    ∃ i ∈ support m, i ≤ j := by
  induction j with
  | zero =>
    have hp := range_digit (i:=0) (m:=m) (by rw [place_zero]; omega)
    refine ⟨0, Finset.mem_filter.mpr ⟨hp,?_⟩,le_rfl⟩
    simpa [place_succ,place_zero,Nat.dvd_iff_mod_eq_zero] using hn
  | succ j ih =>
    by_cases h : placeValue (j+1) ∣ m
    · obtain ⟨a, ha⟩ := h
      have hp : placeValue (j+1) ≤ m := Nat.le_of_dvd hm ⟨a,ha⟩
      refine ⟨j+1, Finset.mem_filter.mpr ⟨range_digit hp,?_⟩,le_rfl⟩
      intro hz
      rw [place_succ (j+1),ha] at hn
      rw [ha,Nat.mul_div_cancel_left _ (place_pos _)] at hz
      exact hn (Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hz))
    · obtain ⟨i,hi,hij⟩ := ih h
      exact ⟨i,hi,by omega⟩

theorem mem_high {m i : ℕ} (h : i ∈ support m) : placeValue i ≤ m := by
  have hh := (Finset.mem_filter.mp h).2
  by_contra! hn
  simp [Nat.div_eq_of_lt hn] at hh

theorem mem_low {m i : ℕ} (h : i ∈ support m) : ¬ placeValue (i+1) ∣ m := by
  intro hd
  obtain ⟨a,ha⟩ := hd
  have h' := (Finset.mem_filter.mp h).2
  rw [ha, place_succ, mul_assoc, Nat.mul_div_cancel_left _ (place_pos _)] at h'
  exact h' (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _))

/-! ## Replacing one prime factor by its predecessor -/

theorem place_prime (i : ℕ) : placeValue (i+1) = primorial (primeAt i) := by
  have parts : (Finset.range (i+1)).image primeAt = Nat.primesLE (primeAt i) := by
    ext p
    simp only [Finset.mem_image,Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨pm.monotone (by omega), pr j⟩
    · rintro ⟨hp,hp'⟩
      obtain ⟨j,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hp'
      exact ⟨j,by have := pm.le_iff_le.mp hp; omega,rfl⟩
  rw [primorial_eq_prod_primesLE, ← parts, Finset.prod_image (by intro x _ y _ h; exact pm.injective h)]
  rfl

theorem inflate_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    inflate (a*b) = inflate a*inflate b := by
  unfold inflate
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index (by simp) (by intros; apply pow_add)

theorem inflate_prime {p : ℕ} (hp : p.Prime) : inflate p = primorial p := by
  simp [inflate, hp.factorization]

theorem inflate_one : inflate 1 = 1 := by simp [inflate]
theorem inflate_pos (n : ℕ) : 0 < inflate n := by
  unfold inflate Finsupp.prod
  apply Finset.prod_pos
  intro i _
  exact pow_pos (primorial_pos _) _

theorem inflate_two_pow (k : ℕ) : inflate (2^k) = 2^k := by
  induction k with
  | zero => simpa using inflate_one
  | succ k ih => rw [pow_succ,inflate_mul (by positivity) (by decide), ih, inflate_prime Nat.prime_two, primorial_two]

theorem smaller {n : ℕ} (hn : 1 < n) :
    ∃ n' : ℕ, 0 < n' ∧ n' < n ∧ ∃ r : ℕ, inflate n = inflate n' * primeAt r ∧
        placeValue (r+1) ∣ inflate n := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  obtain ⟨r,hr⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  change primeAt r = p at hr
  obtain ⟨c,rfl⟩ := hpn
  have hc : 0 < c := by by_contra! hz; simp [show c=0 by omega] at hn
  have he := inflate_mul hp.ne_zero hc.ne'
  have hpv : inflate p = placeValue (r+1) := by rw [inflate_prime hp,place_prime,hr]
  have hd : placeValue (r+1) ∣ inflate (p*c) := by rw [he,hpv]; exact dvd_mul_right _ _
  cases r with
  | zero =>
    have hp2 : p = 2 := hr.symm.trans Nat.nth_prime_zero_eq_two
    refine ⟨c,hc,?_,0,?_,hd⟩
    · rw [hp2]; omega
    · rw [he,inflate_prime hp,hp2,primorial_two]; simp [primeAt,Nat.nth_prime_zero_eq_two,mul_comm]
  | succ i =>
    refine ⟨primeAt i*c,Nat.mul_pos (pr i).pos hc,?_,i+1,?_,hd⟩
    · exact Nat.mul_lt_mul_of_pos_right (by rw [← hr]; exact pm (Nat.lt_succ_self i)) hc
    · rw [he,hpv,place_succ (i+1),inflate_mul (pr i).ne_zero hc.ne',inflate_prime (pr i),←place_prime]
      ring

/-! ## The spread can drop by at most one, and is unbounded -/

theorem span_le (n : ℕ) {i j : ℕ} (hi : i ∈ support (inflate n)) (hj : j ∈ support (inflate n)) :
    i-j ≤ spread n := by
  unfold spread
  exact Finset.le_sup (b := (i,j)) (f:=fun p : ℕ × ℕ => p.1-p.2) (Finset.mem_product.mpr ⟨hi,hj⟩)

theorem decrease (n : ℕ) (hn : 1 < n) :
    ∃ k, 0 < k ∧ k < n ∧ spread n ≤ spread k + 1 := by
  obtain ⟨k,hk,hkn,r,hv,hdiv⟩ := smaller hn
  refine ⟨k,hk,hkn,?_⟩
  apply Finset.sup_le
  rintro ⟨i,j⟩ hmem
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hmem
  change i-j ≤ spread k + 1
  by_cases hij : i ≤ j+1
  · omega
  · have hrj : r < j := by
      by_contra! h
      exact mem_low hj ((place_dvd (Nat.succ_le_succ h)).trans hdiv)
    have hp : placeValue (i-1) ≤ inflate k := by
      have htop := mem_high hi
      have hi' : i-1+1=i := by omega
      have heq : placeValue i = placeValue (i-1)*primeAt (i-1) := by
        nth_rw 1 [← hi']; exact place_succ _
      rw [heq,hv] at htop
      have hx : inflate k*primeAt r ≤ inflate k*primeAt (i-1) :=
        Nat.mul_le_mul_left _ (pm.monotone (by omega))
      exact Nat.le_of_mul_le_mul_right (htop.trans hx) (pr _).pos
    obtain ⟨u,hu,hui⟩ := high_digit hp
    have hlow : ¬ placeValue (j+1) ∣ inflate k := by
      intro hh
      apply mem_low hj
      rw [hv]
      exact hh.trans (dvd_mul_right _ _)
    obtain ⟨v,hhv,hvj⟩ := low_digit (inflate_pos k) j hlow
    have hs := span_le k hu hhv
    omega

theorem large (m : ℕ) : ∃ n, 0 < n ∧ m ≤ spread n := by
  let a := placeValue (m+1)
  let n := 2^a
  have he : inflate n = 2^a := inflate_two_pow a
  have hp : placeValue (m+1) ≤ inflate n := by
    rw [he]
    exact le_of_lt (Nat.lt_two_pow_self)
  obtain ⟨i,hi,hmi⟩ := high_digit hp
  have hl : ¬ placeValue (1+1) ∣ inflate n := by
    rw [he]
    intro hc
    have h3 : 3 ∣ placeValue (1+1) := by rw [place_succ 1]; simp [primeAt,Nat.nth_prime_one_eq_three]
    have := Nat.prime_three.dvd_of_dvd_pow (h3.trans hc)
    norm_num at this
  obtain ⟨j,hj,hj1⟩ := low_digit (inflate_pos n) 1 hl
  have hs := span_le n hi hj
  exact ⟨n,by dsimp [n]; positivity,by omega⟩

theorem spread_one : spread 1 = 0 := by
  have hh : support 1 = {0} := by
    ext i
    simp [support]
    rintro rfl
    simp [place_zero,primeAt,Nat.nth_prime_zero_eq_two]
  simp [spread,inflate_one,hh]

end PrimorialRecords

open PrimorialRecords

theorem OMA.solution : type_of% @OMA.S_oeis_a329343.main := by
  classical
  intro m
  let h := large m
  let n := Nat.find h
  obtain ⟨hn,hbound⟩ : 0 < n ∧ m ≤ spread n := Nat.find_spec h
  have earlier (k : ℕ) (hk : 0 < k) (hkn : k < n) : spread k < m := by
    by_contra! hc
    exact (Nat.find_min h hkn) ⟨hk,hc⟩
  refine ⟨n,hn,?_,earlier⟩
  apply le_antisymm _ hbound
  by_cases he : n=1
  · simp [he,spread_one]
  · obtain ⟨k,hk,hkn,hsmall⟩ := decrease n (by omega)
    have := earlier k hk hkn
    omega
