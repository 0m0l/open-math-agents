import OMAReductions.R_Erdos396_erdos_396_R44
open Finset

private theorem val_carries {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (2*n) < b) :
    n.centralBinom.factorization p = ∑ i ∈ Ico 1 b, if p^i ≤ 2*(n % p^i) then 1 else 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) hb]
  simp [two_mul, Finset.sum_boole]

private theorem split_carries (p r q t : ℕ) (hp : p.Prime) (ht : 2*t < p^r) :
    ((p^r*q+t).centralBinom).factorization p = q.centralBinom.factorization p +
      t.centralBinom.factorization p := by
  let n := p^r*q+t
  let b := max (Nat.log p (2*n)) (Nat.log p (2*q)) + 1
  have hn : Nat.log p (2*n) < r+b := by
    have := le_max_left (Nat.log p (2*n)) (Nat.log p (2*q))
    omega
  have hq : Nat.log p (2*q) < b := Nat.lt_succ_of_le (le_max_right ..)
  have hb : 1 ≤ b := by omega
  have htl : Nat.log p (2*t) < r+1 := by
    by_cases hz : t = 0
    · simp [hz]
    · exact (Nat.log_lt_of_lt_pow (by omega) ht).trans (Nat.lt_succ_self _)
  have lo (i : ℕ) (hi : i ∈ Ico 1 (r+1)) : n % p^i = t % p^i := by
    have hir : i ≤ r := by have := (mem_Ico.mp hi).2; omega
    obtain ⟨s, hs⟩ := pow_dvd_pow p hir
    simp [n, hs, Nat.mul_assoc]
  have hi (j : ℕ) : p^(r+j) ≤ 2*(n % p^(r+j)) ↔ p^j ≤ 2*(q % p^j) := by
    let m := p^r
    let d := p^j
    have hm : 0 < m := pow_pos hp.pos _
    have hd : 0 < d := pow_pos hp.pos _
    have ha := Nat.mod_lt q hd
    have hlt : m*(q % d)+t < m*d := by
      have h := Nat.mul_le_mul_left m (show q % d + 1 ≤ d by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      change 2*t < m at ht
      omega
    have hmod : n % (m*d) = m*(q % d)+t := by
      conv_lhs => rw [show n=m*q+t from rfl, ← Nat.mod_add_div q d, Nat.mul_add]
      rw [show m*(q%d) + m*(d*(q/d)) + t = (m*(q%d)+t) + (m*d)*(q/d) by ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [pow_add]
    change m*d ≤ 2*(n % (m*d)) ↔ d ≤ 2*(q % d)
    rw [hmod]
    have hdis : 2*(m*(q%d)+t) = m*(2*(q%d))+2*t := by ring
    rw [hdis]
    constructor
    · intro h
      by_contra! hbad
      have h' := Nat.mul_le_mul_left m (show 2*(q%d)+1 ≤ d by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      change 2*t < m at ht
      omega
    · intro h
      have h' := Nat.mul_le_mul_left m h
      omega
  change n.centralBinom.factorization p = _
  rw [val_carries hp hn, val_carries hp hq, val_carries hp htl]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ r+1) (by omega : r+1 ≤ r+b)]
  have hlo : (∑ i ∈ Ico 1 (r+1), if p^i ≤ 2*(n % p^i) then 1 else 0) =
      ∑ i ∈ Ico 1 (r+1), if p^i ≤ 2*(t % p^i) then 1 else 0 := by
    exact Finset.sum_congr rfl fun i hi' => by rw [lo i hi']
  have hhi : (∑ i ∈ Ico (r+1) (r+b), if p^i ≤ 2*(n % p^i) then 1 else 0) =
      ∑ j ∈ Ico 1 b, if p^j ≤ 2*(q % p^j) then 1 else 0 := by
    rw [Nat.add_comm r 1, Nat.add_comm r b, ← Finset.sum_Ico_add]
    exact Finset.sum_congr rfl fun j _ => by simp only [hi j]
  rw [hlo, hhi, Nat.add_comm]


private theorem div_shift {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    n.centralBinom.factorization p = (n / p^n.factorization p).centralBinom.factorization p := by
  have hd := (hp.pow_dvd_iff_le_factorization hn).2 (le_refl (n.factorization p))
  have he := Nat.mul_div_cancel' hd
  have hs := split_carries p (n.factorization p) (n / p^n.factorization p) 0 hp
    (by simpa using pow_pos hp.pos (n.factorization p))
  simpa [he] using hs

private theorem segment_val {p k n : ℕ} (hp : p.Prime) (hk : k < n)
    (hr : k < p^n.factorization p) :
    (n.descFactorial (k+1)).factorization p =
      n.factorization p + k.factorial.factorization p := by
  have hn : n ≠ 0 := by omega
  have hd := (hp.pow_dvd_iff_le_factorization hn).2 (le_refl (n.factorization p))
  have each (i : ℕ) (hi : i ∈ range k) :
      (n-(i+1)).factorization p = (i+1).factorization p := by
    have hin : i+1 < n := by have := mem_range.mp hi; omega
    have hip : i+1 < p^n.factorization p := by have := mem_range.mp hi; omega
    have hni : n-(i+1) ≠ 0 := by omega
    have hi0 : i+1 ≠ 0 := by omega
    have hlt : (i+1).factorization p < n.factorization p := by
      by_contra! h
      exact (not_le_of_gt hip) (Nat.le_of_dvd (by omega)
        ((hp.pow_dvd_iff_le_factorization hi0).2 h))
    have he (j : ℕ) (hj : j ≤ n.factorization p) :
        p^j ∣ n-(i+1) ↔ p^j ∣ i+1 :=
      Nat.dvd_sub_iff_right (by omega) (dvd_trans (pow_dvd_pow p hj) hd)
    have hlo := (hp.pow_dvd_iff_le_factorization hni).1
      ((he _ hlt.le).2 ((hp.pow_dvd_iff_le_factorization hi0).2 le_rfl))
    have hhi : ¬ (i+1).factorization p + 1 ≤ (n-(i+1)).factorization p := by
      intro h
      have := (hp.pow_dvd_iff_le_factorization hi0).1
        ((he _ hlt).1 ((hp.pow_dvd_iff_le_factorization hni).2 h))
      omega
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one]
  rw [Nat.factorization_prod_apply (fun i hi =>
    by have := mem_range.mp hi; omega),
    Nat.factorization_prod_apply (fun i _ => by omega), Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [Nat.add_comm (n.factorization p)]
  exact congrArg (· + n.factorization p) (Finset.sum_congr rfl each)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  refine ⟨?_, ?_⟩
  · intro p k n hp hk
    exact ⟨div_shift hp (by omega), segment_val hp hk⟩
  · intro k n hk
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    intro p hp hr
    let v := n.factorization p
    let q := n / p^v
    have hn : n ≠ 0 := by omega
    have hd := (hp.pow_dvd_iff_le_factorization hn).2 (le_refl v)
    have hq : p^v*q=n := Nat.mul_div_cancel' hd
    have hq0 : 2*q ≠ 0 := by
      intro h0
      have hqz : q = 0 := by omega
      simp [hqz] at hq
      exact hn hq.symm
    have hv := Nat.factorization_le_factorization_of_dvd_right (a := p) h
      (Nat.descFactorial_pos.mpr (by omega)).ne' (Nat.centralBinom_ne_zero _)
    rw [segment_val hp hk hr, div_shift hp hn] at hv
    change v+k.factorial.factorization p ≤ q.centralBinom.factorization p at hv
    have hpow : p^(v+k.factorial.factorization p) ≤ 2*q := by
      exact (Nat.pow_le_pow_right hp.pos hv).trans
        (Nat.pow_factorization_choose_le (n := 2*q) (k := q) (Nat.pos_of_ne_zero hq0))
    calc
      p^(2*v+k.factorial.factorization p) = p^v * p^(v+k.factorial.factorization p) := by
        rw [← pow_add]; congr 1; omega
      _ ≤ p^v*(2*q) := Nat.mul_le_mul_left _ hpow
      _ = 2*n := by rw [← hq]; ring
