import OMAReductions.R_oeis_a214583_R1

open Finset

private theorem count (b n d : ℕ) :
    (∑ i ∈ range n, if d ∣ b+i+1 then (1:ℚ) else 0) + (↑(b/d) : ℚ) = ↑((b+n)/d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_right_comm,ih,← Nat.add_assoc,Nat.succ_div]
    split <;> simp

private theorem floorError (b n d : ℕ) (hd : 0 < d) :
    |(∑ i ∈ range n, if d ∣ b+i+1 then (1:ℚ) else 0) - (n:ℚ)/d| ≤ 1 := by
  have hc := count b n d
  have upper (k : ℕ) : (d:ℚ) * ↑(k/d) ≤ k := by exact_mod_cast Nat.mul_div_le k d
  have lower (k : ℕ) : (k:ℚ) < (d:ℚ) * ↑(k/d) + d := by
    exact_mod_cast (show k < d * (k/d) + d by
      have := Nat.div_add_mod k d
      have := Nat.mod_lt k hd
      omega)
  rw [eq_sub_iff_add_eq.mpr hc]
  have pos : 0 < (d:ℚ) := by exact_mod_cast hd
  have lo := lower (b+n)
  have hi := upper (b+n)
  push_cast at lo hi
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ pos]
    nlinarith [upper b, lo]
  · rw [sub_le_iff_le_add,add_comm (1:ℚ),← sub_le_iff_le_add,le_div_iff₀ pos]
    nlinarith [lower b, hi]

private theorem divs (s : Finset ℕ) (x : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∀ p ∈ s, p ∣ x) ↔ (∏ p ∈ s, p) ∣ x := by
  constructor
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [prod_insert hp]
      have co : Nat.Coprime p (∏ q ∈ s,q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes (hs p (mem_insert_self _ _))
          (hs q (mem_insert_of_mem hq))).mpr (by rintro rfl; contradiction)
      exact co.mul_dvd_of_dvd_of_dvd (h _ (mem_insert_self _ _))
        (ih (fun _ hx => hs _ (mem_insert_of_mem hx)) (fun _ hx => h _ (mem_insert_of_mem hx)))
  · intro h p hp
    exact (dvd_prod_of_mem (fun j => j) hp).trans h

private theorem single (b n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    |(∑ i ∈ range n, ∏ p ∈ s, if p ∣ b+i+1 then (-1:ℚ) else 0) -
      (n:ℚ) * (∏ p ∈ s, (-1:ℚ)/p)| ≤ 1 := by
  let d := ∏ p ∈ s,p
  have hd : 0 < d := prod_pos fun p hp => (hs p hp).pos
  have h (i : ℕ) : (∏ p ∈ s, if p ∣ b+i+1 then (-1:ℚ) else 0) =
      (-1:ℚ)^s.card * (if d ∣ b+i+1 then 1 else 0) := by
    simp [prod_ite_zero,divs _ _ hs,d]
  simp_rw [h]
  rw [← mul_sum,prod_div_distrib,prod_const,← Nat.cast_prod,
    show (n:ℚ) * ((-1:ℚ)^s.card / d) = (-1:ℚ)^s.card * ((n:ℚ)/d) by ring,
    ← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact floorError b n d hd

theorem OMA.solution : OMA.R_oeis_a214583_R1.H1 := by
  intro m b hm
  let S := m.primeFactors
  let n := 2 * 4 ^ S.card
  let w (i p : ℕ) := if p ∣ b+i+1 then (-1:ℚ) else 0
  let v (p : ℕ) := (-1:ℚ)/p
  by_contra! miss
  have zero (i : ℕ) (hi : i ∈ range n) : (∏ p ∈ S, (1 + w i p)) = 0 := by
    have bad : ¬ Nat.Coprime (b+i+1) m := by
      rw [add_assoc]
      exact miss (i+1) (mem_range.mp hi)
    obtain ⟨p,hp,dv,dm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact prod_eq_zero (show p ∈ S from Nat.mem_primeFactors.mpr ⟨hp,dm,hm.ne'⟩)
      (by simp [w,dv])
  have err : |(∑ i ∈ range n, ∏ p ∈ S, (1 + w i p)) - (n:ℚ) * ∏ p ∈ S, (1 + v p)| ≤
      (2:ℚ)^S.card := by
    simp_rw [prod_one_add]
    rw [sum_comm,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _s ∈ S.powerset, (1:ℚ) := by
        apply sum_le_sum
        intro s hs
        exact single b n s fun p hp =>
          Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) hp)
      _ = _ := by simp
  rw [sum_eq_zero zero,zero_sub,abs_neg] at err
  have lower : (1/2:ℚ)^S.card ≤ ∏ p ∈ S, (1 + v p) := by
    rw [← prod_const]
    apply prod_le_prod (by intros; norm_num)
    intro p hp
    have hp2 : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold v
    rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < (p:ℚ))]
    linarith
  have strict : (2:ℚ)^S.card < (n:ℚ) * (1/2:ℚ)^S.card := by
    unfold n
    push_cast
    rw [mul_assoc,← mul_pow]
    norm_num
  exact (strict.trans_le (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n))).not_ge
    ((le_abs_self _).trans err)
