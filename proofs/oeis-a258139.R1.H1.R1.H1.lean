import OMAReductions.R_oeis_a258139_R1_H1_R1

/-! For the finite step of OEIS A258139, the byte at index n-41
encodes 8*p+r. The check verifies primality and the target equation. -/
private def entry (i : ℕ) : ℕ :=
  (0x11121314151b1c101112131415101112131011121314151011121314151011121314151b1c101112131415101112131011101112131415191a1b1c1011121314151011121314152b2c2d18191a1b1810111213101110111213101112131415292a2b18191a1b1c1011121314151918191a10111011121310111213141510111011121314151011121314151011121314151011121314151918191a1011101112131415101112131011101112131011121314152918191a1b1c1011121314153b181918191a10111011121310111011121314151918191a10111011121314151011121314151011121310111213141510111213141510111011121314151918191a101110111213141510111213101112131415292a2b18191a1b18101112131011101112131011101112131011121314151b1c1011121314151011121310111213141510111011121310111213141510111011121314151011121314151011121310111011121310 >>> (8*i)) % 256


private def primeCheck (p : ℕ) : Bool :=
  2 ≤ p && p < 2500 && (List.range 50).all fun k => k < 2 || k ≥ p || p%k != 0

private theorem primeOk (p : ℕ) (h : primeCheck p = true) : p.Prime := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  by_contra hn
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have lo := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hi : p.minFac < 50 := by nlinarith [h.1.2]
  have lt : p.minFac < p := by nlinarith
  have e := h.2 p.minFac (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at e
  have d := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  omega

private def check (i : ℕ) : Bool :=
  let n := 41+i
  let r := entry i % 8
  let p := entry i / 8
  let q := n+r-p^2
  r ≤ 5 && primeCheck p && primeCheck q && p^2+q == n+r

set_option maxRecDepth 5000 in
private theorem valid : (List.range 360).all check = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a258139_R1_H1_R1.H1 := by
  intro n _ lo hi
  have h := List.all_eq_true.mp valid (n-41) (List.mem_range.mpr (by omega))
  unfold check at h
  rw [show 41+(n-41)=n by omega] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨_,_,_,h.1.1.1,primeOk _ h.1.1.2,primeOk _ h.1.2,h.2⟩

