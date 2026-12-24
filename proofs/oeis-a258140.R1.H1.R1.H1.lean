import OMAReductions.R_oeis_a258140_R1_H1_R1

/-! For the finite step of OEIS A258140, the byte at index n-41
encodes p. The check verifies primality and the target equation. -/
private def entry (i : ℕ) : ℕ :=
  (0x0305031d1105030313030305070b030503070507030307050b0303110b05030307050d0705070b05030503130307170305030703031303030707050305030d05050303070b0303050d1d030b0d031d0703030305030503030b0b0b03070b07030503050505030705050505112905030d03050307030b05050503070b0705030d05030303030507031103050303050b0b0703110305030303030505050d03050303030705030b050b13170303031d0b0505070b03050303050303030705030505070b030303070b0b0303030b05030703050505070b1d03030303050507050305030d050305030305000b0b0303030b0703030305030507031d05050303050503030705030d0303130305030705070305030505030d07050307050300050303071303030303050505030700030303070b0303030b0b050b070305030307030b03050303050303050305030507030503030707050303030b0b050503030b050305030b030303030503 >>> (8*i)) % 256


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
  let p := entry i
  let q := 6*n+2-p^2
  n == 102 || n == 117 || n == 168 || (primeCheck p && primeCheck q && 6*n+2 == p^2+q)

set_option maxRecDepth 5000 in
private theorem valid : (List.range 360).all check = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a258140_R1_H1_R1.H1 := by
  intro n hn lo hi
  have h := List.all_eq_true.mp valid (n-41) (List.mem_range.mpr (by omega))
  unfold check at h
  rw [show 41+(n-41)=n by omega] at h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,show n≠102 by omega,
    show n≠117 by omega,show n≠168 by omega,false_or] at h
  exact ⟨_,_,primeOk _ h.1.1,primeOk _ h.1.2,h.2⟩

