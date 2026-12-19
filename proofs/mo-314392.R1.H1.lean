import OMAReductions.R_mo_314392_R1

open Nat

-- Prescribe one exact prime-power factor at each of the k+1 consecutive
-- integers. All the primes exceed the largest possible index difference.
theorem OMA.solution : OMA.R_mo_314392_R1.H1 := by
  classical
  intro k a ha
  let p (j : Fin (k+1)) := Nat.nth Nat.Prime (k+2+j.val)
  have hp (j) : (p j).Prime := Nat.prime_nth_prime _
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have large (j) : k+1 < p j := by
    have h := hmono.le_apply (x := k+2+j.val)
    exact lt_of_lt_of_le (by omega : k+1 < k+2+j.val) h
  have distinct : Function.Injective p := by
    intro i j h
    have h' := hmono.injective h
    exact Fin.ext (by omega)
  let w (j : Fin (k+1)) := (p j)^(a j - 1)
  let modl (j : Fin (k+1)) := w j * p j
  have hw (j) : 0 < w j := pow_pos (hp j).pos _
  have hm (j) : modl j = (p j)^(a j) := by
    change (p j)^(a j-1) * p j = (p j)^(a j)
    rw [← pow_succ, Nat.sub_add_cancel (ha j)]
  let residue (j : Fin (k+1)) := w j * (k+1) - j.val
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset residue modl Finset.univ
    (fun j _ => (Nat.mul_pos (hw j) (hp j).pos).ne') (by
      intro i _ j _ hij
      change (modl i).Coprime (modl j)
      rw [hm, hm]
      exact (((Nat.coprime_primes (hp i) (hp j)).mpr (fun e => hij (distinct e))).pow_left _).pow_right _)
  have eqm (j : Fin (k+1)) : s+j.val ≡ w j * (k+1) [MOD modl j] := by
    have h := (hs j (Finset.mem_univ _)).add_right j.val
    have big : j.val ≤ w j * (k+1) := by
      have h' := Nat.mul_le_mul_right (k+1) (show 1 ≤ w j from hw j)
      simp only [one_mul] at h'
      exact j.isLt.le.trans h'
    simpa [residue,Nat.sub_add_cancel big] using h
  have divides (j : Fin (k+1)) : w j ∣ s+j.val :=
    ((eqm j).dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  let c (j : Fin (k+1)) := (s+j.val) / w j
  have hprod (j) : w j * c j = s+j.val := Nat.mul_div_cancel' (divides j)
  let M := ∏ i, w i
  have dw (j : Fin (k+1)) : w j ∣ M := Finset.dvd_prod_of_mem w (Finset.mem_univ j)
  have Mpos : 0 < M := Finset.prod_pos (fun j _ => hw j)
  refine ⟨s,M,p,c,(fun j => M / w j),fun j => ⟨hp j,
    Nat.div_pos (Nat.le_of_dvd Mpos (dw j)) (hw j),hprod j,Nat.mul_div_cancel' (dw j)⟩,?_⟩
  intro j
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  by_cases hz : a i - 1 = 0
  · simp [w,hz]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (hp i).coprime_iff_not_dvd.mpr
  intro hbad
  by_cases he : j = i
  · subst j
    have bad : modl i ∣ s+i.val := hprod i ▸ (Nat.mul_dvd_mul_left (w i) hbad)
    have wrong := ((eqm i).dvd_iff (dvd_refl (modl i))).mp bad
    have hpk : p i ∣ k+1 := (Nat.mul_dvd_mul_iff_left (hw i)).mp wrong
    exact (not_le_of_gt (large i)) (Nat.le_of_dvd (by omega) hpk)
  · have hwi : p i ∣ w i := dvd_pow_self _ hz
    have hi : p i ∣ s+i.val := hwi.trans (divides i)
    have hj : p i ∣ s+j.val := hprod j ▸ (hbad.trans (dvd_mul_left _ _))
    have same : j.val ≡ i.val [MOD p i] := Nat.ModEq.add_left_cancel' s
      (hj.modEq_zero_nat.trans hi.modEq_zero_nat.symm)
    apply he
    exact Fin.ext (same.eq_of_lt_of_lt (j.isLt.trans (large i)) (i.isLt.trans (large i)))
