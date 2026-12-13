import OMAReductions.R_Erdos203_erdos_203_R2

-- Step Erdos203.erdos_203.R2.H2: hypothesis H2 of reduction Erdos203.erdos_203.R2
-- Credit: @58trgrgy2s-oss
-- CRT: pick x = k + 6*(prod p)*(sum p + 1) with k = 1 mod 6 and k = r i mod p i; then x^D = r i^D mod p i preserves divisibility, x is coprime to 6 and large.

namespace OMA.P_Erdos203_erdos_203_R2_H2

theorem crt_lift (D n : ℕ) (p alpha beta r : Fin n → ℕ) (hD : 1 ≤ D)
    (hp : ∀ i, (p i).Prime) (h6 : ∀ i, ¬ p i ∣ 6) (hinj : Function.Injective p)
    (hdiv : ∀ i, p i ∣ 2 ^ alpha i * 3 ^ beta i * r i ^ D + 1) :
    ∃ x : ℕ, 5 ≤ x ∧ x.Coprime 6 ∧
      (∀ i, p i < x ^ D) ∧
      (∀ i, p i ∣ 2 ^ alpha i * 3 ^ beta i * x ^ D + 1) := by
  classical
  let s : Option (Fin n) → ℕ := fun o => match o with
    | none => 6
    | some i => p i
  let a : Option (Fin n) → ℕ := fun o => match o with
    | none => 1
    | some i => r i
  have hs : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), s o ≠ 0 := by
    intro o _
    cases o with
    | none => simp [s]
    | some i => exact (hp i).ne_zero
  have pp : Set.Pairwise ((Finset.univ : Finset (Option (Fin n))) : Set (Option (Fin n)))
      (Function.onFun Nat.Coprime s) := by
    intro o _ o' _ hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some j => exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hp j)).2 (h6 j)))
    | some i =>
      cases o' with
      | none => exact (Nat.Prime.coprime_iff_not_dvd (hp i)).2 (h6 i)
      | some j =>
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact (Nat.coprime_primes (hp i) (hp j)).2 (fun h => hij (hinj h))
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s Finset.univ hs pp
  set P : ℕ := ∏ i, p i with hP
  set S : ℕ := ∑ i, p i with hS
  have hPpos : 0 < P := Finset.prod_pos (fun i _ => (hp i).pos)
  let x := k + 6 * P * (S + 1)
  have hx6 : x ≡ 1 [MOD 6] := by
    have h := hk none (Finset.mem_univ _)
    simp only [s, a] at h
    have : x ≡ k [MOD 6] := by
      apply Nat.ModEq.symm
      apply Nat.modEq_iff_dvd' (by omega) |>.2
      simp only [x, Nat.add_sub_cancel_left]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl 6) _) _
    exact this.trans h
  have hxr : ∀ i, x ≡ r i [MOD p i] := by
    intro i
    have h := hk (some i) (Finset.mem_univ _)
    simp only [s, a] at h
    have : x ≡ k [MOD p i] := by
      apply Nat.ModEq.symm
      apply Nat.modEq_iff_dvd' (by omega) |>.2
      simp only [x, Nat.add_sub_cancel_left]
      apply Dvd.dvd.mul_right
      apply Dvd.dvd.mul_left
      exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    exact this.trans h
  have hxS : S + 1 ≤ x := by
    have : S + 1 ≤ 6 * P * (S + 1) := by
      apply Nat.le_mul_of_pos_left; positivity
    omega
  have hx5 : 5 ≤ x := by
    have : 6 * 1 * (S + 1) ≤ 6 * P * (S + 1) := by gcongr; omega
    omega
  refine ⟨x, hx5, ?_, ?_, ?_⟩
  · have := hx6.gcd_eq
    simpa [Nat.Coprime] using this
  · intro i
    have hpi : p i ≤ S := Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
    calc p i < x := by omega
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ D := Nat.pow_le_pow_right (by omega) hD
  · intro i
    have h1 : 2 ^ alpha i * 3 ^ beta i * x ^ D + 1 ≡ 2 ^ alpha i * 3 ^ beta i * r i ^ D + 1
        [MOD p i] := (((hxr i).pow D).mul_left _).add_right _
    exact (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (hdiv i))))

end OMA.P_Erdos203_erdos_203_R2_H2

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R2.H2 := by
  intro D n p alpha beta r hD hp h6 hinj hdiv
  exact OMA.P_Erdos203_erdos_203_R2_H2.crt_lift D n p alpha beta r hD hp h6 hinj hdiv

