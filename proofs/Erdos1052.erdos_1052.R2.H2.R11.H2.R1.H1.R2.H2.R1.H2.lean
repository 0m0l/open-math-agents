import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R11.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R11.H2.R1.H1.R2.H2.R1
-- Credit: @NathanNT
-- H2 := ∀ (c a L : ℕ) (S T : Finset ℕ), 0 < c → 0 < L →     (∀ q ∈ S, q.Prime) → (∀ r ∈ T, r.Prime ∧ c < r ∧ 2 < r) →     L*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →     (S.filter (fun q => ∃ r ∈ T, r ∣ 1+q)).card ≤ T.card

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro c a L S T hc _ hS hT h
  let U := S.filter (fun q => ∃ r ∈ T, r ∣ 1 + q)
  have pick (x : ℕ) (hx : x ∈ U) : ∃ r ∈ T, r ∣ 1 + x := (Finset.mem_filter.mp hx).2
  choose! f hf hdiv using pick
  refine Finset.card_le_card_of_injOn f (fun x hx => hf x hx) ?_
  intro x hx y hy he
  by_contra hne
  let r := f x
  obtain ⟨hr, hrc, hr2⟩ := hT r (hf x hx)
  have hxS := (Finset.mem_filter.mp hx).1
  have hyS := (Finset.mem_filter.mp hy).1
  have hdx : r ∣ 1 + x := hdiv x hx
  have hdy : r ∣ 1 + y := by
    change f x ∣ 1 + y
    rw [he]
    exact hdiv y hy
  -- A collision would require two copies of r.
  have twice : r * r ∣ 2 * (2 ^ a * c) * ∏ q ∈ S, q := by
    rw [← h, ← Finset.mul_prod_erase S (fun q => 1 + q) hxS]
    have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hyS⟩
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul hdx (hdy.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hy'))) L
  have free : ¬ r ∣ 2 * (2 ^ a * c) := by
    have h2 : ¬ r ∣ 2 := fun d => hr2.not_ge (Nat.le_of_dvd (by decide) d)
    intro d
    rcases hr.dvd_mul.mp d with ht | hpc
    · exact h2 ht
    rcases hr.dvd_mul.mp hpc with hpow | hcc
    · exact h2 (hr.dvd_of_dvd_pow hpow)
    · exact hrc.not_ge (Nat.le_of_dvd hc hcc)
  have locate (A : Finset ℕ) (ha : A ⊆ S) (d : r ∣ ∏ q ∈ A, q) : r ∈ A := by
    obtain ⟨q, hq, hd⟩ := hr.prime.exists_mem_finset_dvd d
    have eq := (Nat.prime_dvd_prime_iff_eq hr (hS q (ha hq))).mp hd
    exact eq.symm ▸ hq
  have mem := locate S (Finset.Subset.refl S)
    ((hr.dvd_mul.mp ((dvd_mul_right r r).trans twice)).resolve_left free)
  rw [← Finset.mul_prod_erase S (fun q => q) mem, mul_left_comm] at twice
  have rest := (Nat.mul_dvd_mul_iff_left hr.pos).mp twice
  exact Finset.notMem_erase r S
    (locate _ (Finset.erase_subset _ _) ((hr.dvd_mul.mp rest).resolve_left free))
