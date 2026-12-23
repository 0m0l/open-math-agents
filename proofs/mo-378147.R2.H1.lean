import OMAReductions.R_mo_378147_R2

open OMA.S_mo_378147 Finset

private theorem factor_unique {p q h k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hh : 0 < h) (hk : 0 < k) (lh : h < p) (lk : k < q)
    (eq : h*p = k*q) : p = q := by
  by_contra ne
  have a : p ∣ k*q := eq ▸ dvd_mul_left _ _
  have b : q ∣ h*p := eq.symm ▸ dvd_mul_left _ _
  have u := Nat.le_of_dvd hk ((hp.dvd_mul.mp a).resolve_right
    (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp ne))
  have v := Nat.le_of_dvd hh ((hq.dvd_mul.mp b).resolve_right
    (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp (Ne.symm ne)))
  omega

theorem OMA.solution : OMA.R_mo_378147_R2.H1 := by
  classical
  intro n S hs
  choose! j h hj hh lh dh dp hc using
    (show ∀ p ∈ S, ∃ j h : ℕ, j < p ∧ 0 < h ∧ h < p ∧ h ∣ n-j ∧
        p ∣ n-j ∧ 2*j+1 ∣ h*p-1 from fun p hp => (hs p hp).2.2)
  let T (i : ℕ) := (n-i).divisors.filter (fun d => 1 < d ∧ d % (2*i+1) = 1 % (2*i+1))
  have l : #S ≤ #((range n).sigma T) := by
    apply card_le_card_of_injOn (fun p => ⟨j p,h p*p⟩)
    · intro p hp
      have pr := (hs p hp).1
      have lt := (hj p hp).trans_le (hs p hp).2.1
      have co := pr.coprime_iff_not_dvd.mpr
        (fun d => (lh p hp).not_ge (Nat.le_of_dvd (hh p hp) d))
      have dv := co.symm.mul_dvd_of_dvd_of_dvd (dh p hp) (dp p hp)
      have big := Nat.one_lt_mul_iff.mpr ⟨hh p hp,pr.pos,Or.inr pr.one_lt⟩
      have eq := (Nat.modEq_iff_dvd' big.le).mpr (hc p hp)
      exact mem_sigma.mpr ⟨mem_range.mpr lt,mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dv,by dsimp;omega⟩,big,eq.symm⟩⟩
    · intro p hp q hq eq
      exact factor_unique (hs p hp).1 (hs q hq).1 (hh p hp) (hh q hq)
        (lh p hp) (lh q hq) (congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq)
  rw [card_sigma] at l
  exact Nat.add_le_add_left l 1
