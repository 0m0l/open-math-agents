import OMAReductions.R_oeis_a230811_R1_H2_R1

/- A product of primes congruent to ±1 modulo 12 is itself ±1.
Use the supplementary law for -2 to lift a prime outside this
subgroup to a specified residue modulo 24. -/

private theorem closed : ∀ u : ℕ, 0 < u →
    (∀ p : ℕ, p.Prime → p ∣ u → p%12 = 1 ∨ p%12 = 11) →
    u%12 = 1 ∨ u%12 = 11 := by
  apply induction_on_primes
  · intro h
    omega
  · intros
    decide
  intro p v pr ih pos all
  have hp := all p pr (dvd_mul_right _ _)
  have hv := ih (Nat.pos_of_mul_pos_left pos)
    (fun q hq h => all q hq (dvd_mul_of_dvd_right h p))
  rw [Nat.mul_mod]
  rcases hp with hp|hp <;> rcases hv with hv|hv <;> rw [hp,hv] <;> decide

private theorem cofactor {u q e : ℕ} (dv : q ∣ u) (one : e ∣ q-1) (two : e ∣ 3*u-1) :
    e ∣ 3*(u/q)-1 := by
  have diff := Nat.dvd_sub two (dvd_mul_of_dvd_left one (3*(u/q)))
  rw [Nat.sub_mul, one_mul, show q*(3*(u/q)) = 3*u by
    rw [mul_left_comm, Nat.mul_div_cancel' dv]] at diff
  have le : u/q ≤ u := Nat.div_le_self _ _
  rwa [show 3*u-1-(3*u-3*(u/q)) = 3*(u/q)-1 by omega] at diff

theorem OMA.solution : OMA.R_oeis_a230811_R1_H2_R1.H2 := by
  rintro u cls ⟨d,dvd,odd,pow⟩
  have up : 0 < u := by omega
  have outside : ¬ ∀ p : ℕ, p.Prime → p ∣ u → p%12 = 1 ∨ p%12 = 11 := by
    intro h
    have := closed u up h
    omega
  push Not at outside
  obtain ⟨q,pr,dv,a,b⟩ := outside
  have : Fact q.Prime := ⟨pr⟩
  have q2 : q ≠ 2 := by rintro rfl; omega
  have q3 : q ≠ 3 := by rintro rfl; omega
  have powq : (-2 : ZMod q)^d = 1 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using
      congrArg (ZMod.castHom (dvd_mul_of_dvd_right dv 3) (ZMod q)) pow
  have sq : IsSquare (-2 : ZMod q) := by
    obtain ⟨k,hk⟩ := odd
    refine ⟨(-2 : ZMod q)^(k+1),?_⟩
    rw [← pow_add, show k+1+(k+1) = d+1 by omega, pow_succ, powq, one_mul]
  have qr := (ZMod.exists_sq_eq_neg_two_iff q2).mp sq
  have qc : q % 24 = 17 ∨ q % 24 = 19 := by
    have nd : ¬ 3 ∣ q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq
      (by decide : Nat.Prime 3) pr).mp h).symm
    have check : ∀ i : Fin 24, ¬ 3 ∣ i.val → i.val%12 ≠ 1 → i.val%12 ≠ 11 →
        (i.val%8 = 1 ∨ i.val%8 = 3) → i.val = 17 ∨ i.val = 19 := by decide
    apply check ⟨q%24,Nat.mod_lt _ (by decide)⟩
    all_goals dsimp <;> omega
  let e := orderOf (-2 : ZMod q)
  have ed : e ∣ d := orderOf_dvd_of_pow_eq_one powq
  have eu := ed.trans dvd
  have pos := Nat.pos_of_dvd_of_pos eu (by omega)
  have gt : 1 < e := by
    by_contra! h
    have eq : (-2 : ZMod q) = 1 := by
      have hh := pow_orderOf_eq_one (-2 : ZMod q)
      rw [show orderOf (-2 : ZMod q) = 1 from (show e = 1 by omega), pow_one] at hh
      exact hh
    have three : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -eq
    have := (ZMod.natCast_eq_zero_iff 3 q).mp three
    exact (q3 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp this)).elim
  have nz : (-2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (show d ≠ 0 by have := Nat.odd_iff.mp odd; omega)] at powq
    exact zero_ne_one powq
  have eq : e ∣ q-1 := ZMod.orderOf_dvd_card_sub_one nz
  have ec := cofactor dv eq eu
  have cp : Nat.Coprime 2 e := Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (by
      have nd : ¬ 2 ∣ e := fun h => (by have := Nat.odd_iff.mp odd; have := h.trans ed; omega)
      omega))
  have small : q < u := by
    have le := Nat.le_of_dvd up dv
    by_contra! h
    rw [show u = q by omega, Nat.div_self pr.pos] at ec
    have h2 : e ∣ 2 := ec
    have := (Nat.dvd_prime Nat.prime_two).mp h2
    have ne := Nat.odd_iff.mp (Nat.coprime_two_left.mp cp)
    omega
  refine ⟨q,Nat.mem_primeFactors.mpr ⟨pr,dv,up.ne'⟩,small,gt,ec,?_⟩
  rcases qc with h|h
  · exact Or.inl ⟨h,(show Nat.Coprime 8 e from cp.pow_left 3).mul_dvd_of_dvd_of_dvd
      (by omega) eq⟩
  · have c3 : Nat.Coprime 3 e := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
      (fun h => by have := h.trans eu; omega)
    exact Or.inr ⟨h,(show Nat.Coprime 6 e from cp.mul_left c3).mul_dvd_of_dvd_of_dvd
      (by omega) eq⟩
