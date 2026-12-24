import OMAStatements.S_mo_13805

-- Problem: mo-13805
-- Statement: statements/mo-13805.lean (declaration OMA.S_mo_13805.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)


theorem OMA.mo13805_summu (R : Type) [CommRing R] (k : ℕ) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k)
    (ArithmeticFunction.moebius_mul_coe_zeta)
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 := congrArg (Int.cast : ℤ → R) h
  push_cast at h2
  rw [h2]

theorem OMA.mo13805_lemA (R : Type) [CommRing R] (f : ℕ → R) (g : ℕ) (hg : 0 < g) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : R) *
      ∑ e ∈ (g / d).divisors, f (d * e) = f 1 := by
  have step1 : ∀ d ∈ g.divisors, ∑ e ∈ (g / d).divisors, f (d * e) =
      ∑ k ∈ g.divisors.filter (fun k => d ∣ k), f k := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hgd : g / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hg hdg) hd0).ne'
    apply Finset.sum_nbij' (fun e => d * e) (fun k => k / d)
    · intro e he
      simp only [Nat.mem_divisors, Finset.mem_filter] at he ⊢
      refine ⟨⟨?_, hg.ne'⟩, Dvd.intro _ rfl⟩
      have := Nat.mul_dvd_mul_left d he.1
      rwa [Nat.mul_div_cancel' hdg] at this
    · intro k hk
      simp only [Nat.mem_divisors, Finset.mem_filter] at hk ⊢
      exact ⟨Nat.div_dvd_div hk.2 hk.1.1, hgd⟩
    · intro e he; exact Nat.mul_div_cancel_left e hd0
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro e he; rfl
  rw [Finset.sum_congr rfl (fun d hd => by rw [step1 d hd])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := g.divisors) (s' := fun k => k.divisors)]
  · simp_rw [← Finset.sum_mul, OMA.mo13805_summu]
    simp [Finset.sum_ite_eq', hg.ne']
  · intro d k
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, ⟨hkg, hg0⟩, hdk⟩
      exact ⟨⟨hdk, (Nat.pos_of_dvd_of_pos hkg hg).ne'⟩, hkg, hg0⟩
    · rintro ⟨⟨hdk, hk0⟩, hkg, hg0⟩
      exact ⟨⟨hdk.trans hkg, hg0⟩, ⟨hkg, hg0⟩, hdk⟩

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T H m n hm hn
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
  have key : ∀ d ∈ (Nat.gcd m n).divisors, T (m / d) * T (n / d) =
      ∑ e ∈ (Nat.gcd m n / d).divisors, T (m * n / (d * e) ^ 2) := by
    intro d hd
    have hdm : d ∣ m := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m n)
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [H (m / d) (n / d) (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0)
      (Nat.div_pos (Nat.le_of_dvd hn hdn) hd0), Nat.gcd_div hdm hdn]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    rw [Nat.div_mul_div_comm hdm hdn, Nat.div_div_eq_div_mul, mul_pow, sq d]
  rw [Finset.sum_congr rfl (fun d hd => by rw [key d hd])]
  have := OMA.mo13805_lemA R (fun k => T (m * n / k ^ 2)) (Nat.gcd m n) hg
  simpa using this.symm
