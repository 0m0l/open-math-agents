import OMAReductions.R_oeis_a247190_R1_H2_R2

theorem OMA_a247190_fact_refl {p : ℕ} [Fact p.Prime] :
    ∀ k, k < p → ((k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p)) = (-1) ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [ZMod.wilsons_lemma]
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have e : p - 1 - k = p - 1 - (k + 1) + 1 := by omega
    rw [e, Nat.factorial_succ (p - 1 - (k + 1)), Nat.cast_mul] at h
    have c : ((p - 1 - (k + 1) + 1 : ℕ) : ZMod p) = -((k : ZMod p) + 1) := by
      have this : p - 1 - (k + 1) + 1 + (k + 1) = p := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod p) this
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h2
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination h2
    rw [c] at h
    rw [Nat.factorial_succ k, Nat.cast_mul]
    push_cast
    linear_combination (-1 : ZMod p) * h

theorem OMA_a247190_sum_succ (n : ℕ) : (∑ k ∈ Finset.range n, (k + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem OMA_a247190_odd (n p : ℕ) (hs : n * 2 = p * (p + 1)) (h4 : p % 4 = 1) : Odd n := by
  obtain ⟨q, hq⟩ : ∃ q, p = 4 * q + 1 := ⟨p / 4, by omega⟩
  subst hq
  exact ⟨q * (4 * q + 3), by nlinarith⟩

theorem OMA_a247190_P {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) :
    (∏ k ∈ Finset.range p, (k.factorial : ZMod p)) ^ 2 = -1 := by
  have r := Finset.prod_range_reflect (fun k => (k.factorial : ZMod p)) p
  beta_reduce at r
  calc (∏ k ∈ Finset.range p, (k.factorial : ZMod p)) ^ 2
      = (∏ k ∈ Finset.range p, (k.factorial : ZMod p)) *
          ∏ j ∈ Finset.range p, ((p - 1 - j).factorial : ZMod p) := by rw [r, sq]
    _ = ∏ k ∈ Finset.range p, (-1 : ZMod p) ^ (k + 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro k hk
        exact OMA_a247190_fact_refl k (Finset.mem_range.mp hk)
    _ = -1 := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact Odd.neg_one_pow (OMA_a247190_odd _ p (OMA_a247190_sum_succ p) h4)

theorem OMA.solution : OMA.R_oeis_a247190_R1_H2_R2.H1 := by
  intro p hp h5 h4 inj m hm miss
  haveI : Fact p.Prime := ⟨hp⟩
  set A := (Finset.Icc 2 (p-1)).image (fun i : ℕ => (i.factorial : ZMod p)) with hA
  have nz : (0 : ZMod p) ∉ A := by
    intro h
    rw [hA] at h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hi' := Finset.mem_Icc.mp hi
    have hle := (Fact.out : p.Prime).dvd_factorial.mp
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  have mA : m ∉ A := by
    intro h
    rw [hA] at h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact miss i hi he
  have ca : A.card = p - 2 := by
    rw [hA, Finset.card_image_of_injOn inj, Nat.card_Icc]
    omega
  have ginj : Set.InjOn (fun i : ℕ => (i : ZMod p) + 1) ↑(Finset.range (p-1)) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have he' : (i : ZMod p) = j := add_right_cancel he
    have := (ZMod.natCast_eq_natCast_iff' i j p).mp he'
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  set E := (Finset.range (p-1)).image (fun i : ℕ => (i : ZMod p) + 1) with hE
  have nzE : (0 : ZMod p) ∉ E := by
    intro h
    rw [hE] at h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hi' := Finset.mem_range.mp hi
    have h0 : ((i + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact he
    have hd := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega
  have cE : E.card = p - 1 := by
    rw [hE, Finset.card_image_of_injOn ginj, Finset.card_range]
  have huE : insert 0 E = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem nzE, cE, Finset.card_univ, ZMod.card]
    omega
  have nzB : (0 : ZMod p) ∉ insert m A := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hm.symm, nz⟩
  have huB : insert 0 (insert m A) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem nzB, Finset.card_insert_of_notMem mA, ca,
      Finset.card_univ, ZMod.card]
    omega
  have hBE : insert m A = E := by
    rw [← Finset.erase_insert nzB, huB, ← huE, Finset.erase_insert nzE]
  have hprodE : ∏ x ∈ E, x = -1 := by
    rw [hE, Finset.prod_image ginj]
    have w := ZMod.wilsons_lemma (p := p)
    rw [← Finset.prod_range_add_one_eq_factorial] at w
    push_cast at w
    exact w
  set P := ∏ i ∈ Finset.Icc 2 (p-1), (i.factorial : ZMod p) with hPdef
  have hprodB : ∏ x ∈ insert m A, x = m * P := by
    rw [Finset.prod_insert mA, hA, Finset.prod_image inj]
  have hP : P ^ 2 = -1 := by
    have h := OMA_a247190_P (p := p) h4
    have e : Finset.Icc 2 (p-1) = Finset.Ico 2 p := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hPdef, e]
    rw [← Finset.prod_range_mul_prod_Ico _ (show 2 ≤ p by omega)] at h
    simpa [Finset.prod_range_succ] using h
  have hm1 : m * P = -1 := by rw [← hprodB, hBE, hprodE]
  linear_combination m ^ 2 * hP - (m * P - 1) * hm1
