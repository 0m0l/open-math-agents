import OMAReductions.R_mo_379999_R1

-- Credit: @vavo
open ArithmeticFunction OMA.S_mo_379999
open scoped ArithmeticFunction.sigma Nat

private def evSum (k n : ℕ) := ∑ d ∈ n.divisors.filter Even, d ^ k

private lemma splitDiv (k n : ℕ) : σ k n = evSum k n + sigmaOdd k n := by
  rw [sigma_apply, evSum, sigmaOdd, ← Finset.sum_filter_add_sum_filter_not n.divisors Even]
  simp only [Nat.not_even_iff_odd]

private lemma doubled (k n : ℕ) : evSum k (2*n) = 2^k * σ k n := by
  rw [evSum, sigma_apply, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun d _ => 2*d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨h,h'⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 h,
      by omega⟩, even_two_mul d⟩
  · intros; omega
  · intro d hd
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hd
    obtain ⟨e,rfl⟩ := even_iff_two_dvd.mp he
    obtain ⟨h,h'⟩ := Nat.mem_divisors.mp h
    exact ⟨e,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h,
      by omega⟩,rfl⟩
  · intro d _
    rw [mul_pow]

theorem OMA.solution : OMA.R_mo_379999_R1.H3 := by
  intro k q hq
  have bound (f : ℕ → ℕ) (hf : ∀ n, f n ≤ σ k n) :
      Summable fun n : ℕ+ => (f n : ℂ) * q ^ (n : ℕ) := by
    suffices hs : Summable (fun n : ℕ => (f n : ℂ) * q ^ n) from hs.subtype (0 < ·)
    apply Summable.of_norm_bounded
      (summable_norm_pow_mul_geometric_of_norm_lt_one (k+1) hq)
    intro n
    simp only [norm_mul, Complex.norm_natCast, norm_pow]
    gcongr
    exact_mod_cast (hf n).trans (sigma_le_pow_succ k n)
  let F : ℕ+ → ℂ := fun n => (evSum k n : ℂ) * q ^ (n : ℕ)
  let double : ℕ+ → ℕ+ := fun n => ⟨2*n.val, by have := n.pos; omega⟩
  have inj : Function.Injective double := by
    intro x y h
    have e : 2*x.val = 2*y.val := congrArg Subtype.val h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
  have supp : Function.support F ⊆ Set.range double := by
    intro n hn
    by_cases h : 2 ∣ n.val
    · obtain ⟨m,hm⟩ := h
      have := n.pos
      exact ⟨⟨m,by omega⟩, Subtype.ext hm.symm⟩
    · have he : n.val.divisors.filter Even = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro d hd
        obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
        exact h (dvd_trans (even_iff_two_dvd.mp hd') (Nat.dvd_of_mem_divisors hd))
      exact False.elim (hn (by simp [F, evSum, he]))
  have corr : (∑' n, F n) = (2 : ℂ)^k * ∑' n : ℕ+, (σ k n : ℂ) * (q^2)^n.val := by
    rw [← inj.tsum_eq supp, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    change (evSum k (2*n.val) : ℂ) * q^(2*n.val) = _
    rw [doubled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, mul_assoc]
  have hs := bound (sigmaOdd k) (fun n => by rw [splitDiv]; omega)
  have ht := bound (evSum k) (fun n => by rw [splitDiv]; omega)
  rw [eq_sub_iff_add_eq, ← corr, ← hs.tsum_add ht]
  refine tsum_congr fun n => ?_
  simp only [splitDiv, Nat.cast_add, add_mul, add_comm]
