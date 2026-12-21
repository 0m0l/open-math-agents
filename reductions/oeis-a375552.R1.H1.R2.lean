import OMAReductions.R_oeis_a375552_R1

-- Reduction oeis-a375552.R1.H1.R2 of step oeis-a375552.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a375552_R1_H1_R2

open OMA.S_oeis_a375552

/-- The failed prime-input searches can be infinite, provided their logarithmic
prime weights form a convergent series. -/
def H1 : Prop := Summable
  ({p : ℕ | p.Prime ∧ ¬ ∃ q : ℕ, q.Prime ∧ (cat (p+q) q).Prime}.indicator
    (fun p : ℕ => Real.log (p : ℝ) / p))

/-- For every finite search limit, the prime inputs that defeat every candidate
through that limit carry a divergent logarithmically weighted series. -/
def H2 : Prop := ∀ B : ℕ, ¬ Summable
  ({p : ℕ | p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ (cat (p+q) q).Prime}.indicator
    (fun p : ℕ => Real.log (p : ℝ) / p))

private theorem no_initial_values (n : ℕ) : b n ≠ 2 ∧ b n ≠ 5 := by
  let S := {q : ℕ | q.Prime ∧ (cat (Nat.nth Nat.Prime n+q) q).Prime}
  by_cases h : S.Nonempty
  · have hs : b n ∈ S := Nat.sInf_mem h
    obtain ⟨_,hp⟩ := hs
    constructor
    · intro he
      rw [he] at hp
      change ((_ + 2) * 10 + 2).Prime at hp
      exact Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega) hp
    · intro he
      rw [he] at hp
      change ((_ + 5) * 10 + 5).Prime at hp
      exact Nat.not_prime_of_dvd_of_lt (m := 5) (by omega) (by decide) (by omega) hp
  · have hz : b n = 0 := by change sInf S = 0; rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty]
    simp [hz]

theorem main : H1 → H2 → OMA.R_oeis_a375552_R1.H1 := by
  classical
  intro sparse sieve
  have unbounded (B : ℕ) : ∃ n : ℕ, B < b n := by
    by_contra! bounded
    apply sieve B
    apply Summable.of_nonneg_of_le _ _ sparse
    · intro p
      apply Set.indicator_apply_nonneg
      intro hp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_le)) (Nat.cast_nonneg _)
    · intro p
      by_cases hp : p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ (cat (p+q) q).Prime
      · have fail : ¬ ∃ q : ℕ, q.Prime ∧ (cat (p+q) q).Prime := by
          rintro ⟨q,hq,hc⟩
          let n := Nat.count Nat.Prime p
          have he : Nat.nth Nat.Prime n = p := Nat.nth_count hp.1
          have hw : (b n).Prime ∧ (cat (p+b n) (b n)).Prime := by
            rw [← he]
            apply Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ (cat (Nat.nth Nat.Prime n+q) q).Prime})
            exact ⟨q,hq,by rwa [he]⟩
          exact hp.2 _ hw.1 (bounded n) hw.2
        simp only [Set.indicator,Set.mem_setOf_eq,if_pos hp,if_pos (And.intro hp.1 fail),le_refl]
      · conv_lhs => simp only [Set.indicator,Set.mem_setOf_eq,if_neg hp]
        apply Set.indicator_apply_nonneg
        intro h
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (Nat.cast_nonneg _)
  have hinf : firstIdx.Infinite := by
    intro hf
    obtain ⟨B,hB⟩ := (hf.image b).bddAbove
    obtain ⟨n,hn⟩ := unbounded B
    have ex : ∃ j : ℕ, b j = b n := ⟨n,rfl⟩
    have first : Nat.find ex ∈ firstIdx := fun j hj he => Nat.find_min ex hj (he.trans (Nat.find_spec ex))
    exact (hB ⟨Nat.find ex,first,Nat.find_spec ex⟩).not_gt hn
  have inf : (Set.ofPred (fun i => i ∈ firstIdx)).Infinite := hinf
  have inj : Function.Injective (fun i => b (Nat.nth (fun j => j ∈ firstIdx) i)) := by
    intro i j h
    apply Nat.nth_injective inf
    rcases lt_trichotomy (Nat.nth (fun j => j ∈ firstIdx) i) (Nat.nth (fun j => j ∈ firstIdx) j) with hlt|he|hgt
    · exact False.elim ((Nat.nth_mem_of_infinite inf j) _ hlt h)
    · exact he
    · exact False.elim ((Nat.nth_mem_of_infinite inf i) _ hgt h.symm)
  intro i j h
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j)
  · rfl
  · norm_num [c] at h
  · exact ((no_initial_values _).1 h.symm).elim
  · norm_num [c] at h
  · rfl
  · exact ((no_initial_values _).2 h.symm).elim
  · exact ((no_initial_values _).1 h).elim
  · exact ((no_initial_values _).2 h).elim
  · exact congrArg (fun i : ℕ => i+2) (inj h)

end OMA.R_oeis_a375552_R1_H1_R2
