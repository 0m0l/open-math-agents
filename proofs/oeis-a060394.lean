import OMAStatements.S_oeis_a060394

open OMA.S_oeis_a060394
open scoped Function

namespace OMA.P_oeis_a060394

lemma avoid (q : ℕ) (hq : Nat.Prime q) :
    ∃ a : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + a := by
  classical
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : Fact (1 < q) := ⟨hq.one_lt⟩
  let f : ZMod q → ZMod q := fun x => -(x ^ 2 + x)
  have hn : ¬ Function.Injective f := by
    intro hi
    have he : f 0 = f (-1) := by
      dsimp [f]
      ring
    have hh := hi he
    have hh' : (0 : ZMod q) = -1 := hh
    exact one_ne_zero (by linear_combination hh')
  have hs : ¬ Function.Surjective f :=
    fun h => hn (Finite.injective_iff_surjective.mpr h)
  simp only [Function.Surjective, not_forall, not_exists] at hs
  obtain ⟨z, hz⟩ := hs
  refine ⟨z.val, fun k hk => ?_⟩
  apply hz (k : ZMod q)
  have hc := (ZMod.natCast_eq_zero_iff _ q).2 hk
  push_cast at hc
  rw [ZMod.natCast_zmod_val] at hc
  dsimp [f]
  linear_combination -hc

lemma exists_parameter (p : ℕ) (hp : Nat.Prime p) :
    ∃ m, hasLeastPrimeDivisor m p := by
  classical
  let t := (Finset.range (p + 1)).filter Nat.Prime
  have ht : ∀ q ∈ t, Nat.Prime q := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  have ht0 : ∀ q ∈ t, id q ≠ 0 := fun q hq => (ht q hq).ne_zero
  have hpair : Set.Pairwise (↑t : Set ℕ) (Nat.Coprime on id) := by
    intro q hq r hr hne
    exact (Nat.coprime_primes (ht q hq) (ht r hr)).2 hne
  let a : ℕ → ℕ := fun q =>
    if h : Nat.Prime q ∧ q < p then Classical.choose (avoid q h.1) else 0
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset a id t ht0 hpair
  have hpm : p ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hdiv : p ∣ m := by
    have hh := hm p hpm
    change m ≡ a p [MOD p] at hh
    simp [a] at hh
    exact Nat.modEq_zero_iff_dvd.mp hh
  refine ⟨m, ⟨⟨hp, ⟨p, ?_, ?_⟩⟩, ?_⟩⟩
  · change 0 < p ^ 2 + p + m
    have := hp.pos
    omega
  · change p ∣ p ^ 2 + p + m
    rw [pow_two]
    exact dvd_add (dvd_add (dvd_mul_right p p) (dvd_refl p)) hdiv
  · intro q hq
    change Nat.Prime q ∧ ∃ k, realizesDivisor m q k at hq
    obtain ⟨hq, k, _, hk⟩ := hq
    by_contra! hlt
    have hqt : q ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hres := hm q hqt
    change m ≡ a q [MOD q] at hres
    have hd : Nat.Prime q ∧ q < p := ⟨hq, hlt⟩
    have ha : ∀ j : ℕ, ¬ q ∣ j ^ 2 + j + a q := by
      simpa only [a, dif_pos hd] using Classical.choose_spec (avoid q hq)
    apply ha k
    have he := (Nat.ModEq.refl (k ^ 2 + k)).add hres
    exact Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hk))

end OMA.P_oeis_a060394

open OMA.P_oeis_a060394

theorem OMA.solution : type_of% @OMA.S_oeis_a060394.main := by
  classical
  intro n _
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hm := Nat.isLeast_find (exists_parameter p hp)
  let m := Nat.find (exists_parameter p hp)
  have hm' : IsLeast {a : ℕ | hasLeastPrimeDivisor a p} m := hm
  have hmp : hasLeastPrimeDivisor m p := hm'.1
  obtain ⟨_, hex⟩ := hmp.1
  have hk := Nat.isLeast_find hex
  refine ⟨Nat.find hex, ⟨m, hm', hk⟩, ?_⟩
  intro j hj
  obtain ⟨m', hm'', hj⟩ := hj
  have he : m' = m := hm''.unique hm'
  subst m'
  exact hj.unique hk
