import OMAStatements.S_mo_299073
import Mathlib

theorem Ycop (m y : ℕ) (hm : 1 < m) : Nat.Coprime m (primorial y) ↔ y < m.minFac := by
  constructor
  · intro hc
    by_contra hle
    push Not at hle
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have h1 := (Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd m) hc).eq_one_of_dvd
      ((hp.dvd_primorial_iff).2 hle)
    exact hp.one_lt.ne' h1
  · intro hlt
    apply Nat.coprime_of_dvd
    intro k hk hkm hky
    have h1 := Nat.minFac_le_of_dvd hk.two_le hkm
    have h2 := (hk.dvd_primorial_iff).1 hky
    omega

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  constructor
  · intro a x y
    set M := (Finset.Icc 1 x).sup a
    have hset : OMA.S_mo_299073.surviving a x y = (Finset.Ioc y M).biUnion
        (fun p => (Finset.Icc 1 x).filter (fun n => 1 < a n ∧ (a n).minFac = p)) := by
      ext n
      simp only [OMA.S_mo_299073.surviving, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨hn, h1, hc⟩
        refine ⟨(a n).minFac, ⟨(Ycop _ _ h1).1 hc, ?_⟩, hn, h1, rfl⟩
        exact (Nat.minFac_le (by omega)).trans (Finset.le_sup hn)
      · rintro ⟨p, ⟨hp1, -⟩, hn, h1, rfl⟩
        exact ⟨hn, h1, (Ycop _ _ h1).2 hp1⟩
    rw [hset, Finset.card_biUnion]
    intro p _ q _ hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_filter] at hn hn'
    exact hpq (hn.2.2.symm.trans hn'.2.2)
  · intro x y S hS
    obtain ⟨q, hqy, hq⟩ := Nat.exists_infinite_primes (y + 1)
    classical
    refine ⟨fun n => if n ∈ S then q else 1, fun n => by dsimp only; split_ifs <;> [exact hq.pos; exact one_pos],
      fun N => ⟨N + x + 1, by omega, ?_⟩, ?_⟩
    · have : N + x + 1 ∉ S := fun h => by
        have := Finset.mem_Icc.1 (hS h); omega
      simp [this]
    · ext n
      simp only [OMA.S_mo_299073.surviving, Finset.mem_filter]
      constructor
      · rintro ⟨-, h1, -⟩
        by_contra hn
        simp [hn] at h1
      · intro hn
        simp only [hn, if_true]
        refine ⟨hS hn, hq.one_lt, (Ycop _ _ hq.one_lt).2 ?_⟩
        rw [hq.minFac_eq]; omega
