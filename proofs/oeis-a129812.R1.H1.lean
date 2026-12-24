import OMAReductions.R_oeis_a129812_R1
import Mathlib

-- Step oeis-a129812.R1.H1: hypothesis H1 of reduction oeis-a129812.R1
-- Credit: @zepedroc

namespace A129812H1

/-- Pigeonhole: a prime `p` not dividing `M` and larger than `H.card` leaves some `x`
with `p` dividing none of the `M * x + b + h`. -/
theorem exists_good_x (p M b : ℕ) (H : Finset ℕ) (hp : p.Prime) (hM : ¬ p ∣ M)
    (hH : H.card < p) : ∃ x : ℕ, ∀ h ∈ H, ¬ p ∣ M * x + b + h := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  have hM' : (M : ZMod p) ≠ 0 := by
    intro h0
    exact hM ((ZMod.natCast_eq_zero_iff M p).1 h0)
  let f : ℕ → ZMod p := fun h => -((b : ZMod p) + h) * (M : ZMod p)⁻¹
  have hcard : (H.image f).card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le hH
  obtain ⟨y, hy⟩ : ∃ y, y ∉ H.image f := by
    by_contra hcon
    have hu : H.image f = Finset.univ :=
      Finset.eq_univ_iff_forall.2 (fun y => by
        by_contra hy
        exact hcon ⟨y, hy⟩)
    rw [hu, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  refine ⟨y.val, fun h hh hdvd => hy (Finset.mem_image.2 ⟨h, hh, ?_⟩)⟩
  have h0 : ((M * y.val + b + h : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at h0
  rw [ZMod.natCast_zmod_val] at h0
  show -((b : ZMod p) + h) * (M : ZMod p)⁻¹ = y
  rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hM']
  linear_combination h0

/-- Chinese remainder theorem over a finite set of primes. -/
theorem crt (P : Finset ℕ) (a : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ b : ℕ, ∀ p ∈ P, b ≡ a p [MOD p] := by
  have hs : ∀ i ∈ P, (id i : ℕ) ≠ 0 := fun i hi => (hP i hi).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hP i hi) (hP j hj)).2 hij
  exact ⟨(Nat.chineseRemainderOfFinset a id P hs pp).1,
    (Nat.chineseRemainderOfFinset a id P hs pp).2⟩

/-- An injective supply of large primes, with the index recoverable from the prime. -/
theorem exists_q (c : ℕ) : ∃ q : ℕ → ℕ, (∀ t, (q t).Prime) ∧ (∀ t, c + t + 2 ≤ q t) ∧
    (∀ t, Nat.count Nat.Prime (q t) = c + t) :=
  ⟨fun t => Nat.nth Nat.Prime (c + t), fun _ => Nat.prime_nth_prime _,
    fun _ => Nat.add_two_le_nth_prime _,
    fun _ => Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _⟩

/-- The residues prescribed to the shift `b`. -/
theorem exists_residues (N c : ℕ) : ∃ a : ℕ → ℕ, (∀ p, p ≤ N → p ≠ 7 → a p = 1) ∧
    (7 ≤ N → a 7 = 2) ∧ (∀ p, N < p → a p = p - (Nat.count Nat.Prime p - c)) := by
  refine ⟨fun p => if p ≤ N then (if p = 7 then 2 else 1)
    else p - (Nat.count Nat.Prime p - c), ?_, ?_, ?_⟩
  · intro p hpN h7
    dsimp only
    rw [if_pos hpN, if_neg h7]
  · intro h7
    dsimp only
    rw [if_pos h7, if_pos rfl]
  · intro p hp
    dsimp only
    rw [if_neg (Nat.not_le.2 hp)]

theorem main_H1 : ∀ k : ℕ, ∃ M b L : ℕ, ∃ H₁ H₇ : Finset ℕ,
    0 < M ∧ 10 ∣ M ∧ b % 10 = 1 ∧
    k ≤ H₁.card ∧ k ≤ H₇.card ∧
    (∀ h ∈ H₁, h ≤ L ∧ h % 10 = 0) ∧
    (∀ h ∈ H₇, h ≤ L ∧ h % 10 = 6) ∧
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ h ∈ H₁ ∪ H₇, ¬ p ∣ M * x + b + h) ∧
    (∀ t ≤ L, t ∉ H₁ ∪ H₇ → ∀ x : ℕ, 1 ≤ x → ¬ (M * x + b + t).Prime) := by
  intro k
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * k + 10 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = N.factorial := ⟨_, rfl⟩
  have hFpos : 0 < F := by
    rw [hF]
    exact Nat.factorial_pos N
  have hF10 : 10 ∣ F := by
    rw [hF]
    exact Nat.dvd_factorial (by norm_num) (by omega)
  have hFp : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ F := by
    intro p hp hpN
    rw [hF]
    exact (Nat.Prime.dvd_factorial hp).2 hpN
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = F * k + 6 := ⟨_, rfl⟩
  -- the two bins
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : Finset ℕ, H₁ = (Finset.range k).image (fun i => F * i) := ⟨_, rfl⟩
  obtain ⟨H₇, hH₇⟩ : ∃ H₇ : Finset ℕ, H₇ = (Finset.range k).image (fun i => F * i + 6) :=
    ⟨_, rfl⟩
  have hinj1 : Function.Injective (fun i : ℕ => F * i) := by
    intro i j hij
    have hij' : F * i = F * j := hij
    exact Nat.eq_of_mul_eq_mul_left hFpos hij'
  have hinj7 : Function.Injective (fun i : ℕ => F * i + 6) := by
    intro i j hij
    have hij' : F * i + 6 = F * j + 6 := hij
    exact Nat.eq_of_mul_eq_mul_left hFpos (Nat.add_right_cancel hij')
  have hc1 : H₁.card = k := by
    rw [hH₁, Finset.card_image_of_injective _ hinj1, Finset.card_range]
  have hc7 : H₇.card = k := by
    rw [hH₇, Finset.card_image_of_injective _ hinj7, Finset.card_range]
  have hm1 : ∀ h ∈ H₁, h ≤ L ∧ h % 10 = 0 ∧ F ∣ h := by
    intro h hh
    rw [hH₁, Finset.mem_image] at hh
    obtain ⟨i, hi, rfl⟩ := hh
    have hik : i < k := Finset.mem_range.1 hi
    have hle : F * i ≤ F * k := Nat.mul_le_mul_left F hik.le
    have h10 : 10 ∣ F * i := hF10.mul_right i
    refine ⟨?_, ?_, Dvd.intro _ rfl⟩
    · omega
    · omega
  have hm7 : ∀ h ∈ H₇, h ≤ L ∧ h % 10 = 6 ∧ ∃ i, h = F * i + 6 := by
    intro h hh
    rw [hH₇, Finset.mem_image] at hh
    obtain ⟨i, hi, rfl⟩ := hh
    have hik : i < k := Finset.mem_range.1 hi
    have hle : F * i ≤ F * k := Nat.mul_le_mul_left F hik.le
    have h10 : 10 ∣ F * i := hF10.mul_right i
    refine ⟨?_, ?_, i, rfl⟩
    · omega
    · omega
  -- the positions to be killed, and their primes
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = Finset.range (L + 1) \ (H₁ ∪ H₇) := ⟨_, rfl⟩
  have hTL : ∀ t ∈ T, t ≤ L ∧ t ∉ H₁ ∪ H₇ := by
    intro t ht
    rw [hT, Finset.mem_sdiff, Finset.mem_range] at ht
    exact ⟨by omega, ht.2⟩
  obtain ⟨q, hqp, hqL, hqc⟩ := exists_q (L + N)
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ,
      P = (Finset.range (N + 1)).filter Nat.Prime ∪ T.image q := ⟨_, rfl⟩
  have hPS : ∀ p : ℕ, p.Prime → p ≤ N → p ∈ P := by
    intro p hp hpN
    rw [hP]
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)
  have hPQ : ∀ t ∈ T, q t ∈ P := by
    intro t ht
    rw [hP]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem q ht)
  have hPcases : ∀ p ∈ P, (p.Prime ∧ p ≤ N) ∨ ∃ t ∈ T, q t = p := by
    intro p hp
    rw [hP, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hp
    rcases hp with ⟨hr, hpp⟩ | ht
    · have hr' := Finset.mem_range.1 hr
      exact Or.inl ⟨hpp, by omega⟩
    · exact Or.inr ht
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases hPcases p hp with ⟨hpp, _⟩ | ⟨t, _, rfl⟩
    · exact hpp
    · exact hqp t
  -- the shift
  obtain ⟨a, ha1, ha7, haq⟩ := exists_residues N (L + N)
  obtain ⟨b, hb⟩ := crt P a hPprime
  have hbS : ∀ p : ℕ, p.Prime → p ≤ N → p ≠ 7 → b ≡ 1 [MOD p] := by
    intro p hp hpN h7
    have h := hb p (hPS p hp hpN)
    rwa [ha1 p hpN h7] at h
  have hb7 : b % 7 = 2 := by
    have h := hb 7 (hPS 7 (by norm_num) (by omega))
    rw [ha7 (by omega)] at h
    have h' : b % 7 = 2 % 7 := h
    omega
  have hbT : ∀ t ∈ T, q t ∣ b + t := by
    intro t ht
    have htL : t ≤ L := (hTL t ht).1
    have h := hb (q t) (hPQ t ht)
    have hq1 := hqL t
    rw [haq (q t) (by omega), hqc t, show L + N + t - (L + N) = t by omega] at h
    have h2 : b + t ≡ (q t - t) + t [MOD q t] := h.add_right t
    rw [Nat.sub_add_cancel (by omega)] at h2
    exact (h2.dvd_iff dvd_rfl).2 dvd_rfl
  have hb10 : b % 10 = 1 := by
    have h2 : b % 2 = 1 % 2 := hbS 2 Nat.prime_two (by omega) (by norm_num)
    have h5 : b % 5 = 1 % 5 := hbS 5 Nat.prime_five (by omega) (by norm_num)
    omega
  -- the modulus
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∏ p ∈ P, p := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]
    exact Finset.prod_pos (fun p hp => (hPprime p hp).pos)
  have hMdvd : ∀ p ∈ P, p ∣ M := by
    intro p hp
    rw [hM]
    exact Finset.dvd_prod_of_mem (fun p => p) hp
  have hMnot : ∀ p : ℕ, p.Prime → p ∉ P → ¬ p ∣ M := by
    intro p hp hpP hd
    rw [hM] at hd
    obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.1 hp) (fun p => p)).1 hd
    have e : p = r := (Nat.prime_dvd_prime_iff_eq hp (hPprime r hr)).1 hpr
    rw [e] at hpP
    exact hpP hr
  have hM10 : 10 ∣ M := by
    have h2 : 2 ∣ M := hMdvd 2 (hPS 2 Nat.prime_two (by omega))
    have h5 : 5 ∣ M := hMdvd 5 (hPS 5 Nat.prime_five (by omega))
    omega
  refine ⟨M, b, L, H₁, H₇, hMpos, hM10, hb10, hc1.ge, hc7.ge,
    fun h hh => ⟨(hm1 h hh).1, (hm1 h hh).2.1⟩, fun h hh => ⟨(hm7 h hh).1, (hm7 h hh).2.1⟩,
    ?_, ?_⟩
  · -- admissibility
    intro p hp
    by_cases hpP : p ∈ P
    · refine ⟨0, fun h hh hd => ?_⟩
      rw [Nat.mul_zero, Nat.zero_add] at hd
      rcases hPcases p hpP with ⟨_, hpN⟩ | ⟨t, ht, rfl⟩
      · rcases Finset.mem_union.1 hh with h1 | h7
        · have hph : p ∣ h := (hFp p hp hpN).trans (hm1 h h1).2.2
          have hpb : p ∣ b := (Nat.dvd_add_left hph).1 hd
          by_cases e7 : p = 7
          · subst e7
            omega
          · exact hp.not_dvd_one (((hbS p hp hpN e7).dvd_iff dvd_rfl).1 hpb)
        · obtain ⟨i, rfl⟩ := (hm7 h h7).2.2
          have hpFi : p ∣ F * i := (hFp p hp hpN).mul_right i
          have hpb : p ∣ b + 6 := by
            have e : b + (F * i + 6) = F * i + (b + 6) := by omega
            rw [e] at hd
            exact (Nat.dvd_add_right hpFi).1 hd
          by_cases e7 : p = 7
          · subst e7
            omega
          · have h7' : p ∣ 1 + 6 :=
              (((hbS p hp hpN e7).add_right 6).dvd_iff dvd_rfl).1 hpb
            exact e7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h7')
      · have hd2 : q t ∣ b + t := hbT t ht
        have hq1 := hqL t
        have htL : t ≤ L := (hTL t ht).1
        have hhL : h ≤ L := by
          rcases Finset.mem_union.1 hh with h1 | h7
          · exact (hm1 h h1).1
          · exact (hm7 h h7).1
        have hne : h ≠ t := by
          intro e
          rw [e] at hh
          exact (hTL t ht).2 hh
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have h3 : q t ∣ (b + t) - (b + h) := Nat.dvd_sub hd2 hd
          have h4 : q t ≤ (b + t) - (b + h) := Nat.le_of_dvd (by omega) h3
          omega
        · have h3 : q t ∣ (b + h) - (b + t) := Nat.dvd_sub hd hd2
          have h4 : q t ≤ (b + h) - (b + t) := Nat.le_of_dvd (by omega) h3
          omega
    · have hpN : N < p := by
        by_contra hle
        exact hpP (hPS p hp (by omega))
      have hcard : (H₁ ∪ H₇).card < p := by
        have hle := Finset.card_union_le H₁ H₇
        omega
      exact exists_good_x p M b _ hp (hMnot p hp hpP) hcard
  · -- composite forcing
    intro t htL htH x hx hprime
    have htT : t ∈ T := by
      rw [hT]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), htH⟩
    have hqd : q t ∣ b + t := hbT t htT
    have hqM : q t ∣ M := hMdvd _ (hPQ t htT)
    have hdvd : q t ∣ M * x + b + t := by
      rw [add_assoc]
      exact dvd_add (hqM.mul_right x) hqd
    rcases (Nat.dvd_prime hprime).1 hdvd with h1 | h2
    · exact (hqp t).ne_one h1
    · have h3 : q t ≤ b + t := Nat.le_of_dvd (by omega) hqd
      have h4 : 0 < M * x := Nat.mul_pos hMpos hx
      omega

end A129812H1

theorem OMA.solution : OMA.R_oeis_a129812_R1.H1 := by
  exact A129812H1.main_H1
