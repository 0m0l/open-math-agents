import OMAReductions.R_oeis_a210452_R1_H2_R1

theorem oma_greedy (S : Finset ℕ) : (∀ d ∈ S, d ≤ (∑ x ∈ S.filter (· < d), x) + 1) →
    ∀ k, k ≤ ∑ d ∈ S, d → ∃ t ⊆ S, ∑ d ∈ t, d = k := by
  refine Finset.induction_on_max S ?_ ?_
  · intro _ k hk
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp at hk ⊢
    omega
  · intro a s ha ih h k hk
    have has : a ∉ s := fun h' => lt_irrefl _ (ha a h')
    have hs : ∀ d ∈ s, d ≤ (∑ x ∈ s.filter (· < d), x) + 1 := by
      intro d hd
      have := h d (Finset.mem_insert_of_mem hd)
      have had := ha d hd
      rwa [Finset.filter_insert, if_neg (show ¬ a < d by omega)] at this
    have haa : a ≤ (∑ x ∈ s, x) + 1 := by
      have := h a (Finset.mem_insert_self a s)
      rwa [Finset.filter_insert, if_neg (lt_irrefl a),
        Finset.filter_true_of_mem (fun x hx => ha x hx)] at this
    rw [Finset.sum_insert has] at hk
    by_cases hks : k ≤ ∑ x ∈ s, x
    · obtain ⟨t, hts, ht⟩ := ih hs k hks
      exact ⟨t, hts.trans (Finset.subset_insert a s), ht⟩
    · obtain ⟨t, hts, ht⟩ := ih hs (k - a) (by omega)
      have hat : a ∉ t := fun h' => has (hts h')
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
      rw [Finset.sum_insert hat]
      omega

theorem oma_lower (m c : ℕ) (hm : OMA.S_oeis_a210452.Practical m) (hc : 1 ≤ c)
    (hc2 : c ≤ (∑ d ∈ m.divisors, d) + 1) : c - 1 ≤ ∑ x ∈ m.divisors.filter (· < c), x := by
  obtain ⟨t, ht, hsum⟩ := hm.2 (c - 1) (by omega)
  have hsub : t ⊆ m.divisors.filter (· < c) := by
    intro x hx
    have : x ≤ ∑ d ∈ t, d := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    exact Finset.mem_filter.mpr ⟨ht hx, show x < c by omega⟩
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => x) hsub (fun _ _ _ => Nat.zero_le _)

theorem oma_mul_prime (m p : ℕ) (hm : OMA.S_oeis_a210452.Practical m) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ m.divisors, d) + 1) : OMA.S_oeis_a210452.Practical (m * p) := by
  have m0 : 0 < m := hm.1
  have p0 : 0 < p := hp.pos
  have mp0 : m * p ≠ 0 := (Nat.mul_pos m0 p0).ne'
  refine ⟨Nat.mul_pos m0 p0, oma_greedy _ ?_⟩
  intro d hd
  have hd' := Nat.mem_divisors.mp hd
  by_cases hpd : p ∣ d
  · obtain ⟨e, rfl⟩ := hpd
    have he : e ∣ m := by
      have h' : p * e ∣ p * m := by rw [mul_comm p m]; exact hd'.1
      exact Nat.dvd_of_mul_dvd_mul_left p0 h'
    have e0 : 0 < e := Nat.pos_of_dvd_of_pos he m0
    have e1 : 1 ≤ e := e0
    have heσ : e ≤ ∑ x ∈ m.divisors, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨he, m0.ne'⟩)
    have h1 := oma_lower m e hm e1 (by omega)
    have h2 := oma_lower m p hm p0 hle
    have hA : ∑ x ∈ (m.divisors.filter (· < e)).image (p * ·), x
        = p * ∑ x ∈ m.divisors.filter (· < e), x := by
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left p0 h), Finset.mul_sum]
    have hdisj : Disjoint ((m.divisors.filter (· < e)).image (p * ·))
        (m.divisors.filter (· < p)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxA
      have hlt : p * y < p := (Finset.mem_filter.mp hxB).2
      have y1 : 1 ≤ y := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hy).1
      nlinarith
    have hsub : (m.divisors.filter (· < e)).image (p * ·) ∪ m.divisors.filter (· < p)
        ⊆ (m * p).divisors.filter (· < p * e) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy1 : y ∈ m.divisors := (Finset.mem_filter.mp hy).1
        have hy2 : y < e := (Finset.mem_filter.mp hy).2
        have hyd := Nat.dvd_of_mem_divisors hy1
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, mp0⟩, show p * y < p * e by nlinarith⟩
        rw [mul_comm m p]
        exact mul_dvd_mul_left p hyd
      · have hx1 : x ∈ m.divisors := (Finset.mem_filter.mp hx).1
        have hx2 : x < p := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors hx1) p, mp0⟩, show x < p * e by nlinarith⟩
    have hT : ∑ x ∈ (m.divisors.filter (· < e)).image (p * ·) ∪ m.divisors.filter (· < p), x
        ≤ ∑ x ∈ (m * p).divisors.filter (· < p * e), x :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => x) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj, hA] at hT
    have h1' : e ≤ (∑ x ∈ m.divisors.filter (· < e), x) + 1 := by omega
    have h2' : p ≤ (∑ x ∈ m.divisors.filter (· < p), x) + 1 := by omega
    have key := Nat.mul_le_mul (le_refl p) h1'
    rw [mul_add, mul_one] at key
    linarith
  · have cop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd
    have hdm : d ∣ m := cop.symm.dvd_of_dvd_mul_right hd'.1
    have d0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdσ : d ≤ ∑ x ∈ m.divisors, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨hdm, m0.ne'⟩)
    have h1 := oma_lower m d hm d0 (by omega)
    have hs : m.divisors.filter (· < d) ⊆ (m * p).divisors.filter (· < d) :=
      Finset.filter_subset_filter _ (Nat.divisors_subset_of_dvd mp0 (dvd_mul_right m p))
    have h3 : ∑ x ∈ m.divisors.filter (· < d), x ≤ ∑ x ∈ (m * p).divisors.filter (· < d), x :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => x) hs (fun _ _ _ => Nat.zero_le _)
    omega

theorem oma_H1 : ∀ k n : ℕ, OMA.S_oeis_a210452.Practical k → 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≤ (∑ d ∈ k.divisors, d) + 1) →
    OMA.S_oeis_a210452.Practical (k * n) := by
  intro k n hk
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hle
    by_cases h1 : n = 1
    · subst h1
      simpa using hk
    · have hp := Nat.minFac_prime h1
      obtain ⟨q, hq⟩ := Nat.minFac_dvd n
      have q0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [h, mul_zero] at hq
          omega
        · exact h
      have hqlt : q < n := by
        have := Nat.mul_le_mul hp.two_le (le_refl q)
        linarith
      have hqn : q ∣ n := Dvd.intro_left n.minFac hq.symm
      have hk' : OMA.S_oeis_a210452.Practical (k * q) :=
        ih q hqlt q0 (fun r hr hrq => hle r hr (hrq.trans hqn))
      have hσ : ∑ d ∈ k.divisors, d ≤ ∑ d ∈ (k * q).divisors, d :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => x)
          (Nat.divisors_subset_of_dvd (Nat.mul_pos hk.1 q0).ne' (dvd_mul_right k q))
          (fun _ _ _ => Nat.zero_le _)
      have hpl := hle n.minFac hp (Nat.minFac_dvd n)
      have hfin := oma_mul_prime (k * q) n.minFac hk' hp (by omega)
      have heq : k * n = k * q * n.minFac := by
        calc k * n = k * (n.minFac * q) := by rw [← hq]
          _ = k * q * n.minFac := by ring
      rw [heq]
      exact hfin

theorem OMA.solution : OMA.R_oeis_a210452_R1_H2_R1.H1 := by
  exact oma_H1
