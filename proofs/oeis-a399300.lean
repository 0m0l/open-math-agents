import OMAStatements.S_oeis_a399300

open OMA.S_oeis_a399300

namespace OMA.P_oeis_a399300

lemma perm_max {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hc : s.card = n)
    (hp : ∀ q ∈ s, q.Prime ∧ Odd q) (ha : Admissible s) :
    ∃ Q, Permitted n Q ∧ Q ∈ s := by
  have hs : s.Nonempty := Finset.card_pos.mp (hc ▸ hn)
  refine ⟨s.max' hs, ⟨s, hc, s.max'_mem hs, ?_, ha⟩, s.max'_mem hs⟩
  intro q hq
  exact ⟨(hp q hq).1, (hp q hq).2, s.le_max' q hq⟩

lemma exists_perm (n : ℕ) (hn : 0 < n) : ∃ Q, Permitted n Q := by
  classical
  obtain ⟨s, hsub, hc⟩ :=
    (Nat.infinite_setOfPred_prime_modEq_one (Nat.factorial_ne_zero (n+2))).exists_subset_card_eq n
  have hm : ∀ q ∈ s, q.Prime ∧ q ≡ 1 [MOD (n+2).factorial] :=
    fun q hq => hsub hq
  have hp : ∀ q ∈ s, q.Prime ∧ Odd q := by
    intro q hq
    refine ⟨(hm q hq).1, Nat.odd_iff.mpr ?_⟩
    have h := (hm q hq).2.of_dvd (Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ n+2))
    simpa [Nat.ModEq] using h
  have ha : Admissible s := by
    intro p hp'
    by_cases h : p ≤ n+2
    · refine ⟨0, hp'.pos, ?_⟩
      intro q hq
      have hmod := (hm q hq).2.of_dvd (Nat.dvd_factorial hp'.pos h)
      change q % p = 1 % p at hmod
      rw [hmod, Nat.mod_eq_of_lt hp'.one_lt]
      decide
    · by_contra hh
      push_neg at hh
      have hsubset : Finset.range p ⊆ s.image (fun x => x % p) := by
        intro r hr
        obtain ⟨x, hx, he⟩ := hh r (Finset.mem_range.mp hr)
        exact Finset.mem_image.mpr ⟨x, hx, he⟩
      have hcard := Finset.card_le_card hsubset
      rw [Finset.card_range] at hcard
      have hle : (s.image (fun x => x % p)).card ≤ s.card := Finset.card_image_le
      omega
  obtain ⟨Q, hQ, _⟩ := perm_max hn hc hp ha
  exact ⟨Q, hQ⟩

end OMA.P_oeis_a399300

open OMA.P_oeis_a399300

theorem OMA.solution : type_of% @OMA.S_oeis_a399300.main := by
  classical
  intro H n hn
  let Q := Nat.find (exists_perm n hn)
  have hQ : IsLeast {q | Permitted n q} Q := Nat.isLeast_find (exists_perm n hn)
  refine ⟨Q, hQ, ?_⟩
  obtain ⟨s, hc, hmem, hp, ha⟩ := hQ.1
  obtain ⟨N, hN, hprime⟩ := H s ha (2*Q+2)
  have hQp := hp Q hmem
  have hcomp := hprime Q hmem
  have heven : Even N := by
    have hh := hQp.2.1.add_odd (hcomp.odd_of_ne_two (by omega))
    rwa [Nat.add_sub_of_le (by omega : Q ≤ N)] at hh
  let t := (Finset.range (Q+1)).filter (fun q => q.Prime ∧ (N-q).Prime)
  have ht : ∀ q ∈ t, q ≤ Q ∧ q.Prime ∧ (N-q).Prime := by
    intro q hq
    have hh := Finset.mem_filter.mp hq
    exact ⟨by have := Finset.mem_range.mp hh.1; omega, hh.2⟩
  have hst : s ⊆ t := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hp q hq).2.2; omega),
      (hp q hq).1, hprime q hq⟩
  have htp : ∀ q ∈ t, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨hle, hqp, hcp⟩ := ht q hq
    refine ⟨hqp, hqp.odd_of_ne_two ?_⟩
    intro he
    have hodd := Nat.odd_iff.mp (hcp.odd_of_ne_two (by omega))
    obtain ⟨k, hk⟩ := heven
    omega
  have hta : Admissible t := by
    intro p hpp
    by_cases h : p ≤ Q
    · refine ⟨N % p, Nat.mod_lt _ hpp.pos, ?_⟩
      intro q hq he
      obtain ⟨hle, _, hcp⟩ := ht q hq
      have hm : q ≡ N [MOD p] := he
      have hz := Nat.ModEq.sub (by omega : q ≤ N) (le_refl N) (Nat.ModEq.refl N) hm
      have hd : p ∣ N-q := Nat.modEq_zero_iff_dvd.mp (by simpa using hz)
      rcases hcp.eq_one_or_self_of_dvd p hd with ha | ha
      · have := hpp.two_le
        omega
      · omega
    · refine ⟨0, hpp.pos, ?_⟩
      intro q hq
      obtain ⟨hle, hqp, _⟩ := ht q hq
      rw [Nat.mod_eq_of_lt (by omega : q < p)]
      exact hqp.ne_zero
  have hcard : t.card = n := by
    have hge := Finset.card_le_card hst
    by_contra hne
    have hlt : n < t.card := by omega
    have hQmem := hst hmem
    have hle : n ≤ (t.erase Q).card := by
      rw [Finset.card_erase_of_mem hQmem]
      omega
    obtain ⟨u, hu, huc⟩ := Finset.exists_subset_card_eq hle
    have hus : u ⊆ t := fun x hx => Finset.mem_of_mem_erase (hu hx)
    have hua : Admissible u := by
      intro p hpp
      obtain ⟨r, hr, hr'⟩ := hta p hpp
      exact ⟨r, hr, fun x hx => hr' x (hus hx)⟩
    obtain ⟨R, hR, hRu⟩ := perm_max hn huc (fun q hq => htp q (hus hq)) hua
    have hne' := (Finset.mem_erase.mp (hu hRu)).1
    have hle' := (ht R (hus hRu)).1
    have hmin := hQ.2 hR
    omega
  have hAtt : Attains n Q N := ⟨heven, by omega, hQp.1, hcomp, hcard⟩
  exact ⟨Nat.find (show ∃ M, Attains n Q M from ⟨N,hAtt⟩),
    Nat.isLeast_find (show ∃ M, Attains n Q M from ⟨N,hAtt⟩)⟩
