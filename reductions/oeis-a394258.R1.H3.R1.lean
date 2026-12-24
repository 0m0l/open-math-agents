import OMAReductions.R_oeis_a394258_R1

namespace OMA.R_oeis_a394258_R1_H3_R1
open OMA.S_oeis_a394258

/-- In the finite range, every prime outside the four known repeated values has at most one preimage. -/
def H1 : Prop := ∀ q : ℕ, q ≤ 10000000000 → q.Prime →
  ¬ (q=31 ∨ q=89 ∨ q=479 ∨ q=4603) → (fiber q).Subsingleton

/-- Any remaining double must follow a prime above ten billion with no prime among its next four successors. -/
def H2 : Prop := ∀ q : ℕ, 10000000000 < q → q.Prime → (∀ r, q < r → r ≤ q+4 → ¬r.Prime) →
  (fiber q).ncard = 2 →
  q=31 ∨ q=89 ∨ q=479 ∨ q=4603

lemma ncard_bound {s : Set ℕ} (hs : s.Subsingleton) : s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with he | ⟨m, hm⟩
  · simp [he]
  · have h : s ⊆ {m} := fun x hx => by simpa using hs hx hm
    simpa using Set.ncard_le_ncard h (Set.finite_singleton m)



/-- A prime-complete integer greater than two is a multiple of four or six. -/
lemma four_or_six {m : ℕ} (hm : 2 < m) (hc : PrimeComplete m) : 4 ∣ m ∨ 6 ∣ m := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have htwo : 2 ∣ m := hc.2 p 2 hp Nat.prime_two hp.two_le hd
  obtain ⟨t,ht⟩ := htwo
  obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd (n := t) (by omega)
  by_cases h : r = 2
  · obtain ⟨k,hk⟩ := h ▸ hrt
    exact Or.inl ⟨k, by omega⟩
  · have hm' : r ∣ m := ht ▸ dvd_mul_of_dvd_right hrt 2
    have h3 := hc.2 r 3 hr (by decide) (by have := hr.two_le; omega) hm'
    exact Or.inr (Nat.lcm_dvd (show 2 ∣ m from ⟨t,ht⟩) h3)

/-- Every gap of width at most four following a prime above three has at most
one prime-complete member. -/
lemma short_gap {q r : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hr : r.Prime) (hqr : q < r)
    (hw : r ≤ q + 4) : (fiber q).Subsingleton := by
  have bounds {m : ℕ} (hm : m ∈ fiber q) : q < m ∧ m ≤ r := by
    have hb : BddAbove {p : ℕ | p.Prime ∧ p < m} := ⟨m, fun _ h => h.2.le⟩
    have hn : ({p : ℕ | p.Prime ∧ p < m} : Set ℕ).Nonempty := ⟨2,Nat.prime_two,hm.1⟩
    have hlow : prevPrime m < m := (Nat.sSup_mem hn hb).2
    rw [hm.2.2] at hlow
    refine ⟨hlow,?_⟩
    by_contra! hh
    have H : r ≤ prevPrime m := le_csSup hb (show r.Prime ∧ r < m from ⟨hr,hh⟩)
    rw [hm.2.2] at H
    omega
  have avoid {p : ℕ} (hp : p.Prime) (h : 3 < p) : ¬ 2 ∣ p ∧ ¬ 3 ∣ p := by
    constructor
    · intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      omega
    · intro hd
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      omega
  obtain ⟨hq2,hqmod⟩ := avoid hq hq3
  obtain ⟨hr2,hrmod⟩ := avoid hr (by omega)
  intro m hm n hn
  obtain ⟨hm1,hm2⟩ := bounds hm
  obtain ⟨hn1,hn2⟩ := bounds hn
  have rem := Nat.mod_add_div q 12
  have lim := Nat.mod_lt q (by decide : 0 < 12)
  rcases four_or_six hm.1 hm.2.1 with hm4|hm6 <;>
    rcases four_or_six hn.1 hn.2.1 with hn4|hn6 <;> interval_cases hz : q % 12 <;> omega


theorem main : H1 → H2 → OMA.R_oeis_a394258_R1.H3 := by
  intro finite tail q hq hcard
  by_cases hb : q ≤ 10000000000
  · by_contra h
    have := ncard_bound (finite q hb hq h)
    omega
  · by_cases gap : ∀ r, q < r → r ≤ q+4 → ¬ r.Prime
    · exact tail q (by omega) hq gap hcard
    · push_neg at gap
      obtain ⟨r,hr1,hr2,hr⟩ := gap
      have := ncard_bound (short_gap hq (by omega) hr hr1 hr2)
      omega
end OMA.R_oeis_a394258_R1_H3_R1
