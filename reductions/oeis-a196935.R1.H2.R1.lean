import OMAReductions.R_oeis_a196935_R1

/-!
Allow an endpoint to be a prime or the square of a prime greater than three.
For centers congruent to two modulo three, no square can occur. For other
centers a prime root determines the entire unordered pair, so the number of
possible roots bounds the number of pairs lost on removing squares.
-/

namespace OMA.R_oeis_a196935_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100 < p → (2*p-3).Prime → p % 3 = 2 →
    let A := fun n : ℕ => n.Prime ∨ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ n = q^2
    ∃ a : ℕ, 3 < a ∧ a < p ∧ A a ∧ A (2*p-a)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100 < p → (2*p-3).Prime → p % 3 = 1 →
    let A := fun n : ℕ => n.Prime ∨ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ n = q^2
    let roots := (Finset.Icc 4 (Nat.sqrt (2*p-4))).filter Nat.Prime
    ∃ S : Finset ℕ, roots.card < S.card ∧
      ∀ a ∈ S, 3 < a ∧ a < p ∧ A a ∧ A (2*p-a)

lemma prime_mod {n : ℕ} (hp : n.Prime) (h : 3 < n) : n % 3 ≠ 0 := by
  intro hz
  have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz)
  omega

lemma square_mod {q : ℕ} (hp : q.Prime) (h : 3 < q) : q^2 % 3 = 1 := by
  have hn := prime_mod hp h
  have hr : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases hr with hr | hr <;> simp [hr]

lemma endpoint_mod {n : ℕ} (hn : 3 < n)
    (h : n.Prime ∨ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ n = q^2) : n % 3 ≠ 0 := by
  rcases h with hp | ⟨q, hq, hq3, rfl⟩
  · exact prime_mod hp hn
  · rw [square_mod hq hq3]
    decide

lemma prime_of_residue {n : ℕ} (hm : n % 3 ≠ 1)
    (h : n.Prime ∨ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ n = q^2) : n.Prime := by
  rcases h with hp | ⟨q, hq, hq3, rfl⟩
  · exact hp
  · exact (hm (square_mod hq hq3)).elim

lemma extract_pair {p : ℕ} {S : Finset ℕ}
    (hc : ((Finset.Icc 4 (Nat.sqrt (2*p-4))).filter Nat.Prime).card < S.card)
    (hs : ∀ a ∈ S, 3 < a ∧ a < p ∧
      (a.Prime ∨ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ a = q^2) ∧
      ((2*p-a).Prime ∨ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ 2*p-a = q^2)) :
    ∃ a : ℕ, 3 < a ∧ a < p ∧ a.Prime ∧ (2*p-a).Prime := by
  classical
  let roots := (Finset.Icc 4 (Nat.sqrt (2*p-4))).filter Nat.Prime
  let smaller := fun q : ℕ => min (q^2) (2*p-q^2)
  have hex : ∃ a ∈ S, a ∉ roots.image smaller := by
    by_contra! hall
    have hsub : S ⊆ roots.image smaller := fun a ha => hall a ha
    exact (Nat.not_le_of_gt hc) ((Finset.card_le_card hsub).trans Finset.card_image_le)
  obtain ⟨a, ha, hout⟩ := hex
  obtain ⟨hl, hu, h₁, h₂⟩ := hs a ha
  have exclude (q : ℕ) (hq : q.Prime) (h3 : 3 < q)
      (he : a = q^2 ∨ 2*p-a = q^2) : False := by
    have hsq : q^2 ≤ 2*p-4 := by rcases he with h | h <;> omega
    have hroot : q ∈ roots := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (by simpa [pow_two] using hsq)⟩, hq⟩
    apply hout
    apply Finset.mem_image.mpr
    refine ⟨q, hroot, ?_⟩
    dsimp [smaller]
    rcases he with h | h
    · rw [← h, min_eq_left (by omega)]
    · rw [← h, min_eq_right (by omega)]
      omega
  refine ⟨a, hl, hu, ?_, ?_⟩
  · rcases h₁ with hp | ⟨q, hq, h3, he⟩
    · exact hp
    · exact (exclude q hq h3 (.inl he)).elim
  · rcases h₂ with hp | ⟨q, hq, h3, he⟩
    · exact hp
    · exact (exclude q hq h3 (.inr he)).elim

theorem main : H1 → H2 → OMA.R_oeis_a196935_R1.H2 := by
  intro h₁ h₂ p hp hl hthree
  suffices h : ∃ a : ℕ, 3 < a ∧ a < p ∧ a.Prime ∧ (2*p-a).Prime by
    obtain ⟨a, ha, hlt, hpa, hpb⟩ := h
    exact ⟨3, a, ha, hlt, Nat.prime_three, hthree, hpa, hpb⟩
  have hp3 := prime_mod hp (by omega)
  by_cases hm : p % 3 = 2
  · obtain ⟨a, ha, hlt, hpa, hpb⟩ := h₁ p hp hl hthree hm
    have hma := endpoint_mod ha hpa
    have hmb := endpoint_mod (by omega : 3 < 2*p-a) hpb
    exact ⟨a, ha, hlt, prime_of_residue (by omega) hpa, prime_of_residue (by omega) hpb⟩
  · obtain ⟨S, hc, hs⟩ := h₂ p hp hl hthree (by omega)
    exact extract_pair hc hs

end OMA.R_oeis_a196935_R1_H2_R1
