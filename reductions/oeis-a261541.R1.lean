import OMAStatements.S_oeis_a261541

namespace OMA.R_oeis_a261541_R1

open OMA.S_oeis_a261541

/-- In the same list of saturated wheel blocks, the central ranks can meet
both dilates of any reduced numerator and denominator. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ d > 0,
  ∀ k ∈ ({a*d, b*d} : Finset ℕ), ∃ t : ℕ,
    Nat.count Nat.Prime (30*t+24) = Nat.count Nat.Prime (30*t+7)+6 ∧
    k = Nat.count Nat.Prime (30*t+7)+2

/-- The corresponding two rank hits may use either neighboring rank of a block. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ d > 0,
  ∀ k ∈ ({a*d, b*d} : Finset ℕ), ∃ t : ℕ,
    Nat.count Nat.Prime (30*t+24) = Nat.count Nat.Prime (30*t+7)+6 ∧
    (k = Nat.count Nat.Prime (30*t+7)+1 ∨ k = Nat.count Nat.Prime (30*t+7)+3)

/-- No prime divides at least one of the six forms for every parameter. -/
lemma locally_admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ∀ j ∈ ({7,11,13,17,19,23} : Finset ℕ), ¬ p ∣ 30*t+j := by
  by_cases h : p ≤ 23
  · have cert : ∀ q : Fin 24, q.val.Prime → ∃ t : Fin 7,
        ∀ j ∈ ({7,11,13,17,19,23} : Finset ℕ), ¬ q.val ∣ 30*t.val+j := by decide +kernel
    obtain ⟨t, ht⟩ := cert ⟨p, by omega⟩ hp
    exact ⟨t.val, ht⟩
  · refine ⟨0, fun j hj => ?_⟩
    simp at hj
    rcases hj with h | h | h | h | h | h <;> subst j <;>
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma wheel_support (t : ℕ) :
    ((Finset.range 17).filter fun j => (30*t+7+j).Prime) ⊆
      ({0,4,6,10,12,16} : Finset ℕ) := by
  intro j hj
  obtain ⟨bound, prime⟩ := Finset.mem_filter.mp hj
  have hj := Finset.mem_range.mp bound
  have cop : (30*t+7+j).Coprime 30 := by
    apply prime.coprime_iff_not_dvd.mpr
    intro hd
    have split := (prime.dvd_mul.mp (show 30*t+7+j ∣ 2*(3*5) from hd))
    rcases split with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
    · rcases prime.dvd_mul.mp h with h | h <;>
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  have congr : 7+j ≡ 30*t+7+j [MOD 30] := by
    dsimp [Nat.ModEq]
    simp [Nat.add_mod]
  have small : (7+j).Coprime 30 := congr.gcd_eq.trans cop
  have tab : ∀ i : Fin 17, (7+i.val).Coprime 30 →
      i.val ∈ ({0,4,6,10,12,16} : Finset ℕ) := by decide
  exact tab ⟨j, hj⟩ small

/-- Saturation fixes every prime offset and the three starting ranks. -/
lemma saturated_ranks (t : ℕ)
    (jump : Nat.count Nat.Prime (30*t+24) = Nat.count Nat.Prime (30*t+7)+6) :
    let C := Nat.count Nat.Prime (30*t+7)
    C+1 ∈ S 4 6 10 ∧ C+2 ∈ S 2 6 8 ∧ C+3 ∈ S 4 6 10 := by
  let x := 30*t+7
  let W : Finset ℕ := {0,4,6,10,12,16}
  let V := (Finset.range 17).filter fun j => (x+j).Prime
  have total := Nat.count_add Nat.Prime x 17
  rw [Nat.count_eq_card_filter_range (fun j => (x+j).Prime)] at total
  change Nat.count Nat.Prime (x+17) = Nat.count Nat.Prime x + V.card at total
  change Nat.count Nat.Prime (x+17) = Nat.count Nat.Prime x + 6 at jump
  have card : V.card = 6 := by omega
  have eq : V = W := Finset.eq_of_subset_of_card_le (wheel_support t) (by rw [card]; decide)
  have prime (j : ℕ) (hj : j ∈ W) : (x+j).Prime :=
    (Finset.mem_filter.mp (eq ▸ hj : j ∈ V)).2
  have rank (j : ℕ) (hj : j ∈ W) (hj17 : j ≤ 17) :
      Nat.nth Nat.Prime (Nat.count Nat.Prime x + (W.filter (· < j)).card) = x+j := by
    have cnt := Nat.count_add Nat.Prime x j
    rw [Nat.count_eq_card_filter_range (fun i => (x+i).Prime)] at cnt
    have eq' : ((Finset.range j).filter fun i => (x+i).Prime) = W.filter (· < j) := by
      ext i
      rw [← eq]
      simp only [V, Finset.mem_filter, Finset.mem_range]
      grind
    rw [eq'] at cnt
    rw [← cnt]
    exact Nat.nth_count (prime j hj)
  have p0 := rank 0 (by decide) (by decide)
  have p4 := rank 4 (by decide) (by decide)
  have p6 := rank 6 (by decide) (by decide)
  change Nat.nth Nat.Prime (Nat.count Nat.Prime x + 0) = x+0 at p0
  change Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1) = x+4 at p4
  change Nat.nth Nat.Prime (Nat.count Nat.Prime x + 2) = x+6 at p6
  dsimp only
  change Nat.count Nat.Prime x + 1 ∈ _ ∧ Nat.count Nat.Prime x + 2 ∈ _ ∧
    Nat.count Nat.Prime x + 3 ∈ _
  simp only [S, Set.mem_ofPred_eq, Nat.add_sub_cancel,
    Nat.add_zero] at *
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ⟨by omega, ?_, ?_, ?_⟩, ⟨by omega, ?_, ?_, ?_⟩⟩
  all_goals simp only [show Nat.count Nat.Prime x + 2 - 1 = Nat.count Nat.Prime x + 1 by omega,
    show Nat.count Nat.Prime x + 3 - 1 = Nat.count Nat.Prime x + 2 by omega, p0, p4, p6]
  all_goals first | exact prime 4 (by decide) | exact prime 6 (by decide) |
    exact prime 10 (by decide) | exact prime 12 (by decide) | exact prime 16 (by decide)

lemma quotients {T : Set ℕ} (hits : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    ∃ d > 0, a*d ∈ T ∧ b*d ∈ T) (r : ℚ) (hr : 0 < r) :
    ∃ m ∈ T, ∃ n ∈ T, r = (m : ℚ)/n := by
  have hn := Rat.num_pos.mpr hr
  have ha : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hn.le
  have apos : 0 < r.num.natAbs := by omega
  obtain ⟨d, hd, hm, hk⟩ := hits _ _ apos r.pos r.reduced
  refine ⟨_, hm, _, hk, ?_⟩
  have he : (r.num.natAbs : ℚ) = r.num := by rw [← Int.cast_natCast, ha]
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by exact_mod_cast hd.ne'), he,
    Rat.num_div_den]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261541.main := by
  intro center sides
  constructor
  · apply quotients
    intro a b ha hb hab
    obtain ⟨d, hd, h⟩ := center a b ha hb hab
    have mem (k : ℕ) (hk : k ∈ ({a*d,b*d} : Finset ℕ)) : k ∈ S 2 6 8 := by
      obtain ⟨t, jump, rfl⟩ := h k hk
      exact (saturated_ranks t jump).2.1
    exact ⟨d, hd, mem _ (by simp), mem _ (by simp)⟩
  · apply quotients
    intro a b ha hb hab
    obtain ⟨d, hd, h⟩ := sides a b ha hb hab
    have mem (k : ℕ) (hk : k ∈ ({a*d,b*d} : Finset ℕ)) : k ∈ S 4 6 10 := by
      obtain ⟨t, jump, l | r⟩ := h k hk
      · exact l ▸ (saturated_ranks t jump).1
      · exact r ▸ (saturated_ranks t jump).2.2
    exact ⟨d, hd, mem _ (by simp), mem _ (by simp)⟩

end OMA.R_oeis_a261541_R1
