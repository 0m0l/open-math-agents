import OMAStatements.S_oeis_a164958

/-!
A prime cluster in an interval whose k-dilate contains no primes
forces the count to drop. The first recovery by two then produces
a non-Labos prime in the interior of a scaled prime gap.
-/

namespace OMA.R_oeis_a164958_R1

open OMA.S_oeis_a164958

def H1 : Prop :=
  ∀ k : ℝ, 1 < k → ∀ N : ℕ, ∃ y : ℕ, N < labosCount k y

def H2 : Prop :=
  ∀ k : ℝ, 1 < k → ∀ y z w : ℕ, y < z → z < w → 3 ≤ ⌊(z:ℝ)/k⌋₊ →
    (∀ a b : ℕ, ⌊(z:ℝ)/k⌋₊ ≤ a → a.Prime → b.Prime → k*a ≠ (b:ℝ)) →
    labosCount k z + 2 ≤ labosCount k y → labosCount k z + 2 ≤ labosCount k w →
    ∃ p : ℕ, z < p ∧ p.Prime ∧ ¬ IsLabosPrime k p ∧ HasIntervalProperty k p

def H3 : Prop :=
  ∀ k : ℝ, 1 < k → ∀ N : ℕ, ∃ y z : ℕ, y < z ∧ N ≤ ⌊(z:ℝ)/k⌋₊ ∧
    (∀ p : ℕ, y < p → p ≤ z → ¬ p.Prime) ∧
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ ⌊(y:ℝ)/k⌋₊ < a ∧ a < b ∧ b ≤ ⌊(z:ℝ)/k⌋₊

private theorem separated (k : ℝ) (hk : 1 < k) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → a.Prime → b.Prime → k*a ≠ (b:ℝ) := by
  by_cases h : ∃ c d : ℕ, c.Prime ∧ d.Prime ∧ k*c = (d:ℝ)
  · obtain ⟨c,d,hc,hd,e⟩ := h
    refine ⟨c+1,?_⟩
    intro a b ha ha' _ he
    have lt : c < d := by
      have cp : 0 < (c:ℝ) := by exact_mod_cast hc.pos
      have : (c:ℝ) < d := by rw [← e]; nlinarith
      exact_mod_cast this
    have eq : d*a = b*c := by
      have : (d:ℝ)*a = (b:ℝ)*c := by rw [← e,← he];ring
      exact_mod_cast this
    have dv : c ∣ d*a := by rw [eq]; exact Nat.dvd_mul_left _ _
    rcases hc.dvd_mul.mp dv with h1|h2
    · exact lt.ne ((Nat.prime_dvd_prime_iff_eq hc hd).mp h1)
    · have := (Nat.prime_dvd_prime_iff_eq hc ha').mp h2
      omega
  · exact ⟨0,fun a b _ ha hb he => h ⟨a,b,ha,hb,he⟩⟩

private theorem primeStep (a i j : ℕ) (hp : a.Prime) (hi : i < a) (hj : a ≤ j) :
    i.primeCounting < j.primeCounting :=
  lt_of_le_of_lt (Nat.count_monotone Nat.Prime (show i+1 ≤ a from hi))
    (Nat.count_strict_mono hp (show a < j+1 by omega))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a164958.main := by
  intro grow recover gaps k hk
  obtain ⟨N,hN⟩ := separated k hk
  obtain ⟨y,z,hyz,hz,g,a,b,ha,hb,hya,hab,hbz⟩ := gaps k hk (N+3)
  have heq : z.primeCounting = y.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
    congr 1
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primesLE]
    exact ⟨fun h => ⟨le_of_not_gt (fun hl => g p hl h.1 h.2),h.2⟩,
      fun h => ⟨h.1.trans hyz.le,h.2⟩⟩
  have fall : labosCount k z + 2 ≤ labosCount k y := by
    have h1 := primeStep _ _ _ ha hya le_rfl
    have h2 := primeStep _ _ _ hb hab hbz
    have le : ⌊(z:ℝ)/k⌋₊ ≤ z := by
      simpa using Nat.floor_mono (div_le_self (by positivity : 0 ≤ (z:ℝ)) hk.le)
    have h3 := Nat.monotone_primeCounting le
    unfold labosCount
    omega
  obtain ⟨w,hw⟩ := grow k hk (z+labosCount k z+2)
  have hw' : labosCount k w ≤ w+1 := Nat.sub_le _ _ |>.trans (Nat.count_le Nat.Prime)
  obtain ⟨p,_,hp,hn,hi⟩ := recover k hk y z w hyz (by omega) (by omega)
    (fun a b ha => hN a b (by omega)) fall (by omega)
  exact ⟨p,hp,hn,hi⟩

end OMA.R_oeis_a164958_R1
