import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1
import Mathlib.Tactic

-- Credit: @Pampasgras
-- The modular construction develops @perturbedmuffin's root board note 552902.
namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1

/-- Supply of residue witnesses on the progression missed by the six certificates. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → Odd n → 6115722811 ∣ n →
  ∃ t : ℕ, ∃ u v e : ℕ, Odd u ∧ Odd v ∧ u + 2^(e+1)*v = n ∧
      (3*u.totient + 2^e*v.totient = 30*t+12 ∨
       3*(2^e*v.totient) + u.totient = 30*t+12)

/-- Among the represented indices, at least one passes all four prime tests
whenever the set of indices is nonempty. Both weight orientations are allowed. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n → Odd n →
  let S : Set ℕ := {t | ∃ u v e : ℕ, Odd u ∧ Odd v ∧ u + 2^(e+1)*v = n ∧
      (3*u.totient + 2^e*v.totient = 30*t+12 ∨
       3*(2^e*v.totient) + u.totient = 30*t+12)}
  S.Nonempty → ∃ t ∈ S, (30*t+11).Prime ∧ (30*t+13).Prime ∧
    (30*t+17).Prime ∧ (30*t+19).Prime

theorem candidate_of_residues {n q r : ℕ} (hn : Odd n) (hlt : 2*q < n)
    (hr : r.Prime) (hr10 : r % 10 = 1) (hq : q.Prime) (hq30 : q % 30 = 13)
    (heq : 2*q ≡ n [MOD r]) : (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  let u := n - 2*q
  have hud : r ∣ u := heq.dvd'
  have h10 : 10 ∣ r.totient := by
    rw [Nat.totient_prime hr, Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨k, hk⟩ := h10.trans (Nat.totient_dvd_of_dvd hud)
  refine ⟨hq, ?_, u, ?_, ?_, ?_⟩
  · rw [Nat.odd_iff]; omega
  · obtain ⟨a, ha⟩ := hn
    rw [Nat.odd_iff]; dsimp [u]; omega
  · dsimp [u]; omega
  · rw [hk, Nat.totient_prime hq]; omega

/-- For a concrete modulus, a small table of prime offsets gives a uniform
threshold of 50000. The entry at index zero is unused. -/
private theorem candidate_from_table {r n : ℕ} (hr : r.Prime) (hr10 : r % 10 = 1)
    (qs : List ℕ)
    (cert : ∀ i : Fin r, i.val ≠ 0 → let q := qs[i.val]?.getD 0
      2 ≤ q ∧ (∀ d : Fin 160, 2 ≤ d.val → d.val < q → q % d.val ≠ 0) ∧
      q % 30 = 13 ∧ 2*q ≤ 50000 ∧ (2*q) % r = i.val)
    (hn : 50000 < n) (ho : Odd n) (hnd : ¬ r ∣ n) : ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  let i : Fin r := ⟨n % r, Nat.mod_lt _ hr.pos⟩
  have hi : i.val ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨hq2, hdiv, h30, hlt, heq⟩ := cert i hi
  let q := qs[i.val]?.getD 0
  have hs : q.sqrt < 160 := Nat.sqrt_lt.mpr (by dsimp [q]; omega)
  have hp : q.Prime := Nat.prime_def_le_sqrt.mpr ⟨hq2, fun d hd hds h =>
    hdiv ⟨d, lt_of_le_of_lt hds hs⟩ hd
      (lt_of_le_of_lt hds (Nat.sqrt_lt_self hq2)) (Nat.mod_eq_zero_of_dvd h)⟩
  exact ⟨_, candidate_of_residues ho (lt_of_le_of_lt hlt hn) hr hr10 hp h30 heq⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem cover11 {n : ℕ} (hn : 50000 < n) (ho : Odd n) (h : ¬ 11 ∣ n) :
    ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  apply candidate_from_table (r := 11) (by decide) (by decide)
    [0, 193, 463, 73, 13, 283, 223, 163, 103, 43, 313] _ hn ho h
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem cover31 {n : ℕ} (hn : 50000 < n) (ho : Odd n) (h : ¬ 31 ∣ n) :
    ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  apply candidate_from_table (r := 31) (by decide) (by decide)
    [0, 853, 373, 823, 2203, 1723, 313, 1693, 283, 733, 2113, 4423, 223,
     673, 193, 643, 163, 613, 1063, 3373, 103, 1483, 73, 523, 43, 1423,
     13, 463, 5563, 433, 883] _ hn ho h
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem cover41 {n : ℕ} (hn : 50000 < n) (ho : Odd n) (h : ¬ 41 ∣ n) :
    ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  apply candidate_from_table (r := 41) (by decide) (by decide)
    [0, 103, 1723, 883, 43, 433, 823, 1213, 373, 1993, 1153, 313, 1933,
     1093, 1483, 643, 1033, 193, 4273, 2203, 2593, 523, 2143, 73, 463, 853,
     13, 4093, 3253, 3643, 2803, 733, 1123, 283, 673, 1063, 223, 613, 3463,
     163, 1783] _ hn ho h
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem cover61 {n : ℕ} (hn : 50000 < n) (ho : Odd n) (h : ¬ 61 ∣ n) :
    ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  apply candidate_from_table (r := 61) (by decide) (by decide)
    [0, 2593, 733, 4363, 673, 643, 613, 4243, 2383, 523, 4153, 463, 433,
     7723, 373, 4003, 313, 283, 2083, 223, 193, 163, 3793, 103, 73, 43,
     13, 3643, 1783, 1753, 1723, 1693, 1663, 3463, 3433, 5233, 1543, 3343, 1483,
     1453, 1423, 6883, 5023, 3163, 1303, 4933, 4903, 1213, 6673, 1153, 1123, 1093,
     1063, 1033, 2833, 2803, 4603, 8233, 883, 853, 823] _ hn ho h
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem cover71 {n : ℕ} (hn : 50000 < n) (ho : Odd n) (h : ¬ 71 ∣ n) :
    ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  apply candidate_from_table (r := 71) (by decide) (by decide)
    [0, 3373, 853, 463, 73, 3943, 1423, 1033, 643, 2383, 1993, 3733, 1213,
     823, 433, 43, 1783, 5653, 7393, 613, 223, 4093, 7963, 3313, 11443, 4663,
     13, 1753, 5623, 5233, 2713, 193, 1933, 1543, 1153, 5023, 373, 2113, 1723,
     3463, 7333, 2683, 163, 6163, 3643, 1123, 733, 2473, 2083, 1693, 1303, 9433,
     523, 21433, 1873, 1483, 1093, 2833, 313, 2053, 1663, 11923, 883, 6883, 103,
     8233, 1453, 1063, 673, 283, 4153] _ hn ho h
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem cover101 {n : ℕ} (hn : 50000 < n) (ho : Odd n) (h : ¬ 101 ∣ n) :
    ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  apply candidate_from_table (r := 101) (by decide) (by decide)
    [0, 9343, 1213, 8233, 103, 1063, 11113, 9043, 3943, 1873, 2833, 3793, 1723,
     2683, 613, 4603, 5563, 463, 1423, 2383, 313, 7333, 8293, 163, 1123, 2083,
     13, 4003, 1933, 5923, 823, 1783, 8803, 673, 4663, 2593, 523, 1483, 14563,
     373, 4363, 2293, 223, 7243, 2143, 73, 1033, 1993, 2953, 883, 13963, 2803,
     733, 1693, 5683, 3613, 1543, 2503, 433, 4423, 11443, 283, 4273, 2203, 3163,
     1093, 2053, 6043, 13063, 4933, 8923, 3823, 1753, 2713, 643, 13723, 8623, 6553,
     1453, 5443, 3373, 1303, 11353, 193, 1153, 2113, 43, 10093, 4993, 5953, 853,
     7873, 11863, 3733, 1663, 5653, 3583, 7573, 2473, 3433, 10453] _ hn ho h
  decide +kernel

/-- All odd inputs above the cutoff are covered outside one progression. -/
theorem concrete_candidates {n : ℕ} (hn : 50000 < n) (ho : Odd n)
    (h : ¬ 6115722811 ∣ n) : ∃ q : ℕ, (q.Prime ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ u + 2*q = n ∧ (3*u.totient + q.totient) % 30 = 12) := by
  by_contra hno
  have d11 : 11 ∣ n := Classical.byContradiction fun hd => hno (cover11 hn ho hd)
  have d31 : 31 ∣ n := Classical.byContradiction fun hd => hno (cover31 hn ho hd)
  have d41 : 41 ∣ n := Classical.byContradiction fun hd => hno (cover41 hn ho hd)
  have d61 : 61 ∣ n := Classical.byContradiction fun hd => hno (cover61 hn ho hd)
  have d71 : 71 ∣ n := Classical.byContradiction fun hd => hno (cover71 hn ho hd)
  have d101 : 101 ∣ n := Classical.byContradiction fun hd => hno (cover101 hn ho hd)
  have d341 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 11 31) d11 d31
  have d13981 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 341 41) d341 d41
  have d852841 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 13981 61) d13981 d61
  have d60551711 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 852841 71) d852841 d71
  have d6115722811 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 60551711 101) d60551711 d101
  exact h d6115722811


theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1_H2_R1.H1 := by
  intro exceptional primes n hn ho
  have supply : ∃ t : ℕ, ∃ u v e : ℕ, Odd u ∧ Odd v ∧ u + 2^(e+1)*v = n ∧
      (3*u.totient + 2^e*v.totient = 30*t+12 ∨
       3*(2^e*v.totient) + u.totient = 30*t+12) := by
    by_cases h : 6115722811 ∣ n
    · exact exceptional n hn ho h
    · obtain ⟨q, _, hq, u, hu, heq, hmod⟩ := concrete_candidates hn ho h
      refine ⟨(3*u.totient + q.totient)/30, u, q, 0, hu, hq, ?_, Or.inl ?_⟩
      · simpa using heq
      · simp only [pow_zero, one_mul]; omega
  obtain ⟨t, ⟨u, v, e, hu, hv, heq, hs⟩, hp⟩ := primes n hn ho supply
  refine ⟨u, v, e, hu, hv, heq, ?_⟩
  rcases hs with h | h
  · exact Or.inl ⟨t, h, hp⟩
  · exact Or.inr ⟨t, h, hp⟩

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1
