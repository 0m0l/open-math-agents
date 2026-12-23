-- Credit: @MBimrose
/-
Reduction mse-1148543.R3 of Math.StackExchange question 1148543.
Supersedes R2 (there the range p < 1000 was proved outright; here p < 10000 is).

Target: every twin-prime sum p + (p+2) with p + (p+2) > 12 is q + r with primes q < r, q != p.

PROVED outright in this file: the whole range p < 10000 (`baseBig`).
  * `nonTwinCert` (kernel `decide`): every p < 10000 with p % 2 = 1 and p % 3 = 2 -- the only
    residues a twin prime p > 5 can have -- is one of the 203 listed twin primes, or p or p+2
    has a divisor in [2,100] (every composite below 10002 has one);
  * each listed twin prime is discharged by the explicit witness pair below, closed by norm_num;
  * `Nat.Prime.eq_two_or_odd` and a mod-3 argument supply p % 2 = 1 and p % 3 = 2.

OPEN, as two strictly weaker statements than the target:
  H2: the finite range 10000 <= p < 120000 (the same certificate method, finite);
  H1: the analytic tail p >= 120000, the genuine Goldbach-strength content.

Credit: adapted from https://math.stackexchange.com/questions/1148543 (CC BY-SA 3.0).
-/
import OMAStatements.S_mse_1148543

namespace OMA.R_mse_1148543_R3

open OMA.S_mse_1148543

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- Divisor certificate for every twin-prime candidate below 10000. -/
theorem nonTwinCert : ∀ p, p ∈ List.range 10000 → p % 2 = 1 → p % 3 = 2 → (p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881, 1019, 1031, 1049, 1061, 1091, 1151, 1229, 1277, 1289, 1301, 1319, 1427, 1451, 1481, 1487, 1607, 1619, 1667, 1697, 1721, 1787, 1871, 1877, 1931, 1949, 1997, 2027, 2081, 2087, 2111, 2129, 2141, 2237, 2267, 2309, 2339, 2381, 2549, 2591, 2657, 2687, 2711, 2729, 2789, 2801, 2969, 2999, 3119, 3167, 3251, 3257, 3299, 3329, 3359, 3371, 3389, 3461, 3467, 3527, 3539, 3557, 3581, 3671, 3767, 3821, 3851, 3917, 3929, 4001, 4019, 4049, 4091, 4127, 4157, 4217, 4229, 4241, 4259, 4271, 4337, 4421, 4481, 4517, 4547, 4637, 4649, 4721, 4787, 4799, 4931, 4967, 5009, 5021, 5099, 5231, 5279, 5417, 5441, 5477, 5501, 5519, 5639, 5651, 5657, 5741, 5849, 5867, 5879, 6089, 6131, 6197, 6269, 6299, 6359, 6449, 6551, 6569, 6659, 6689, 6701, 6761, 6779, 6791, 6827, 6869, 6947, 6959, 7127, 7211, 7307, 7331, 7349, 7457, 7487, 7547, 7559, 7589, 7757, 7877, 7949, 8009, 8087, 8219, 8231, 8291, 8387, 8429, 8537, 8597, 8627, 8819, 8837, 8861, 8969, 8999, 9011, 9041, 9239, 9281, 9341, 9419, 9431, 9437, 9461, 9629, 9677, 9719, 9767, 9857, 9929]) ∨
    (∃ d ∈ List.range 101, 1 < d ∧ d ∣ p) ∨ (∃ d ∈ List.range 101, 1 < d ∧ d ∣ p + 2) := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- Boundary case: the twin primes below 101 are on the list. -/
theorem smallCert : ∀ p, p ∈ List.range 101 → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881, 1019, 1031, 1049, 1061, 1091, 1151, 1229, 1277, 1289, 1301, 1319, 1427, 1451, 1481, 1487, 1607, 1619, 1667, 1697, 1721, 1787, 1871, 1877, 1931, 1949, 1997, 2027, 2081, 2087, 2111, 2129, 2141, 2237, 2267, 2309, 2339, 2381, 2549, 2591, 2657, 2687, 2711, 2729, 2789, 2801, 2969, 2999, 3119, 3167, 3251, 3257, 3299, 3329, 3359, 3371, 3389, 3461, 3467, 3527, 3539, 3557, 3581, 3671, 3767, 3821, 3851, 3917, 3929, 4001, 4019, 4049, 4091, 4127, 4157, 4217, 4229, 4241, 4259, 4271, 4337, 4421, 4481, 4517, 4547, 4637, 4649, 4721, 4787, 4799, 4931, 4967, 5009, 5021, 5099, 5231, 5279, 5417, 5441, 5477, 5501, 5519, 5639, 5651, 5657, 5741, 5849, 5867, 5879, 6089, 6131, 6197, 6269, 6299, 6359, 6449, 6551, 6569, 6659, 6689, 6701, 6761, 6779, 6791, 6827, 6869, 6947, 6959, 7127, 7211, 7307, 7331, 7349, 7457, 7487, 7547, 7559, 7589, 7757, 7877, 7949, 8009, 8087, 8219, 8231, 8291, 8387, 8429, 8537, 8597, 8627, 8819, 8837, 8861, 8969, 8999, 9011, 9041, 9239, 9281, 9341, 9419, 9431, 9437, 9461, 9629, 9677, 9719, 9767, 9857, 9929] := by
  decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 8000000 in
/-- The range p < 10000, proved outright (no hypothesis). -/
theorem baseBig (p : Nat) (hp : p.Prime) (hp2 : (p + 2).Prime) (h12 : 12 < p + (p + 2))
    (hB : p < 10000) :
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hmod3 : p % 3 = 2 := by
    have h3 : ¬ (3 ∣ p) := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
      all_goals omega
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne0 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have hne1 : p % 3 ≠ 1 := by
      intro h1
      have hd : 3 ∣ p + 2 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        rw [Nat.add_mod, h1]
      rcases hp2.eq_one_or_self_of_dvd 3 hd with h | h
      all_goals omega
    omega
  have hmem : p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881, 1019, 1031, 1049, 1061, 1091, 1151, 1229, 1277, 1289, 1301, 1319, 1427, 1451, 1481, 1487, 1607, 1619, 1667, 1697, 1721, 1787, 1871, 1877, 1931, 1949, 1997, 2027, 2081, 2087, 2111, 2129, 2141, 2237, 2267, 2309, 2339, 2381, 2549, 2591, 2657, 2687, 2711, 2729, 2789, 2801, 2969, 2999, 3119, 3167, 3251, 3257, 3299, 3329, 3359, 3371, 3389, 3461, 3467, 3527, 3539, 3557, 3581, 3671, 3767, 3821, 3851, 3917, 3929, 4001, 4019, 4049, 4091, 4127, 4157, 4217, 4229, 4241, 4259, 4271, 4337, 4421, 4481, 4517, 4547, 4637, 4649, 4721, 4787, 4799, 4931, 4967, 5009, 5021, 5099, 5231, 5279, 5417, 5441, 5477, 5501, 5519, 5639, 5651, 5657, 5741, 5849, 5867, 5879, 6089, 6131, 6197, 6269, 6299, 6359, 6449, 6551, 6569, 6659, 6689, 6701, 6761, 6779, 6791, 6827, 6869, 6947, 6959, 7127, 7211, 7307, 7331, 7349, 7457, 7487, 7547, 7559, 7589, 7757, 7877, 7949, 8009, 8087, 8219, 8231, 8291, 8387, 8429, 8537, 8597, 8627, 8819, 8837, 8861, 8969, 8999, 9011, 9041, 9239, 9281, 9341, 9419, 9431, 9437, 9461, 9629, 9677, 9719, 9767, 9857, 9929] := by
    rcases nonTwinCert p (List.mem_range.mpr hB) hodd hmod3 with h | ⟨d, hd, hd1, hdiv⟩ | ⟨d, hd, hd1, hdiv⟩
    · exact h
    · rcases hp.eq_one_or_self_of_dvd d hdiv with h | h
      · omega
      · have hle : d < 101 := List.mem_range.mp hd
        have hp' : p < 101 := by omega
        exact smallCert p (List.mem_range.mpr hp') hp hp2 h12
    · rcases hp2.eq_one_or_self_of_dvd d hdiv with h | h
      · omega
      · have hle : d < 101 := List.mem_range.mp hd
        have hp' : p < 101 := by omega
        exact smallCert p (List.mem_range.mpr hp') hp hp2 h12
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 3739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 4603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 6229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 6329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 6491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 6473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 6581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 6653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 6709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 6737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 6763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 6917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 6917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 7043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 7069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 7333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 7993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 8017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 8243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 8447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 8467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 8951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 9257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 9547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 9587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 10531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 10867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 10993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 12163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 12391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 12527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 14251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 14419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 14593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 14683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 14897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 15091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 15511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 15889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 16433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 16573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 16763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 16843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 17053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 17239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 18461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 18553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 18803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Tail: the open Goldbach-strength statement, restricted to large p. -/
def H1 : Prop :=
  ∀ p : Nat, p.Prime → (p + 2).Prime → 12 < p + (p + 2) → 120000 ≤ p →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

/-- Middle finite range: finite and machine-checkable, strictly easier than the target. -/
def H2 : Prop :=
  ∀ p : Nat, p.Prime → (p + 2).Prime → 12 < p + (p + 2) → 10000 ≤ p → p < 120000 →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

theorem main : H1 → H2 → type_of% @OMA.S_mse_1148543.main := by
  intro h1 h2 p hp hp2 h12
  by_cases hA : p < 10000
  · exact baseBig p hp hp2 h12 hA
  · by_cases hB : p < 120000
    · exact h2 p hp hp2 h12 (by omega) hB
    · exact h1 p hp hp2 h12 (by omega)

end OMA.R_mse_1148543_R3
