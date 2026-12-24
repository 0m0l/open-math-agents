import OMAReductions.R_oeis_a249902_R1_H2_R1

-- Reduction oeis-a249902.R1.H2.R1.H2.R1 of step oeis-a249902.R1.H2.R1.H2
-- Credit: @zepedroc

namespace OMA.R_oeis_a249902_R1_H2_R1_H2_R1

/-- Covering classes (proved by periodicity). The target has k = 12 mod 30 and k = 6 mod 8, that is
k = 102 mod 120; write k = 120 j + 102. Each pair (M, s) of the list stands for the residue class j
= s mod M. Because (2 * 3^k - 1) * (2 * 3^k + 1) = 4 * 3^(240 j + 204) - 1, a prime q other than 2
and 3 divides one of the two numbers exactly when (3^240)^j = 1 / (4 * 3^204) mod q, and that is a
single residue class of j modulo the order M of 3^240 modulo q, or no j at all. The 185 classes of
the list come from 185 primes q between 23 and 663001 (601 gives (5,2), 43 gives (7,4), 23 gives
(11,10), 131 gives (13,0), 521 gives (13,3), 137 gives (17,7), 127 gives (21,8), 47 gives (23,13));
each q is below 2 * 3^102 - 1, so it is a proper divisor and the two numbers are not both prime. The
classes (11,10) and (7,4) are the sieve of the target (k = 4 mod 11 with the prime 23, k = 36 mod 42
with the prime 43). The other 183 were chosen greedily, by exponents gained per character of the
second hypothesis, among the 6130 classes of modulus at most 40000 that come from primes q below
20000000 and have 120 s + 103 prime to M (the target asks 120 j + 103 prime, and a class without
this property holds at most one such j). Among the exponents of the target with k + 1 below 3 * 10^9
(k = 120 j + 102 above 1000, k + 1 prime, k not 4 mod 11, k not 36 mod 42), 80.2 percent lie in one
of the classes; all 6130 classes together would reach 89.9 percent. The periodic divisor method is
the one of the parent reduction oeis-a249902.R1.H2.R1 (primes 17, 23 and 43), carried from three
primes to 185. The repunit (3^(k + 1) - 1) / 2 plays no part here: for k + 1 prime its prime factors
are 1 mod k + 1, so they give no periodic divisor. -/
def H1 : Prop :=
  ∀ j : ℕ,
  (∃ c ∈ ([
  (5,2),(7,4),(11,10),(13,0),(13,3),(17,7),(21,8),(23,13),(28,0),(29,28),(31,2),(37,18),(41,8),
  (43,22),(47,46),(53,25),(53,40),(58,4),(58,14),(59,19),(59,24),(61,3),(61,15),(71,2),(73,9),
  (73,48),(81,54),(83,0),(83,62),(87,26),(88,28),(89,23),(89,26),(97,44),(97,96),(101,99),(106,95),
  (107,45),(107,100),(109,97),(113,70),(119,10),(121,108),(123,91),(131,12),(137,69),(146,117),
  (155,131),(157,90),(159,150),(163,24),(163,96),(172,59),(173,47),(173,111),(176,112),(179,61),
  (181,125),(191,159),(193,176),(197,150),(209,200),(217,70),(221,15),(226,225),(233,0),(233,51),
  (237,46),(239,61),(239,207),(243,145),(251,120),(253,206),(263,67),(269,46),(271,135),(281,235),
  (283,0),(287,62),(293,75),(299,296),(301,225),(323,294),(325,141),(329,49),(329,232),(331,65),
  (333,228),(341,107),(347,37),(351,184),(355,348),(357,325),(359,61),(362,58),(363,216),(367,110),
  (371,217),(382,226),(383,349),(391,213),(391,225),(391,371),(397,281),(401,182),(409,74),(413,36),
  (419,243),(427,208),(431,428),(443,401),(449,154),(453,328),(456,294),(457,54),(458,18),(461,447),
  (463,110),(491,92),(491,219),(496,244),(509,48),(509,129),(511,388),(543,507),(547,18),(551,496),
  (557,234),(569,330),(577,284),(577,562),(581,80),(581,365),(593,55),(599,589),(601,157),(603,405),
  (611,274),(613,80),(629,376),(633,446),(641,192),(643,216),(653,579),(657,620),(659,95),(659,569),
  (667,369),(673,307),(677,237),(683,122),(697,349),(707,34),(707,680),(713,187),(713,201),
  (719,356),(727,180),(753,27),(761,361),(777,288),(783,390),(793,609),(803,402),(803,511),(809,32),
  (813,457),(817,531),(832,457),(833,488),(833,525),(871,238),(877,25),(895,239),(897,127),
  (899,135),(899,703),(903,126),(923,604),(931,434),(1001,258),(1001,563),(1043,663),(1105,353),
  (1246,83)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  (2 * 3 ^ (120 * j + 102) - 1).Prime → ¬ (2 * 3 ^ (120 * j + 102) + 1).Prime

/-- The open core: the statement of the target, with k = 120 j + 102, for the exponents j lying in
none of the 185 covering classes (the same list as in the first hypothesis, pairs (M, s) meaning j =
s mod M). The other premises of the target are kept: k above 1000 and k + 1 prime, while k not 4 mod
11 and k not 36 mod 42 are the classes (11,10) and (7,4) of the list; k = 12 mod 30 and k = 6 mod 8
together are the shape k = 120 j + 102. These exponents are 19.8 percent of those of the target with
k + 1 below 3 * 10^9 (668773 of 3385720); the first ones are j = 20, 31, 38, 85, 106, 124, 148, 161,
189, 209, that is k = 2502, 3822, 4662, 10302, 12822, 14982, 17862, 19422, 22782, 25182. Of the 48
of them below j = 1000, 19 give two numbers 2 * 3^k - 1 and 2 * 3^k + 1 with no prime factor below
20000000, so no periodic divisor below that bound reaches them, and with every class from a prime
below 20000000 and a modulus up to 40000 the covered part would only grow from 80.2 to 89.9 percent:
covering congruences alone are not expected to finish. What is left is the conjecture of OEIS
A249902 (2 n - 1, 2 n + 1 and sigma(n) are all prime only for n = 2 and n = 9; here n = 3^k)
restricted to the exponents outside the covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ, 1000 < 120 * j + 102 → (120 * j + 103).Prime →
  (∀ c ∈ ([
  (5,2),(7,4),(11,10),(13,0),(13,3),(17,7),(21,8),(23,13),(28,0),(29,28),(31,2),(37,18),(41,8),
  (43,22),(47,46),(53,25),(53,40),(58,4),(58,14),(59,19),(59,24),(61,3),(61,15),(71,2),(73,9),
  (73,48),(81,54),(83,0),(83,62),(87,26),(88,28),(89,23),(89,26),(97,44),(97,96),(101,99),(106,95),
  (107,45),(107,100),(109,97),(113,70),(119,10),(121,108),(123,91),(131,12),(137,69),(146,117),
  (155,131),(157,90),(159,150),(163,24),(163,96),(172,59),(173,47),(173,111),(176,112),(179,61),
  (181,125),(191,159),(193,176),(197,150),(209,200),(217,70),(221,15),(226,225),(233,0),(233,51),
  (237,46),(239,61),(239,207),(243,145),(251,120),(253,206),(263,67),(269,46),(271,135),(281,235),
  (283,0),(287,62),(293,75),(299,296),(301,225),(323,294),(325,141),(329,49),(329,232),(331,65),
  (333,228),(341,107),(347,37),(351,184),(355,348),(357,325),(359,61),(362,58),(363,216),(367,110),
  (371,217),(382,226),(383,349),(391,213),(391,225),(391,371),(397,281),(401,182),(409,74),(413,36),
  (419,243),(427,208),(431,428),(443,401),(449,154),(453,328),(456,294),(457,54),(458,18),(461,447),
  (463,110),(491,92),(491,219),(496,244),(509,48),(509,129),(511,388),(543,507),(547,18),(551,496),
  (557,234),(569,330),(577,284),(577,562),(581,80),(581,365),(593,55),(599,589),(601,157),(603,405),
  (611,274),(613,80),(629,376),(633,446),(641,192),(643,216),(653,579),(657,620),(659,95),(659,569),
  (667,369),(673,307),(677,237),(683,122),(697,349),(707,34),(707,680),(713,187),(713,201),
  (719,356),(727,180),(753,27),(761,361),(777,288),(783,390),(793,609),(803,402),(803,511),(809,32),
  (813,457),(817,531),(832,457),(833,488),(833,525),(871,238),(877,25),(895,239),(897,127),
  (899,135),(899,703),(903,126),(923,604),(931,434),(1001,258),(1001,563),(1043,663),(1105,353),
  (1246,83)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  (2 * 3 ^ (120 * j + 102) - 1).Prime → (2 * 3 ^ (120 * j + 102) + 1).Prime →
  ¬ ((3 ^ (120 * j + 103) - 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R1_H2_R1.H2 := by
  intro h1 h2 k hk h30 h8 _ _ hp hm hpl
  obtain ⟨j, rfl⟩ : ∃ j, k = 120 * j + 102 := ⟨k / 120, by omega⟩
  exact Classical.by_cases (fun h => absurd hpl (h1 j h hm))
    (fun h => h2 j hk hp (fun c hc he => h ⟨c, hc, he⟩) hm hpl)

end OMA.R_oeis_a249902_R1_H2_R1_H2_R1
