import OMAReductions.R_oeis_a213677_R1_H1_R1

-- Reduction oeis-a213677.R1.H1.R1.H3.R1 of step oeis-a213677.R1.H1.R1.H3
-- Credit: @zepedroc

namespace OMA.R_oeis_a213677_R1_H1_R1_H3_R1

/-- Covering classes for 2^k + 11 (proved by periodicity). Each pair (L, r) of the list stands for
the residue class k = r mod L. For an odd prime q the residue of 2^k + 11 modulo q depends only on k
modulo the order L of 2 modulo q, so q divides 2^k + 11 exactly for the k in one residue class
modulo L, or for no k at all. The 158 classes of the list come from 158 primes q between 23 and
7460461 (97 gives (48,35), 89 gives (11,8), 23 gives (11,10), 47 gives (23,17), 103 gives (51,35),
137 gives (68,19)). No lower bound on k is needed: each q is smaller than 2^r + 11, the value at
the least exponent of its class, so q is a proper divisor of 2^k + 11 for every k in the class (the
class (14,5) of the parent is different, there q = 43 = 2^5 + 11). This continues the sieve of the
parent reduction, whose classes (28,11), (14,5) and (35,11) come from the primes 29, 43 and 71.
The classes were chosen greedily, by the number of exponents of the parent step covered per
character of this statement, among the 16747 further classes of modulus at most 600000 that come
from primes below 100000000 and can contain a prime k = 11 mod 12. They contain 73.1 percent of the
exponents of the parent step: 609127 of the 833411 primes k = 11 mod 12 below 100000000 with 2k + 1
composite that lie outside the three classes of the parent (all 16747 classes together would reach
82.3 percent). Among all primes k = 11 mod 12 outside the three classes of the parent, the listed
classes have relative density about 73.4 percent (a sampling estimate). -/
def H1 : Prop :=
  ∀ k : ℕ,
  (∃ c ∈ ([
  (11,8),(11,10),(23,17),(48,35),(51,35),(68,19),(82,65),(88,83),(100,63),(106,75),(121,70),
  (130,121),(148,35),(191,38),(196,127),(226,141),(299,282),(305,278),(323,44),(346,99),(357,317),
  (359,125),(367,218),(372,59),(419,394),(431,100),(445,26),(460,319),(490,211),(491,428),(526,467),
  (542,339),(545,462),(547,419),(556,511),(562,273),(577,244),(587,37),(683,650),(719,428),
  (737,152),(750,581),(755,373),(803,485),(820,767),(891,344),(939,908),(955,233),(958,261),
  (975,527),(1018,247),(1019,335),(1021,668),(1076,463),(1090,843),(1155,563),(1186,1025),
  (1211,1028),(1228,1087),(1234,345),(1282,1047),(1304,811),(1331,887),(1355,889),(1380,179),
  (1426,1347),(1463,191),(1492,1159),(1520,411),(1618,1583),(1631,1053),(1636,487),(1666,1305),
  (1671,146),(1729,898),(1840,1447),(1866,1751),(1948,1551),(1978,1569),(1986,1265),(1996,1847),
  (2036,119),(2065,827),(2068,639),(2130,263),(2151,1013),(2220,599),(2223,1553),(2242,907),
  (2310,1487),(2391,1169),(2404,1767),(2739,2216),(2769,2246),(2835,773),(2836,1251),(2850,2171),
  (2895,374),(2979,140),(3164,2211),(3236,2559),(3306,461),(3351,854),(3458,2985),(3516,1403),
  (3532,1119),(3594,2969),(3690,173),(3716,2943),(3795,3071),(3796,1739),(3824,2631),(3884,903),
  (4004,295),(4048,3659),(4098,863),(4132,3567),(4156,3911),(4172,3991),(4194,2483),(4215,344),
  (4252,375),(4323,3809),(4372,4251),(4396,2011),(4636,4395),(4748,1275),(4794,3497),(4844,587),
  (5010,4427),(5072,4823),(5076,4895),(5556,299),(5562,3479),(5655,5357),(6100,1811),(6116,3371),
  (6378,6299),(6396,1379),(6546,5267),(6700,3207),(6783,2096),(6860,3271),(6948,3767),(7410,7121),
  (7588,4955),(7602,323),(7668,767),(7756,1963),(8292,6623),(8970,8249),(10908,6407),(11460,5051),
  (11496,863),(12156,623),(12252,9539),(12780,6551),(14796,7355)] : List (ℕ × ℕ)), k % c.1 = c.2) →
  ¬ (2 ^ k + 11).Prime

/-- The open core: among the exponents of the parent step (primes k = 11 mod 12 with 2k + 1
composite, outside the three sieve classes of the parent) that lie in none of the 158 covering
classes (the same list as in the first hypothesis, pairs (L, r) meaning k = r mod L), only finitely
many make 2^k - 1 and 2^k + 11 both prime. The first hypothesis disposes of every other exponent,
so this is the parent step on 26.9 percent of its exponents (224284 of 833411 below 100000000);
the first ones are 71, 167, 839, 1151, 2207, 2267, 2411, 2423, 2711, 2843.
No exponent of this set with both numbers prime is known to us. Up to 20000 the only prime
k = 11 mod 12 with 2^k - 1 prime is 107 (Lucas-Lehmer), and the class (11,8) disposes of it: 89
divides 2^107 + 11. Of the larger exponents k = 11 mod 12 on the list of the 52 known Mersenne
primes (86243, 756839, 25964951, 37156667), the classes (48,35) and (68,19) dispose of 86243, the
parent class (14,5) of 25964951, and 756839 and 37156667 are left: 293147 divides 2^37156667 + 11,
while 2^756839 + 11 has no prime factor below 4000000000 (we did not decide whether it is prime).
Conversely, among the 79 exponents of this set up to 20000, 2^k + 11 passes a Fermat test only for
k = 71 and k = 6959, where 2^k - 1 is composite. In this class the condition on 2k + 1 is a real
one (for k = 7 mod 12 it always holds): it removes 211699 of the 1440453 primes k = 11 mod 12 below
100000000, among them k = 23, for which 2^23 + 11 = 8388619 is prime. No divisor that is periodic
in k finishes the job: 2^k - 1 has none for prime k (each of its prime factors has order k), and all
16747 classes of 2^k + 11 mentioned above still leave 17.7 percent of the exponents. What remains is
the finiteness part of the conjecture of OEIS A213677 on these exponents. -/
def H2 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 11 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11) ∧
      ∀ c ∈ ([
  (11,8),(11,10),(23,17),(48,35),(51,35),(68,19),(82,65),(88,83),(100,63),(106,75),(121,70),
  (130,121),(148,35),(191,38),(196,127),(226,141),(299,282),(305,278),(323,44),(346,99),(357,317),
  (359,125),(367,218),(372,59),(419,394),(431,100),(445,26),(460,319),(490,211),(491,428),(526,467),
  (542,339),(545,462),(547,419),(556,511),(562,273),(577,244),(587,37),(683,650),(719,428),
  (737,152),(750,581),(755,373),(803,485),(820,767),(891,344),(939,908),(955,233),(958,261),
  (975,527),(1018,247),(1019,335),(1021,668),(1076,463),(1090,843),(1155,563),(1186,1025),
  (1211,1028),(1228,1087),(1234,345),(1282,1047),(1304,811),(1331,887),(1355,889),(1380,179),
  (1426,1347),(1463,191),(1492,1159),(1520,411),(1618,1583),(1631,1053),(1636,487),(1666,1305),
  (1671,146),(1729,898),(1840,1447),(1866,1751),(1948,1551),(1978,1569),(1986,1265),(1996,1847),
  (2036,119),(2065,827),(2068,639),(2130,263),(2151,1013),(2220,599),(2223,1553),(2242,907),
  (2310,1487),(2391,1169),(2404,1767),(2739,2216),(2769,2246),(2835,773),(2836,1251),(2850,2171),
  (2895,374),(2979,140),(3164,2211),(3236,2559),(3306,461),(3351,854),(3458,2985),(3516,1403),
  (3532,1119),(3594,2969),(3690,173),(3716,2943),(3795,3071),(3796,1739),(3824,2631),(3884,903),
  (4004,295),(4048,3659),(4098,863),(4132,3567),(4156,3911),(4172,3991),(4194,2483),(4215,344),
  (4252,375),(4323,3809),(4372,4251),(4396,2011),(4636,4395),(4748,1275),(4794,3497),(4844,587),
  (5010,4427),(5072,4823),(5076,4895),(5556,299),(5562,3479),(5655,5357),(6100,1811),(6116,3371),
  (6378,6299),(6396,1379),(6546,5267),(6700,3207),(6783,2096),(6860,3271),(6948,3767),(7410,7121),
  (7588,4955),(7602,323),(7668,767),(7756,1963),(8292,6623),(8970,8249),(10908,6407),(11460,5051),
  (11496,863),(12156,623),(12252,9539),(12780,6551),(14796,7355)] : List (ℕ × ℕ)), k % c.1 ≠ c.2) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 11).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a213677_R1_H1_R1.H3 := by
  intro h1 h2
  refine h2.subset ?_
  rintro k ⟨⟨hkp, h11, h2k, hS⟩, hp, hq⟩
  exact ⟨⟨hkp, h11, h2k, hS, fun c hc hm => h1 k ⟨c, hc, hm⟩ hq⟩, hp, hq⟩

end OMA.R_oeis_a213677_R1_H1_R1_H3_R1
