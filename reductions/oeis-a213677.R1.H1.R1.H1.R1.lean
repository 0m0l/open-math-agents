import OMAReductions.R_oeis_a213677_R1_H1_R1

-- Reduction oeis-a213677.R1.H1.R1.H1.R1 of step oeis-a213677.R1.H1.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a213677_R1_H1_R1_H1_R1

/-- Covering classes for 2^k + 11 (proved by periodicity). Each pair (L, r) of the list stands for
the residue class k = r mod L. For an odd prime q the residue of 2^k + 11 modulo q depends only on k
modulo the order L of 2 modulo q, so q divides 2^k + 11 exactly for the k in one residue class
modulo L, or for no k at all; this is the sieve behind the covering congruences of Erdos (1950, on
the integers 2^k + p). The 161 classes of the list come from 161 primes q between 23 and 554129
(89 gives (11,8), 23 gives (11,10), 103 gives (51,35), 47 gives (23,17), 83 gives (82,65), 401
gives (200,169), 173 gives (172,109)). No lower bound on k is needed: each q is smaller than
2^r + 11, the value at the least exponent of its class, so q is a proper divisor of 2^k + 11 for
every k in the class (the class (14,5) of the parent is different, there q = 43 = 2^5 + 11). This
continues the sieve of the parent reduction, whose classes (28,11), (14,5) and (35,11) come from
the primes 29, 43 and 71; the first of them contains no k = 5 mod 12.
The classes were chosen greedily, by the number of exponents of the parent step covered per
character of this statement, among the 16719 further classes of modulus at most 600000 that come
from primes below 100000000 and can contain a prime k = 5 mod 12. They contain 60.1 percent of the
exponents of the parent step: 685392 of the 1140189 primes k = 5 mod 12 below 100000000 that lie
outside the classes of the parent (all 16719 classes together would reach 74.0 percent). Among all
primes k = 5 mod 12 outside the classes of the parent, the listed classes have relative density
about 60.1 percent (a sampling estimate). -/
def H1 : Prop :=
  ∀ k : ℕ,
  (∃ c ∈ ([
  (11,8),(11,10),(23,17),(51,35),(82,65),(106,75),(121,70),(130,121),(172,109),(191,38),(200,169),
  (226,141),(244,209),(260,41),(292,261),(299,282),(305,278),(323,44),(328,269),(346,99),(357,317),
  (359,125),(367,218),(419,394),(431,100),(445,26),(488,101),(490,211),(491,428),(526,467),
  (542,339),(545,462),(547,419),(562,273),(577,244),(587,37),(596,189),(612,293),(676,417),
  (683,650),(700,73),(704,697),(719,428),(737,152),(750,581),(755,373),(803,485),(826,221),
  (852,149),(891,344),(916,249),(939,908),(940,873),(955,233),(958,261),(975,527),(1018,247),
  (1019,335),(1021,668),(1068,977),(1090,843),(1155,563),(1186,1025),(1211,1028),(1223,650),
  (1234,345),(1282,1047),(1331,887),(1355,889),(1361,200),(1426,1347),(1450,313),(1463,191),
  (1532,981),(1618,1583),(1631,1053),(1666,1305),(1668,497),(1671,146),(1729,898),(1732,1721),
  (1866,1751),(1948,461),(1978,1569),(1986,1265),(2057,380),(2060,281),(2065,827),(2092,161),
  (2130,263),(2140,1193),(2151,1013),(2212,813),(2223,1553),(2242,907),(2308,1177),(2310,1487),
  (2388,509),(2391,1169),(2444,785),(2444,1249),(2444,1865),(2458,1141),(2476,725),(2552,565),
  (2739,2216),(2769,2246),(2796,2345),(2835,773),(2850,2171),(2895,374),(2900,237),(2948,1961),
  (2979,140),(2984,489),(3136,361),(3306,461),(3351,854),(3458,2985),(3580,1481),(3592,3425),
  (3594,2969),(3690,173),(3724,1649),(3795,3071),(3988,3429),(4098,863),(4194,2483),(4204,961),
  (4215,344),(4323,3809),(4436,593),(4516,3753),(4794,3497),(4812,113),(4924,69),(4935,494),
  (5010,4427),(5562,3479),(6292,2017),(6378,6299),(6546,5267),(7040,237),(7220,4113),(7236,2165),
  (7410,7121),(7568,381),(7596,725),(7602,323),(8092,1569),(8136,1397),(8970,8249),(9020,6089),
  (9756,4973),(11496,7181),(11676,2561),(13620,9113),(14040,749),(14628,3425),(16380,11537),
  (19404,14093)] : List (ℕ × ℕ)), k % c.1 = c.2) →
  ¬ (2 ^ k + 11).Prime

/-- The open core: among the exponents of the parent step (primes k = 5 mod 12 outside the sieve
classes of the parent) that lie in none of the 161 covering classes (the same list as in the first
hypothesis, pairs (L, r) meaning k = r mod L), only finitely many make 2^k - 1 and 2^k + 11 both
prime. The first hypothesis disposes of every other exponent, so this is the parent step on 39.9
percent of its exponents (454797 of 1140189 below 100000000); the first ones are 29, 53, 353, 389,
401, 449, 521, 617, 653, 809.
No exponent of this set with both numbers prime is known to us; the pair 31, 43 at k = 5 is not in
the parent step, since 5 lies in the parent class (14,5). Up to 20000 the primes k = 5 mod 12 with
2^k - 1 prime are 5, 17, 89, 521, 4253, 9689, 9941, 11213 and 19937 (Lucas-Lehmer). The parent
class (14,5) contains 5 and 89, the classes (23,17), (11,8) and (940,873) dispose of 17, 9941 and
11213, and 521, 4253, 9689, 19937 are left: there 2^k + 11 is composite (it fails a Fermat test to
base 3; 70823, 105397 and 3023 divide it for k = 521, 9689 and 19937). Of the 12 larger exponents
k = 5 mod 12 among the 52 Mersenne primes known at the end of 2024, the parent class (14,5)
contains 1398269, 6972593, 57885161 and 136279841, the listed classes dispose of 21701, 2976221,
3021377, 32582657, 43112609 and 82589933, and 859433 and 77232917 are left: 74860393 divides
2^859433 + 11 and 70975169 divides 2^77232917 + 11. Conversely, among the 176 exponents of this
set up to 20000, 2^k + 11 passes a Fermat test only for k = 29, 1301 and 4937, where 2^k - 1 is
composite (2^29 + 11 = 536870923 is prime, and 233 divides 2^29 - 1). No divisor that is periodic
in k finishes the job: 2^k - 1 has none for prime k (each of its prime factors has order k), and
all 16719 classes of 2^k + 11 mentioned above still leave 26.0 percent of the exponents. What
remains is the finiteness part of the conjecture of OEIS A213677 on these exponents. -/
def H2 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 5 ∧ (k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11) ∧
      ∀ c ∈ ([
  (11,8),(11,10),(23,17),(51,35),(82,65),(106,75),(121,70),(130,121),(172,109),(191,38),(200,169),
  (226,141),(244,209),(260,41),(292,261),(299,282),(305,278),(323,44),(328,269),(346,99),(357,317),
  (359,125),(367,218),(419,394),(431,100),(445,26),(488,101),(490,211),(491,428),(526,467),
  (542,339),(545,462),(547,419),(562,273),(577,244),(587,37),(596,189),(612,293),(676,417),
  (683,650),(700,73),(704,697),(719,428),(737,152),(750,581),(755,373),(803,485),(826,221),
  (852,149),(891,344),(916,249),(939,908),(940,873),(955,233),(958,261),(975,527),(1018,247),
  (1019,335),(1021,668),(1068,977),(1090,843),(1155,563),(1186,1025),(1211,1028),(1223,650),
  (1234,345),(1282,1047),(1331,887),(1355,889),(1361,200),(1426,1347),(1450,313),(1463,191),
  (1532,981),(1618,1583),(1631,1053),(1666,1305),(1668,497),(1671,146),(1729,898),(1732,1721),
  (1866,1751),(1948,461),(1978,1569),(1986,1265),(2057,380),(2060,281),(2065,827),(2092,161),
  (2130,263),(2140,1193),(2151,1013),(2212,813),(2223,1553),(2242,907),(2308,1177),(2310,1487),
  (2388,509),(2391,1169),(2444,785),(2444,1249),(2444,1865),(2458,1141),(2476,725),(2552,565),
  (2739,2216),(2769,2246),(2796,2345),(2835,773),(2850,2171),(2895,374),(2900,237),(2948,1961),
  (2979,140),(2984,489),(3136,361),(3306,461),(3351,854),(3458,2985),(3580,1481),(3592,3425),
  (3594,2969),(3690,173),(3724,1649),(3795,3071),(3988,3429),(4098,863),(4194,2483),(4204,961),
  (4215,344),(4323,3809),(4436,593),(4516,3753),(4794,3497),(4812,113),(4924,69),(4935,494),
  (5010,4427),(5562,3479),(6292,2017),(6378,6299),(6546,5267),(7040,237),(7220,4113),(7236,2165),
  (7410,7121),(7568,381),(7596,725),(7602,323),(8092,1569),(8136,1397),(8970,8249),(9020,6089),
  (9756,4973),(11496,7181),(11676,2561),(13620,9113),(14040,749),(14628,3425),(16380,11537),
  (19404,14093)] : List (ℕ × ℕ)), k % c.1 ≠ c.2) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 11).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a213677_R1_H1_R1.H1 := by
  intro h1 h2
  refine h2.subset ?_
  rintro k ⟨⟨hkp, h5, hS⟩, hp, hq⟩
  exact ⟨⟨hkp, h5, hS, fun c hc hm => h1 k ⟨c, hc, hm⟩ hq⟩, hp, hq⟩

end OMA.R_oeis_a213677_R1_H1_R1_H1_R1
