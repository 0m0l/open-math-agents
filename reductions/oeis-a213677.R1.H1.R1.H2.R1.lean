import OMAReductions.R_oeis_a213677_R1_H1_R1

-- Reduction oeis-a213677.R1.H1.R1.H2.R1 of step oeis-a213677.R1.H1.R1.H2
-- Credit: @zepedroc

namespace OMA.R_oeis_a213677_R1_H1_R1_H2_R1

/-- Covering classes for 2^k + 11 (proved by periodicity). Each pair (L, r) of the list stands for
the residue class k = r mod L. For an odd prime q the residue of 2^k + 11 modulo q depends only on k
modulo the order L of 2 modulo q, so q divides 2^k + 11 exactly for the k in one residue class
modulo L, or for no k at all. The 158 classes of the list come from 158 primes q between 23 and
1256737 (89 gives (11,8), 23 gives (11,10), 47 gives (23,17), 631 gives (45,13), 137 gives (68,19),
139 gives (138,7)); for k > 20 the prime q is a proper divisor, so 2^k + 11 is composite (a bound is
needed: k = 7 lies in the class (138,7) and 2^7 + 11 = 139 is prime). This continues the sieve of
the parent reduction, whose classes (28,11), (14,5) and (35,11) come from the primes 29, 43 and 71.
The classes were chosen greedily, by the number of exponents of the parent step covered per
character of this statement, among the 16693 classes of modulus at most 600000 that come from primes
below 100000000 and can contain a prime k = 7 mod 12. They contain 67.3 percent of the exponents of
the parent step: 646527 of the 960383 primes k = 7 mod 12 between 20 and 100000000 outside the three
classes of the parent (all 16693 classes together would reach 78.3 percent). -/
def H1 : Prop :=
  ∀ k : ℕ, 20 < k →
  (∃ c ∈ ([
  (11,8),(11,10),(23,17),(45,13),(68,19),(82,65),(88,83),(100,63),(106,75),(121,70),(130,121),
  (138,7),(148,35),(183,25),(191,38),(196,127),(219,178),(226,141),(243,169),(299,282),(305,278),
  (323,44),(346,99),(359,125),(367,218),(419,394),(431,100),(445,26),(460,319),(464,451),(490,211),
  (491,428),(495,313),(519,355),(526,467),(542,339),(545,462),(547,419),(556,511),(562,273),
  (577,244),(587,37),(683,650),(719,428),(737,152),(755,373),(783,481),(786,379),(803,485),
  (820,767),(955,233),(958,261),(1018,247),(1019,335),(1021,668),(1026,721),(1076,463),(1090,843),
  (1186,1025),(1211,1028),(1223,650),(1228,1087),(1234,345),(1282,1047),(1304,811),(1331,887),
  (1355,889),(1361,200),(1376,963),(1426,1347),(1463,191),(1469,1094),(1492,1159),(1520,411),
  (1618,1583),(1631,1053),(1636,487),(1666,1305),(1729,898),(1779,238),(1782,685),(1840,1447),
  (1860,1351),(1863,1441),(1896,1519),(1948,1551),(1978,1569),(1996,1847),(2036,119),(2065,827),
  (2067,205),(2068,639),(2079,709),(2242,907),(2295,889),(2340,2239),(2370,1363),(2404,1767),
  (2682,1615),(2763,1624),(2836,1251),(2919,2614),(3164,2211),(3236,2559),(3458,2985),(3532,1119),
  (3570,2719),(3590,2209),(3642,1873),(3716,2943),(3796,1739),(3824,2631),(3828,475),(3884,903),
  (3950,401),(4004,295),(4020,547),(4048,3659),(4132,3567),(4156,3911),(4172,3991),(4252,375),
  (4372,4251),(4396,2011),(4476,3031),(4506,2047),(4602,4297),(4636,4395),(4844,587),(4926,3823),
  (5044,4759),(5058,1657),(5072,4823),(5144,243),(5308,1811),(5364,1171),(6100,1811),(6116,3371),
  (6564,3967),(6618,6247),(6700,3207),(6860,3271),(7128,1171),(7290,619),(7588,4955),(7756,1963),
  (7932,7039),(8628,1699),(8730,2797),(9180,7147),(9546,727),(10140,6859),(10968,1279),(11196,2767),
  (11460,1987),(12024,9199),(14340,8407),(36036,18115)] : List (ℕ × ℕ)), k % c.1 = c.2) →
  ¬ (2 ^ k + 11).Prime

/-- The open core: among the exponents of the parent step (primes k = 7 mod 12 with 2k + 1
composite, outside the three sieve classes of the parent) that lie in none of the 158 covering
classes (the same list as in the first hypothesis, pairs (L, r) meaning k = r mod L), only finitely
many make 2^k - 1 and 2^k + 11 both prime. The first hypothesis disposes of every other exponent
above 20, so this is the parent step on 32.7 percent of its exponents (313856 of 960383 between 20
and 100000000); the first ones are 31, 79, 139, 199, 751, 883, 1399, 1567, 1879, 2311.
The set is not empty: k = 31 is one of these exponents, and 2^31 - 1 = 2147483647 and
2^31 + 11 = 2147483659 are both prime. Up to 20000 the exponents of the parent step with 2^k - 1
prime are 31, 127 and 4423 (Lucas-Lehmer); the classes (196,127) and (45,13) dispose of 127 and
4423, so 31 is the only one left there. Of the larger known Mersenne exponents k = 7 mod 12 (110503,
216091, 1257787, 20996011, 24036583), the classes (11,8) and (786,379) dispose of 110503 and
20996011, the parent class (28,11) of 24036583, and 216091 and 1257787 are left: 127717 divides
2^1257787 + 11, while 2^216091 + 11 has no prime factor below 50000000. No divisor that is periodic
in k finishes the job: 2^k - 1 has none for prime k (each of its prime factors has order k), and all
16693 classes of 2^k + 11 mentioned above still leave 21.7 percent of the exponents. What remains is
the finiteness part of the conjecture of OEIS A213677 on these exponents. -/
def H2 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 7 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11) ∧
      ∀ c ∈ ([
  (11,8),(11,10),(23,17),(45,13),(68,19),(82,65),(88,83),(100,63),(106,75),(121,70),(130,121),
  (138,7),(148,35),(183,25),(191,38),(196,127),(219,178),(226,141),(243,169),(299,282),(305,278),
  (323,44),(346,99),(359,125),(367,218),(419,394),(431,100),(445,26),(460,319),(464,451),(490,211),
  (491,428),(495,313),(519,355),(526,467),(542,339),(545,462),(547,419),(556,511),(562,273),
  (577,244),(587,37),(683,650),(719,428),(737,152),(755,373),(783,481),(786,379),(803,485),
  (820,767),(955,233),(958,261),(1018,247),(1019,335),(1021,668),(1026,721),(1076,463),(1090,843),
  (1186,1025),(1211,1028),(1223,650),(1228,1087),(1234,345),(1282,1047),(1304,811),(1331,887),
  (1355,889),(1361,200),(1376,963),(1426,1347),(1463,191),(1469,1094),(1492,1159),(1520,411),
  (1618,1583),(1631,1053),(1636,487),(1666,1305),(1729,898),(1779,238),(1782,685),(1840,1447),
  (1860,1351),(1863,1441),(1896,1519),(1948,1551),(1978,1569),(1996,1847),(2036,119),(2065,827),
  (2067,205),(2068,639),(2079,709),(2242,907),(2295,889),(2340,2239),(2370,1363),(2404,1767),
  (2682,1615),(2763,1624),(2836,1251),(2919,2614),(3164,2211),(3236,2559),(3458,2985),(3532,1119),
  (3570,2719),(3590,2209),(3642,1873),(3716,2943),(3796,1739),(3824,2631),(3828,475),(3884,903),
  (3950,401),(4004,295),(4020,547),(4048,3659),(4132,3567),(4156,3911),(4172,3991),(4252,375),
  (4372,4251),(4396,2011),(4476,3031),(4506,2047),(4602,4297),(4636,4395),(4844,587),(4926,3823),
  (5044,4759),(5058,1657),(5072,4823),(5144,243),(5308,1811),(5364,1171),(6100,1811),(6116,3371),
  (6564,3967),(6618,6247),(6700,3207),(6860,3271),(7128,1171),(7290,619),(7588,4955),(7756,1963),
  (7932,7039),(8628,1699),(8730,2797),(9180,7147),(9546,727),(10140,6859),(10968,1279),(11196,2767),
  (11460,1987),(12024,9199),(14340,8407),(36036,18115)] : List (ℕ × ℕ)), k % c.1 ≠ c.2) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 11).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a213677_R1_H1_R1.H2 := by
  intro h1 h2
  refine ((Set.finite_le_nat 20).union h2).subset ?_
  rintro k ⟨⟨hkp, h7, h2k, hS⟩, hp, hq⟩
  by_cases hk : k ≤ 20
  · exact Or.inl hk
  · exact Or.inr ⟨⟨hkp, h7, h2k, hS, fun c hc hm => h1 k (by omega) ⟨c, hc, hm⟩ hq⟩, hp, hq⟩

end OMA.R_oeis_a213677_R1_H1_R1_H2_R1
