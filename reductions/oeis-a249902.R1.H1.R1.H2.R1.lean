import OMAReductions.R_oeis_a249902_R1_H1_R1

-- Reduction oeis-a249902.R1.H1.R1.H2.R1 of step oeis-a249902.R1.H1.R1.H2
-- Credit: @zepedroc

namespace OMA.R_oeis_a249902_R1_H1_R1_H2_R1

/-- Covering classes (proved by periodicity). The target has k = 0 mod 30 and k = 6 mod 8, that is k
= 30 mod 120; write k = 120 j + 30. Each pair (M, s) of the list stands for the residue class j = s
mod M. Because (2 * 3^k - 1) * (2 * 3^k + 1) = 4 * 3^(240 j + 60) - 1, a prime q other than 2 and 3
divides one of the two numbers exactly when (3^240)^j = 1 / (4 * 3^60) mod q, and that is a single
residue class of j modulo the order M of 3^240 modulo q, or no j at all. The 185 classes of the list
come from 185 primes q between 23 and 202471 (43 gives (7,6), 23 gives (11,4), 137 gives (17,11),
127 gives (21,17), 47 gives (23,9), 251 gives (25,23)); each q is below 2 * 3^30 - 1, so it is a
proper divisor and the two numbers are not both prime. The class (11,4) is the sieve of the target
(k = 4 mod 11, prime 23). The other 184 were chosen greedily, by exponents gained per character of
the second hypothesis, among the 6160 classes of modulus at most 40000 that come from primes q below
20000000 and have 120 s + 31 prime to M (the target asks 120 j + 31 prime, and a class without this
property holds at most one such j). Among the exponents of the target with k + 1 below 3 * 10^9 (k =
120 j + 30 above 1000, k + 1 prime, k not 4 mod 11), 77.3 percent lie in one of the classes; all
6160 classes together would reach 88.4 percent. The periodic divisor method is the one of the parent
reduction oeis-a249902.R1.H1.R1 (primes 17 and 23) and of the reduction oeis-a249902.R1.H1.R1.H1.R1
of the sibling step (k = 0 mod 60). The repunit (3^(k + 1) - 1) / 2 plays no part here: for k + 1
prime its prime factors are 1 mod k + 1, so they give no periodic divisor. -/
def H1 : Prop :=
  ∀ j : ℕ,
  (∃ c ∈ ([
  (7,6),(11,4),(17,11),(21,17),(23,9),(25,23),(28,23),(29,17),(31,1),(37,26),(41,25),(43,14),(47,9),
  (53,15),(53,22),(58,3),(58,51),(59,1),(59,55),(61,40),(68,12),(71,31),(73,34),(73,68),(83,46),
  (83,67),(87,44),(88,11),(89,77),(91,5),(91,28),(91,61),(97,19),(97,22),(97,64),(101,39),(106,32),
  (107,15),(107,67),(111,31),(113,48),(113,98),(119,82),(121,24),(121,36),(123,67),(131,65),
  (151,38),(157,122),(159,87),(163,155),(172,94),(173,13),(173,77),(179,169),(181,15),(181,17),
  (181,20),(191,45),(193,138),(197,190),(217,114),(221,104),(226,90),(233,5),(233,64),(233,187),
  (235,146),(237,94),(239,112),(239,205),(241,6),(243,97),(251,221),(263,15),(269,208),(271,244),
  (281,67),(283,227),(287,120),(289,99),(293,17),(295,175),(299,177),(317,315),(325,8),(326,185),
  (329,101),(329,247),(333,162),(341,244),(347,107),(357,40),(359,277),(363,144),(367,184),
  (371,366),(382,303),(391,137),(391,382),(397,35),(397,361),(401,343),(410,64),(413,367),(419,76),
  (421,2),(427,294),(431,170),(443,313),(449,424),(456,21),(458,385),(461,171),(463,18),(475,363),
  (487,58),(491,289),(491,416),(493,91),(496,443),(509,354),(509,435),(535,450),(543,399),(547,128),
  (547,133),(551,132),(551,166),(557,346),(569,103),(571,103),(577,101),(581,17),(581,313),
  (583,366),(593,530),(599,350),(601,398),(611,519),(629,125),(633,320),(637,310),(641,340),
  (641,449),(643,88),(653,449),(657,95),(659,306),(659,491),(667,503),(671,529),(673,173),(677,373),
  (679,157),(683,669),(697,489),(707,115),(707,176),(713,45),(718,435),(719,69),(743,354),(743,679),
  (753,630),(761,532),(761,666),(777,444),(803,351),(809,44),(832,624),(833,322),(833,359),
  (845,465),(869,139),(897,307),(899,344),(899,675),(903,849),(931,807),(1001,325),(1001,659),
  (1001,964),(1043,455),(1246,582)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  (2 * 3 ^ (120 * j + 30) - 1).Prime → ¬ (2 * 3 ^ (120 * j + 30) + 1).Prime

/-- The open core: the statement of the target, with k = 120 j + 30, for the exponents j lying in
none of the 185 covering classes (the same list as in the first hypothesis, pairs (M, s) meaning j =
s mod M). The other premises of the target are kept: k above 1000, k + 1 prime, and k not 4 mod 11,
which is the class (11,4) of the list; k = 0 mod 30 and k = 6 mod 8 together are the shape k = 120 j
+ 30. These exponents are 22.7 percent of those of the target with k + 1 below 3 * 10^9 (924291 of
4063021); the first ones are j = 10, 16, 29, 30, 52, 84, 89, 117, 127, 134, that is k = 1230, 1950,
3510, 3630, 6270, 10110, 10710, 14070, 15270, 16110. Of the 72 of them below j = 1000, 16 give two
numbers 2 * 3^k - 1 and 2 * 3^k + 1 with no prime factor below 20000000, so no periodic divisor
below that bound reaches them, and with every class from a prime below 20000000 and a modulus up to
40000 the covered part would only grow from 77.3 to 88.4 percent: covering congruences alone are not
expected to finish. What is left is the conjecture of OEIS A249902 (2 n - 1, 2 n + 1 and sigma(n)
are all prime only for n = 2 and n = 9; here n = 3^k) restricted to the exponents outside the
covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ, 1000 < 120 * j + 30 → (120 * j + 31).Prime →
  (∀ c ∈ ([
  (7,6),(11,4),(17,11),(21,17),(23,9),(25,23),(28,23),(29,17),(31,1),(37,26),(41,25),(43,14),(47,9),
  (53,15),(53,22),(58,3),(58,51),(59,1),(59,55),(61,40),(68,12),(71,31),(73,34),(73,68),(83,46),
  (83,67),(87,44),(88,11),(89,77),(91,5),(91,28),(91,61),(97,19),(97,22),(97,64),(101,39),(106,32),
  (107,15),(107,67),(111,31),(113,48),(113,98),(119,82),(121,24),(121,36),(123,67),(131,65),
  (151,38),(157,122),(159,87),(163,155),(172,94),(173,13),(173,77),(179,169),(181,15),(181,17),
  (181,20),(191,45),(193,138),(197,190),(217,114),(221,104),(226,90),(233,5),(233,64),(233,187),
  (235,146),(237,94),(239,112),(239,205),(241,6),(243,97),(251,221),(263,15),(269,208),(271,244),
  (281,67),(283,227),(287,120),(289,99),(293,17),(295,175),(299,177),(317,315),(325,8),(326,185),
  (329,101),(329,247),(333,162),(341,244),(347,107),(357,40),(359,277),(363,144),(367,184),
  (371,366),(382,303),(391,137),(391,382),(397,35),(397,361),(401,343),(410,64),(413,367),(419,76),
  (421,2),(427,294),(431,170),(443,313),(449,424),(456,21),(458,385),(461,171),(463,18),(475,363),
  (487,58),(491,289),(491,416),(493,91),(496,443),(509,354),(509,435),(535,450),(543,399),(547,128),
  (547,133),(551,132),(551,166),(557,346),(569,103),(571,103),(577,101),(581,17),(581,313),
  (583,366),(593,530),(599,350),(601,398),(611,519),(629,125),(633,320),(637,310),(641,340),
  (641,449),(643,88),(653,449),(657,95),(659,306),(659,491),(667,503),(671,529),(673,173),(677,373),
  (679,157),(683,669),(697,489),(707,115),(707,176),(713,45),(718,435),(719,69),(743,354),(743,679),
  (753,630),(761,532),(761,666),(777,444),(803,351),(809,44),(832,624),(833,322),(833,359),
  (845,465),(869,139),(897,307),(899,344),(899,675),(903,849),(931,807),(1001,325),(1001,659),
  (1001,964),(1043,455),(1246,582)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  (2 * 3 ^ (120 * j + 30) - 1).Prime → (2 * 3 ^ (120 * j + 30) + 1).Prime →
  ¬ ((3 ^ (120 * j + 31) - 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R1_H1_R1.H2 := by
  intro h1 h2 k hk h30 h8 _ hp hm hpl
  obtain ⟨j, rfl⟩ : ∃ j, k = 120 * j + 30 := ⟨k / 120, by omega⟩
  exact Classical.by_cases (fun h => absurd hpl (h1 j h hm))
    (fun h => h2 j hk hp (fun c hc he => h ⟨c, hc, he⟩) hm hpl)

end OMA.R_oeis_a249902_R1_H1_R1_H2_R1
