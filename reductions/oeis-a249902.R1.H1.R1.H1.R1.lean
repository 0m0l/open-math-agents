import OMAReductions.R_oeis_a249902_R1_H1_R1

-- Reduction oeis-a249902.R1.H1.R1.H1.R1 of step oeis-a249902.R1.H1.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a249902_R1_H1_R1_H1_R1

/-- Covering classes (proved by periodicity). The target has k = 0 mod 60; write k = 60 j. Each pair
(M, s) of the list stands for the residue class j = s mod M. Because (2 * 3^(60 j) - 1) * (2 * 3^(60
j) + 1) = 4 * 3^(120 j) - 1, a prime q other than 2 and 3 divides one of the two numbers exactly
when (3^120)^j = 1/4 mod q, and that is a single residue class of j modulo the order M of 3^120
modulo q, or no j at all. The 186 classes of the list come from 186 primes q between 23 and 704161
(43 gives (7,2), 23 gives (11,3), 89 gives (11,10), 113 gives (14,11), 127 gives (21,3), 47 gives
(23,7)); for j at least 1 each q is below 2 * 3^60 - 1, so it is a proper divisor and the two
numbers are not both prime (for j = 0 the first number is 1). The class (11,3) is the sieve of the
target (k = 4 mod 11, prime 23). The other 185 were chosen greedily, by exponents gained per
character of the second hypothesis, among the 6171 classes of modulus at most 40000 that come from
primes q below 20000000 and have 60 s + 1 prime to M (the target asks 60 j + 1 prime, and a class
without this property holds at most one such j). Among the exponents of the target with k + 1 below
3 * 10^9 (k = 60 j above 1000, k + 1 prime, k not 4 mod 11), 80.4 percent lie in one of the classes;
all 6171 classes together would reach 90.0 percent. The periodic divisor method is the one of the
parent reduction oeis-a249902.R1.H1.R1 (primes 17 and 23). The repunit (3^(k + 1) - 1) / 2 plays no
part here: for k + 1 prime its prime factors are 1 mod k + 1, so they give no periodic divisor. -/
def H1 : Prop :=
  ∀ j : ℕ,
  (∃ c ∈ ([
  (7,2),(11,3),(11,10),(14,11),(21,3),(23,7),(25,9),(29,20),(29,22),(32,12),(37,25),(37,34),(41,30),
  (43,7),(44,9),(44,30),(47,42),(47,43),(53,4),(53,18),(59,22),(73,27),(73,32),(74,57),(83,10),
  (83,51),(87,45),(89,21),(91,11),(91,56),(91,77),(94,57),(97,93),(107,84),(111,7),(113,27),
  (113,40),(121,12),(123,73),(131,25),(131,65),(137,80),(149,20),(151,1),(152,118),(157,9),(159,95),
  (173,68),(173,113),(179,70),(179,174),(181,121),(181,131),(191,186),(193,180),(194,184),(201,100),
  (217,120),(221,98),(221,218),(233,12),(233,25),(233,127),(235,175),(236,145),(237,70),(238,27),
  (239,52),(239,105),(239,107),(241,133),(243,73),(251,66),(263,162),(271,82),(281,275),(283,30),
  (284,27),(287,97),(289,54),(293,181),(299,205),(317,155),(323,201),(325,179),(328,22),(329,38),
  (332,144),(333,158),(357,259),(359,16),(363,107),(367,185),(371,146),(371,176),(386,365),
  (391,178),(392,113),(397,127),(397,269),(402,149),(407,337),(413,115),(419,362),(421,215),
  (431,125),(431,424),(434,174),(443,405),(451,228),(461,41),(461,112),(463,268),(475,14),(479,124),
  (487,360),(489,180),(491,333),(493,429),(509,454),(527,161),(536,333),(543,527),(547,540),
  (551,10),(551,57),(551,540),(557,373),(557,414),(569,491),(571,116),(571,492),(577,491),(581,336),
  (583,441),(593,171),(601,496),(616,339),(617,326),(629,565),(633,324),(637,302),(641,360),
  (641,578),(653,572),(657,519),(659,653),(662,292),(667,6),(674,461),(674,613),(679,654),(683,314),
  (713,447),(719,160),(719,498),(743,244),(743,337),(753,131),(761,182),(761,191),(769,601),
  (777,500),(782,186),(793,527),(794,562),(803,301),(806,192),(813,782),(836,414),(869,713),
  (891,18),(897,166),(899,239),(902,512),(903,344),(923,379),(931,218),(958,72),(979,719),
  (1001,427),(1001,818),(1067,60),(1071,820),(1239,63),(1771,875)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  (2 * 3 ^ (60 * j) - 1).Prime → ¬ (2 * 3 ^ (60 * j) + 1).Prime

/-- The open core: the statement of the target, with k = 60 j, for the exponents j lying in none of
the 186 covering classes (the same list as in the first hypothesis, pairs (M, s) meaning j = s mod
M). The other premises of the target are kept: k above 1000, k + 1 prime, and k not 4 mod 11, which
is the class (11,3) of the list. These exponents are 19.6 percent of those of the target with k + 1
below 3 * 10^9 (1594168 of 8124137); the first ones are j = 17, 29, 31, 55, 85, 88, 92, 94, 106,
111, that is k = 1020, 1740, 1860, 3300, 5100, 5280, 5520, 5640, 6360, 6660. Of the 51 of them below
j = 1000, 14 give two numbers 2 * 3^k - 1 and 2 * 3^k + 1 with no prime factor below 20000000, so no
periodic divisor below that bound reaches them, and with every class from a prime below 20000000 and
a modulus up to 40000 the covered part would only grow from 80.4 to 90.0 percent: covering
congruences alone are not expected to finish. What is left is the conjecture of OEIS A249902 (2 n -
1, 2 n + 1 and sigma(n) are all prime only for n = 2 and n = 9; here n = 3^k) restricted to the
exponents outside the covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ, 1000 < 60 * j → (60 * j + 1).Prime →
  (∀ c ∈ ([
  (7,2),(11,3),(11,10),(14,11),(21,3),(23,7),(25,9),(29,20),(29,22),(32,12),(37,25),(37,34),(41,30),
  (43,7),(44,9),(44,30),(47,42),(47,43),(53,4),(53,18),(59,22),(73,27),(73,32),(74,57),(83,10),
  (83,51),(87,45),(89,21),(91,11),(91,56),(91,77),(94,57),(97,93),(107,84),(111,7),(113,27),
  (113,40),(121,12),(123,73),(131,25),(131,65),(137,80),(149,20),(151,1),(152,118),(157,9),(159,95),
  (173,68),(173,113),(179,70),(179,174),(181,121),(181,131),(191,186),(193,180),(194,184),(201,100),
  (217,120),(221,98),(221,218),(233,12),(233,25),(233,127),(235,175),(236,145),(237,70),(238,27),
  (239,52),(239,105),(239,107),(241,133),(243,73),(251,66),(263,162),(271,82),(281,275),(283,30),
  (284,27),(287,97),(289,54),(293,181),(299,205),(317,155),(323,201),(325,179),(328,22),(329,38),
  (332,144),(333,158),(357,259),(359,16),(363,107),(367,185),(371,146),(371,176),(386,365),
  (391,178),(392,113),(397,127),(397,269),(402,149),(407,337),(413,115),(419,362),(421,215),
  (431,125),(431,424),(434,174),(443,405),(451,228),(461,41),(461,112),(463,268),(475,14),(479,124),
  (487,360),(489,180),(491,333),(493,429),(509,454),(527,161),(536,333),(543,527),(547,540),
  (551,10),(551,57),(551,540),(557,373),(557,414),(569,491),(571,116),(571,492),(577,491),(581,336),
  (583,441),(593,171),(601,496),(616,339),(617,326),(629,565),(633,324),(637,302),(641,360),
  (641,578),(653,572),(657,519),(659,653),(662,292),(667,6),(674,461),(674,613),(679,654),(683,314),
  (713,447),(719,160),(719,498),(743,244),(743,337),(753,131),(761,182),(761,191),(769,601),
  (777,500),(782,186),(793,527),(794,562),(803,301),(806,192),(813,782),(836,414),(869,713),
  (891,18),(897,166),(899,239),(902,512),(903,344),(923,379),(931,218),(958,72),(979,719),
  (1001,427),(1001,818),(1067,60),(1071,820),(1239,63),(1771,875)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  (2 * 3 ^ (60 * j) - 1).Prime → (2 * 3 ^ (60 * j) + 1).Prime →
  ¬ ((3 ^ (60 * j + 1) - 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R1_H1_R1.H1 := by
  intro h1 h2 k hk h30 h4 _ hp hm hpl
  obtain ⟨j, rfl⟩ : ∃ j, k = 60 * j := ⟨k / 60, by omega⟩
  exact Classical.by_cases (fun h => absurd hpl (h1 j h hm))
    (fun h => h2 j hk hp (fun c hc he => h ⟨c, hc, he⟩) hm hpl)

end OMA.R_oeis_a249902_R1_H1_R1_H1_R1
