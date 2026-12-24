import OMAReductions.R_oeis_a249902_R1_H2_R1

-- Reduction oeis-a249902.R1.H2.R1.H1.R1 of step oeis-a249902.R1.H2.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a249902_R1_H2_R1_H1_R1

/-- Covering classes (proved by periodicity). The target has k = 12 mod 30 and 4 dividing k, that is
k = 12 mod 60; write k = 60 j + 12. Each pair (M, s) of the list stands for the residue class j = s
mod M. Because (2 * 3^k - 1) * (2 * 3^k + 1) = 4 * 3^(120 j + 24) - 1, a prime q other than 2 and 3
divides one of the two numbers exactly when (3^120)^j = 1 / (4 * 3^24) mod q, and that is a single
residue class of j modulo the order M of 3^120 modulo q, or no j at all. The 186 classes of the list
come from 186 primes q between 23 and 6000961 (601 gives (5,3), 43 gives (7,6), 89 gives (11,1), 23
gives (11,5), 131 gives (13,8), 113 gives (14,8), 127 gives (21,7), 47 gives (23,16)); for j at
least 1 each q is below 2 * 3^72 - 1, so it is a proper divisor and the two numbers are not both
prime (for j = 0 the second number is 1062883 = 353 * 3011). The classes (11,5) and (7,6) are the
sieve of the target (k = 4 mod 11 with the prime 23, k = 36 mod 42 with the prime 43). The other 184
were chosen greedily, by exponents gained per character of the second hypothesis, among the 6165
classes of modulus at most 40000 that come from primes q below 20000000 and have 60 s + 13 prime to
M (the target asks k + 1 = 60 j + 13 prime, and a class without this property holds at most one such
j). Among the exponents of the target with k + 1 below 3 * 10^9 (k = 60 j + 12 above 1000, k + 1
prime, k not 4 mod 11, k not 36 mod 42), 82.1 percent lie in one of the classes; all 6165 classes
together would reach 90.8 percent. The periodic divisor method is the one of the parent reduction
oeis-a249902.R1.H2.R1 (primes 17, 23 and 43). The repunit (3^(k + 1) - 1) / 2 plays no part here:
for k + 1 prime its prime factors are 1 mod k + 1, so they give no periodic divisor. -/
def H1 : Prop :=
  ∀ j : ℕ,
  (∃ c ∈ ([
  (5,3),(7,6),(11,1),(11,5),(13,8),(14,8),(21,7),(23,16),(29,14),(29,16),(31,21),(32,31),(37,10),
  (37,19),(37,28),(41,38),(43,24),(44,0),(44,21),(47,23),(47,24),(53,25),(59,10),(61,38),(73,56),
  (73,61),(74,42),(81,69),(83,1),(83,43),(87,10),(89,3),(89,9),(107,41),(113,85),(121,36),(123,122),
  (131,51),(131,91),(137,25),(137,71),(149,139),(152,57),(155,31),(157,103),(159,63),(173,9),
  (173,137),(178,139),(179,34),(179,138),(191,33),(193,64),(194,145),(201,140),(209,88),(217,33),
  (221,41),(221,142),(232,185),(233,118),(233,220),(236,192),(237,212),(239,4),(239,57),(239,59),
  (243,170),(251,116),(263,4),(271,136),(281,50),(283,50),(283,143),(284,254),(287,269),(293,5),
  (299,145),(301,0),(304,52),(323,7),(325,121),(328,153),(329,301),(331,297),(332,11),(333,291),
  (351,194),(355,165),(357,116),(358,83),(359,303),(363,252),(367,38),(371,220),(371,250),(383,125),
  (386,56),(391,256),(392,348),(397,365),(402,390),(407,174),(409,112),(409,354),(413,280),
  (419,278),(431,79),(431,211),(433,142),(434,87),(443,139),(453,431),(457,338),(461,204),(463,453),
  (479,28),(491,431),(509,352),(527,477),(536,440),(543,201),(551,120),(551,167),(557,150),
  (557,191),(569,377),(571,230),(577,260),(581,452),(593,408),(601,15),(603,510),(613,468),
  (616,462),(617,79),(629,439),(633,577),(641,65),(653,180),(657,256),(659,521),(662,27),(667,406),
  (683,587),(694,689),(713,19),(713,47),(719,16),(719,354),(736,6),(743,634),(753,432),(761,75),
  (777,189),(782,655),(783,390),(793,30),(793,51),(794,403),(803,404),(803,622),(806,353),(817,655),
  (821,18),(833,109),(836,581),(841,608),(856,587),(871,42),(874,109),(891,196),(893,10),(895,32),
  (897,704),(899,59),(903,705),(923,748),(931,404),(994,843),(1001,17),(1001,627),(1071,1034),
  (1288,1),(1316,458),(1771,1229)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  (2 * 3 ^ (60 * j + 12) - 1).Prime → ¬ (2 * 3 ^ (60 * j + 12) + 1).Prime

/-- The open core: the statement of the target, with k = 60 j + 12, for the exponents j lying in
none of the 186 covering classes (the same list as in the first hypothesis, pairs (M, s) meaning j =
s mod M). The other premises of the target are kept: k above 1000 and k + 1 prime, while k not 4 mod
11 and k not 36 mod 42 are the classes (11,5) and (7,6) of the list. These exponents are 17.9
percent of those of the target with k + 1 below 3 * 10^9 (1215091 of 6771502); the first ones are j
= 29, 35, 54, 80, 94, 152, 171, 172, 179, 206, that is k = 1752, 2112, 3252, 4812, 5652, 9132,
10272, 10332, 10752, 12372. Of the 50 of them below j = 1000, 15 give two numbers 2 * 3^k - 1 and 2
* 3^k + 1 with no prime factor below 20000000, so no periodic divisor below that bound reaches them,
and with every class from a prime below 20000000 and a modulus up to 40000 the covered part would
only grow from 82.1 to 90.8 percent: covering congruences alone are not expected to finish. What is
left is the conjecture of OEIS A249902 (2 n - 1, 2 n + 1 and sigma(n) are all prime only for n = 2
and n = 9; here n = 3^k) restricted to the exponents outside the covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ, 1000 < 60 * j + 12 → (60 * j + 13).Prime →
  (∀ c ∈ ([
  (5,3),(7,6),(11,1),(11,5),(13,8),(14,8),(21,7),(23,16),(29,14),(29,16),(31,21),(32,31),(37,10),
  (37,19),(37,28),(41,38),(43,24),(44,0),(44,21),(47,23),(47,24),(53,25),(59,10),(61,38),(73,56),
  (73,61),(74,42),(81,69),(83,1),(83,43),(87,10),(89,3),(89,9),(107,41),(113,85),(121,36),(123,122),
  (131,51),(131,91),(137,25),(137,71),(149,139),(152,57),(155,31),(157,103),(159,63),(173,9),
  (173,137),(178,139),(179,34),(179,138),(191,33),(193,64),(194,145),(201,140),(209,88),(217,33),
  (221,41),(221,142),(232,185),(233,118),(233,220),(236,192),(237,212),(239,4),(239,57),(239,59),
  (243,170),(251,116),(263,4),(271,136),(281,50),(283,50),(283,143),(284,254),(287,269),(293,5),
  (299,145),(301,0),(304,52),(323,7),(325,121),(328,153),(329,301),(331,297),(332,11),(333,291),
  (351,194),(355,165),(357,116),(358,83),(359,303),(363,252),(367,38),(371,220),(371,250),(383,125),
  (386,56),(391,256),(392,348),(397,365),(402,390),(407,174),(409,112),(409,354),(413,280),
  (419,278),(431,79),(431,211),(433,142),(434,87),(443,139),(453,431),(457,338),(461,204),(463,453),
  (479,28),(491,431),(509,352),(527,477),(536,440),(543,201),(551,120),(551,167),(557,150),
  (557,191),(569,377),(571,230),(577,260),(581,452),(593,408),(601,15),(603,510),(613,468),
  (616,462),(617,79),(629,439),(633,577),(641,65),(653,180),(657,256),(659,521),(662,27),(667,406),
  (683,587),(694,689),(713,19),(713,47),(719,16),(719,354),(736,6),(743,634),(753,432),(761,75),
  (777,189),(782,655),(783,390),(793,30),(793,51),(794,403),(803,404),(803,622),(806,353),(817,655),
  (821,18),(833,109),(836,581),(841,608),(856,587),(871,42),(874,109),(891,196),(893,10),(895,32),
  (897,704),(899,59),(903,705),(923,748),(931,404),(994,843),(1001,17),(1001,627),(1071,1034),
  (1288,1),(1316,458),(1771,1229)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  (2 * 3 ^ (60 * j + 12) - 1).Prime → (2 * 3 ^ (60 * j + 12) + 1).Prime →
  ¬ ((3 ^ (60 * j + 13) - 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R1_H2_R1.H1 := by
  intro h1 h2 k hk h30 h4 _ _ hp hm hpl
  obtain ⟨j, rfl⟩ : ∃ j, k = 60 * j + 12 := ⟨k / 60, by omega⟩
  exact Classical.by_cases (fun h => absurd hpl (h1 j h hm))
    (fun h => h2 j hk hp (fun c hc he => h ⟨c, hc, he⟩) hm hpl)

end OMA.R_oeis_a249902_R1_H2_R1_H1_R1
