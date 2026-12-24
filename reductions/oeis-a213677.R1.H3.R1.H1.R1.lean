import OMAReductions.R_oeis_a213677_R1_H3_R1

-- Reduction oeis-a213677.R1.H3.R1.H1.R1 of step oeis-a213677.R1.H3.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a213677_R1_H3_R1_H1_R1

/-- Covering classes (proved by periodicity). Write k = 4 j, so that 2^k = 16^j: the exponents
k = 0 mod 4 of the target are the j, and its numbers are 16^j - 5 and 16^j + 7. Each pair (M, s) of
the list stands for the residue class j = s mod M. For an odd prime q the residue of 16^j modulo q
depends only on j modulo the order M of 16 modulo q, so q divides 16^j - 5 exactly for the j in one
residue class modulo M, or for no j at all, and the same holds for 16^j + 7. The 195 classes of the
list come from 179 primes q between 11 and 179411, 98 of them through 16^j - 5 and 97 through
16^j + 7 (53 gives (13,10), 193 gives (24,17), 181 gives (45,39), 67 gives (33,14), 59 gives
(29,16), 401 gives (50,12), and 79 gives both (39,35) and (39,38)). The exponent j = 1 is left out
because 16 - 5 = 11 and 16 + 7 = 23 are both prime (k = 4), and they are the primes of the classes
(5,1) and (11,1); from j = 2 on they are proper divisors. For every other class q + 5 < 16^s, so q
is a proper divisor at the least exponent s of its class and hence at every exponent of the class.
Seven of the classes, (5,1), (5,3), (7,6), (9,4), (11,1), (35,7) and (35,19), are the sieve of the
target written for j (its primes 11, 11, 113, 19, 23, 71 and 71). The other 188 were chosen
greedily, by the number of exponents of the target covered per character of this statement, among
the 10287 further classes of modulus at most 60000 that come from primes below 100000000. The 195
classes contain 71.9 percent of the exponents of the target: 7971548 of the 11082251 j below
30000000 that pass its sieve (all 10294 classes together would reach 87.3 percent). The periodic
divisor method is the one of the parent reductions oeis-a213677.R1 and oeis-a213677.R1.H3.R1. -/
def H1 : Prop :=
  ∀ j : ℕ, j ≠ 1 →
  (∃ c ∈ ([
  (5,1),(5,3),(7,6),(9,4),(11,1),(13,10),(24,17),(29,16),(33,14),(35,7),(35,19),(37,17),(37,26),
  (39,35),(39,38),(45,39),(49,12),(50,12),(51,15),(53,24),(56,12),(65,44),(67,52),(69,56),(71,33),
  (79,52),(81,79),(89,65),(89,79),(91,26),(93,3),(95,10),(97,21),(105,39),(111,89),(115,12),
  (115,102),(119,9),(119,87),(119,106),(123,19),(135,20),(135,124),(135,132),(139,45),(155,72),
  (155,122),(161,29),(173,29),(176,76),(179,60),(179,99),(189,36),(189,86),(201,39),(205,12),
  (207,23),(209,68),(221,186),(229,170),(231,30),(234,137),(237,211),(239,112),(243,57),(243,149),
  (243,201),(245,94),(263,255),(269,198),(273,94),(279,226),(283,252),(287,15),(299,200),(299,202),
  (305,277),(307,185),(309,82),(327,69),(329,19),(333,43),(350,227),(350,245),(357,156),(359,246),
  (363,223),(371,72),(371,193),(373,193),(375,84),(375,224),(387,28),(391,310),(403,180),(405,269),
  (409,132),(411,37),(413,37),(415,289),(419,348),(425,292),(429,305),(431,4),(431,382),(435,232),
  (449,389),(453,44),(461,50),(465,270),(469,417),(471,34),(473,44),(475,354),(483,320),(487,134),
  (491,19),(499,137),(509,218),(509,257),(513,159),(515,260),(519,78),(525,390),(535,495),(542,216),
  (542,289),(543,447),(543,462),(545,365),(547,194),(549,246),(551,234),(552,302),(555,509),
  (567,529),(570,519),(571,134),(571,187),(573,56),(575,509),(577,458),(585,55),(585,442),(593,47),
  (597,296),(609,520),(621,299),(629,19),(637,156),(637,269),(637,379),(639,191),(639,637),
  (641,128),(641,417),(651,430),(655,575),(659,90),(660,270),(671,381),(679,29),(683,570),(691,128),
  (697,150),(710,12),(715,392),(719,318),(719,564),(719,637),(725,327),(745,617),(749,728),(761,66),
  (765,594),(784,738),(785,619),(803,356),(831,222),(833,466),(845,187),(855,25),(865,50),(873,295),
  (895,640),(927,288),(927,559),(935,795),(985,144),(1045,440),(1125,907),(1165,240),(1315,395),
  (1425,735),(1845,280)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  (16 ^ j - 5).Prime → ¬ (16 ^ j + 7).Prime

/-- The open core: among the j that lie in none of the 195 covering classes (the same list as in
the first hypothesis, pairs (M, s) meaning j = s mod M), only finitely many make 16^j - 5 and
16^j + 7 both prime; with k = 4 j these are the numbers 2^k - 5 and 2^k + 7 of the target. The list
contains the whole sieve of the target, so these j are among the exponents the target leaves, and
the first hypothesis disposes of all the others. They are 28.1 percent of the exponents of the
target (3110703 of 11082251 below 30000000; density about 0.104 among all j, against 256/693 for
the target); the first ones are j = 2, 5, 32, 59, 64, 70, 92, 95, 107, 115, that is k = 8, 20, 128,
236, 256, 280, 368, 380, 428, 460 (j = 0 is in no class either, but 16^0 - 5 is 0 in the natural
numbers).
The set is not empty: j = 2 and j = 5 give the prime pairs 251, 263 (k = 8) and 1048571, 1048583
(k = 20), which are the terms 251 and 1048571 of OEIS A213677. We know no other: among the
exponents of this set from 2 to 10000 (k up to 40000) for which trial division finds no prime
factor in either number, 16^j - 5 passes a base-3 Fermat test only for j = 2, 5, 284 and 592, and
16^j + 7 fails it for 284 and 592. Of the 88 exponents of this set from 2 to 999, 19 give two
numbers with no proper prime factor below 100000000, so no periodic divisor below that bound
reaches them, and all 10294 classes of modulus at most 60000 that come from primes below 100000000
would only raise the covered part from 71.9 to 87.3 percent: covering congruences alone are not
expected to finish. What remains is the finiteness part of the conjecture of OEIS A213677 (primes n
with n + 12 prime and a power of two strictly between them) for the pairs 2^k - 5, 2^k + 7 on these
exponents. -/
def H2 : Prop :=
  {j : ℕ | (∀ c ∈ ([
  (5,1),(5,3),(7,6),(9,4),(11,1),(13,10),(24,17),(29,16),(33,14),(35,7),(35,19),(37,17),(37,26),
  (39,35),(39,38),(45,39),(49,12),(50,12),(51,15),(53,24),(56,12),(65,44),(67,52),(69,56),(71,33),
  (79,52),(81,79),(89,65),(89,79),(91,26),(93,3),(95,10),(97,21),(105,39),(111,89),(115,12),
  (115,102),(119,9),(119,87),(119,106),(123,19),(135,20),(135,124),(135,132),(139,45),(155,72),
  (155,122),(161,29),(173,29),(176,76),(179,60),(179,99),(189,36),(189,86),(201,39),(205,12),
  (207,23),(209,68),(221,186),(229,170),(231,30),(234,137),(237,211),(239,112),(243,57),(243,149),
  (243,201),(245,94),(263,255),(269,198),(273,94),(279,226),(283,252),(287,15),(299,200),(299,202),
  (305,277),(307,185),(309,82),(327,69),(329,19),(333,43),(350,227),(350,245),(357,156),(359,246),
  (363,223),(371,72),(371,193),(373,193),(375,84),(375,224),(387,28),(391,310),(403,180),(405,269),
  (409,132),(411,37),(413,37),(415,289),(419,348),(425,292),(429,305),(431,4),(431,382),(435,232),
  (449,389),(453,44),(461,50),(465,270),(469,417),(471,34),(473,44),(475,354),(483,320),(487,134),
  (491,19),(499,137),(509,218),(509,257),(513,159),(515,260),(519,78),(525,390),(535,495),(542,216),
  (542,289),(543,447),(543,462),(545,365),(547,194),(549,246),(551,234),(552,302),(555,509),
  (567,529),(570,519),(571,134),(571,187),(573,56),(575,509),(577,458),(585,55),(585,442),(593,47),
  (597,296),(609,520),(621,299),(629,19),(637,156),(637,269),(637,379),(639,191),(639,637),
  (641,128),(641,417),(651,430),(655,575),(659,90),(660,270),(671,381),(679,29),(683,570),(691,128),
  (697,150),(710,12),(715,392),(719,318),(719,564),(719,637),(725,327),(745,617),(749,728),(761,66),
  (765,594),(784,738),(785,619),(803,356),(831,222),(833,466),(845,187),(855,25),(865,50),(873,295),
  (895,640),(927,288),(927,559),(935,795),(985,144),(1045,440),(1125,907),(1165,240),(1315,395),
  (1425,735),(1845,280)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) ∧
    (16 ^ j - 5).Prime ∧ (16 ^ j + 7).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a213677_R1_H3_R1.H1 := by
  intro h1 h2
  refine (h2.image (fun j => 4 * j)).subset ?_
  rintro k ⟨⟨h4, -, h54, -⟩, hp, hq⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j := ⟨k / 4, by omega⟩
  have e : 2 ^ (4 * j) = 16 ^ j := by rw [pow_mul]; norm_num
  rw [e] at hp hq
  exact ⟨j, ⟨fun c hc hm => h1 j (by omega) ⟨c, hc, hm⟩ hp hq, hp, hq⟩, rfl⟩

end OMA.R_oeis_a213677_R1_H3_R1_H1_R1
