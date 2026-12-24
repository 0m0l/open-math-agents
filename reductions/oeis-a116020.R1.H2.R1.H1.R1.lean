import OMAReductions.R_oeis_a116020_R1_H2_R1

-- Reduction oeis-a116020.R1.H2.R1.H1.R1 of step oeis-a116020.R1.H2.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a116020_R1_H2_R1_H1_R1

/-- Covering classes (proved by periodicity). The target has n = 3 mod 12; write n = 12 j + 3, so
that n at least 4 means j at least 1. Each pair (M, s) of the list stands for the residue class j =
s mod M. A prime q other than 2, 3 and 5 divides 4 * 10^n + 1 exactly when (10^12)^j = -1 / 4000 mod
q, and divides (4 * 10^n - 13) / 9 exactly when (10^12)^j = 13 / 4000 mod q; each condition is a
single residue class of j modulo the order M of 10^12 modulo q, or no j at all. The 193 classes of
the list come from 174 primes q between 19 and 116201 (a prime can give one class for each of the
two numbers: 47 gives (23,12) for the first and (23,18) for the second); for j at least 1 both
numbers are above 10^14, so q is a proper divisor and the two numbers are not both prime. The
exponent j = 0 is left out because n = 3 gives the primes 4001 and 443, which are the divisors
behind the classes (125,0) and (221,0). The twelve classes (3,1), (5,4), (7,4), (11,3), (13,9),
(23,12), (23,18), (23,21), (25,12), (29,12), (29,27) and (43,1) are the sieve of the target (its
premise Residual n) read on j, with the primes 19, 41, 127, 23, 53, 47, 47, 277, 251, 59, 59 and 173
of the parent reductions; the condition n not 2 mod 21 always holds when 3 divides n. The other 181
were chosen greedily, by exponents gained per character of the second hypothesis, among the 6929
further classes of modulus at most 40000 that come from primes q below 20000000. Among the exponents
of the target with n below 6 * 10^8 (n = 12 j + 3 at least 4 with Residual n), 66.4 percent lie in
one of these 181 classes; the 272 classes from primes below 5000 would give 64.9 percent and all
6929 classes together 83.7 percent. The periodic divisor method is the one of the parent reductions
oeis-a116020.R1 and oeis-a116020.R1.H2.R1. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j →
  (∃ c ∈ ([
  (3,1),(5,4),(7,4),(8,6),(11,3),(13,9),(23,12),(23,18),(23,21),(25,12),(29,12),(29,27),(33,29),
  (37,6),(37,10),(37,16),(43,1),(43,38),(48,5),(53,34),(61,12),(65,13),(65,26),(71,36),(79,27),
  (81,11),(83,20),(83,43),(83,72),(85,78),(87,38),(89,84),(91,72),(115,27),(125,0),(125,30),
  (127,105),(131,72),(133,120),(145,136),(151,126),(153,96),(155,57),(155,132),(161,3),(165,152),
  (169,8),(173,1),(173,69),(173,167),(181,83),(185,66),(185,107),(191,70),(191,165),(193,152),
  (197,13),(199,2),(205,160),(209,9),(215,148),(221,0),(221,142),(233,71),(235,32),(235,76),
  (251,51),(253,99),(253,162),(263,29),(265,41),(271,68),(276,210),(281,53),(281,81),(283,161),
  (293,183),(297,254),(299,10),(303,120),(305,123),(307,130),(319,72),(319,207),(323,92),(323,231),
  (329,112),(333,231),(347,271),(359,217),(371,42),(371,115),(373,161),(376,10),(377,351),(388,365),
  (397,123),(397,203),(401,40),(403,266),(403,271),(409,160),(415,98),(417,377),(419,327),(424,283),
  (425,26),(425,100),(431,12),(431,34),(433,348),(436,137),(443,28),(451,108),(453,108),(455,353),
  (455,376),(461,196),(461,457),(463,392),(478,86),(485,411),(488,239),(491,121),(491,297),
  (491,298),(491,302),(509,73),(509,241),(511,449),(536,436),(543,510),(545,290),(551,19),(551,33),
  (553,23),(557,158),(560,356),(570,326),(570,515),(577,439),(583,156),(583,555),(589,130),
  (593,351),(593,480),(595,581),(601,28),(601,151),(607,605),(611,439),(611,498),(611,561),
  (619,600),(629,270),(629,590),(635,18),(637,177),(641,609),(655,192),(657,491),(661,365),
  (664,316),(671,2),(675,501),(683,188),(683,583),(685,528),(697,42),(709,509),(719,590),(723,45),
  (737,24),(741,123),(743,8),(755,623),(785,408),(785,433),(793,634),(803,543),(803,682),(811,8),
  (811,79),(835,613),(871,27),(895,463),(895,765),(905,346),(1001,721),(1015,86),(1125,831),
  (1161,219),(1755,963)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  ¬ ((4 * 10 ^ (12 * j + 3) + 1).Prime ∧ ((4 * 10 ^ (12 * j + 3) - 13) / 9).Prime)

/-- The open core: the statement of the target, with n = 12 j + 3, for the exponents j at least 1
lying in none of the 193 covering classes (the same list as in the first hypothesis, pairs (M, s)
meaning j = s mod M). The premise Residual n of the target is kept: on n = 12 j + 3 it says exactly
that j avoids the twelve classes (3,1), (5,4), (7,4), (11,3), (13,9), (23,12), (23,18), (23,21),
(25,12), (29,12), (29,27) and (43,1) of the list. These exponents are 33.6 percent of those of the
target with n below 6 * 10^8 (4835080 of 14409191); the first ones are j = 15, 17, 50, 63, 65, 75,
77, 93, 111, 122, that is n = 183, 207, 603, 759, 783, 903, 927, 1119, 1335, 1467. Of the 92 of them
below j = 1000, 28 give two numbers 4 * 10^n + 1 and (4 * 10^n - 13) / 9 with no prime factor below
20000000, so no periodic divisor below that bound reaches them, and with every class from a prime
below 20000000 and a modulus up to 40000 the covered part would only grow from 66.4 to 83.7 percent:
covering congruences alone are not expected to finish. What is left is the conjecture of Farideh
Firoozbakht recorded in OEIS A116020 (4 * 10^n + 1 and (4 * 10^n - 13) / 9 are both prime only for n
= 1, 2, 3) restricted to the exponents n = 3 mod 12 outside the covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j →
  (∀ c ∈ ([
  (3,1),(5,4),(7,4),(8,6),(11,3),(13,9),(23,12),(23,18),(23,21),(25,12),(29,12),(29,27),(33,29),
  (37,6),(37,10),(37,16),(43,1),(43,38),(48,5),(53,34),(61,12),(65,13),(65,26),(71,36),(79,27),
  (81,11),(83,20),(83,43),(83,72),(85,78),(87,38),(89,84),(91,72),(115,27),(125,0),(125,30),
  (127,105),(131,72),(133,120),(145,136),(151,126),(153,96),(155,57),(155,132),(161,3),(165,152),
  (169,8),(173,1),(173,69),(173,167),(181,83),(185,66),(185,107),(191,70),(191,165),(193,152),
  (197,13),(199,2),(205,160),(209,9),(215,148),(221,0),(221,142),(233,71),(235,32),(235,76),
  (251,51),(253,99),(253,162),(263,29),(265,41),(271,68),(276,210),(281,53),(281,81),(283,161),
  (293,183),(297,254),(299,10),(303,120),(305,123),(307,130),(319,72),(319,207),(323,92),(323,231),
  (329,112),(333,231),(347,271),(359,217),(371,42),(371,115),(373,161),(376,10),(377,351),(388,365),
  (397,123),(397,203),(401,40),(403,266),(403,271),(409,160),(415,98),(417,377),(419,327),(424,283),
  (425,26),(425,100),(431,12),(431,34),(433,348),(436,137),(443,28),(451,108),(453,108),(455,353),
  (455,376),(461,196),(461,457),(463,392),(478,86),(485,411),(488,239),(491,121),(491,297),
  (491,298),(491,302),(509,73),(509,241),(511,449),(536,436),(543,510),(545,290),(551,19),(551,33),
  (553,23),(557,158),(560,356),(570,326),(570,515),(577,439),(583,156),(583,555),(589,130),
  (593,351),(593,480),(595,581),(601,28),(601,151),(607,605),(611,439),(611,498),(611,561),
  (619,600),(629,270),(629,590),(635,18),(637,177),(641,609),(655,192),(657,491),(661,365),
  (664,316),(671,2),(675,501),(683,188),(683,583),(685,528),(697,42),(709,509),(719,590),(723,45),
  (737,24),(741,123),(743,8),(755,623),(785,408),(785,433),(793,634),(803,543),(803,682),(811,8),
  (811,79),(835,613),(871,27),(895,463),(895,765),(905,346),(1001,721),(1015,86),(1125,831),
  (1161,219),(1755,963)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  ¬ ((4 * 10 ^ (12 * j + 3) + 1).Prime ∧ ((4 * 10 ^ (12 * j + 3) - 13) / 9).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a116020_R1_H2_R1.H1 := by
  intro h1 h2 n hn h12 _ both
  obtain ⟨j, rfl⟩ : ∃ j, n = 12 * j + 3 := ⟨n / 12, by omega⟩
  have hj : 1 ≤ j := by omega
  exact Classical.by_cases (fun h => h1 j hj h both)
    (fun h => h2 j hj (fun c hc he => h ⟨c, hc, he⟩) both)

end OMA.R_oeis_a116020_R1_H2_R1_H1_R1
