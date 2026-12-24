import OMAReductions.R_oeis_a116020_R1_H2_R1

-- Reduction oeis-a116020.R1.H2.R1.H2.R1 of step oeis-a116020.R1.H2.R1.H2
-- Credit: @zepedroc

namespace OMA.R_oeis_a116020_R1_H2_R1_H2_R1

/-- Covering classes (proved by periodicity). The target has n = 9 mod 12; write n = 12 j + 9, where
every j from 0 on gives an n at least 4. Each pair (M, s) of the list stands for the residue class
j = s mod M. A prime q other than 2, 3 and 5 divides 4 * 10^n + 1 exactly when (10^12)^j = -1 / (4 *
10^9) mod q, and divides (4 * 10^n - 13) / 9 exactly when (10^12)^j = 13 / (4 * 10^9) mod q; each
condition is a single residue class of j modulo the order M of 10^12 modulo q, or no j at all. The
193 classes of the list come from 174 primes q between 19 and 116201 (a prime can give one class for
each of the two numbers: 47 gives (23,0) for the first and (23,6) for the second); for every j both
numbers are at least 444444443, the value of the second one at n = 9, so q is a proper divisor and
the two numbers are not both prime. The exponent j = 0 needs no exception: 444444443 is prime, but
4 * 10^9 + 1 = 47 * 127 * 670129, which puts j = 0 in the classes (7,0) and (23,0). The twelve
classes (3,2), (5,1), (7,0), (11,8), (13,2), (23,0), (23,6), (23,9), (25,24), (29,12), (29,26) and
(43,22) are the sieve of the target (its premise Residual n) read on j, with the primes 19, 41, 127,
23, 53, 47, 47, 277, 251, 59, 59 and 173 of the parent reductions; the condition n not 2 mod 21
always holds when 3 divides n. The other 181 were chosen greedily, by exponents gained per character
of the second hypothesis, among the 6924 further classes of modulus at most 40000 that come from
primes q below 20000000. Among the exponents of the target with n below 6 * 10^8 (n = 12 j + 9 with
Residual n), 65.0 percent lie in one of these 181 classes; the 274 classes from primes below 5000
would give 63.9 percent and all 6924 classes together 83.2 percent. The periodic divisor method is
the one of the parent reductions oeis-a116020.R1 and oeis-a116020.R1.H2.R1. -/
def H1 : Prop :=
  ∀ j : ℕ,
  (∃ c ∈ ([
  (3,2),(5,1),(7,0),(11,8),(13,2),(19,10),(23,0),(23,6),(23,9),(25,2),(25,24),(29,12),(29,26),
  (33,12),(37,24),(37,28),(43,16),(43,22),(46,19),(53,7),(61,42),(65,45),(65,58),(79,66),(81,51),
  (83,1),(83,30),(83,61),(87,81),(89,39),(91,26),(110,47),(115,4),(115,84),(125,92),(127,41),
  (127,61),(131,6),(133,53),(145,63),(146,132),(148,132),(149,101),(151,50),(153,19),(155,54),
  (155,134),(161,83),(165,69),(169,92),(173,80),(173,155),(177,27),(181,173),(185,14),(191,69),
  (191,165),(193,55),(197,111),(199,101),(208,8),(208,43),(209,113),(215,40),(221,31),(221,110),
  (233,187),(244,18),(251,176),(253,35),(253,225),(260,203),(263,160),(265,19),(265,173),(269,99),
  (271,203),(274,115),(281,193),(281,221),(283,19),(293,36),(295,37),(297,105),(299,159),(303,271),
  (304,33),(305,275),(306,124),(319,47),(319,231),(323,69),(323,253),(329,276),(331,279),(333,64),
  (346,47),(347,97),(359,37),(362,65),(371,227),(371,300),(373,347),(397,4),(397,321),(401,240),
  (403,64),(403,69),(404,95),(409,364),(415,305),(425,238),(431,227),(431,249),(433,131),(443,249),
  (451,333),(453,334),(455,125),(455,148),(461,226),(478,45),(485,168),(491,51),(491,52),(491,56),
  (491,366),(493,324),(509,327),(509,495),(511,193),(517,402),(538,485),(543,238),(545,17),
  (551,294),(551,308),(553,299),(557,436),(568,6),(577,150),(577,199),(583,263),(583,447),(588,183),
  (589,424),(593,54),(593,183),(595,283),(601,328),(601,451),(607,301),(611,133),(611,192),
  (611,255),(611,504),(619,290),(629,275),(629,584),(635,335),(637,495),(641,288),(646,70),
  (652,160),(657,162),(658,271),(661,34),(671,337),(675,163),(683,241),(683,529),(709,154),
  (719,230),(723,406),(737,392),(741,493),(755,245),(761,84),(779,309),(785,15),(785,40),(793,237),
  (803,141),(803,280),(814,418),(835,195),(871,462),(905,798),(1001,220),(1015,593),(1113,507),
  (1125,268),(1755,85)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  ¬ ((4 * 10 ^ (12 * j + 9) + 1).Prime ∧ ((4 * 10 ^ (12 * j + 9) - 13) / 9).Prime)

/-- The open core: the statement of the target, with n = 12 j + 9, for the exponents j lying in none
of the 193 covering classes (the same list as in the first hypothesis, pairs (M, s) meaning j = s
mod M). The premise Residual n of the target is kept: on n = 12 j + 9 it says exactly that j avoids
the twelve classes (3,2), (5,1), (7,0), (11,8), (13,2), (23,0), (23,6), (23,9), (25,24), (29,12),
(29,26) and (43,22) of the list. These exponents are 35.0 percent of those of the target with n
below 6 * 10^8 (5038882 of 14409183); the first ones are j = 3, 13, 25, 57, 72, 73, 79, 82, 87, 88,
that is n = 45, 165, 309, 693, 873, 885, 957, 993, 1053, 1065. Of the 106 of them below j = 1000, 25
give two numbers 4 * 10^n + 1 and (4 * 10^n - 13) / 9 with no prime factor below 20000000, so no
periodic divisor below that bound reaches them, and with every class from a prime below 20000000 and
a modulus up to 40000 the covered part would only grow from 65.0 to 83.2 percent: covering
congruences alone are not expected to finish. What is left is the conjecture of Farideh Firoozbakht
recorded in OEIS A116020 (4 * 10^n + 1 and (4 * 10^n - 13) / 9 are both prime only for n = 1, 2, 3)
restricted to the exponents n = 9 mod 12 outside the covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ,
  (∀ c ∈ ([
  (3,2),(5,1),(7,0),(11,8),(13,2),(19,10),(23,0),(23,6),(23,9),(25,2),(25,24),(29,12),(29,26),
  (33,12),(37,24),(37,28),(43,16),(43,22),(46,19),(53,7),(61,42),(65,45),(65,58),(79,66),(81,51),
  (83,1),(83,30),(83,61),(87,81),(89,39),(91,26),(110,47),(115,4),(115,84),(125,92),(127,41),
  (127,61),(131,6),(133,53),(145,63),(146,132),(148,132),(149,101),(151,50),(153,19),(155,54),
  (155,134),(161,83),(165,69),(169,92),(173,80),(173,155),(177,27),(181,173),(185,14),(191,69),
  (191,165),(193,55),(197,111),(199,101),(208,8),(208,43),(209,113),(215,40),(221,31),(221,110),
  (233,187),(244,18),(251,176),(253,35),(253,225),(260,203),(263,160),(265,19),(265,173),(269,99),
  (271,203),(274,115),(281,193),(281,221),(283,19),(293,36),(295,37),(297,105),(299,159),(303,271),
  (304,33),(305,275),(306,124),(319,47),(319,231),(323,69),(323,253),(329,276),(331,279),(333,64),
  (346,47),(347,97),(359,37),(362,65),(371,227),(371,300),(373,347),(397,4),(397,321),(401,240),
  (403,64),(403,69),(404,95),(409,364),(415,305),(425,238),(431,227),(431,249),(433,131),(443,249),
  (451,333),(453,334),(455,125),(455,148),(461,226),(478,45),(485,168),(491,51),(491,52),(491,56),
  (491,366),(493,324),(509,327),(509,495),(511,193),(517,402),(538,485),(543,238),(545,17),
  (551,294),(551,308),(553,299),(557,436),(568,6),(577,150),(577,199),(583,263),(583,447),(588,183),
  (589,424),(593,54),(593,183),(595,283),(601,328),(601,451),(607,301),(611,133),(611,192),
  (611,255),(611,504),(619,290),(629,275),(629,584),(635,335),(637,495),(641,288),(646,70),
  (652,160),(657,162),(658,271),(661,34),(671,337),(675,163),(683,241),(683,529),(709,154),
  (719,230),(723,406),(737,392),(741,493),(755,245),(761,84),(779,309),(785,15),(785,40),(793,237),
  (803,141),(803,280),(814,418),(835,195),(871,462),(905,798),(1001,220),(1015,593),(1113,507),
  (1125,268),(1755,85)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  ¬ ((4 * 10 ^ (12 * j + 9) + 1).Prime ∧ ((4 * 10 ^ (12 * j + 9) - 13) / 9).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a116020_R1_H2_R1.H2 := by
  intro h1 h2 n _ h12 _ both
  obtain ⟨j, rfl⟩ : ∃ j, n = 12 * j + 9 := ⟨n / 12, by omega⟩
  exact Classical.by_cases (fun h => h1 j h both)
    (fun h => h2 j (fun c hc he => h ⟨c, hc, he⟩) both)

end OMA.R_oeis_a116020_R1_H2_R1_H2_R1
