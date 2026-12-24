import OMAReductions.R_oeis_a116020_R1_H1_R1

-- Reduction oeis-a116020.R1.H1.R1.H1.R1 of step oeis-a116020.R1.H1.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a116020_R1_H1_R1_H1_R1

/-- Covering classes (proved by periodicity). The target has n = 6 mod 12; write n = 12 j + 6. Each
pair (M, s) of the list stands for the residue class j = s mod M. A prime q other than 2, 3 and 5
divides 4 * 10^n + 1 exactly when (10^12)^j = -1 / (4 * 10^6) mod q, and it divides
(4 * 10^n - 13) / 9 exactly when (10^12)^j = 13 / (4 * 10^6) mod q (9 divides 4 * 10^n - 13 and q is
prime to 9); each condition is a single residue class of j modulo the order M of 10^12 modulo q, or
no j at all. The 193 classes of the list come from 180 primes q between 23 and 6712729, 91 classes
through the first number and 102 through the second (41 gives (5,0), 23 gives (11,1), 89 gives
(11,10), 157 gives (13,10), 53 gives (13,12), 4013 gives (17,4), 277 gives (23,12) and (23,15), 601
gives (25,16), 113 gives (28,5)); for j at least 1 both numbers are above 4 * 10^17, so q is a
proper divisor and the two numbers are not both prime (for j = 0 the first number is
4000001 = 41 * 97561). Six classes are the sieve of the target: (5,0) is n = 1 mod 5 (prime 41),
(13,12) is n = 7 mod 13 (prime 53), (11,1) is n = 18 mod 22 (prime 23), (11,10) is n = 38 mod 44
(prime 89), (49,23) is n = 86 mod 98 (prime 197) and (33,4) is n = 54 mod 99 (prime 397); the other
three conditions of the target (n not 2 mod 21, not 46 mod 60, not 74 mod 78) always hold for n = 6
mod 12. The other 187 classes were chosen greedily, by exponents gained per character of the
hypothesis, among the 6763 classes of modulus at most 40000 that come from primes q below 20000000.
Among the exponents of the target with n below 6 * 10^8 (n = 12 j + 6 outside the six sieve
classes), 70.8 percent lie in one of these 187 classes; all 6763 classes together would reach 85.7
percent. The periodic divisor method is the one of the parent reductions oeis-a116020.R1 (@Value-DD)
and oeis-a116020.R1.H1.R1 (@EN1AK). -/
def H1 : Prop :=
  ∀ j : ℕ,
  (∃ c ∈ ([
  (5,0),(11,1),(11,10),(13,10),(13,12),(17,4),(23,12),(23,15),(25,16),(28,5),(33,4),(43,27),(43,33),
  (49,23),(50,33),(53,47),(58,50),(61,27),(64,8),(65,42),(65,56),(73,26),(75,73),(77,50),(79,7),
  (83,45),(87,16),(87,73),(89,43),(97,68),(101,42),(101,81),(116,4),(116,31),(125,61),(127,73),
  (131,37),(131,46),(131,105),(133,20),(133,80),(137,39),(139,20),(151,88),(153,134),(155,18),
  (162,158),(163,89),(163,133),(165,28),(169,5),(169,81),(170,64),(170,102),(172,61),(173,37),
  (173,112),(175,7),(185,9),(185,153),(193,7),(197,62),(197,173),(199,151),(209,118),(214,31),
  (215,88),(215,213),(233,129),(238,155),(243,201),(245,112),(251,122),(253,162),(253,225),(257,37),
  (260,183),(271,0),(271,97),(277,22),(277,83),(281,123),(281,151),(290,11),(293,256),(298,102),
  (298,212),(299,234),(303,44),(305,199),(307,185),(309,270),(319,15),(319,311),(323,11),(323,57),
  (325,288),(326,318),(329,17),(329,137),(333,314),(341,30),(341,239),(343,189),(347,184),(350,93),
  (359,127),(373,254),(383,25),(388,36),(397,222),(403,165),(403,170),(403,241),(409,262),(416,105),
  (425,132),(433,23),(433,87),(433,332),(443,316),(451,134),(451,446),(453,221),(455,208),(455,239),
  (469,162),(471,305),(475,292),(485,7),(487,417),(491,174),(491,179),(493,473),(499,56),(503,54),
  (505,214),(509,398),(511,321),(511,366),(517,367),(535,51),(535,304),(542,221),(545,291),
  (548,420),(553,161),(553,422),(559,52),(559,381),(574,400),(583,409),(589,83),(589,218),(589,292),
  (593,35),(593,499),(595,109),(595,432),(595,517),(601,301),(604,152),(607,453),(608,282),
  (611,263),(611,345),(611,408),(619,445),(637,620),(641,128),(657,104),(673,102),(680,627),
  (690,669),(709,439),(709,686),(713,49),(719,410),(725,127),(725,699),(728,20),(731,247),(731,474),
  (731,666),(755,434),(775,172),(793,39),(805,482),(820,371),(845,587),(875,563),(890,504),
  (935,499)] : List (ℕ × ℕ)), j % c.1 = c.2) →
  ¬ ((4 * 10 ^ (12 * j + 6) + 1).Prime ∧ ((4 * 10 ^ (12 * j + 6) - 13) / 9).Prime)

/-- The open core: the statement of the target, with n = 12 j + 6, for the exponents j lying in none
of the 193 covering classes (the same list as in the first hypothesis, pairs (M, s) meaning j = s
mod M). Nothing of the target is lost: n is at least 4, the six sieve conditions of the target that
can fail for n = 6 mod 12 are the classes (5,0), (13,12), (11,1), (11,10), (49,23) and (33,4) of the
list, and the other three always hold. These exponents are 29.2 percent of those of the target with
n below 6 * 10^8 (8309893 of 28497218); the first ones are j = 2, 3, 6, 13, 14, 19, 24, 29, 48, 53,
that is n = 30, 42, 78, 162, 174, 234, 294, 354, 582, 642. Of the 155 of them below j = 1000, 45
give two numbers with no prime factor below 20000000, so no periodic divisor below that bound
reaches them (for each of these 45 a Fermat test to base 3 still shows that one of the two numbers
is composite), and with every class from a prime below 20000000 and a modulus up to 40000 the
covered part would only grow from 70.8 to 85.7 percent: covering congruences alone are not expected
to finish. What is left is the conjecture of Farideh Firoozbakht recorded in OEIS A116020
(4 * 10^n + 1 and (4 * 10^n - 13) / 9 are both prime only for n = 1, 2, 3) restricted to the
exponents n = 6 mod 12 outside the covering classes. -/
def H2 : Prop :=
  ∀ j : ℕ,
  (∀ c ∈ ([
  (5,0),(11,1),(11,10),(13,10),(13,12),(17,4),(23,12),(23,15),(25,16),(28,5),(33,4),(43,27),(43,33),
  (49,23),(50,33),(53,47),(58,50),(61,27),(64,8),(65,42),(65,56),(73,26),(75,73),(77,50),(79,7),
  (83,45),(87,16),(87,73),(89,43),(97,68),(101,42),(101,81),(116,4),(116,31),(125,61),(127,73),
  (131,37),(131,46),(131,105),(133,20),(133,80),(137,39),(139,20),(151,88),(153,134),(155,18),
  (162,158),(163,89),(163,133),(165,28),(169,5),(169,81),(170,64),(170,102),(172,61),(173,37),
  (173,112),(175,7),(185,9),(185,153),(193,7),(197,62),(197,173),(199,151),(209,118),(214,31),
  (215,88),(215,213),(233,129),(238,155),(243,201),(245,112),(251,122),(253,162),(253,225),(257,37),
  (260,183),(271,0),(271,97),(277,22),(277,83),(281,123),(281,151),(290,11),(293,256),(298,102),
  (298,212),(299,234),(303,44),(305,199),(307,185),(309,270),(319,15),(319,311),(323,11),(323,57),
  (325,288),(326,318),(329,17),(329,137),(333,314),(341,30),(341,239),(343,189),(347,184),(350,93),
  (359,127),(373,254),(383,25),(388,36),(397,222),(403,165),(403,170),(403,241),(409,262),(416,105),
  (425,132),(433,23),(433,87),(433,332),(443,316),(451,134),(451,446),(453,221),(455,208),(455,239),
  (469,162),(471,305),(475,292),(485,7),(487,417),(491,174),(491,179),(493,473),(499,56),(503,54),
  (505,214),(509,398),(511,321),(511,366),(517,367),(535,51),(535,304),(542,221),(545,291),
  (548,420),(553,161),(553,422),(559,52),(559,381),(574,400),(583,409),(589,83),(589,218),(589,292),
  (593,35),(593,499),(595,109),(595,432),(595,517),(601,301),(604,152),(607,453),(608,282),
  (611,263),(611,345),(611,408),(619,445),(637,620),(641,128),(657,104),(673,102),(680,627),
  (690,669),(709,439),(709,686),(713,49),(719,410),(725,127),(725,699),(728,20),(731,247),(731,474),
  (731,666),(755,434),(775,172),(793,39),(805,482),(820,371),(845,587),(875,563),(890,504),
  (935,499)] : List (ℕ × ℕ)), j % c.1 ≠ c.2) →
  ¬ ((4 * 10 ^ (12 * j + 6) + 1).Prime ∧ ((4 * 10 ^ (12 * j + 6) - 13) / 9).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a116020_R1_H1_R1.H1 := by
  intro h1 h2 n _ h12 _ _ _ _ _ _ _ _ _
  obtain ⟨j, rfl⟩ : ∃ j, n = 12 * j + 6 := ⟨n / 12, by omega⟩
  exact Classical.by_cases (fun h => h1 j h) (fun h => h2 j (fun c hc he => h ⟨c, hc, he⟩))

end OMA.R_oeis_a116020_R1_H1_R1_H1_R1
