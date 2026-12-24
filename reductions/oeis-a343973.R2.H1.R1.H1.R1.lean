import OMAReductions.R_oeis_a343973_R2_H1_R1

-- Reduction oeis-a343973.R2.H1.R1.H1.R1 of step oeis-a343973.R2.H1.R1.H1
-- Credit: @zepedroc

namespace OMA.R_oeis_a343973_R2_H1_R1_H1_R1

/-- Covering classes (proved by periodicity). Each pair (M, s) of the list stands for the residue
class k = s mod M. A prime q other than 2 and 3 divides 96 * 4096^k + 1 exactly when 4096^k = -1/96
mod q, and that is a single residue class of k modulo the order M of 4096 modulo q, or no k at all;
the same holds for 192 * 4096^k + 1 with -1/192. The 194 classes of the list come from 187 primes q
between 11 and 1422061 (97 gives (4,0), 11 gives (5,1), 29 gives (7,5), 67 gives (11,10), 79 gives
(13,2), 53 gives (13,9), 103 gives (17,3), 307 gives (17,13)). Seven of the primes give two classes,
one for each number, as 439 gives (73,43) and (73,49). Each q is below 96 * 4096^5 + 1, so for k at
least 5 it is a proper divisor and the two numbers are not both prime. The bound on k is needed: k =
0 lies in the class (4,0) and gives the primes 97 and 193. Thirteen of the classes are the sieve of
the target: (5,1) is its premise k not 1 mod 5 (the prime 11 divides 96 * 4096^k + 1 for these k)
and the other twelve are its own list (primes 97, 29, 53, 79, 67, 131, 199, 1873, 463, 547, 1093 and
2861 in the parent reduction). The other 181 were chosen greedily, by exponents gained per character
of this statement, among the 6774 classes of modulus at most 40000 that come from primes q below
20000000. Among the exponents the target leaves (k at least 5, k not 1 mod 5, k in none of its
twelve classes: 20885 of every 60060 consecutive k), 65.1 percent lie in one of the 194 classes
(counted for k below 120120000); all 6774 classes together would reach 82.8 percent. The periodic
divisor method is the one of the parent reduction oeis-a343973.R2.H1.R1 by @mwbimh, carried from 12
classes to 194. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  (∃ c ∈ ([
  (4,0),(5,1),(7,5),(11,10),(13,2),(13,9),(17,3),(17,13),(25,23),(29,22),(33,9),(41,38),(45,28),
  (47,7),(49,9),(53,7),(61,34),(63,24),(65,64),(67,24),(71,50),(73,23),(73,43),(73,49),(77,16),
  (78,27),(79,71),(81,32),(83,63),(87,40),(89,87),(91,32),(91,84),(93,47),(99,20),(103,19),(107,83),
  (113,24),(121,47),(121,63),(121,92),(121,102),(125,53),(127,20),(131,105),(133,59),(137,71),
  (139,133),(147,42),(153,121),(161,116),(169,88),(169,110),(169,124),(173,59),(173,68),(175,168),
  (177,47),(185,48),(193,30),(193,82),(197,154),(205,118),(205,187),(207,156),(209,148),(213,10),
  (217,18),(221,102),(230,124),(233,60),(233,98),(233,196),(241,168),(257,167),(261,67),(265,233),
  (267,190),(271,63),(277,51),(281,4),(281,213),(293,33),(293,86),(297,248),(311,27),(311,45),
  (313,305),(319,316),(320,94),(320,233),(321,224),(329,176),(337,285),(341,169),(355,307),
  (367,148),(377,193),(387,33),(389,326),(395,258),(397,278),(397,311),(409,105),(409,286),(411,55),
  (413,127),(413,288),(417,152),(430,283),(439,409),(445,89),(467,208),(469,302),(473,357),
  (475,312),(481,348),(485,335),(486,69),(493,337),(497,95),(503,468),(509,47),(511,9),(513,436),
  (517,187),(517,397),(531,139),(545,365),(553,249),(557,29),(557,354),(563,433),(569,477),
  (577,164),(583,62),(589,342),(589,561),(593,94),(594,321),(597,367),(601,188),(601,238),(605,64),
  (607,548),(611,448),(619,131),(629,380),(631,30),(637,625),(641,82),(641,486),(643,591),(649,632),
  (650,302),(651,107),(653,247),(661,491),(671,270),(683,340),(685,69),(685,680),(693,233),
  (697,541),(711,359),(713,198),(715,143),(719,328),(721,542),(725,354),(726,625),(738,605),
  (739,216),(739,414),(741,390),(747,135),(749,549),(752,277),(785,542),(803,204),(825,177),
  (833,662),(865,667),(871,7),(885,627),(889,799),(895,582),(913,704),(922,133),(949,11),(973,111),
  (1015,577),(1045,964),(1065,65)] : List (ℕ × ℕ)), k % c.1 = c.2) →
  ¬ ((96 * 4096 ^ k + 1).Prime ∧ (192 * 4096 ^ k + 1).Prime)

/-- The open core: 96 * 4096^k + 1 and 192 * 4096^k + 1 are not both prime for the exponents k at
least 5 lying in none of the 194 covering classes (the same list as in the first hypothesis, pairs
(M, s) meaning k = s mod M). The list contains the whole sieve of the target, the class (5,1) and
its twelve classes, so these exponents are among the ones the target leaves, and they are 34.9
percent of them (14578101 of 41769999 for k below 120120000); the first ones are k = 14, 17, 25, 39,
57, 70, 77, 78, 85, 90. Of the 117 of them below k = 1000, 35 give two numbers with no prime factor
below 20000000, so no periodic divisor below that bound reaches them, and with every class from a
prime below 20000000 and a modulus up to 40000 the covered part would only grow from 65.1 to 82.8
percent: covering congruences alone are not expected to finish. For k = 17 the first number, 3 *
2^209 + 1, is prime (Proth test), so only the second number can exclude that exponent (it is
divisible by 1358437, a prime for which 4096 has order above 40000). What is left is the conjecture
of OEIS A343973 (no prime p above 383 has p - 1 and p + 1 both of the form 2^i times 1 or a prime;
here p = 192 * 4096^k + 1, with p - 1 = 3 * 2^(12 k + 6) and p + 1 = 2 * (96 * 4096^k + 1))
restricted to the exponents outside the covering classes. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  (∀ c ∈ ([
  (4,0),(5,1),(7,5),(11,10),(13,2),(13,9),(17,3),(17,13),(25,23),(29,22),(33,9),(41,38),(45,28),
  (47,7),(49,9),(53,7),(61,34),(63,24),(65,64),(67,24),(71,50),(73,23),(73,43),(73,49),(77,16),
  (78,27),(79,71),(81,32),(83,63),(87,40),(89,87),(91,32),(91,84),(93,47),(99,20),(103,19),(107,83),
  (113,24),(121,47),(121,63),(121,92),(121,102),(125,53),(127,20),(131,105),(133,59),(137,71),
  (139,133),(147,42),(153,121),(161,116),(169,88),(169,110),(169,124),(173,59),(173,68),(175,168),
  (177,47),(185,48),(193,30),(193,82),(197,154),(205,118),(205,187),(207,156),(209,148),(213,10),
  (217,18),(221,102),(230,124),(233,60),(233,98),(233,196),(241,168),(257,167),(261,67),(265,233),
  (267,190),(271,63),(277,51),(281,4),(281,213),(293,33),(293,86),(297,248),(311,27),(311,45),
  (313,305),(319,316),(320,94),(320,233),(321,224),(329,176),(337,285),(341,169),(355,307),
  (367,148),(377,193),(387,33),(389,326),(395,258),(397,278),(397,311),(409,105),(409,286),(411,55),
  (413,127),(413,288),(417,152),(430,283),(439,409),(445,89),(467,208),(469,302),(473,357),
  (475,312),(481,348),(485,335),(486,69),(493,337),(497,95),(503,468),(509,47),(511,9),(513,436),
  (517,187),(517,397),(531,139),(545,365),(553,249),(557,29),(557,354),(563,433),(569,477),
  (577,164),(583,62),(589,342),(589,561),(593,94),(594,321),(597,367),(601,188),(601,238),(605,64),
  (607,548),(611,448),(619,131),(629,380),(631,30),(637,625),(641,82),(641,486),(643,591),(649,632),
  (650,302),(651,107),(653,247),(661,491),(671,270),(683,340),(685,69),(685,680),(693,233),
  (697,541),(711,359),(713,198),(715,143),(719,328),(721,542),(725,354),(726,625),(738,605),
  (739,216),(739,414),(741,390),(747,135),(749,549),(752,277),(785,542),(803,204),(825,177),
  (833,662),(865,667),(871,7),(885,627),(889,799),(895,582),(913,704),(922,133),(949,11),(973,111),
  (1015,577),(1045,964),(1065,65)] : List (ℕ × ℕ)), k % c.1 ≠ c.2) →
  ¬ ((96 * 4096 ^ k + 1).Prime ∧ (192 * 4096 ^ k + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a343973_R2_H1_R1.H1 := by
  intro h1 h2 k hk _ _
  exact Classical.by_cases (fun h => h1 k hk h)
    (fun h => h2 k hk (fun c hc he => h ⟨c, hc, he⟩))

end OMA.R_oeis_a343973_R2_H1_R1_H1_R1
