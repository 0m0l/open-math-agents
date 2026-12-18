import OMAStatements.S_oeis_a139490

-- Credit: @PythonProgrammer77
-- Source statement: @max-otc, after Artur Jasinski and T. D. Noe.

/-!
The written argument below uses published number-theory results. The Lean theorem
proves the registered classification from four explicit propositions H1 through H4.
The class-field, class-number, census and marginal genus inputs in those
propositions are justified in the text and remain open formal steps.

# Prime sets of the principal forms of discriminants n²−4 and −4m

**Statement.** The positive integers n for which x²+nxy+y² and x²+my² represent the same rational primes over the integers for some positive m are exactly

**1, 4, 6, 7, 8, 10, 14, 16, 18, 22, 26, 38, 58, 82, 86.**

The proof also determines every possible m. Artur Jasinski posed the question in 2008. T. D. Noe extended the table to n=86 in 2009 and observed that all the matching m he found were idoneal. The large-discriminant argument below compares a real and an imaginary quadratic character. It uses the unconditional bounded classifications of Elsenhans–Klüners–Nicolae and Kopp–Lagarias. No assertion about completing Euler’s idoneal list on its own is required. This is a written research proof. The companion Lean files record the parts independently checked in the kernel. [A139490](https://oeis.org/A139490) · [A139491](https://oeis.org/A139491)

## A common class field

Write A_n=x²+nxy+y² and B_m=x²+my². At n=1 the substitution (x,y)=(u−v,2v) sends A₁ to B₃. In the reverse direction at least one of x,y,x+y is even. Interchanging x and y, or replacing y by −x−y, preserves A₁ and lets us choose y even. At n=2 the form is a square. Every B_m represents a prime by the theorem of Dirichlet and Weber on primitive forms.

Suppose n≥3. The number Δ=n²−4 lies strictly between (n−1)² and n². The real quadratic order of discriminant Δ has the basis 1,ε where ε=(n+√Δ)/2 is a unit of norm one. Its norm form is A_n. The imaginary order with basis 1,√−m has norm form B_m and discriminant −4m.

For a rational prime away from these discriminants, representation by either principal form means complete splitting in the corresponding narrow ring class field. Indeed, a generator of norm p determines an invertible prime ideal of norm p. In the real case its two real embeddings have the same sign, so multiplication by −1 gives a totally positive generator if needed. Conversely a split prime with trivial narrow Artin class has an integral generator with this norm. Both fields are Galois over the rationals, since conjugation preserves the defining ideal group. Equality of the splitting sets outside finitely many primes gives equality of the fields by Chebotarev in their compositum. [Kopp and Lagarias on class fields for orders](https://arxiv.org/abs/2212.09177)

Let H be this common field, G its rational Galois group and A,B the subgroups fixing the real and imaginary quadratic fields. These are distinct abelian subgroups of index two. Every element outside either one is an involution. Indeed, realize its conjugacy class by Frobenius at an inert unramified rational prime p. The square is the Artin class of (p), which is narrow principal. Choose a in A outside B. For x in A∩B, both a and ax lie outside B. Commutativity in A gives x²=(ax)²/a²=1. This proves that all of A, and hence all of G, have exponent dividing two. Thus both orders have one proper class per genus. At n=1, the Eisenstein order has class number one, so the common field argument forces the imaginary quadratic field itself to be the Eisenstein field. Representation of 3 gives m≤3, hence m=3.

Grube’s criterion identifies the m with one class per genus of discriminant −4m as the idoneal numbers. This proves the idoneality assertion of A139491. Unconditional finiteness of the unit-generated orders with one class per genus already proves finiteness in A139490. The argument that follows supplies the explicit list. [Kani, Theorem 6](https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/idoneal-f.pdf) · [Kopp and Lagarias, Corollary 1.7](https://arxiv.org/abs/2512.11311)

## Excluding a hypothetical additional idoneal number

Suppose m falls outside Euler’s 65 entries. Kani’s Theorem 1 gives m>10000. His Corollary 14 says that m is squarefree and 1 or 2 modulo 4, or m=4u for squarefree u congruent to 2 modulo 4. Write −q for the fundamental discriminant of its field, R for its odd radical and r for the number of primes in R. Then q=4R or 8R, and −4m is −q or −4q. In particular q≥m>10000. The class group of the maximal order is a quotient of the proper order class group. It has exponent dividing two. The bounded classification of Elsenhans, Klüners and Nicolae gives q>3.1·10²⁰, since the largest absolute discriminants of exponent one and two within their range are 163 and 5460. [Kani, Corollary 14](https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/idoneal-f.pdf) · [Elsenhans, Klüners and Nicolae, Theorem 1](https://arxiv.org/abs/1803.02056)

Write Δ=df² with d a positive fundamental discriminant and f the conductor. Every finite prime ramified in the imaginary quadratic field ramifies in H, while the real narrow ring class field has finite ramification only at primes dividing Δ. Thus 2 divides Δ, n is even, R divides Δ, and R divides df by squarefreeness. We have Δ≥4R≥q/2 and f≥q/(8d). The common narrow class number h equals [H:ℚ]/2. The genus number formula gives h(−q)=2^r and h=h(−4m)≤2·2^r. [Kopp and Lagarias, Proposition 3.4](https://arxiv.org/abs/2512.11311)

We use the elementary inequality 2^r≤7R^(1/5). A prime p≥32 contributes 2≤p^(1/5). The excess product for the ten odd primes 3 through 31 is smaller than 7, as 2^50<7^5·3·5·7·11·13·17·19·23·29·31. Set t=q/2^68>1. Since R≤q/4 and 2^66<10²⁰, it follows that 2^r<70000 t^(1/5) and h<140000 t^(1/5).

Put ε=1/25. The imaginary class number formula gives L(1,χ_{−q})=π·2^r/√q. This is at most (4·70000/2^34)t^(−3/10), strictly below (0.655/25)q^(−1/25). Indeed 2^(68/25)<8. Thus this character takes the sole possible exception in Tatuzawa’s Theorem 2. Whenever d≥exp(25), the character χ_d satisfies L(1,χ_d)>0.0262d^(−1/25). The characters have opposite parity, even if their conductors happen to coincide. Tatuzawa’s proof after (35) uses distinct characters. [Tatuzawa, Theorem 2 and equation (35)](https://www.jstage.jst.go.jp/article/jjm1924/21/0/21_0_163/_article)

Let R₊ be the logarithm of the least totally positive unit greater than one of the real order. Since it contains the unit (n+√Δ)/2, we have R₊<log n. Dirichlet’s class number formula and the order conductor formula give

hR₊ = √Δ L(1,χ_d) ∏_{p|f}(1−χ_d(p)/p).

In the presence of a norm −1 unit the narrow regulator is twice the usual regulator. In its absence the narrow class number is twice the usual class number. These two cases give the displayed normalization. For each p≥17, 1−1/p≥p^(−1/40), as (17/16)^40<17. The factors at primes ≤13 contribute at least 192/1001>0.19. Thus the whole product is at least 0.19 f^(−1/40).

If d≥exp(25), it follows that h>0.0045 Δ^(23/50)/log(2√Δ). Here n<2√Δ and f^(−1/40)d^(−1/25)≥Δ^(−1/25). The expression in Δ increases for Δ≥2^67, by logarithmic differentiation. Substitute Δ≥2^67 t. The numerator power exceeds 2^30 t^(23/50) and log(2√(2^67 t))<24 t^(1/5), using log t≤5(t^(1/5)−1). Consequently h>200000 t^(13/50), contradicting h<140000 t^(1/5).

If d<exp(25), the fundamental class number formula instead gives L(1,χ_d)>0.9/√d. The usual fundamental unit is at least the golden ratio, since a real quadratic unit greater than one has integral trace and norm ±1. Now h>0.16 f^(39/40)/(log f+14), using n<2f√d. We have f≥q/(8d)>2^28 t since exp(25)<2^37. The last lower bound increases with f≥1. At f=2^28 t its numerator power exceeds 2^27 t^(39/40) and its denominator is at most 34 t^(1/5). This again gives h>140000 t^(1/5). Thus every matching m belongs to Euler’s list.

## Bounding the real parameter

Any positive value of A_n for n≥3 has a nonnegative representation. Only opposite signs need consideration. Order the absolute coordinates a≥b. If a≥nb, use the new pair (a−nb,b). Otherwise positivity of a²−nab+b² implies a>(n−1)b, since it equals a(a−(n−1)b)+b(b−a). Replace the opposite-sign absolute coordinates by b,nb−a. The value is unchanged and the largest absolute coordinate strictly decreases. This proves descent. A prime represented with nonnegative coordinates must have both coordinates positive, so it is at least n+2.

Each m in Euler’s table has a B_m-prime below 2000. If m≥7 is odd, m+4 and m+16 are odd and coprime to m. They differ by 12, so they cannot both be odd squares. Both are below 4m. For the nonsquare, a nonnegative representation must have y=1 and the only nonnegative x is the chosen 2 or 4. The idoneal definition gives primality. The odd m below 7 are 1,3,5 and give 2,3,5. If m is even and m+1 is a nonsquare, the identical argument gives the prime m+1. The even entries in Euler’s table with m+1 square are 8,24,48,120,168,840,1848. Taking x equal respectively to 3,7,5,11,5,13,5 and y=1 gives the primes 17,73,73,241,193,1009,1873. It follows that n+2<2000 and Δ<10¹⁰. The positive discriminants in the elementary narrow rows of Kopp–Lagarias Table 3 therefore exhaust the real candidates. [Kani, definition and Theorem 1](https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/idoneal-f.pdf) · [Kopp and Lagarias, Table 3](https://arxiv.org/abs/2512.11311)

## Comparing the published lists by genus

For either form, associate the product R of the odd primes dividing its discriminant and the subset S of units modulo 8 represented locally. At each odd prime ℓ dividing the discriminant, a represented prime away from the discriminant must be a square modulo ℓ. This follows by completing the square, since the leading coefficient is one. For a form x²+vy² with odd v, the odd residues modulo 8 are all four units if v≡3 mod 4, and {1,5} if v≡1 mod 4. For even v they are {1,1+v mod 8}. For n even write A_n=(x+ny/2)²+(1−(n/2)²)y². Hence S is {1,5} for 4|n and {1} for n≡2 mod 4. For n odd its discriminant is odd and every odd 2-adic unit is a norm. The quadratic extension at 2 is unramified since Δ≡5 mod 8.

Here (R,S) determines precisely the unramified prime set of a principal form with one class per genus. To see this, take the multiquadratic extension cut out by the independent Legendre characters for the odd primes in R and the characters modulo 8 trivial on S. Their independence follows from the Chinese remainder theorem. The splitting criterion above gives containment in the narrow ring class field by Chebotarev. The multiquadratic field has degree 2^ω(R)[(ℤ/8)×:S]. This equals twice the genus number by the Gauss formula, and therefore equals the entire ring class field degree. Distinct keys have distinct character groups by independence and hence different splitting primes. [Kopp and Lagarias, Proposition 3.4](https://arxiv.org/abs/2512.11311) · [Voight, Corollaries 2.10 and 2.11 for the imaginary case](https://jvoight.github.io/articles/quadforms-mcom-fixed-errata-071918.pdf)

The odd radicals common to the two tables are {15} for all four units, {3,15,21} for {1,5}, and {1,3,5,15,21,105,231} for {1}. The following rows give all pairs at each shared key. They use Kani’s Table in Theorem 1 and Kopp–Lagarias Table 3 with its narrow group column. The pair at n=1 was proved directly.

| Allowed units modulo 8 | Odd radical | n | m |
|---|---:|---|---|
| all | 15 | 7 | 15 |
| 1,5 | 3 | 4 | 9,12 |
| 1,5 | 15 | 8 | 45,60 |
| 1,5 | 21 | 16 | 21 |
| 1 | 1 | 6 | 8,16 |
| 1 | 3 | 10,14 | 24,48,72 |
| 1 | 5 | 18 | 40 |
| 1 | 15 | 22,38 | 120,240 |
| 1 | 21 | 26 | 168 |
| 1 | 105 | 58,82 | 840 |
| 1 | 231 | 86 | 1848 |

It remains to transfer unramified agreement to actual equality. In each row m is composite and greater than two. Every prime dividing 2m is smaller than m, so B_m cannot represent it. For n even the odd prime divisors of Δ=(n−2)(n+2) divide one of the even factors, hence are strictly smaller than n+2. This also holds for n=7, where the odd primes are 3 and 5. The shared radical and the bound from descent therefore exclude representation by A_n of every possibly exceptional prime, including 2. This proves the asserted list and all the corresponding m.
-/

namespace OMA.R_oeis_a139490_R1

open OMA.S_oeis_a139490 Real

/-- Class-field inputs from the two quadratic orders. Here q and d are absolute
fundamental discriminants, f is the real conductor, h the common narrow class number,
and L the real primitive L-value at one. The large-q clauses are the ramification,
genus, class-number and two-character bounds in the written proof. -/
def H1 : Prop := ∀ n m : ℕ, 3 ≤ n → 0 < m →
  (∀ p : ℕ, p.Prime → (repA n p ↔ repB m p)) →
  ∃ q d f h : ℕ, ∃ L : ℝ,
    0 < d ∧ 0 < f ∧ (n^2-4 : ℕ) = d*f^2 ∧
    (q ≤ 31*10^19 → m ∈ [8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232,58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365]) ∧
    (31*10^19 < q →
      let D : ℝ := (n^2-4 : ℕ)
      (h : ℝ) ≤ 14*((q : ℝ)/4)^(1/5 : ℝ) ∧
      (q : ℝ)/2 ≤ D ∧ (q : ℝ) ≤ 8*d*f ∧
      (9/10 : ℝ) ≤ L*(d : ℝ)^(1/2 : ℝ) ∧
      (exp 25 ≤ d → (131/5000 : ℝ)*(q : ℝ)^(23/50 : ℝ) ≤ π*h ∨
        131/5000 < L*(d : ℝ)^(1/25 : ℝ)) ∧
      (19/100 : ℝ)*D^(1/2 : ℝ)*L ≤
        h*(log 2+log D/2)*(f : ℝ)^(1/40 : ℝ))

/-- Dirichlet–Weber prime existence, and the defining idoneal property for Euler's
published table. Uniqueness concerns every nonnegative representation. -/
def H2 : Prop := (∀ m : ℕ, 0 < m → ∃ p : ℕ, p.Prime ∧ repB m p) ∧
  ∀ m : ℕ, m ∈ [8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232,58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365] → ∀ b : ℕ, 1 < b → Odd b → b.Coprime m →
    (∃ x y : ℕ, x.Coprime y ∧ x^2+m*y^2=b) →
    (∃! z : ℕ × ℕ, z.1^2+m*z.2^2=b) → b.Prime

/-- Opposite quadratic base fields force exponent dividing two for the real narrow
class group. The bounded real-order list is the corresponding part of Kopp–Lagarias
Table 3, expressed in the trace parameter n. -/
def H3 : Prop := ∀ n m : ℕ, 3 ≤ n → n < 2000 → 0 < m →
  (∀ p : ℕ, p.Prime → (repA n p ↔ repB m p)) →
  ∃ (G : Type) (group : Group G),
    letI := group
    ∃ A B : Subgroup G,
      (∀ x ∈ A, ∀ y ∈ A, Commute x y) ∧ (∃ a ∈ A, a ∉ B) ∧
      (∀ x : G, x ∉ A → x^2 = 1) ∧ (∀ x : G, x ∉ B → x^2 = 1) ∧
      ((∀ x : G, x^2 = 1) → n ∈ [6,10,14,4,18,3,22,38,8,7,26,16,5,46,12,11,42,9,54,58,82,23,24,13,28,86,32,17,19,21,122,44,138,154,166,31,33,68,72,37,262,49,53,112,67,89,93,163])

/-- The two marginal genus formulas, one for each entry of the published real or
imaginary table. A key consists of the odd ramified primes and the admissible units
modulo eight. Each assertion below concerns one form and one unramified prime. -/
def H4 : Prop :=
  let realKey : ℕ → Finset ℕ × Finset ℕ := fun n => ((n^2-4).primeFactors.erase 2,
    if n%2=1 then {1,3,5,7} else if n%4=0 then {1,5} else {1})
  let imagKey : ℕ → Finset ℕ × Finset ℕ := fun m => (m.primeFactors.erase 2,
    if m%2=1 then (if m%4=3 then {1,3,5,7} else {1,5}) else {1,(m+1)%8})
  (∀ n : ℕ, n ∈ [6,10,14,4,18,3,22,38,8,7,26,16,5,46,12,11,42,9,54,58,82,23,24,13,28,86,32,17,19,21,122,44,138,154,166,31,33,68,72,37,262,49,53,112,67,89,93,163] → ∀ p : ℕ, p.Prime → ¬p ∣ 2*(n^2-4) →
    (repA n p ↔ p%8 ∈ (realKey n).2 ∧ ∀ l ∈ (realKey n).1, IsSquare (p : ZMod l))) ∧
  (∀ m : ℕ, m ∈ [8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232,58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365] → ∀ p : ℕ, p.Prime → ¬p ∣ 2*m →
    (repB m p ↔ p%8 ∈ (imagKey m).2 ∧ ∀ l ∈ (imagKey m).1, IsSquare (p : ZMod l)))

section

variable {G : Type*} [Group G]

/-- An element of one abelian subgroup outside the other tests every element of their
intersection. This applies to the subgroups fixing the two quadratic base fields. -/
theorem subgroup_square_eq_one (A B : Subgroup G)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (hdiff : ∃ a ∈ A, a ∉ B) (hout : ∀ z : G, z ∉ B → z ^ 2 = 1)
    (x : G) (hx : x ∈ A) : x ^ 2 = 1 := by
  by_cases hb : x ∈ B
  · obtain ⟨a, ha, hab⟩ := hdiff
    have hax : a * x ∉ B := by
      intro h
      apply hab
      simpa using B.mul_mem h (B.inv_mem hb)
    have h := hout (a * x) hax
    rwa [(hcomm a ha x hx).mul_pow, hout a hab, one_mul] at h
  · exact hout x hb

theorem common_group_square_eq_one (A B : Subgroup G)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (hdiff : ∃ a ∈ A, a ∉ B)
    (houtA : ∀ z : G, z ∉ A → z ^ 2 = 1)
    (houtB : ∀ z : G, z ∉ B → z ^ 2 = 1) (x : G) : x ^ 2 = 1 := by
  by_cases hx : x ∈ A
  · exact subgroup_square_eq_one A B hcomm hdiff houtB x hx
  · exact houtA x hx

end

section

/-- A mixed-sign representation is equivalent to one in the nonnegative quadrant.
Use the larger absolute coordinate as the strictly decreasing measure. -/
theorem opposite_descent (n : ℕ) (hn : 3 ≤ n) (a b : ℕ) (hba : b ≤ a)
    (hp : 0 < (a : ℤ)^2 - n*a*b + b^2) :
    ∃ u v : ℕ, (u : ℤ)^2 + n*u*v + v^2 = (a : ℤ)^2 - n*a*b + b^2 := by
  by_cases hab : n*b ≤ a
  · refine ⟨a - n*b, b, ?_⟩
    push_cast [Nat.cast_sub hab]
    ring
  · have hcast : (b : ℤ) ≤ a := by exact_mod_cast hba
    have hA : (0 : ℤ) ≤ a := by positivity
    have hB : (0 : ℤ) ≤ b := by positivity
    have hgt : ((n : ℤ)-1)*b < a := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr h),
        mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hcast)]
    have hab' : a ≤ n*b := by omega
    have hsmall : n*b-a ≤ b := by
      have h' : n*b < a+b := by exact_mod_cast (show (n : ℤ)*b < a+b by linarith)
      omega
    have hdecr : b < a := by
      have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
      have h' : (b : ℤ) < a := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') hB]
      exact_mod_cast h'
    have hid : (b : ℤ)^2 - n*b*(n*b-a : ℕ) + (n*b-a : ℕ)^2 =
        (a : ℤ)^2 - n*a*b + b^2 := by
      push_cast [Nat.cast_sub hab']
      ring
    obtain ⟨u,v,h⟩ := opposite_descent n hn b (n*b-a) hsmall (hid.symm ▸ hp)
    exact ⟨u,v,h.trans hid⟩
termination_by a

theorem nonnegative_representation (n : ℕ) (hn : 3 ≤ n) (x y : ℤ)
    (hp : 0 < x^2 + n*x*y + y^2) :
    ∃ u v : ℕ, (u : ℤ)^2 + n*u*v + v^2 = x^2 + n*x*y + y^2 := by
  have opp (a b : ℕ) (h : 0 < (a : ℤ)^2 - n*a*b + b^2) :
      ∃ u v : ℕ, (u : ℤ)^2 + n*u*v + v^2 = (a : ℤ)^2 - n*a*b + b^2 := by
    rcases le_total b a with hab | hab
    · exact opposite_descent n hn a b hab h
    · have switch : (a : ℤ)^2 - n*a*b + b^2 = (b : ℤ)^2 - n*b*a + a^2 := by ring
      rw [switch] at h ⊢
      exact opposite_descent n hn b a hab h
  have sign (z : ℤ) : z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) := by omega
  rcases sign x with hx | hx <;> rcases sign y with hy | hy
  · refine ⟨x.natAbs,y.natAbs,?_⟩
    conv_rhs => rw [hx,hy]
  · have eq : x^2 + n*x*y + y^2 = (x.natAbs : ℤ)^2 - n*x.natAbs*y.natAbs + y.natAbs^2 := by
      conv_lhs => rw [hx, hy]
      ring
    exact eq.symm ▸ opp _ _ (eq ▸ hp)
  · have eq : x^2 + n*x*y + y^2 = (x.natAbs : ℤ)^2 - n*x.natAbs*y.natAbs + y.natAbs^2 := by
      conv_lhs => rw [hx, hy]
      ring
    exact eq.symm ▸ opp _ _ (eq ▸ hp)
  · refine ⟨x.natAbs,y.natAbs,?_⟩
    conv_rhs => rw [hx,hy]
    ring

end

section

theorem lower_bound_A {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (h : repA n p) :
    n + 2 ≤ p := by
  obtain ⟨x,y,hxy⟩ := h
  have hpos : 0 < x ^ 2 + (n : ℤ)*x*y + y^2 := by
    rw [hxy]
    exact_mod_cast hp.pos
  obtain ⟨u,v,huv⟩ := nonnegative_representation n hn x y hpos
  have e : u^2 + n*u*v + v^2 = p := by exact_mod_cast huv.trans hxy
  have hu : u ≠ 0 := by
    rintro rfl
    simp at e
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (e ▸ hp)
  have hv : v ≠ 0 := by
    rintro rfl
    simp at e
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (e ▸ hp)
  have huv' : 1 ≤ u*v := Nat.mul_pos (by omega) (by omega)
  have hmul := Nat.mul_le_mul_left n huv'
  have hu2 : 1 ≤ u^2 := Nat.pow_pos (by omega)
  have hv2 : 1 ≤ v^2 := Nat.pow_pos (by omega)
  rw [← Nat.mul_assoc] at hmul
  omega

theorem lower_bound_B {m p : ℕ} (hp : p.Prime) (h : repB m p) : m ≤ p := by
  obtain ⟨x,y,hxy⟩ := h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hxy
    have eq : x.natAbs ^ 2 = p := by
      have hh := congrArg Int.natAbs hxy
      simpa using hh
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ hp)
  have hyn : (1 : ℤ) ≤ y^2 := by nlinarith [sq_pos_of_ne_zero hy]
  have hm : (0 : ℤ) ≤ m := by positivity
  have := mul_le_mul_of_nonneg_left hyn hm
  exact_mod_cast (show (m : ℤ) ≤ p by nlinarith [sq_nonneg x])

theorem two_represents_no_prime {p : ℕ} (hp : p.Prime) : ¬repA 2 p := by
  rintro ⟨x,y,h⟩
  have hh : ((x+y).natAbs)^2 = p := by
    have e : (x+y)^2 = (p : ℤ) := by push_cast at h; nlinarith
    simpa using congrArg Int.natAbs e
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (hh ▸ hp)

theorem eisenstein_values (p : ℕ) : repA 1 p ↔ repB 3 p := by
  constructor
  · rintro ⟨x,y,h⟩
    have even_second (a b : ℤ) (hb : 2 ∣ b)
        (he : a^2 + a*b + b^2 = (p : ℤ)) : repB 3 p := by
      obtain ⟨v,rfl⟩ := hb
      exact ⟨a+v,v,by push_cast; nlinarith⟩
    simp only [Nat.cast_one, one_mul] at h
    by_cases hy : 2 ∣ y
    · exact even_second x y hy h
    by_cases hx : 2 ∣ x
    · exact even_second y x hx (by nlinarith)
    · exact even_second x (-x-y) (by omega) (by nlinarith)
  · rintro ⟨u,v,h⟩
    exact ⟨u-v,2*v,by push_cast at h ⊢; nlinarith⟩

end

section

private theorem log_le_fifth (x : ℝ) (hx : 0 < x) :
    log x ≤ 5 * (x ^ (1/5 : ℝ) - 1) := by
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx (1/5))
  rw [log_rpow hx] at h
  linarith

private theorem dyadic_power (k : ℕ) (s : ℝ) :
    ((2 : ℝ)^k)^s = (2 : ℝ)^((k : ℝ)*s) := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

private theorem fifth_squared (u : ℝ) (hu : 1 ≤ u) :
    u^(1/5 : ℝ) * u^(1/5 : ℝ) = u^(2/5 : ℝ) := by
  rw [← rpow_add (by linarith : 0 < u)]
  congr 1
  norm_num

/-- An upper bound for the common narrow class number from the odd prime factors of
the imaginary discriminant. The normalization is t=q/2^68. -/
theorem genus_upper_scaled (q h : ℝ) (hq : 0 ≤ q)
    (hh : h ≤ 14*(q/4)^(1/5 : ℝ)) :
    h ≤ 140000*(q/2^68)^(1/5 : ℝ) := by
  have eq : q/4 = (2 : ℝ)^66 * (q/2^68) := by ring
  have hc : ((2 : ℝ)^66)^(1/5 : ℝ) ≤ 10000 := by
    have h := rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2^66)
      (by norm_num : (2:ℝ)^66 ≤ 10000^5) (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← rpow_natCast (10000:ℝ) 5, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 10000)] at h
    norm_num at h ⊢
    exact h
  rw [eq, mul_rpow (by positivity) (by positivity)] at hh
  have hmul := mul_le_mul_of_nonneg_right hc (rpow_nonneg (by positivity : 0 ≤ q/(2:ℝ)^68) (1/5))
  linarith

/-- In the large fundamental-discriminant case Tatuzawa and the conductor formula give
the lower bound on the left. The real parameter may grow independently of q. -/
theorem regular_real_impossible (t D h : ℝ) (ht : 1 ≤ t) (hh : 0 ≤ h)
    (hD : 2^67*t ≤ D) (hupper : h ≤ 140000*t^(1/5 : ℝ))
    (hlower : (9/2000 : ℝ)*D^(23/50 : ℝ) < h * (log 2 + log D / 2)) : False := by
  let u := D/(2:ℝ)^67
  have htu : t ≤ u := by dsimp [u]; apply (le_div_iff₀ (by norm_num)).mpr; linarith
  have hu : 1 ≤ u := ht.trans htu
  have hup : 0 < u := by linarith
  have hD' : D = (2:ℝ)^67*u := by dsimp [u]; ring
  have hp := rpow_le_rpow (by linarith : 0 ≤ t) htu (by norm_num : (0:ℝ) ≤ 1/5)
  have hupper' : h ≤ 140000*u^(1/5 : ℝ) := by linarith
  have hu1 : 1 ≤ u^(1/5 : ℝ) := one_le_rpow hu (by norm_num)
  have hlog : log 2 + log D/2 ≤ 25*u^(1/5 : ℝ) := by
    rw [hD', log_mul (by positivity) hup.ne', log_pow]
    linarith [log_two_lt_d9, log_le_fifth u hup]
  have hc : (2:ℝ)^30 ≤ ((2:ℝ)^67)^(23/50 : ℝ) := by
    rw [dyadic_power, ← rpow_natCast (2:ℝ) 30]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hpow : (2:ℝ)^30*u^(23/50 : ℝ) ≤ D^(23/50 : ℝ) := by
    rw [hD', mul_rpow (by positivity) hup.le]
    exact mul_le_mul_of_nonneg_right hc (rpow_nonneg hup.le _)
  have hprod := (mul_le_mul_of_nonneg_left hlog hh).trans
    (mul_le_mul_of_nonneg_right hupper' (by positivity))
  have he : 140000*u^(1/5 : ℝ)*(25*u^(1/5 : ℝ)) = 3500000*u^(2/5 : ℝ) := by
    rw [← fifth_squared u hu]
    ring
  rw [he] at hprod
  have he' := rpow_le_rpow_of_exponent_le hu (by norm_num : (2/5:ℝ) ≤ 23/50)
  have hpos := rpow_pos_of_pos hup (23/50 : ℝ)
  norm_num at hpow
  linarith

/-- For small real fundamental discriminant the conductor is large by ramification.
The elementary lower bound for the regulator now suffices. -/
theorem small_real_impossible (t f h : ℝ) (ht : 1 ≤ t) (hh : 0 ≤ h)
    (hf : 2^28*t ≤ f) (hupper : h ≤ 140000*t^(1/5 : ℝ))
    (hlower : (4/25 : ℝ)*f^(39/40 : ℝ) < h*(log f + 14)) : False := by
  let u := f/(2:ℝ)^28
  have htu : t ≤ u := by dsimp [u]; apply (le_div_iff₀ (by norm_num)).mpr; linarith
  have hu := ht.trans htu
  have hup : 0 < u := by linarith
  have hf' : f = (2:ℝ)^28*u := by dsimp [u]; ring
  have hp := rpow_le_rpow (by linarith : 0 ≤ t) htu (by norm_num : (0:ℝ) ≤ 1/5)
  have hupper' : h ≤ 140000*u^(1/5 : ℝ) := by linarith
  have hu1 : 1 ≤ u^(1/5 : ℝ) := one_le_rpow hu (by norm_num)
  have hlog : log f + 14 ≤ 34*u^(1/5 : ℝ) := by
    rw [hf', log_mul (by positivity) hup.ne', log_pow]
    linarith [log_two_lt_d9, log_le_fifth u hup]
  have hc : (2:ℝ)^27 ≤ ((2:ℝ)^28)^(39/40 : ℝ) := by
    rw [dyadic_power, ← rpow_natCast (2:ℝ) 27]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hpow : (2:ℝ)^27*u^(39/40 : ℝ) ≤ f^(39/40 : ℝ) := by
    rw [hf', mul_rpow (by positivity) hup.le]
    exact mul_le_mul_of_nonneg_right hc (rpow_nonneg hup.le _)
  have hprod := (mul_le_mul_of_nonneg_left hlog hh).trans
    (mul_le_mul_of_nonneg_right hupper' (by positivity))
  have he : 140000*u^(1/5 : ℝ)*(34*u^(1/5 : ℝ)) = 4760000*u^(2/5 : ℝ) := by
    rw [← fifth_squared u hu]
    ring
  rw [he] at hprod
  have he' := rpow_le_rpow_of_exponent_le hu (by norm_num : (2/5:ℝ) ≤ 39/40)
  have hpos := rpow_pos_of_pos hup (39/40 : ℝ)
  norm_num at hpow
  linarith

theorem class_number_cutoff (q D f h : ℝ) (hq : 31*10^19 < q) (hh : 0 ≤ h)
    (hupper : h ≤ 14*(q/4)^(1/5 : ℝ))
    (halternative :
      (q/2 ≤ D ∧ (9/2000 : ℝ)*D^(23/50 : ℝ) < h*(log 2 + log D/2)) ∨
      (q/2^40 ≤ f ∧ (4/25 : ℝ)*f^(39/40 : ℝ) < h*(log f+14))) : False := by
  have ht : (1:ℝ) ≤ q/2^68 := by apply (le_div_iff₀ (by norm_num)).mpr; linarith
  have hu := genus_upper_scaled q h (by linarith) hupper
  rcases halternative with ⟨hd,hl⟩ | ⟨hf,hl⟩
  · exact regular_real_impossible _ _ _ ht hh (by linarith) hu hl
  · exact small_real_impossible _ _ _ ht hh (by linarith) hu hl

end

section

/-- The imaginary primitive character consumes Tatuzawa's one exception. -/
theorem exceptional_negative_character (q h : ℝ) (hq : 31*10^19 < q) (hh : 0 ≤ h)
    (hupper : h ≤ 14*(q/4)^(1/5 : ℝ)) :
    π*h < (131/5000 : ℝ)*q^(23/50 : ℝ) := by
  let t := q/(2:ℝ)^68
  have ht : 1 ≤ t := by dsimp [t]; apply (le_div_iff₀ (by norm_num)).mpr; linarith
  have htp : 0 < t := by linarith
  have hq' : q = (2:ℝ)^68*t := by dsimp [t]; ring
  have hub : h ≤ 140000*t^(1/5 : ℝ) := genus_upper_scaled q h (by linarith) hupper
  have hc : (2:ℝ)^30 ≤ ((2:ℝ)^68)^(23/50 : ℝ) := by
    rw [← rpow_natCast (2:ℝ) 68, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← rpow_natCast (2:ℝ) 30]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hp : (2:ℝ)^30*t^(23/50 : ℝ) ≤ q^(23/50 : ℝ) := by
    rw [hq',mul_rpow (by positivity) htp.le]
    exact mul_le_mul_of_nonneg_right hc (rpow_nonneg htp.le _)
  have h1 := rpow_le_rpow_of_exponent_le ht (by norm_num : (1/5:ℝ) ≤ 23/50)
  have h2 := mul_le_mul_of_nonneg_right pi_lt_four.le hh
  have h3 := rpow_pos_of_pos htp (23/50 : ℝ)
  norm_num at hp
  linarith

theorem exp_twenty_five_bound : exp 25 < (2:ℝ)^37 := by
  apply (lt_log_iff_exp_lt (by positivity)).mp
  rw [log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [log_two_gt_d9]

/-- For a large real fundamental discriminant the nonexceptional L-bound survives
the Euler factors in the conductor formula. -/
theorem conductor_regular (D d f L h : ℝ) (hd : 1 ≤ d) (hf : 1 ≤ f) (hh : 0 ≤ h)
    (hD : D = d*f^2) (hL : 131/5000 < L*d^(1/25 : ℝ))
    (hformula : (19/100 : ℝ)*D^(1/2 : ℝ)*L ≤
      h*(log 2+log D/2)*f^(1/40 : ℝ)) :
    (9/2000 : ℝ)*D^(23/50 : ℝ) < h*(log 2+log D/2) := by
  have hdp : 0 < d := by linarith
  have hfp : 0 < f := by linarith
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hf)
  have hDp : 0 < D := by linarith
  have hk : 0 ≤ h*(log 2+log D/2) := by
    have := log_nonneg hD1
    positivity
  have heuler : f^(1/40 : ℝ)*d^(1/25 : ℝ) ≤ D^(1/25 : ℝ) := by
    rw [hD,mul_rpow hdp.le (sq_nonneg f), ← rpow_natCast f 2,
      ← rpow_mul hfp.le,mul_comm (f^_) (d^_)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hf (by norm_num)) (rpow_nonneg hdp.le _)
  have hright := mul_le_mul_of_nonneg_left heuler hk
  have hmid := mul_le_mul_of_nonneg_right hformula (rpow_nonneg hdp.le (1/25))
  have hcoeffpos : 0 < (19/100 : ℝ)*D^(1/2 : ℝ) := by positivity
  have hleft := mul_lt_mul_of_pos_left hL hcoeffpos
  have hlow : (9/2000 : ℝ)*D^(1/2 : ℝ) <
      (h*(log 2+log D/2))*D^(1/25 : ℝ) := by
    have hs : 0 < D^(1/2 : ℝ) := rpow_pos_of_pos hDp _
    linarith [show (19/100 : ℝ)*D^(1/2 : ℝ)*(L*d^(1/25 : ℝ)) =
       ((19/100 : ℝ)*D^(1/2 : ℝ)*L)*d^(1/25 : ℝ) by ring,
      show (h*(log 2+log D/2)*f^(1/40 : ℝ))*d^(1/25 : ℝ) =
       h*(log 2+log D/2)*(f^(1/40 : ℝ)*d^(1/25 : ℝ)) by ring]
  apply (lt_of_mul_lt_mul_right (a := D^(1/25 : ℝ)) ?_ (rpow_nonneg hDp.le _))
  rw [mul_assoc, ← rpow_add hDp]
  norm_num
  exact hlow

/-- Ramification bounds the conductor when the real fundamental discriminant is small.
The elementary fundamental regulator estimate gives a second lower bound. -/
theorem conductor_small (q D d f L h : ℝ) (hd : 1 ≤ d) (hf : 1 ≤ f) (hh : 0 ≤ h)
    (hD : D = d*f^2) (hram : q ≤ 8*d*f) (hsmall : d < exp 25)
    (hL : 9/10 ≤ L*d^(1/2 : ℝ))
    (hformula : (19/100 : ℝ)*D^(1/2 : ℝ)*L ≤
      h*(log 2+log D/2)*f^(1/40 : ℝ)) :
    q/2^40 ≤ f ∧ (4/25 : ℝ)*f^(39/40 : ℝ) < h*(log f+14) := by
  have hdp : 0 < d := by linarith
  have hfp : 0 < f := by linarith
  have hup := mul_le_mul_of_nonneg_right (hsmall.trans exp_twenty_five_bound).le hfp.le
  constructor
  · apply (div_le_iff₀ (by norm_num)).mpr
    linarith
  have he : D^(1/2 : ℝ) = d^(1/2 : ℝ)*f := by
    rw [hD,mul_rpow hdp.le (sq_nonneg f),← rpow_natCast f 2,← rpow_mul hfp.le]
    norm_num
  have hlog : log 2+log D/2 ≤ log f+14 := by
    have hld : log d < 25 := (log_lt_iff_lt_exp hdp).mpr hsmall
    rw [hD,log_mul hdp.ne' (by positivity),log_pow]
    linarith [log_two_lt_d9]
  have hs := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (19/100 : ℝ)*f)
  have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hh)
    (rpow_nonneg hfp.le (1/40))
  rw [he] at hformula
  have hlow : (4/25 : ℝ)*f < h*(log f+14)*f^(1/40 : ℝ) := by
    linarith [show (19/100 : ℝ)*f*(L*d^(1/2 : ℝ)) = 19/100*(d^(1/2 : ℝ)*f)*L by ring]
  apply (lt_of_mul_lt_mul_right (a := f^(1/40 : ℝ)) ?_ (rpow_nonneg hfp.le _))
  rw [mul_assoc, ← rpow_add hfp]
  norm_num
  exact hlow

/-- The common class-number and conductor identities exclude a fundamental imaginary
discriminant larger than the unconditional EKN boundary. -/
theorem simultaneous_discriminant_bound (q D d f L h : ℝ) (hd : 1 ≤ d)
    (hf : 1 ≤ f) (hh : 0 ≤ h) (hD : D = d*f^2) (hupper : h ≤ 14*(q/4)^(1/5 : ℝ))
    (hramD : q/2 ≤ D) (hramf : q ≤ 8*d*f)
    (hreg : 9/10 ≤ L*d^(1/2 : ℝ))
    (htat : exp 25 ≤ d → (131/5000 : ℝ)*q^(23/50 : ℝ) ≤ π*h ∨
      131/5000 < L*d^(1/25 : ℝ))
    (hformula : (19/100 : ℝ)*D^(1/2 : ℝ)*L ≤ h*(log 2+log D/2)*f^(1/40 : ℝ)) :
    q ≤ 31*10^19 := by
  by_contra! hq
  apply class_number_cutoff q D f h hq hh hupper
  by_cases hdreg : exp 25 ≤ d
  · have hneg := exceptional_negative_character q h hq hh hupper
    exact Or.inl ⟨hramD,conductor_regular D d f L h hd hf hh hD
      ((htat hdreg).resolve_left (not_le.mpr hneg)) hformula⟩
  · exact Or.inr (conductor_small q D d f L h hd hf hh hD hramf (lt_of_not_ge hdreg)
      hreg hformula)

end

section

/-- Below 4m every nonsquare represented by the diagonal form with y=1 has
exactly one nonnegative representation. -/
theorem unique_near_norm (m k : ℕ) (hk : k^2 < 3*m)
    (hns : ¬ IsSquare (m+k^2)) :
    ∃! z : ℕ × ℕ, z.1^2 + m*z.2^2 = m+k^2 := by
  refine ⟨(k,1), by simp [Nat.add_comm], ?_⟩
  rintro ⟨x,y⟩ h
  change x^2 + m*y^2 = m+k^2 at h
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero] at h
    exact hns ⟨x, by simpa [pow_two] using h.symm⟩
  have hy : y = 1 := by
    by_contra hn
    have hy2 : 2 ≤ y := by omega
    have hsq := Nat.pow_le_pow_left hy2 2
    have hbig := Nat.mul_le_mul_left m hsq
    nlinarith
  subst y
  simp only [one_pow, mul_one] at h
  have hx : x = k := by nlinarith only [h]
  simp [hx]

theorem repB_near (m k : ℕ) : repB m (m+k^2) :=
  ⟨k,1,by push_cast; ring⟩

theorem odd_square_remainder {a : ℕ} (ha : Odd a) : a^2 % 8 = 1 := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨c,hc⟩ := Nat.two_dvd_mul_add_one b
  have h : (2*b+1)^2 = 8*c+1 := by nlinarith
  omega

/-- The two odd candidates differ by four modulo eight, while both being squares
would force their difference to be zero modulo eight. -/
theorem odd_short_prime (m : ℕ) (hm : 7 ≤ m) (ho : Odd m)
    (heuler : ∀ k : ℕ, (m+k^2).Coprime m → Odd (m+k^2) →
      k^2 < 3*m → ¬ IsSquare (m+k^2) → (m+k^2).Prime) :
    ∃ p : ℕ, p.Prime ∧ repB m p ∧ p ≤ m+16 := by
  have hcop := Nat.coprime_two_left.mpr ho
  have h4 : (m+2^2).Coprime m := Nat.coprime_self_add_left.mpr (hcop.pow_left 2)
  have h16 : (m+4^2).Coprime m := Nat.coprime_self_add_left.mpr (by simpa using hcop.pow_left 4)
  have ho4 : Odd (m+2^2) := by obtain ⟨k,h⟩ := ho; exact ⟨k+2,by omega⟩
  have ho16 : Odd (m+4^2) := by obtain ⟨k,h⟩ := ho; exact ⟨k+8,by omega⟩
  by_cases hs : IsSquare (m+2^2)
  · have hns : ¬ IsSquare (m+4^2) := by
      obtain ⟨a,ha⟩ := hs
      rintro ⟨b,hb⟩
      rw [← sq] at ha hb
      have hodd (c : ℕ) (hc : Odd (c^2)) : Odd c := by
        exact (Nat.odd_mul.mp (by simpa only [pow_two] using hc)).1
      have h1 := odd_square_remainder (hodd a (ha ▸ ho4))
      have h2 := odd_square_remainder (hodd b (hb ▸ ho16))
      omega
    exact ⟨_,heuler 4 h16 ho16 (by omega) hns,repB_near m 4,by omega⟩
  · exact ⟨_,heuler 2 h4 ho4 (by omega) hs,repB_near m 2,by omega⟩

end

section

private theorem explicit_short (m k : ℕ) (hp : (m+k^2).Prime) (hb : m+k^2<2000) :
    ∃ p : ℕ, p.Prime ∧ repB m p ∧ p<2000 := ⟨_,hp,repB_near m k,hb⟩

theorem even_square_entries {m : ℕ} (hm : m ∈ [8,24,48,120,168,840,1848]) :
    ∃ p : ℕ, p.Prime ∧ repB m p ∧ p<2000 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact explicit_short 8 3 (by norm_num) (by decide)
  · exact explicit_short 24 7 (by norm_num) (by decide)
  · exact explicit_short 48 5 (by norm_num) (by decide)
  · exact explicit_short 120 11 (by norm_num) (by decide)
  · exact explicit_short 168 5 (by norm_num) (by decide)
  · exact explicit_short 840 13 (by norm_num) (by decide)
  · exact explicit_short 1848 5 (by norm_num) (by decide)

/-- Euler's finite table and the short-norm criterion bound the first represented prime.
Only the square-successor projection of the published table is used. -/
theorem listed_small_prime {m : ℕ} (hmpos : 0 < m) (hm : m ∈ [8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232,58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365])
    (heuler : ∀ k : ℕ, (m+k^2).Coprime m → Odd (m+k^2) →
      k^2 < 3*m → ¬ IsSquare (m+k^2) → (m+k^2).Prime) :
    ∃ p : ℕ, p.Prime ∧ repB m p ∧ p<2000 := by
  have tab : ([8,16,2,1,4,24,48,72,18,9,12,6,3,40,10,5,25,112,28,7,88,22,13,120,240,45,60,30,15,168,42,21,232,58,33,280,70,37,312,78,408,102,57,520,130,85,93,760,190,840,210,105,133,1320,330,165,177,1848,462,253,273,345,357,385,1365] : List ℕ).all (fun x =>
      decide (x ≤ 1848 ∧ (x%2=0 → (x+1).sqrt^2=x+1 → x∈[8,24,48,120,168,840,1848]))) =
      true := by decide +kernel
  have props := of_decide_eq_true (List.all_eq_true.mp tab m hm)
  by_cases hodd : Odd m
  · by_cases h7 : 7 ≤ m
    · obtain ⟨p,hp,hB,hb⟩ := odd_short_prime m h7 hodd heuler
      exact ⟨p,hp,hB,by omega⟩
    · have ho : m%2=1 := Nat.odd_iff.mp hodd
      have small : m=1 ∨ m=3 ∨ m=5 := by omega
      rcases small with rfl | rfl | rfl
      · exact explicit_short 1 1 (by norm_num) (by decide)
      · exact explicit_short 3 0 (by norm_num) (by decide)
      · exact explicit_short 5 0 (by norm_num) (by decide)
  · have heven : m%2=0 := by rw [Nat.odd_iff] at hodd; omega
    by_cases hs : IsSquare (m+1)
    · obtain ⟨a,ha⟩ := hs
      have hsq : (m+1).sqrt^2 = m+1 := by rw [ha,Nat.sqrt_eq,pow_two]
      exact even_square_entries (props.2 heven hsq)
    · apply explicit_short m 1
      · apply heuler
        · simp
        · apply Nat.odd_iff.mpr
          omega
        · omega
        · simpa using hs
      · omega

end

section

/-- Dirichlet's theorem applied to the single progression supplied by CRT. -/
theorem prime_two_progressions (M L a b N : ℕ) (hML : M.Coprime L)
    (ha : a.Coprime M) (hb : b.Coprime L) (hM : 0 < M) (hL : 0 < L) :
    ∃ p > N, p.Prime ∧ p ≡ a [MOD M] ∧ p ≡ b [MOD L] := by
  obtain ⟨s,hsM,hsL⟩ := Nat.chineseRemainder hML a b
  have hcM : s.Coprime M := hsM.gcd_eq.trans ha
  have hcL : s.Coprime L := hsL.gcd_eq.trans hb
  obtain ⟨p,hpN,hp,hps⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.mul_ne_zero hM.ne' hL.ne') (hcM.mul_right hcL)
  exact ⟨p,hpN,hp,((Nat.ModEq.of_dvd (dvd_mul_right M L) hps).trans hsM),
    ((Nat.ModEq.of_dvd (dvd_mul_left L M) hps).trans hsL)⟩

private theorem squares_at_product (S : Finset ℕ) (p : ℕ)
    (h : p ≡ 1 [MOD ∏ l ∈ S, l]) :
    ∀ l ∈ S, IsSquare (p : ZMod l) := by
  intro l hl
  have e := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hl) h
  have eq : (p : ZMod l) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff p 1 l).mpr e
  rw [eq]
  exact IsSquare.one

/-- Inclusion of the prime sets forces the opposite inclusion on odd-prime
conditions and the direct inclusion on admissible residues at two. -/
theorem genus_condition_inclusion (S T U V : Finset ℕ) (N : ℕ)
    (hs : ∀ l ∈ S, l.Prime ∧ l ≠ 2) (ht : ∀ l ∈ T, l.Prime ∧ l ≠ 2)
    (h1 : 1 ∈ U) (hu : ∀ u ∈ U, u < 8 ∧ u.Coprime 8)
    (himp : ∀ p > N, Nat.Prime p →
      (p%8 ∈ U ∧ ∀ l ∈ S, IsSquare (p : ZMod l)) →
      (p%8 ∈ V ∧ ∀ l ∈ T, IsSquare (p : ZMod l))) :
    T ⊆ S ∧ U ⊆ V := by
  let r := ∏ l ∈ S, l
  have hr : 0 < r := Finset.prod_pos (fun l hl => (hs l hl).1.pos)
  have hc8 (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) : (8 : ℕ).Coprime l :=
    (Nat.coprime_two_left.mpr (hl.odd_of_ne_two hne)).pow_left 3
  constructor
  · intro l hlt
    by_contra hls
    obtain ⟨hlp,hl2⟩ := ht l hlt
    let _ : Fact l.Prime := ⟨hlp⟩
    obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rw [ZMod.ringChar_zmod_n]; exact hl2)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha ⟨0,by simp⟩
    have hav : a.val.Coprime l := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hlp).mpr
      intro hd
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun e => ha0 ((ZMod.val_eq_zero a).mp e))
      exact (Nat.le_of_dvd hpos hd).not_gt a.val_lt
    have hrl : r.Coprime l := by
      apply Nat.coprime_prod_left_iff.mpr
      intro k hk
      exact (Nat.coprime_primes (hs k hk).1 hlp).mpr (fun e => hls (e ▸ hk))
    obtain ⟨p,hpN,hp,hp1,hpa⟩ := prime_two_progressions (8*r) l 1 a.val N
      ((hc8 l hlp hl2).mul_left hrl) (by simp) hav (by positivity) hlp.pos
    have h8 : p%8 = 1 := Nat.ModEq.of_dvd (dvd_mul_right 8 r) hp1
    have hpS := squares_at_product S p (Nat.ModEq.of_dvd (dvd_mul_left r 8) hp1)
    have hpT := (himp p hpN hp ⟨h8 ▸ h1,hpS⟩).2 l hlt
    have eq : (p : ZMod l) = a := by
      simpa using (ZMod.natCast_eq_natCast_iff p a.val l).mpr hpa
    exact ha (eq ▸ hpT)
  · intro u huU
    have h8r : (8 : ℕ).Coprime r :=
      Nat.coprime_prod_right_iff.mpr (fun l hl => hc8 l (hs l hl).1 (hs l hl).2)
    obtain ⟨p,hpN,hp,hpu,hpr⟩ := prime_two_progressions 8 r u 1 N
      h8r (hu u huU).2 (by simp) (by decide) hr
    have eq : p%8=u := (show p%8=u%8 from hpu).trans (Nat.mod_eq_of_lt (hu u huU).1)
    have h := (himp p hpN hp ⟨eq ▸ huU,squares_at_product S p hpr⟩).1
    exact eq ▸ h

theorem genus_conditions_determine_key (A B : Finset ℕ × Finset ℕ) (N : ℕ)
    (ha : (∀ l ∈ A.1, l.Prime ∧ l ≠ 2) ∧ 1 ∈ A.2 ∧ ∀ u ∈ A.2, u < 8 ∧ u.Coprime 8)
    (hb : (∀ l ∈ B.1, l.Prime ∧ l ≠ 2) ∧ 1 ∈ B.2 ∧ ∀ u ∈ B.2, u < 8 ∧ u.Coprime 8)
    (heq : ∀ p > N, Nat.Prime p →
      ((p%8 ∈ A.2 ∧ ∀ l ∈ A.1, IsSquare (p : ZMod l)) ↔
       (p%8 ∈ B.2 ∧ ∀ l ∈ B.1, IsSquare (p : ZMod l)))) : A=B := by
  have ab := genus_condition_inclusion A.1 B.1 A.2 B.2 N ha.1 hb.1 ha.2.1 ha.2.2
    (fun p h hp => (heq p h hp).mp)
  have ba := genus_condition_inclusion B.1 A.1 B.2 A.2 N hb.1 ha.1 hb.2.1 hb.2.2
    (fun p h hp => (heq p h hp).mpr)
  exact Prod.ext (Finset.Subset.antisymm ba.1 ab.1) (Finset.Subset.antisymm ab.2 ba.2)

end

section

theorem discriminant_prime_small {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hcomposite : ¬(n+2).Prime) (hdiv : p ∣ n^2-4) : p < n+2 := by
  have fac : n^2-4 = (n+2)*(n-2) := by simpa using Nat.sq_sub_sq n 2
  rw [fac] at hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · have hle := Nat.le_of_dvd (by omega : 0 < n+2) h
    by_contra! hge
    exact hcomposite ((le_antisymm hle hge) ▸ hp)
  · have hle := Nat.le_of_dvd (by omega : 0 < n-2) h
    omega

theorem include_ramified_primes {n m : ℕ} (hn : 3 ≤ n) (hsize : n+2 ≤ m)
    (hcomposite : ¬(n+2).Prime) (hmd : m ∣ (n^2-4)^2)
    (hopen : ∀ p : ℕ, p.Prime → ¬p ∣ 2*m*(n^2-4) → (repA n p ↔ repB m p)) :
    ∀ p : ℕ, p.Prime → (repA n p ↔ repB m p) := by
  intro p hp
  by_cases h : p ∣ 2*m*(n^2-4)
  · have hlt : p < n+2 := by
      rcases hp.dvd_mul.mp h with h2m | hD
      · rcases hp.dvd_mul.mp h2m with h2 | hm
        · have := Nat.le_of_dvd (by decide : 0 < 2) h2
          omega
        · exact discriminant_prime_small hn hp hcomposite (hp.dvd_of_dvd_pow (hm.trans hmd))
      · exact discriminant_prime_small hn hp hcomposite hD
    exact iff_of_false (fun ha => (lower_bound_A hn hp ha).not_gt hlt)
      (fun hb => (lower_bound_B hp hb).not_gt (hlt.trans_le hsize))
  · exact hopen p hp h

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a139490.main := by
  intro hfields heuler hreal hgenus
  let rows : List ((Finset ℕ × Finset ℕ) × List ℕ × List ℕ) := [
    ((∅,{1}),[6],[8,16]),
    ((∅,{1,3}),[],[2]),
    ((∅,{1,5}),[],[1,4]),
    (({3},{1}),[10,14],[24,48,72]),
    (({3},{1,3}),[],[18]),
    (({3},{1,5}),[4],[9,12]),
    (({3},{1,7}),[],[6]),
    (({3},{1,3,5,7}),[],[3]),
    (({5},{1}),[18],[40]),
    (({5},{1,3}),[],[10]),
    (({5},{1,5}),[],[5,25]),
    (({5},{1,3,5,7}),[3],[]),
    (({7},{1}),[],[112]),
    (({7},{1,5}),[],[28]),
    (({7},{1,3,5,7}),[],[7]),
    (({11},{1}),[],[88]),
    (({11},{1,7}),[],[22]),
    (({13},{1,5}),[],[13]),
    (({3,5},{1}),[22,38],[120,240]),
    (({3,5},{1,5}),[8],[45,60]),
    (({3,5},{1,7}),[],[30]),
    (({3,5},{1,3,5,7}),[7],[15]),
    (({3,7},{1}),[26],[168]),
    (({3,7},{1,3}),[],[42]),
    (({3,7},{1,5}),[16],[21]),
    (({3,7},{1,3,5,7}),[5],[]),
    (({29},{1}),[],[232]),
    (({29},{1,3}),[],[58]),
    (({3,11},{1}),[46],[]),
    (({3,11},{1,5}),[],[33]),
    (({5,7},{1}),[],[280]),
    (({5,7},{1,5}),[12],[]),
    (({5,7},{1,7}),[],[70]),
    (({37},{1,5}),[],[37]),
    (({3,13},{1}),[],[312]),
    (({3,13},{1,7}),[],[78]),
    (({3,13},{1,3,5,7}),[11],[]),
    (({3,17},{1}),[],[408]),
    (({3,17},{1,7}),[],[102]),
    (({5,11},{1}),[42],[]),
    (({3,19},{1,5}),[],[57]),
    (({5,13},{1}),[],[520]),
    (({5,13},{1,3}),[],[130]),
    (({7,11},{1,3,5,7}),[9],[]),
    (({5,17},{1,5}),[],[85]),
    (({7,13},{1}),[54],[]),
    (({3,31},{1,5}),[],[93]),
    (({5,19},{1}),[],[760]),
    (({5,19},{1,7}),[],[190]),
    (({3,5,7},{1}),[58,82],[840]),
    (({3,5,7},{1,3}),[],[210]),
    (({3,5,7},{1,5}),[],[105]),
    (({3,5,7},{1,3,5,7}),[23],[]),
    (({7,19},{1,5}),[],[133]),
    (({11,13},{1,5}),[24],[]),
    (({3,5,11},{1}),[],[1320]),
    (({3,5,11},{1,3}),[],[330]),
    (({3,5,11},{1,5}),[],[165]),
    (({3,5,11},{1,3,5,7}),[13],[]),
    (({3,59},{1,5}),[],[177]),
    (({3,5,13},{1,5}),[28],[]),
    (({3,7,11},{1}),[86],[1848]),
    (({3,7,11},{1,7}),[],[462]),
    (({11,23},{1,5}),[],[253]),
    (({3,5,17},{1,5}),[32],[]),
    (({3,7,13},{1,5}),[],[273]),
    (({3,5,19},{1,3,5,7}),[17],[]),
    (({3,5,23},{1,5}),[],[345]),
    (({3,7,17},{1,5}),[],[357]),
    (({3,7,17},{1,3,5,7}),[19],[]),
    (({5,7,11},{1,5}),[],[385]),
    (({19,23},{1,3,5,7}),[21],[]),
    (({3,5,31},{1}),[122],[]),
    (({3,7,23},{1,5}),[44],[]),
    (({5,7,17},{1}),[138],[]),
    (({3,13,19},{1}),[154],[]),
    (({3,7,41},{1}),[166],[]),
    (({3,11,29},{1,3,5,7}),[31],[]),
    (({5,7,31},{1,3,5,7}),[33],[]),
    (({3,5,7,11},{1,5}),[68],[]),
    (({5,7,37},{1,5}),[72],[]),
    (({3,5,7,13},{1,5}),[],[1365]),
    (({3,5,7,13},{1,3,5,7}),[37],[]),
    (({3,5,11,13},{1}),[262],[]),
    (({3,17,47},{1,3,5,7}),[49],[]),
    (({3,5,11,17},{1,3,5,7}),[53],[]),
    (({3,5,11,19},{1,5}),[112],[]),
    (({3,5,13,23},{1,3,5,7}),[67],[]),
    (({3,7,13,29},{1,3,5,7}),[89],[]),
    (({5,7,13,19},{1,3,5,7}),[93],[]),
    (({3,5,7,11,23},{1,3,5,7}),[163],[])]
  let shared := rows.flatMap (fun r => if r.2.2.isEmpty then [] else r.2.1)
  let code := fun r : (Finset ℕ × Finset ℕ) × List ℕ × List ℕ =>
    128*r.1.1.prod id + r.1.2.prod id
  let realKey : ℕ → Finset ℕ × Finset ℕ := fun n => ((n^2-4).primeFactors.erase 2,
    if n%2=1 then {1,3,5,7} else if n%4=0 then {1,5} else {1})
  let imagKey : ℕ → Finset ℕ × Finset ℕ := fun m => (m.primeFactors.erase 2,
    if m%2=1 then (if m%4=3 then {1,3,5,7} else {1,5}) else {1,(m+1)%8})
  have marginal : rows.all (fun r => r.2.1.all (fun n => decide (realKey n = r.1)) &&
      r.2.2.all (fun m => decide (imagKey m = r.1))) = true := by decide +kernel
  have genus_row (r) (hr : r ∈ rows) :
      (∀ n ∈ r.2.1, ∀ p : ℕ, p.Prime → ¬p ∣ 2*(n^2-4) →
        (repA n p ↔ p%8 ∈ r.1.2 ∧ ∀ l ∈ r.1.1, IsSquare (p : ZMod l))) ∧
      (∀ m ∈ r.2.2, ∀ p : ℕ, p.Prime → ¬p ∣ 2*m →
        (repB m p ↔ p%8 ∈ r.1.2 ∧ ∀ l ∈ r.1.1, IsSquare (p : ZMod l))) := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp marginal r hr)
    constructor
    · intro n hn p hp hu
      have hmem : n ∈ rows.flatMap (fun x => x.2.1) := List.mem_flatMap.mpr ⟨r,hr,hn⟩
      have h := hgenus.1 n hmem p hp hu
      have he : realKey n = r.1 := of_decide_eq_true (List.all_eq_true.mp ha n hn)
      change repA n p ↔ p%8 ∈ (realKey n).2 ∧ ∀ l ∈ (realKey n).1, IsSquare (p : ZMod l) at h
      rwa [he] at h
    · intro m hm p hp hu
      have hmem : m ∈ rows.flatMap (fun x => x.2.2) := List.mem_flatMap.mpr ⟨r,hr,hm⟩
      have h := hgenus.2 m hmem p hp hu
      have he : imagKey m = r.1 := of_decide_eq_true (List.all_eq_true.mp hb m hm)
      change repB m p ↔ p%8 ∈ (imagKey m).2 ∧ ∀ l ∈ (imagKey m).1, IsSquare (p : ZMod l) at h
      rwa [he] at h
  -- Adjacent strict inequalities certify that each key occurs in a single row.
  have hchain : (rows.map code).IsChain (· < ·) := by decide +kernel
  have hnodup : (rows.map code).Nodup := hchain.pairwise.imp (fun h => ne_of_lt h)
  have hrows := (List.nodup_map_iff_inj_on (hnodup.of_map code)).mp hnodup
  have hvalid : rows.all (fun r => decide ((∀ l ∈ r.1.1, l.Prime ∧ l ≠ 2) ∧
      1 ∈ r.1.2 ∧ ∀ u ∈ r.1.2, u < 8 ∧ u.Coprime 8)) = true := by decide +kernel
  -- These divisibilities concern only the explicit pairs sharing a key.
  have hram : rows.all (fun r => r.2.1.all (fun n => r.2.2.all (fun m =>
      decide (3 ≤ n ∧ n+2 ≤ m ∧ ¬(n+2).Prime ∧ m ∣ (n^2-4)^2)))) = true := by decide +kernel
  have hanswer : insert (1:ℕ) shared.toFinset =
      ({1,4,6,7,8,10,14,16,18,22,26,38,58,82,86} : Finset ℕ) := by decide +kernel
  intro n hn
  rw [← hanswer,Finset.mem_insert,List.mem_toFinset]
  constructor
  · rintro ⟨m,hmpos,hsame⟩
    by_cases hone : n=1
    · exact Or.inl hone
    by_cases htwo : n=2
    · obtain ⟨p,hp,hB⟩ := heuler.1 m hmpos
      subst n
      exact False.elim (two_represents_no_prime hp ((hsame p hp).mpr hB))
    have hn3 : 3 ≤ n := by omega
    obtain ⟨q,d,f,h,L,hd,hf,hD,hknown,hlarge⟩ := hfields n m hn3 hmpos hsame
    have hq : q ≤ 31*10^19 := by
      by_contra! hx
      obtain ⟨hup,hrD,hrf,hreg,htat,hform⟩ := hlarge hx
      have bound := simultaneous_discriminant_bound q (n^2-4 : ℕ) d f L h
        (by exact_mod_cast hd) (by exact_mod_cast hf) (by positivity)
        (by exact_mod_cast hD) hup hrD hrf hreg htat hform
      exact (not_le_of_gt hx) (by exact_mod_cast bound)
    have hm := hknown hq
    have hnear (k : ℕ) (hc : (m+k^2).Coprime m) (ho : Odd (m+k^2))
        (hk : k^2 < 3*m) (hs : ¬IsSquare (m+k^2)) : (m+k^2).Prime := by
      have hne : m+k^2 ≠ 1 := fun he => hs (he ▸ IsSquare.one)
      exact heuler.2 m hm (m+k^2) (by omega) ho hc
        ⟨k,1,by simp,by ring⟩ (unique_near_norm m k hk hs)
    obtain ⟨p,hp,hB,hbp⟩ := listed_small_prime hmpos hm hnear
    have hmin := lower_bound_A hn3 hp ((hsame p hp).mpr hB)
    obtain ⟨G,g,hG⟩ := hreal n m hn3 (by omega) hmpos hsame
    let _ : Group G := g
    obtain ⟨A,B,hcomm,hdiff,houtA,houtB,horder⟩ := hG
    have hR : n ∈ rows.flatMap (fun r => r.2.1) :=
      horder (common_group_square_eq_one A B hcomm hdiff houtA houtB)
    have hI : m ∈ rows.flatMap (fun r => r.2.2) := hm
    obtain ⟨r,hr,hnr⟩ := List.mem_flatMap.mp hR
    obtain ⟨s,hs,hms⟩ := List.mem_flatMap.mp hI
    have hkey : r.1=s.1 := by
      apply genus_conditions_determine_key r.1 s.1 (2*(n^2-4)+2*m)
        (of_decide_eq_true (List.all_eq_true.mp hvalid r hr))
        (of_decide_eq_true (List.all_eq_true.mp hvalid s hs))
      intro P hPN hP
      have hdpos : 0 < n^2-4 := by nlinarith
      have hA : ¬P ∣ 2*(n^2-4) := fun hdvd => by
        have := Nat.le_of_dvd (by omega : 0 < 2*(n^2-4)) hdvd
        omega
      have hB' : ¬P ∣ 2*m := fun hdvd => by
        have := Nat.le_of_dvd (by omega : 0 < 2*m) hdvd
        omega
      exact ((genus_row r hr).1 n hnr P hP hA).symm.trans
        ((hsame P hP).trans ((genus_row s hs).2 m hms P hP hB'))
    have he : r=s := hrows r hr s hs (by simp only [code,hkey])
    subst s
    have hnempty : ¬ r.2.2.isEmpty=true := fun hz => by
      simp [List.isEmpty_iff.mp hz] at hms
    exact Or.inr (List.mem_flatMap.mpr ⟨r,hr,by simpa [hnempty] using hnr⟩)
  · rintro (rfl | hnshared)
    · exact ⟨3,by decide,fun p _ => eisenstein_values p⟩
    obtain ⟨r,hr,hnrow⟩ := List.mem_flatMap.mp hnshared
    by_cases he : r.2.2.isEmpty=true
    · simp [he] at hnrow
    have hnr : n ∈ r.2.1 := by simpa [he] using hnrow
    obtain ⟨m,hmr⟩ := List.exists_mem_of_ne_nil _ (fun h => he (List.isEmpty_iff.mpr h))
    have hd := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hram r hr) n hnr) m hmr)
    obtain ⟨hn3,hsize,hcomposite,hmd⟩ := hd
    refine ⟨m,by omega,include_ramified_primes hn3 hsize hcomposite hmd ?_⟩
    intro p hp hgood
    have hA : ¬p ∣ 2*(n^2-4) := fun h => hgood (h.trans ⟨m,by ring⟩)
    have hB : ¬p ∣ 2*m := fun h => hgood (h.trans (dvd_mul_right _ _))
    exact ((genus_row r hr).1 n hnr p hp hA).trans ((genus_row r hr).2 m hmr p hp hB).symm

end OMA.R_oeis_a139490_R1
