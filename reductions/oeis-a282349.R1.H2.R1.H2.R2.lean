import OMAReductions.R_oeis_a282349_R1_H2_R1

/-!
Pollock's octahedral problem, reduced to two bounded computations and
the regularity of explicit ternary forms. Compare Brady, arXiv:1509.04316,
for the use of three pairs, and Jones and Pall, Acta Math. 70, Table I.

The three centres here may all differ. For the large range this gives
strictly positive indices. In H3 a simultaneous shift u = x - J*s
is chosen using just two integer bins y,z and three finite residues.
The theorem below proves the reduction only. The three inputs are
separate statements, including the finite covering calculation.

Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-/

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2

open OMA.S_oeis_a282349

/-- A single bounded five-sum computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 11580 ≤ n → n ≤ 274877906943 →
    ∃ k : Fin 5 → ℕ, n = ∑ i, octahedral (k i)

/-- The regularity input. These triples are from Table I of Jones and Pall,
Acta Math. 70 (1939), 190. The local tests require *every* residue in
the indicated class. For a nonzero target of p-adic order k, precision
k+3 at 2 and k+1 at odd primes allows a square-unit lift. Two successive
orders suffice in the tail, by scaling all three variables by p. -/
def H2 : Prop :=
  ∀ A B C h m : ℕ,
    (A,B,C) ∈ [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)] →
    h ∣ 62208 →
    (∀ t : ℕ, t < 4096 → t%256 = m%256 →
        ∃ X Y Z : ℕ, X < 4096 ∧ Y < 4096 ∧ Z < 4096 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%4096 = t) →
    (∀ t : ℕ, t < 2187 → t%243 = m%243 →
        ∃ X Y Z : ℕ, X < 2187 ∧ Y < 2187 ∧ Z < 2187 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%2187 = t) →
    (∀ t : ℕ, t < 125 → t%5 = m%5 →
        ∃ X Y Z : ℕ, X < 125 ∧ Y < 125 ∧ Z < 125 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%125 = t) →
    ∃ X Y Z : ℕ, m = h*(A*X^2+B*Y^2+C*Z^2)

/-- A finite covering problem. The grid scale is R = 2^25, with
60817408 = 29R/16, 122683392 = 117R/32, 268435456 = 8R.
The modular parameter range is 12 * 311040 * (R * 3^13).
The witness bounds follow also from w dividing R*3^13, h dividing
2^8*3^5, the positive coefficients, J+c=y+z and the square identities. -/
def H3 : Prop :=
  ∀ y z S X E : ℕ, 60817408 ≤ y → y<122683392 → z<268435456 →
    S<199674999606639329280 → X<199674999606639329280 →
    E<199674999606639329280 → S%2=0 → S%3 ≠ 0 → S%5 ≠ 0 →
    ∃ w J c f g i a r A B C h p q l : ℕ,
    0<w ∧ w ∣ 53496602689536 ∧ z+1 ≤ J ∧ J+c=y+z ∧
    0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w ≤ 122683392 ∧ g*w ≤ 122683392 ∧ i*w ≤ 122683392 ∧
    (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912 ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
    r<311040 ∧
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] ∧
    (A,B,C) ∈ [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)] ∧
    h ∣ 62208 ∧
    f*p^2=h*A ∧ g*q^2=h*B ∧ i*l^2=h*C ∧
    (∀ t : ℕ, t<4096 → t%256=r%256 →
        ∃ U V W : ℕ, U<4096 ∧ V<4096 ∧ W<4096 ∧
          (h*(A*U^2+B*V^2+C*W^2))%4096=t) ∧
    (∀ t : ℕ, t<2187 → t%243=r%243 →
        ∃ U V W : ℕ, U<2187 ∧ V<2187 ∧ W<2187 ∧
          (h*(A*U^2+B*V^2+C*W^2))%2187=t) ∧
    (∀ t : ℕ, t<125 → t%5=r%5 →
        ∃ U V W : ℕ, U<125 ∧ V<125 ∧ W<125 ∧
          (h*(A*U^2+B*V^2+C*W^2))%125=t)

theorem oct_step (i : ℕ) :
    octahedral (i+1) = octahedral i + (2*i*(i+1)+1) := by
  unfold octahedral
  have eq : (i+1) * (2*(i+1)^2+1) = i*(2*i^2+1) + 3*(2*i*(i+1)+1) := by ring
  rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]

theorem oct_scale (i : ℕ) : 3*octahedral i = 2*i^3+i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [oct_step,mul_add,ih]; ring

theorem attach {k n : ℕ} (h : (∃ f : Fin k → ℕ, n = ∑ j, octahedral (f j))) (i : ℕ) : (∃ f : Fin (k+1) → ℕ, octahedral i+n = ∑ j, octahedral (f j)) := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨Fin.cons i f, ?_⟩
  rw [Fin.sum_univ_succ]
  simp

theorem extend {k L U : ℕ} (H : ∀ n, L ≤ n → n ≤ U → (∃ f : Fin k → ℕ, n = ∑ j, octahedral (f j)))
    (a : ℕ) (ha : 2*a*(a+1)+L ≤ U) :
    ∀ n, L ≤ n → n ≤ U + octahedral (a+1) → (∃ f : Fin (k+1) → ℕ, n = ∑ j, octahedral (f j)) := by
  induction a with
  | zero =>
    intro n hlo hhi
    by_cases hn : n ≤ U
    · simpa [octahedral] using attach (H n hlo hn) 0
    · rw [oct_step] at hhi
      change n ≤ U + (0 + (2*0*(0+1)+1)) at hhi
      have ho : octahedral 1 = 1 := rfl
      have h := attach (H (n-1) (by omega) (by omega)) 1
      rwa [ho, Nat.add_sub_of_le (by omega : 1 ≤ n)] at h
  | succ a ih =>
    intro n hlo hhi
    by_cases hn : n ≤ U + octahedral (a+1)
    · exact ih (by nlinarith) n hlo hn
    · have he := oct_step (a+1)
      have h := attach (H (n-octahedral (a+1+1)) (by omega) (by omega)) (a+1+1)
      rwa [Nat.add_sub_of_le (by omega : octahedral (a+1+1) ≤ n)] at h

theorem by_five (n : ℕ) (k : Fin 5 → ℕ)
    (h : n = ∑ i, octahedral (k i)) : ∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j) :=
  ⟨k,h⟩

theorem tile_1947 (n : ℕ) (hl : 1947 ≤ n) (hr : n ≤ 1959) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 1947 ![0,3,6,11,11] (by decide)
  · exact by_five 1948 ![7,6,7,10,10] (by decide)
  · exact by_five 1949 ![0,4,8,10,11] (by decide)
  · exact by_five 1950 ![1,4,8,10,11] (by decide)
  · exact by_five 1951 ![4,6,6,6,13] (by decide)
  · exact by_five 1952 ![0,5,5,11,11] (by decide)
  · exact by_five 1953 ![1,5,5,11,11] (by decide)
  · exact by_five 1954 ![0,5,9,9,11] (by decide)
  · exact by_five 1955 ![1,5,9,9,11] (by decide)
  · exact by_five 1956 ![0,9,9,9,9] (by decide)
  · exact by_five 1957 ![1,9,9,9,9] (by decide)
  · exact by_five 1958 ![2,5,5,11,11] (by decide)
  · exact by_five 1959 ![4,7,8,10,10] (by decide)

theorem tile_1960 (n : ℕ) (hl : 1960 ≤ n) (hr : n ≤ 1972) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 1960 ![2,5,9,9,11] (by decide)
  · exact by_five 1961 ![0,5,7,9,12] (by decide)
  · exact by_five 1962 ![2,9,9,9,9] (by decide)
  · exact by_five 1963 ![1,7,7,8,12] (by decide)
  · exact by_five 1964 ![10,5,7,9,9] (by decide)
  · exact by_five 1965 ![7,7,8,9,10] (by decide)
  · exact by_five 1966 ![0,4,4,4,14] (by decide)
  · exact by_five 1967 ![2,5,7,9,12] (by decide)
  · exact by_five 1968 ![2,7,7,8,12] (by decide)
  · exact by_five 1969 ![3,3,7,7,13] (by decide)
  · exact by_five 1970 ![1,2,4,5,14] (by decide)
  · exact by_five 1971 ![3,5,5,11,11] (by decide)
  · exact by_five 1972 ![2,4,4,4,14] (by decide)

theorem tile_1973 (n : ℕ) (hl : 1973 ≤ n) (hr : n ≤ 1985) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 1973 ![3,5,9,9,11] (by decide)
  · exact by_five 1974 ![3,7,8,9,11] (by decide)
  · exact by_five 1975 ![3,9,9,9,9] (by decide)
  · exact by_five 1976 ![8,6,6,10,10] (by decide)
  · exact by_five 1977 ![0,0,3,9,13] (by decide)
  · exact by_five 1978 ![4,2,6,11,11] (by decide)
  · exact by_five 1979 ![2,1,6,10,12] (by decide)
  · exact by_five 1980 ![3,5,7,9,12] (by decide)
  · exact by_five 1981 ![3,7,7,8,12] (by decide)
  · exact by_five 1982 ![7,4,6,10,11] (by decide)
  · exact by_five 1983 ![0,5,5,8,13] (by decide)
  · exact by_five 1984 ![1,5,5,8,13] (by decide)
  · exact by_five 1985 ![3,4,4,4,14] (by decide)

theorem tile_1986 (n : ℕ) (hl : 1986 ≤ n) (hr : n ≤ 1998) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 1986 ![4,4,5,8,13] (by decide)
  · exact by_five 1987 ![0,1,2,6,14] (by decide)
  · exact by_five 1988 ![7,6,7,9,11] (by decide)
  · exact by_five 1989 ![5,2,5,8,13] (by decide)
  · exact by_five 1990 ![0,5,8,10,11] (by decide)
  · exact by_five 1991 ![4,3,6,11,11] (by decide)
  · exact by_five 1992 ![5,6,6,6,13] (by decide)
  · exact by_five 1993 ![4,4,8,10,11] (by decide)
  · exact by_five 1994 ![3,6,9,10,10] (by decide)
  · exact by_five 1995 ![6,7,7,7,12] (by decide)
  · exact by_five 1996 ![4,5,5,11,11] (by decide)
  · exact by_five 1997 ![2,3,6,10,12] (by decide)
  · exact by_five 1998 ![4,5,9,9,11] (by decide)

theorem tile_1999 (n : ℕ) (hl : 1999 ≤ n) (hr : n ≤ 2011) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 1999 ![7,4,8,9,11] (by decide)
  · exact by_five 2000 ![4,9,9,9,9] (by decide)
  · exact by_five 2001 ![4,3,3,5,14] (by decide)
  · exact by_five 2002 ![8,3,5,5,13] (by decide)
  · exact by_five 2003 ![0,1,4,9,13] (by decide)
  · exact by_five 2004 ![1,1,4,9,13] (by decide)
  · exact by_five 2005 ![4,5,7,9,12] (by decide)
  · exact by_five 2006 ![4,7,7,8,12] (by decide)
  · exact by_five 2007 ![0,4,4,5,14] (by decide)
  · exact by_five 2008 ![11,5,8,8,8] (by decide)
  · exact by_five 2009 ![5,3,8,10,11] (by decide)
  · exact by_five 2010 ![8,8,8,9,9] (by decide)
  · exact by_five 2011 ![8,3,9,9,10] (by decide)

theorem tile_2012 (n : ℕ) (hl : 2012 ≤ n) (hr : n ≤ 2024) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2012 ![1,1,10,10,10] (by decide)
  · exact by_five 2013 ![2,4,4,5,14] (by decide)
  · exact by_five 2014 ![3,2,8,9,12] (by decide)
  · exact by_five 2015 ![0,6,9,9,11] (by decide)
  · exact by_five 2016 ![1,6,9,9,11] (by decide)
  · exact by_five 2017 ![1,2,10,10,10] (by decide)
  · exact by_five 2018 ![0,3,3,6,14] (by decide)
  · exact by_five 2019 ![4,6,9,10,10] (by decide)
  · exact by_five 2020 ![1,2,7,11,11] (by decide)
  · exact by_five 2021 ![2,6,9,9,11] (by decide)
  · exact by_five 2022 ![0,6,7,9,12] (by decide)
  · exact by_five 2023 ![1,6,7,9,12] (by decide)
  · exact by_five 2024 ![1,7,7,10,11] (by decide)

theorem tile_2025 (n : ℕ) (hl : 2025 ≤ n) (hr : n ≤ 2031) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2025 ![9,6,7,9,10] (by decide)
  · exact by_five 2026 ![3,4,4,5,14] (by decide)
  · exact by_five 2027 ![5,4,5,8,13] (by decide)
  · exact by_five 2028 ![0,8,8,10,10] (by decide)
  · exact by_five 2029 ![1,8,8,10,10] (by decide)
  · exact by_five 2030 ![1,3,10,10,10] (by decide)
  · exact by_five 2031 ![1,2,4,6,14] (by decide)

theorem block_1947 (n : ℕ) (hl : 1947 ≤ n) (hr : n ≤ 2031) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  by_cases h0 : n ≤ 1959
  · exact tile_1947 n (by omega) h0
  by_cases h1 : n ≤ 1972
  · exact tile_1960 n (by omega) h1
  by_cases h2 : n ≤ 1985
  · exact tile_1973 n (by omega) h2
  by_cases h3 : n ≤ 1998
  · exact tile_1986 n (by omega) h3
  by_cases h4 : n ≤ 2011
  · exact tile_1999 n (by omega) h4
  by_cases h5 : n ≤ 2024
  · exact tile_2012 n (by omega) h5
  exact tile_2025 n (by omega) hr

theorem tile_2263 (n : ℕ) (hl : 2263 ≤ n) (hr : n ≤ 2275) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2263 ![3,7,7,11,11] (by decide)
  · exact by_five 2264 ![4,7,8,9,12] (by decide)
  · exact by_five 2265 ![1,1,5,8,14] (by decide)
  · exact by_five 2266 ![0,4,4,8,14] (by decide)
  · exact by_five 2267 ![11,8,8,8,8] (by decide)
  · exact by_five 2268 ![3,8,8,10,11] (by decide)
  · exact by_five 2269 ![3,3,10,10,11] (by decide)
  · exact by_five 2270 ![1,2,5,8,14] (by decide)
  · exact by_five 2271 ![4,4,4,10,13] (by decide)
  · exact by_five 2272 ![2,4,4,8,14] (by decide)
  · exact by_five 2273 ![5,8,8,8,12] (by decide)
  · exact by_five 2274 ![8,3,5,10,12] (by decide)
  · exact by_five 2275 ![6,5,7,8,13] (by decide)

theorem tile_2276 (n : ℕ) (hl : 2276 ≤ n) (hr : n ≤ 2288) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2276 ![4,1,10,10,11] (by decide)
  · exact by_five 2277 ![4,4,7,9,13] (by decide)
  · exact by_five 2278 ![1,2,9,11,11] (by decide)
  · exact by_five 2279 ![4,5,5,7,14] (by decide)
  · exact by_five 2280 ![5,2,7,9,13] (by decide)
  · exact by_five 2281 ![5,6,9,10,11] (by decide)
  · exact by_five 2282 ![6,7,8,10,11] (by decide)
  · exact by_five 2283 ![6,9,9,9,10] (by decide)
  · exact by_five 2284 ![0,2,7,11,12] (by decide)
  · exact by_five 2285 ![3,4,4,8,14] (by decide)
  · exact by_five 2286 ![4,5,8,8,13] (by decide)
  · exact by_five 2287 ![4,3,5,10,13] (by decide)
  · exact by_five 2288 ![4,7,7,11,11] (by decide)

theorem tile_2289 (n : ℕ) (hl : 2289 ≤ n) (hr : n ≤ 2301) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2289 ![1,7,7,10,12] (by decide)
  · exact by_five 2290 ![0,3,9,11,11] (by decide)
  · exact by_five 2291 ![7,7,9,10,10] (by decide)
  · exact by_five 2292 ![1,2,6,10,13] (by decide)
  · exact by_five 2293 ![4,8,8,10,11] (by decide)
  · exact by_five 2294 ![2,7,7,10,12] (by decide)
  · exact by_five 2295 ![1,1,3,3,15] (by decide)
  · exact by_five 2296 ![8,5,5,11,11] (by decide)
  · exact by_five 2297 ![2,2,6,10,13] (by decide)
  · exact by_five 2298 ![5,8,9,9,11] (by decide)
  · exact by_five 2299 ![11,7,8,8,9] (by decide)
  · exact by_five 2300 ![8,9,9,9,9] (by decide)
  · exact by_five 2301 ![3,3,5,8,14] (by decide)

theorem tile_2302 (n : ℕ) (hl : 2302 ≤ n) (hr : n ≤ 2314) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2302 ![10,6,6,10,10] (by decide)
  · exact by_five 2303 ![3,2,7,11,12] (by decide)
  · exact by_five 2304 ![5,5,9,9,12] (by decide)
  · exact by_five 2305 ![5,7,8,9,12] (by decide)
  · exact by_five 2306 ![7,7,8,8,12] (by decide)
  · exact by_five 2307 ![3,7,7,10,12] (by decide)
  · exact by_five 2308 ![6,7,7,7,13] (by decide)
  · exact by_five 2309 ![0,5,5,10,13] (by decide)
  · exact by_five 2310 ![1,5,5,10,13] (by decide)
  · exact by_five 2311 ![0,2,2,4,15] (by decide)
  · exact by_five 2312 ![5,4,4,10,13] (by decide)
  · exact by_five 2313 ![2,4,5,8,14] (by decide)
  · exact by_five 2314 ![2,2,8,9,13] (by decide)

theorem tile_2315 (n : ℕ) (hl : 2315 ≤ n) (hr : n ≤ 2327) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2315 ![2,5,5,10,13] (by decide)
  · exact by_five 2316 ![4,1,9,11,11] (by decide)
  · exact by_five 2317 ![2,2,2,4,15] (by decide)
  · exact by_five 2318 ![5,4,7,9,13] (by decide)
  · exact by_five 2319 ![6,8,9,10,10] (by decide)
  · exact by_five 2320 ![5,5,5,7,14] (by decide)
  · exact by_five 2321 ![4,2,9,11,11] (by decide)
  · exact by_five 2322 ![0,4,7,11,12] (by decide)
  · exact by_five 2323 ![1,4,7,11,12] (by decide)
  · exact by_five 2324 ![10,2,9,9,10] (by decide)
  · exact by_five 2325 ![7,4,9,10,11] (by decide)
  · exact by_five 2326 ![7,5,10,10,10] (by decide)
  · exact by_five 2327 ![5,5,8,8,13] (by decide)

theorem tile_2328 (n : ℕ) (hl : 2328 ≤ n) (hr : n ≤ 2340) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2328 ![3,5,5,10,13] (by decide)
  · exact by_five 2329 ![5,7,7,11,11] (by decide)
  · exact by_five 2330 ![3,2,2,4,15] (by decide)
  · exact by_five 2331 ![7,7,9,9,11] (by decide)
  · exact by_five 2332 ![4,7,7,10,12] (by decide)
  · exact by_five 2333 ![0,8,8,9,12] (by decide)
  · exact by_five 2334 ![5,8,8,10,11] (by decide)
  · exact by_five 2335 ![5,3,10,10,11] (by decide)
  · exact by_five 2336 ![10,8,8,9,9] (by decide)
  · exact by_five 2337 ![9,3,9,10,10] (by decide)
  · exact by_five 2338 ![7,7,7,9,12] (by decide)
  · exact by_five 2339 ![2,8,8,9,12] (by decide)
  · exact by_five 2340 ![1,6,6,11,12] (by decide)

theorem tile_2341 (n : ℕ) (hl : 2341 ≤ n) (hr : n ≤ 2353) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2341 ![3,4,7,11,12] (by decide)
  · exact by_five 2342 ![6,6,9,10,11] (by decide)
  · exact by_five 2343 ![2,2,3,12,12] (by decide)
  · exact by_five 2344 ![0,1,4,4,15] (by decide)
  · exact by_five 2345 ![2,6,6,11,12] (by decide)
  · exact by_five 2346 ![7,2,4,7,14] (by decide)
  · exact by_five 2347 ![6,4,8,8,13] (by decide)
  · exact by_five 2348 ![4,3,6,10,13] (by decide)
  · exact by_five 2349 ![7,6,6,10,12] (by decide)
  · exact by_five 2350 ![0,3,3,12,12] (by decide)
  · exact by_five 2351 ![4,4,5,8,14] (by decide)
  · exact by_five 2352 ![3,8,8,9,12] (by decide)
  · exact by_five 2353 ![4,5,5,10,13] (by decide)

theorem tile_2354 (n : ℕ) (hl : 2354 ≤ n) (hr : n ≤ 2366) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2354 ![0,8,10,10,10] (by decide)
  · exact by_five 2355 ![1,8,10,10,10] (by decide)
  · exact by_five 2356 ![2,3,3,12,12] (by decide)
  · exact by_five 2357 ![5,1,9,11,11] (by decide)
  · exact by_five 2358 ![0,9,9,9,11] (by decide)
  · exact by_five 2359 ![1,9,9,9,11] (by decide)
  · exact by_five 2360 ![2,8,10,10,10] (by decide)
  · exact by_five 2361 ![5,1,1,3,15] (by decide)
  · exact by_five 2362 ![10,4,9,9,10] (by decide)
  · exact by_five 2363 ![0,5,7,11,12] (by decide)
  · exact by_five 2364 ![2,9,9,9,11] (by decide)
  · exact by_five 2365 ![6,5,9,9,12] (by decide)
  · exact by_five 2366 ![6,7,8,9,12] (by decide)

theorem tile_2367 (n : ℕ) (hl : 2367 ≤ n) (hr : n ≤ 2379) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2367 ![7,7,8,10,11] (by decide)
  · exact by_five 2368 ![7,9,9,9,10] (by decide)
  · exact by_five 2369 ![2,5,7,11,12] (by decide)
  · exact by_five 2370 ![0,0,7,10,13] (by decide)
  · exact by_five 2371 ![9,2,7,9,12] (by decide)
  · exact by_five 2372 ![8,8,8,10,10] (by decide)
  · exact by_five 2373 ![3,8,10,10,10] (by decide)
  · exact by_five 2374 ![1,2,4,9,14] (by decide)
  · exact by_five 2375 ![5,3,9,11,11] (by decide)
  · exact by_five 2376 ![8,3,7,11,11] (by decide)
  · exact by_five 2377 ![3,9,9,9,11] (by decide)
  · exact by_five 2378 ![1,6,10,10,11] (by decide)
  · exact by_five 2379 ![6,4,7,9,13] (by decide)

theorem tile_2380 (n : ℕ) (hl : 2380 ≤ n) (hr : n ≤ 2392) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2380 ![9,3,3,3,14] (by decide)
  · exact by_five 2381 ![0,5,7,7,14] (by decide)
  · exact by_five 2382 ![3,5,7,11,12] (by decide)
  · exact by_five 2383 ![2,6,10,10,11] (by decide)
  · exact by_five 2384 ![14,4,4,7,7] (by decide)
  · exact by_five 2385 ![0,1,4,5,15] (by decide)
  · exact by_five 2386 ![0,3,4,9,14] (by decide)
  · exact by_five 2387 ![10,6,7,10,10] (by decide)
  · exact by_five 2388 ![0,7,8,8,13] (by decide)
  · exact by_five 2389 ![1,7,8,8,13] (by decide)
  · exact by_five 2390 ![6,7,7,11,11] (by decide)
  · exact by_five 2391 ![1,2,4,5,15] (by decide)
  · exact by_five 2392 ![5,4,5,8,14] (by decide)

theorem tile_2393 (n : ℕ) (hl : 2393 ≤ n) (hr : n ≤ 2405) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2393 ![7,7,7,7,13] (by decide)
  · exact by_five 2394 ![0,8,9,10,11] (by decide)
  · exact by_five 2395 ![1,8,9,10,11] (by decide)
  · exact by_five 2396 ![3,6,10,10,11] (by decide)
  · exact by_five 2397 ![3,3,3,5,15] (by decide)
  · exact by_five 2398 ![4,8,10,10,10] (by decide)
  · exact by_five 2399 ![1,1,5,12,12] (by decide)
  · exact by_five 2400 ![2,8,9,10,11] (by decide)
  · exact by_five 2401 ![11,4,7,8,11] (by decide)
  · exact by_five 2402 ![4,9,9,9,11] (by decide)
  · exact by_five 2403 ![9,5,9,10,10] (by decide)
  · exact by_five 2404 ![7,8,9,10,10] (by decide)
  · exact by_five 2405 ![3,3,4,9,14] (by decide)

theorem tile_2406 (n : ℕ) (hl : 2406 ≤ n) (hr : n ≤ 2418) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2406 ![2,5,9,10,12] (by decide)
  · exact by_five 2407 ![3,7,8,8,13] (by decide)
  · exact by_five 2408 ![3,3,7,10,13] (by decide)
  · exact by_five 2409 ![3,2,4,5,15] (by decide)
  · exact by_five 2410 ![0,3,8,11,12] (by decide)
  · exact by_five 2411 ![0,4,4,9,14] (by decide)
  · exact by_five 2412 ![11,8,8,8,9] (by decide)
  · exact by_five 2413 ![3,8,9,10,11] (by decide)
  · exact by_five 2414 ![0,4,7,10,13] (by decide)
  · exact by_five 2415 ![0,2,7,8,14] (by decide)
  · exact by_five 2416 ![0,3,5,12,12] (by decide)
  · exact by_five 2417 ![0,6,9,11,11] (by decide)
  · exact by_five 2418 ![5,8,8,9,12] (by decide)

theorem tile_2419 (n : ℕ) (hl : 2419 ≤ n) (hr : n ≤ 2431) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2419 ![7,8,8,8,12] (by decide)
  · exact by_five 2420 ![8,3,7,10,12] (by decide)
  · exact by_five 2421 ![4,6,10,10,11] (by decide)
  · exact by_five 2422 ![2,3,5,12,12] (by decide)
  · exact by_five 2423 ![2,6,9,11,11] (by decide)
  · exact by_five 2424 ![0,6,7,11,12] (by decide)
  · exact by_five 2425 ![1,6,7,11,12] (by decide)
  · exact by_five 2426 ![12,6,6,9,9] (by decide)
  · exact by_five 2427 ![7,6,9,10,11] (by decide)
  · exact by_five 2428 ![0,3,7,8,14] (by decide)
  · exact by_five 2429 ![1,3,7,8,14] (by decide)
  · exact by_five 2430 ![2,6,7,11,12] (by decide)
  · exact by_five 2431 ![8,4,5,9,13] (by decide)

theorem tile_2432 (n : ℕ) (hl : 2432 ≤ n) (hr : n ≤ 2443) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  interval_cases n
  · exact by_five 2432 ![4,7,8,8,13] (by decide)
  · exact by_five 2433 ![8,5,5,5,14] (by decide)
  · exact by_five 2434 ![6,7,7,10,12] (by decide)
  · exact by_five 2435 ![0,4,8,11,12] (by decide)
  · exact by_five 2436 ![3,6,9,11,11] (by decide)
  · exact by_five 2437 ![6,2,6,10,13] (by decide)
  · exact by_five 2438 ![4,8,9,10,11] (by decide)
  · exact by_five 2439 ![5,8,10,10,10] (by decide)
  · exact by_five 2440 ![1,3,3,6,15] (by decide)
  · exact by_five 2441 ![9,5,5,11,11] (by decide)
  · exact by_five 2442 ![0,6,7,7,14] (by decide)
  · exact by_five 2443 ![5,9,9,9,11] (by decide)

theorem block_2263 (n : ℕ) (hl : 2263 ≤ n) (hr : n ≤ 2443) :
    (∃ f : Fin 5 → ℕ, n = ∑ j, octahedral (f j)) := by
  by_cases h0 : n ≤ 2275
  · exact tile_2263 n (by omega) h0
  by_cases h1 : n ≤ 2288
  · exact tile_2276 n (by omega) h1
  by_cases h2 : n ≤ 2301
  · exact tile_2289 n (by omega) h2
  by_cases h3 : n ≤ 2314
  · exact tile_2302 n (by omega) h3
  by_cases h4 : n ≤ 2327
  · exact tile_2315 n (by omega) h4
  by_cases h5 : n ≤ 2340
  · exact tile_2328 n (by omega) h5
  by_cases h6 : n ≤ 2353
  · exact tile_2341 n (by omega) h6
  by_cases h7 : n ≤ 2366
  · exact tile_2354 n (by omega) h7
  by_cases h8 : n ≤ 2379
  · exact tile_2367 n (by omega) h8
  by_cases h9 : n ≤ 2392
  · exact tile_2380 n (by omega) h9
  by_cases h10 : n ≤ 2405
  · exact tile_2393 n (by omega) h10
  by_cases h11 : n ≤ 2418
  · exact tile_2406 n (by omega) h11
  by_cases h12 : n ≤ 2431
  · exact tile_2419 n (by omega) h12
  exact tile_2432 n (by omega) hr

/-- Just two short five-sum intervals bridge the small range. -/
theorem small_gap (n : ℕ) (hl : 2000 < n) (hh : n < 11580) :
    ∃ f : Fin 7 → ℕ, n = ∑ j, octahedral (f j) := by
  have h6 : ∀ t : ℕ, 1947 ≤ t → t ≤ 3113 →
      ∃ f : Fin 6 → ℕ, t = ∑ j, octahedral (f j) := by
    intro t t1 t2
    by_cases h : t ≤ 2262
    · exact extend block_1947 6 (by decide) t t1 h
    · exact extend block_2263 9 (by decide) t (by omega) t2
  exact extend h6 23 (by decide) n (by omega) (by
    change n ≤ 12337
    omega)

theorem mid_gap (five : H1) (n : ℕ) (hl : 11580 ≤ n)
    (hh : n < 1208925819614629174706176) :
    ∃ f : Fin 7 → ℕ, n = ∑ j, octahedral (f j) := by
  have six : ∀ t : ℕ, 11580 ≤ t → t ≤ 33768941544696943 →
      ∃ f : Fin 6 → ℕ, t = ∑ j, octahedral (f j) :=
    extend (k:=5) (L:=11580) (U:=274877906943) five 369999 (by decide)
  exact extend six 124999999 (by decide) n hl (by
    change n ≤ 1302083367102274919696943
    omega)

/-- In any consecutive block of length 2^k starting sufficiently far to
the right, solve 2*x^3+x = 3*n modulo 2^k by lifting a bit at a time. -/
theorem shift_lift (n a k : ℕ) (ha : 3*n ≤ 2*a^3) :
    ∃ x e : ℕ, a ≤ x ∧ x < a+2^k ∧ 2*x^3+x = 3*n+2^k*e := by
  induction k with
  | zero =>
    refine ⟨a, 2*a^3+a-3*n, le_rfl, ?_, ?_⟩ <;> rw [pow_zero] <;> omega
  | succ k ih =>
    obtain ⟨x,e,lo,hi,eq⟩ := ih
    rw [pow_succ]
    by_cases h : e%2=0
    · refine ⟨x, e/2, lo, by omega, ?_⟩
      have he : e = 2*(e/2) := by omega
      rw [eq, mul_assoc (2^k) 2, ← he]
    · refine ⟨x+2^k, e/2+1+3*x^2+3*x*2^k+(2^k)^2, by omega, by omega, ?_⟩
      have he : e = 2*(e/2)+1 := by omega
      rw [he] at eq
      linarith only [eq]

/-- Reduce to a scale s that is a positive power of two. -/
theorem choose_scale (n : ℕ) (hn : 1208925819614629174706176 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 4*(33554432*2^k)^3 ≤ n ∧ n < 32*(33554432*2^k)^3 := by
  let L := Nat.log 8 (n / 4)
  have hl : 8^L ≤ n/4 := Nat.pow_log_le_self 8 (by omega)
  have hh : n/4 < 8^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hL : 26 ≤ L := by
    by_contra! h
    have hp : 8^(L+1) ≤ 8^26 := Nat.pow_le_pow_right (by decide) h
    norm_num at hp
    omega
  refine ⟨L-25, by omega, ?_⟩
  have es : 33554432 * 2^(L-25) = (2:ℕ)^L := by
    change 2^25 * 2^(L-25) = (2:ℕ)^L
    rw [← pow_add, Nat.add_sub_of_le (by omega : 25 ≤ L)]
  have ep : ((2:ℕ)^L)^3 = 8^L := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  rw [es,ep]
  rw [pow_succ] at hh
  omega

/-- An all-integer replacement for rounding a cube root. -/
theorem choose_cut (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, 2*a^3 < 3*n ∧ 3*n ≤ 2*(a+1)^3 := by
  have he : ∃ r : ℕ, 3*n ≤ 2*r^3 := by
    refine ⟨3*n, ?_⟩
    have h : 3*n ≤ (3*n)^3 := Nat.le_self_pow (by decide) _
    omega
  have h := Nat.find_spec he
  cases heq : Nat.find he with
  | zero => rw [heq] at h; norm_num at h; omega
  | succ a =>
    rw [heq] at h
    exact ⟨a,lt_of_not_ge (Nat.find_min he (by rw [heq]; exact Nat.lt_succ_self a)),h⟩

theorem normalized (n k : ℕ)
    (lo : 4*(33554432*2^k)^3 ≤ n) (hi : n < 32*(33554432*2^k)^3) :
    ∃ a x E y z : ℕ,
      2*a^3 < 3*n ∧ 3*n ≤ 2*(a+1)^3 ∧
      octahedral x = n + 268435456*2^k*E ∧
      60817408 ≤ y ∧ y < 122683392 ∧ z < 268435456 ∧
      y*2^k ≤ a ∧ a+1 ≤ (y+1)*2^k ∧
      a+1 + z*2^k ≤ x ∧ x ≤ a+(z+1)*2^k := by
  have hs : 0 < (2:ℕ)^k := by positivity
  obtain ⟨a,ha,hA⟩ := choose_cut n (lt_of_lt_of_le (by positivity) lo)
  obtain ⟨x,e,hx,hX,he⟩ := shift_lift n (a+1) (28+k) hA
  rw [pow_add, ← oct_scale] at he
  rw [pow_add] at hX
  have h3 : 3 ∣ 2^(28+k)*e := by
    rw [pow_add]
    exact (Nat.dvd_add_iff_right (dvd_mul_right 3 n)).mpr (he ▸ dvd_mul_right 3 (octahedral x))
  have hd : 3 ∣ e := (show Nat.Coprime 3 (2^(28+k)) from
    (by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left h3
  obtain ⟨E,rfl⟩ := hd
  have eq : octahedral x = n+268435456*2^k*E := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [he]
    norm_num
    ring
  let y := a/2^k
  let z := (x-(a+1))/2^k
  have h1 : y*2^k ≤ a := Nat.div_mul_le_self _ _
  have h2 : a+1 ≤ (y+1)*2^k := by
    have hh := Nat.lt_mul_div_succ a hs
    dsimp [y]
    rw [mul_comm]
    exact hh
  have h3 : a+1+z*2^k ≤ x := by
    have hh : z*2^k ≤ x-(a+1) := Nat.div_mul_le_self _ _
    omega
  have h4 : x ≤ a+(z+1)*2^k := by
    have hh : x-(a+1) < 2^k*(z+1) := Nat.lt_mul_div_succ _ hs
    rw [mul_comm (2^k)] at hh
    omega
  refine ⟨a,x,E,y,z,ha,hA,eq,?_,?_,?_,h1,h2,h3,h4⟩
  · by_contra! h
    have le := Nat.pow_le_pow_left (h2.trans (Nat.mul_le_mul_right _ h)) 3
    have hp : 0 < (2^k)^3 := by positivity
    linarith only [lo,hA,le,hp]
  · by_contra! h
    have le := Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ h).trans h1) 3
    linarith only [hi,ha,le]
  · by_contra! h
    have h5 := Nat.mul_le_mul_right (2^k) h
    norm_num at hX
    omega

theorem cube_dif (p q d : ℕ) (hp : p ≤ q) :
    (p+d)^3 + q^3 ≤ (q+d)^3 + p^3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  calc
    _ ≤ (p+d)^3 + (p+r)^3 + 3*r*d*(2*p+r+d) := Nat.le_add_right _ _
    _ = _ := by ring

/-- The rectangle test, applied using two rounded integer coordinates.
Both extrema contain (c+1)^3, since the changes in y and z have opposite effects. -/
theorem cube_box {n s A x y z J c : ℕ}
    (ha : 2*A^3 < 3*n) (hA : 3*n ≤ 2*(A+1)^3)
    (hy : y*s ≤ A) (hY : A+1 ≤ (y+1)*s)
    (hz : A+1+z*s ≤ x) (hZ : x ≤ A+(z+1)*s)
    (hj : z+1 ≤ J) (hc : J+c = y+z) :
    ∃ u : ℕ, 0 < u ∧ u ≤ A ∧ x = u+J*s ∧
      2*u^3 + 2*y^3*s^3 < 3*n+2*(c+1)^3*s^3 ∧
      3*n+2*(c+1)^3*s^3 ≤ 2*u^3+2*(y+1)^3*s^3 := by
  have he := congrArg (fun t : ℕ => t*s) hc
  change (J+c)*s = (y+z)*s at he
  rw [add_mul,add_mul] at he
  have ej := Nat.mul_le_mul_right s hj
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show J*s ≤ x by omega)
  have hup : 0 < u := by omega
  have hua : u ≤ A := by omega
  refine ⟨u,hup,hua,hu.trans (add_comm _ _),?_,?_⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hy
    rw [add_mul,one_mul] at hZ
    have hb : (c+1)*s ≤ y*s := Nat.mul_le_mul_right s (by omega)
    have h1 : u^3 ≤ ((c+1)*s+d)^3 :=
      Nat.pow_le_pow_left (by rw [add_mul,one_mul]; omega) _
    have h2 := cube_dif _ _ d hb
    rw [← hd] at h2
    linarith only [ha,h1,h2]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hY
    have he' : y*s+s = A+1+d := by simpa [add_mul] using hd
    have h1 : ((c+1)*s)^3 ≤ (u+d)^3 :=
      Nat.pow_le_pow_left (by rw [add_mul,one_mul]; omega) _
    have h2 := cube_dif u (A+1) d (by omega)
    rw [← hd] at h2
    linarith only [hA,h1,h2]

theorem scaled_centres (u w s f g i : ℕ) :
    3*(octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
      octahedral (i*(w*s)))) =
    2*u^3 + 4*(f^3+g^3+i^3)*w^3*s^3 + (u+2*(f+g+i)*w*s) := by
  rw [mul_add,oct_scale,mul_left_comm 3 2, mul_add 3, mul_add 3,oct_scale,oct_scale,oct_scale]
  ring

theorem size_box {n s A y c u f g i w a : ℕ}
    (hA : A+1 ≤ (y+1)*s) (hy : y < 122683392)
    (hu : 0 < u) (hua : u ≤ A)
    (hlo : 2*u^3+2*y^3*s^3 < 3*n+2*(c+1)^3*s^3)
    (hhi : 3*n+2*(c+1)^3*s^3 ≤ 2*u^3+2*(y+1)^3*s^3)
    (hf : f*w ≤ 122683392) (hg : g*w ≤ 122683392) (hi : i*w ≤ 122683392)
    (hb : (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912 ≤ y^3)
    (ht : (y+1)^3 ≤ (c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3) :
    let b := octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
      octahedral (i*(w*s)))
    b < n ∧ n < b + 4*a^3*(w*s)^3 := by
  let b := octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
    octahedral (i*(w*s)))
  have eq : 3*b = _ := scaled_centres u w s f g i
  change b < n ∧ n < b + 4*a^3*(w*s)^3
  constructor
  · have hya := Nat.mul_le_mul_right s (show y+1 ≤ 122683392 from hy)
    have hfs := Nat.mul_le_mul_right s hf
    have hgs := Nat.mul_le_mul_right s hg
    have his := Nat.mul_le_mul_right s hi
    have he : s ≤ s^3 := Nat.le_self_pow (by decide) _
    linarith only [Nat.mul_le_mul_right (s^3) hb, hya, hA, hua, hfs, hgs, his, he, eq, hlo]
  · linarith only [Nat.mul_le_mul_right (s^3) ht,hhi,eq,hu,Nat.zero_le ((f+g+i)*w*s)]

theorem lift_chart {s x e J f g i w r : ℕ} (hw : w ∣ 53496602689536)
    (h :
    let S := s%199674999606639329280
    let X := x%199674999606639329280
    let E := e%199674999606639329280
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040]) :
    J*(6*x^2+1)+2*J^3*s^2 ≡
      805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] := by
  have hd : 12*w*311040 ∣ 199674999606639329280 := by
    obtain ⟨k,hk⟩ := hw
    refine ⟨k, ?_⟩
    change 12*53496602689536*311040 = _
    rw [hk]; ring
  have hx := (Nat.mod_modEq x _).of_dvd hd
  have he := (Nat.mod_modEq e _).of_dvd hd
  have hs := (Nat.mod_modEq s _).of_dvd hd
  have hl := ((((hx.pow 2).mul_left 6).add (Nat.ModEq.refl 1)).mul_left J).add
    ((hs.pow 2).mul_left (2*J^3))
  have hm := (((hx.mul_left 6).mul_right (J^2)).mul hs)
  have hr := ((((he.mul_left 805306368).add hm).add
    ((hs.pow 2).mul_left (4*(f^3+g^3+i^3)*w^3))).add
    (Nat.ModEq.refl (2*(f+g+i)*w))).add (Nat.ModEq.refl (12*w*r))
  exact hl.symm.trans (Nat.ModEq.trans h hr)

/-- Use the congruence only at its actual modulus. The integer multiplier
is determined by its least nonnegative residue and the quotient. -/
theorem quotient_from_residue {p r d : ℕ} (hp : 0 < p) (hr : r < 311040)
    (he : 3*d ≡ p*r [MOD p*311040]) :
    ∃ m : ℕ, m%311040 = r ∧ 3*d = p*m := by
  have hl := Nat.mul_lt_mul_of_pos_left hr hp
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt hl] at he
  refine ⟨r+311040*(3*d/(p*311040)),?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · have h := Nat.mod_add_div (3*d) (p*311040)
    rw [he] at h
    rw [mul_add, ← mul_assoc p 311040]
    exact h.symm

theorem transfer {n s x e J u f g i w r : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hr : r < 311040)
    (he : octahedral x = n+268435456*s*e) (hx : x = u+J*s)
    (hc : J*(6*x^2+1)+2*J^3*s^2 ≡
      805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040])
    (hlo : octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
      octahedral (i*(w*s))) < n) :
    ∃ m : ℕ, m%311040 = r ∧
      n = octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
        octahedral (i*(w*s))) + 4*(w*s)*m := by
  let b := octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
    octahedral (i*(w*s)))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b ≤ n from hlo.le)
  have hb : 3*b = _ := scaled_centres u w s f g i
  let a := s*(805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+2*(f+g+i)*w)
  have hl : s*(J*(6*x^2+1)+2*J^3*s^2) = a+3*d := by
    have h := oct_scale x
    rw [he,hd] at h
    dsimp [a]
    rw [hx] at h ⊢
    linarith only [h,hb]
  have hh := hc.mul_left' s
  rw [hl, mul_add s _ (12*w*r)] at hh
  have h := hh.add_left_cancel' a
  rw [show s*(12*w*r) = 12*(w*s)*r by ring,
      show s*(12*w*311040) = 12*(w*s)*311040 by ring] at h
  obtain ⟨m,hm,hq⟩ := quotient_from_residue (by positivity) hr h
  refine ⟨m,hm,?_⟩
  change n = b + _
  linarith only [hd,hq]

theorem oct_pair (a x : ℕ) (h : x ≤ a) :
    octahedral (a+x) + octahedral (a-x) = 2*octahedral a + 4*a*x^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_add,oct_scale,oct_scale,mul_add 3 (2*octahedral _),mul_left_comm 3 2,oct_scale]
  ring

theorem pos_cons {k n : ℕ} (h : ∃ f : Fin k → ℕ,
    (∀ j, 0 < f j) ∧ n = ∑ j, octahedral (f j)) (i : ℕ) (hi : 0 < i) :
    ∃ f : Fin (k+1) → ℕ, (∀ j, 0 < f j) ∧ octahedral i+n = ∑ j, octahedral (f j) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨Fin.cons i f, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using hi
    | succ t => simpa using hf t
  · rw [Fin.sum_univ_succ]
    simp

theorem pos_pairs (u a b c x y z : ℕ)
    (hu : 0 < u) (hx : x < a) (hy : y < b) (hz : z < c) :
    ∃ f : Fin 7 → ℕ, (∀ j, 0 < f j) ∧
      octahedral u + 2*(octahedral a + octahedral b + octahedral c) +
        4*(a*x^2+b*y^2+c*z^2) = ∑ j, octahedral (f j) := by
  have h0 : ∃ f : Fin 0 → ℕ, (∀ j, 0 < f j) ∧ 0 = ∑ j, octahedral (f j) :=
    ⟨fun _ => 1, fun _ => Nat.zero_lt_one, by simp⟩
  have h := pos_cons (pos_cons (pos_cons (pos_cons (pos_cons (pos_cons (pos_cons h0 u hu)
    (a-x) (by omega)) (a+x) (by omega)) (b-y) (by omega)) (b+y) (by omega))
    (c-z) (by omega)) (c+z) (by omega)
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,?_⟩
  rw [← he]
  linarith only [oct_pair a x hx.le, oct_pair b y hy.le, oct_pair c z hz.le]

theorem force_coord {f a x m t : ℕ} (hf : a ≤ f) (hx : f*x^2 ≤ m) (hm : m < a^3*t^2) :
    x < f*t := by
  by_contra! h
  apply not_le_of_gt hm
  calc
    a^3*t^2 = a*(a*t)^2 := by ring
    _ ≤ f*x^2 := Nat.mul_le_mul hf (Nat.pow_le_pow_left ((Nat.mul_le_mul_right t hf).trans h) 2)
    _ ≤ m := hx

theorem from_form {n u f g i t a x y z m : ℕ}
    (hu : 0 < u) (hf : a ≤ f) (hg : a ≤ g) (hi : a ≤ i)
    (he : m = f*x^2 + g*y^2 + i*z^2)
    (hn : n = octahedral u + 2*(octahedral (f*t) + octahedral (g*t) +
        octahedral (i*t)) + 4*t*m)
    (hh : n < octahedral u + 2*(octahedral (f*t) + octahedral (g*t) +
        octahedral (i*t)) + 4*a^3*t^3) :
    ∃ k : Fin 7 → ℕ, (∀ j, 0 < k j) ∧ n = ∑ j, octahedral (k j) := by
  have hm : m < a^3*t^2 := by
    by_contra! h
    linarith only [hh,hn,Nat.mul_le_mul_left (4*t) h]
  have h1 : x < f*t := force_coord hf (by omega) hm
  have h2 : y < g*t := force_coord hg (by omega) hm
  have h3 : z < i*t := force_coord hi (by omega) hm
  obtain ⟨k,hk,hs⟩ := pos_pairs u (f*t) (g*t) (i*t) x y z hu h1 h2 h3
  refine ⟨k,hk,?_⟩
  rw [← hs,hn,he]
  ring

theorem pow_unit (k : ℕ) (hk : 1 ≤ k) :
    2^k%2 = 0 ∧ 2^k%3 ≠ 0 ∧ 2^k%5 ≠ 0 := by
  constructor
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    rw [ht,pow_add,pow_one,Nat.mul_mod_right]
  · constructor
    · intro h
      exact (by decide : ¬ 3 ∣ 2)
        ((by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
    · intro h
      exact (by decide : ¬ 5 ∣ 2)
        ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))

theorem large_pos (regular : H2) (cover : H3) (n : ℕ)
    (hn : 1208925819614629174706176 ≤ n) :
    ∃ k : Fin 7 → ℕ, (∀ j, 0 < k j) ∧ n = ∑ j, octahedral (k j) := by
  obtain ⟨k,hk,lo,hi⟩ := choose_scale n hn
  obtain ⟨a,x,e,y,z,h1,h2,hx,hl,hh,hz,y1,y2,z1,z2⟩ := normalized n k lo hi
  obtain ⟨p2,p3,p5⟩ := pow_unit k hk
  let L : ℕ := 199674999606639329280
  have hL : 0 < L := by decide
  obtain ⟨w,J,c,f,g,i,b,r,A,B,C,h,p,q,l,hw,hw',hj,hc,_,hf,hg,hi',
    hfw,hgw,hiw,hb,ht,hr,hmod,hg3,hh',hp,hq,hl',t2,t3,t5⟩ :=
    cover y z (2^k%L) (x%L) (e%L) hl hh hz (Nat.mod_lt _ hL) (Nat.mod_lt _ hL)
      (Nat.mod_lt _ hL)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ L)]; exact p2)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ L)]; exact p3)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ L)]; exact p5)
  obtain ⟨u,hu,hua,hxu,cl,ch⟩ := cube_box h1 h2 y1 y2 z1 z2 hj hc
  obtain ⟨low,high⟩ := size_box y2 hh hu hua cl ch hfw hgw hiw hb ht
  have he := lift_chart (s := 2^k) (x := x) (e := e) (J := J)
    (f := f) (g := g) (i := i) (r := r) hw' hmod
  obtain ⟨m,hm,hnm⟩ := transfer (by positivity) hw hr hx hxu he low
  have ht2 := congrArg (·%256) hm
  have ht3 := congrArg (·%243) hm
  have ht5 := congrArg (·%5) hm
  change m%311040%256 = r%256 at ht2
  change m%311040%243 = r%243 at ht3
  change m%311040%5 = r%5 at ht5
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 311040)] at ht2
  rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 311040)] at ht3
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 311040)] at ht5
  obtain ⟨X,Y,Z,hm'⟩ := regular A B C h m hg3 hh'
    (fun t ht heq => t2 t ht (heq.trans ht2))
    (fun t ht heq => t3 t ht (heq.trans ht3))
    (fun t ht heq => t5 t ht (heq.trans ht5))
  have eq : m = f*(p*X)^2+g*(q*Y)^2+i*(l*Z)^2 := by
    rw [hm',mul_add h,mul_add h,← mul_assoc h A,← mul_assoc h B,← mul_assoc h C,
        ← hp,← hq,← hl']
    ring
  exact from_form hu hf hg hi' eq hnm high

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282349_R1_H2_R1.H2 := by
  intro five regular cover n hn
  by_cases h1 : n < 11580
  · exact small_gap n hn h1
  by_cases h2 : n < 1208925819614629174706176
  · exact mid_gap five n (by omega) h2
  obtain ⟨k,_,h⟩ := large_pos regular cover n (by omega)
  exact ⟨k,h⟩

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2
